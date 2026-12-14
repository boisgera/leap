namespace Brainfuck

namespace V1

structure Data where
  tape : Array UInt8 := #[0]
  index : Nat := 0

partial def Data.incr (data : Data) : Data :=
  let tape := data.tape
  let index := data.index
  let value := tape[index]!
  { data with tape := tape.set! index (value + 1) }

partial def Data.decr (data : Data) : Data :=
  let tape := data.tape
  let index := data.index
  let value := tape[index]!
  { data with tape := tape.set! index (value - 1) }

def Data.right (data : Data) : Data :=
  let index := data.index + 1
  let tape :=
    if index < data.tape.size then
      data.tape
    else
      data.tape.push 0
  { tape , index }

def Data.left (data : Data) : Data :=
  { data with index := data.index - 1 }

def _root_.UInt8.toHex (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  "".pushn '0' (2 - s.length) ++ s

partial def Data.toStringAux (data : Data) (tag : Bool) : List String :=
  let tape := data.tape
  let index := data.index
  if tape.size = 0 then
    []
  else
    let value := tape[0]!
    let (s, tag) :=
      if index = 0 ∧ tag then
        (s!"[{value.toHex}]", false)
      else
        (value.toHex, tag)
    let data : Data := { tape := tape.drop 1, index := index - 1 }
    s :: data.toStringAux tag

def Data.toString (data : Data) : String :=
  data
    |>.toStringAux (tag := true)
    |> " ".intercalate


def testData : Data := ({} : Data).right.incr.right.incr.incr

#guard testData.toString = "00 01 [02]"
#guard testData.right.toString = "00 01 02 [00]"
#guard testData.left.toString = "00 [01] 02"
#guard testData.incr.toString = "00 01 [03]"
#guard testData.decr.toString = "00 01 [01]"

abbrev DataM := StateM Data

def incr : DataM Unit := modify Data.incr
def decr : DataM Unit := modify Data.decr
def left: DataM Unit := modify Data.left
def right : DataM Unit := modify Data.right

def modifyTestData : DataM Unit := do
  left ; incr
  left ; incr ; incr

def testData2 :=
  testData          -- start with testData
  |> modifyTestData -- i.e. apply modifyTestData.run
  |>.2              -- get the state out of the (value, state) pair

#guard testData2.toString == "[02] 02 02"

inductive Command where
  | incr
  | decr
  | left
  | right

def Command.toString (command : Command) : String :=
  match command with
  | incr => "+"
  | decr => "-"
  | left => "<"
  | right => ">"

def Command.exec (command : Command) : DataM Unit :=
  match command with
  | incr => V1.incr
  | decr => V1.decr
  | left => V1.left
  | right => V1.right

structure Program where
  commands : List Command := []

def Program.toString (program : Program) : String :=
  program.commands
    |>.map Command.toString
    |> "".intercalate

partial def Program.exec (program : Program) : DataM Unit := do
  match program.commands with
  | [] => return
  | command :: commands =>
    command.exec
    { commands : Program }.exec

def parseSymbol (symbol : Char) : Option Command :=
  match symbol with
  | '+' => Command.incr
  | '-' => Command.decr
  | '<' => Command.left
  | '>' => Command.right
  | _   => failure

partial def parseAux (symbols : List Char) : Option Program := do
  match symbols with
  | symbol :: symbols =>
    let command ← parseSymbol symbol
    let commands := (← parseAux symbols).commands
    let commands := command :: commands
    return { commands }
  | [] => some {}

def parse (src : String) : Option Program :=
  parseAux src.toList

/-!
This is how we would parse & run a program and display the tape
-/
#eval (do
  let prg ← parse ">+>++"
  return (prg.exec {}) |>.2 |>.toString
  : Option String
)
-- some "00 01 [02]"

/-!
`Program.exec` is a tape mutator ; we can chain the exec of two programs
-/
#eval (do
  let prg1 ← parse ">+>++"
  let prg2 ← parse "<+<++"
  let mut data : Data := {}
  (_, data) := prg1.exec data
  (_, data) := prg2.exec data
  return data.toString
  : Option String
)
-- some "[02] 02 02"

/-!
We can also use an inner do block with the state monad to have a more convenient
combination of program executions.
-/

#eval (do
  let prg1 ← parse ">+>++"
  let prg2 ← parse "<+<++"
  let combinedExec : DataM Unit := do prg1.exec ; prg2.exec
  return combinedExec.run {} |>.2 |>.toString
  : Option String
)
-- some "[02] 02 02"

def main (args : List String) : IO UInt32 := do
  let stderr ← IO.getStderr
  match args with
  | [] => stderr.putStrLn "brainfuck2 [FILE.bf]" ; return 1
  | filename :: _ =>
    let src ← IO.FS.readFile filename
    let prg? := parse src
    match prg? with
    | none => stderr.putStrLn "invalid program" ; return 1
    | some prg =>
      let data := (prg.exec {}).2
      IO.println data.toString
  return 0


end V1

namespace V2

mutual

inductive Command where
  | incr
  | decr
  | left
  | right
  | read
  | write
  | loop (program : Program)

structure Program where
  commands : List Command := []

end

mutual

partial def Command.toString (command : Command) : String :=
  match command with
  | .incr => "+"
  | .decr => "-"
  | .left => "<"
  | .right => ">"
  | .read => ","
  | .write => "."
  | .loop program => s!"[{program.toString}]"

partial def Program.toString (program : Program) : String :=
  program.commands
    |>.map Command.toString
    |> "".intercalate

end

structure Data where
  tape : Array UInt8 := #[0]
  index : Nat := 0

partial def Data.read (data : Data) : IO Data := do
  let stdin ← IO.getStdin
  let bytes ← stdin.read 1
  let byte := bytes[0]!
  return { data with tape := data.tape.set! data.index byte }

partial def Data.write (data : Data) : IO Unit := do
  let byte := data.tape[data.index]!
  let byteArray := ByteArray.mk #[byte]
  let stdout ← IO.getStdout
  stdout.write byteArray
  stdout.flush

partial def Data.incr (data : Data) : Data :=
  let tape := data.tape
  let index := data.index
  let value := tape[index]!
  { data with tape := tape.set! index (value + 1) }

partial def Data.decr (data : Data) : Data :=
  let tape := data.tape
  let index := data.index
  let value := tape[index]!
  { data with tape := tape.set! index (value - 1) }

def Data.right (data : Data) : Data :=
  let index := data.index + 1
  let tape :=
    if index < data.tape.size then
      data.tape
    else
      data.tape.push 0
  { tape , index }

def Data.left (data : Data) : Data :=
  { data with index := data.index - 1 }

partial def Data.toStringAux (data : Data) (tag : Bool) : List String :=
  let tape := data.tape
  let index := data.index
  if tape.size = 0 then
    []
  else
    let value := tape[0]!
    let (s, tag) :=
      if index = 0 ∧ tag then
        (s!"[{value.toHex}]", false)
      else
        (value.toHex, tag)
    let data : Data := { tape := tape.drop 1, index := index - 1 }
    s :: data.toStringAux tag

def Data.toString (data : Data) : String :=
  data
    |>.toStringAux (tag := true)
    |> " ".intercalate

def testData : Data := ({} : Data).right.incr.right.incr.incr

#guard testData.toString = "00 01 [02]"
#guard testData.right.toString = "00 01 02 [00]"
#guard testData.left.toString = "00 [01] 02"
#guard testData.incr.toString = "00 01 [03]"
#guard testData.decr.toString = "00 01 [01]"

-- DataM α = Data → IO (α × Data)
abbrev DataM := StateT Data IO

def read : DataM Unit := fun data => do
  let data ← data.read ; return ((), data)
def write : DataM Unit := fun data => do
  data.write ; return ((), data)
def incr : DataM Unit := modify Data.incr
def decr : DataM Unit := modify Data.decr
def left: DataM Unit := modify Data.left
def right : DataM Unit := modify Data.right

mutual

partial def Command.exec (command : Command) : DataM Unit := do
  match command with
  | .incr => V2.incr
  | .decr => V2.decr
  | .left => V2.left
  | .right => V2.right
  | .read => V2.read
  | .write => V2.write
  | .loop program => do
      let data ← get
      if data.tape[data.index]! ≠ 0 then
        let prg : Program := {
          commands := program.commands ++ [Command.loop program]
        }
        prg.exec

partial def Program.exec (program : Program) : DataM Unit := do
  match program.commands with
  | [] => return
  | command :: commands =>
    command.exec
    { commands : Program }.exec

end

/--
Read one symbol, display the symbol and the next two in ASCII order
-/
def test : IO Unit := do
  let program : Program := {
    commands := [
      .read,
      .right,
      .incr,
      .incr,
      .incr,
      .loop { commands := [.left, .write, .incr, .right, .decr] }
    ]
  }
  IO.println s!"program: {program.toString}"
  _ ← program.exec.run {}

-- ParserM α = List Char → Option (α × (List Char))
abbrev ParserM := StateT (List Char) Option

def parseIncr : ParserM Command := do
  match (← get) with
  | '+' :: tokens =>
    set tokens
    return Command.incr
  | _ => failure

def parseDecr : ParserM Command := do
  match (← get) with
  | '-' :: tokens =>
    set tokens
    return Command.decr
  | _ => failure

def parseLeft : ParserM Command := do
  match (← get) with
  | '<' :: tokens =>
    set tokens
    return Command.left
  | _ => failure

def parseRight : ParserM Command := do
  match (← get) with
  | '>' :: tokens =>
    set tokens
    return Command.right
  | _ => failure

def parseRead : ParserM Command := do
  match (← get) with
  | ',' :: tokens =>
    set tokens
    return Command.read
  | _ => failure

def parseWrite : ParserM Command := do
  match (← get) with
  | '.' :: tokens =>
    set tokens
    return Command.write
  | _ => failure

def parseSimpleCommand : ParserM Command :=
  parseIncr
  <|> parseDecr
  <|> parseLeft
  <|> parseRight
  <|> parseRead
  <|> parseWrite

def parseOpenBracket : ParserM Unit := do
  match (← get) with
  | '[' :: tokens =>
    set tokens
  | _ => failure

def parseClosedBracket : ParserM Unit := do
  match (← get) with
  | ']' :: tokens =>
    set tokens
  | _ => failure

mutual

partial def parseCommand : ParserM Command :=
  parseSimpleCommand <|> parseLoop

partial def parseLoop : ParserM Command := do
  parseOpenBracket
  let commands ← parseCommands
  parseClosedBracket
  return Command.loop { commands := commands }

partial def parseCommands : ParserM (List Command) := do
  let mut commands := []
  repeat
    try
      commands := (← parseCommand) :: commands
    catch _ =>
      break
  return commands.reverse

-- Functional alternative:
partial def parseCommands' : ParserM (List Command) := fun tokens =>
  match parseCommand tokens with
  | none => some ([], tokens)
  | some (command, tokens) =>
    match parseCommands' tokens with
    | none => none -- never happens: parseCommands' always succeeds
    | some (commands, tokens) => some (command :: commands, tokens)

end

def parse (src : String) : Option Program :=
  let tokens := src.toList
  match parseCommands.run tokens with
  | some (commands, []) => return { commands } -- parsed up to the end
  | _ => failure -- error (impossible actually) or partial parse

#eval do
  let prg ← parse ",>+++[<.+>-]"
  return prg.toString

def main (args : List String) : IO UInt32 := do
  let stderr ← IO.getStderr
  match args with
  | [] => stderr.putStrLn "brainfuck2 [FILE.bf]" ; return 1
  | filename :: _ =>
    let src ← IO.FS.readFile filename
    let prg? := parse src
    match prg? with
    | none =>
      stderr.putStrLn "invalid program" ; return 1
    | some prg =>
      _ ←  prg.exec {} -- discard data
  return 0
end V2

end Brainfuck

-- def main := Brainfuck.V1.main
def main := Brainfuck.V2.main
