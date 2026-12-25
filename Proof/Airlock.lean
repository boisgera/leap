
inductive Door where
  | outer
  | inner

inductive Status where
  | unlocked
  | locked

structure Airlock where
  outer : Status
  inner : Status
  occupancy : Nat

def safe (airlock : Airlock) : Prop :=
  ¬(airlock.outer = .unlocked ∧ airlock.inner = .unlocked)

abbrev AirlockM := StateT Airlock Option -- i.e. fun α => Airlock → Option (α × Airlock)

def Airlock.lock (door : Door) : AirlockM Unit := do
  let airlock ← get
  match door with
  | .outer => set {airlock with outer := .locked}
  | .inner => set {airlock with inner := .locked}

def Airlock.enter (door : Door) : AirlockM Unit := do
  let airlock ← get
  match door with
  | .outer =>
    match airlock.outer with
    | .unlocked => set {airlock with occupancy := airlock.occupancy + 1}
    | .locked => failure
  | .inner =>
    match airlock.inner with
    | .unlocked => set {airlock with occupancy := airlock.occupancy + 1}
    | .locked => failure

def Airlock.exit (door : Door) : AirlockM Unit := do
  let airlock ← get
  if airlock.occupancy = 0 then failure
  match door with
  | .outer =>
    match airlock.outer with
    | .unlocked => set {airlock with occupancy := airlock.occupancy - 1}
    | .locked => failure
  | .inner =>
    match airlock.inner with
    | .unlocked => set {airlock with occupancy := airlock.occupancy - 1}
    | .locked => failure

-- TODO: prove that if the initial airlock state is safe or errored,
--       the >>= applied to it is safe or errored for enter and exit.

-- TODO: implement lock and unlock. Define a sequence of actions,
--       prove that it's safe?
