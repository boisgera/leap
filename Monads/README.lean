/-!

Total: 2h15.

Practical, IO and Id monads (~30 min)
  - [X] The `IO` monad, sequencing, `do` blocks, `←` and `return` (example).
  - [X] `for`, `while`, `repeat`, `break`, `continue` and mutable variables.
        Warning: the mutability is *local* to the do block and the *data*
        is still immutable
  - [X] Fibonacci : the naive FP version and the efficient one.
  - [X] The second version, rewritten in `IO`.
  - [X] The second version, rewritten in `Id`. `Id α = α` and `Id.run`.

State Monad (~45 min):
  - [X] Counting the number of recursive calls in the naive version:
        fib in `ℕ → ℕ → ℕ × ℕ` (args: `n` and `count`).
  - [X] The `StateM ℕ` monad. `StateM ℕ α = (ℕ → α × ℕ)`; rewrite the
        signature of fib (not the implementation).
        Show the invocation as a fun call, `run` and `run'`.
  - [X] Semantics of sequencing, `←` and `return` in `StateM σ`.
        Rewrite fib in a do block using that (and only that)
        (which means that we have to perform "manually" the +1 on
        the state).
  - [X] get, set, modify, rewrite partially.

Option Monad (~15 min):
  - [X] write a `Option ℕ` valued version of (the naive) fib, that
        chokes whenever an intermediate computation is > 255.
        No sugar initially, nested match stuff happen.
  - [X] semantics of `return`, `<-` and sequencing. Adapt the impl above
        with a do block. Introduce `failure`.

StateT, Monad Transformer (~15 min)
  - [X] Combine both sugary version in `StateT ℕ Option`.
        Pure magic, it works out of the box!

Theory (~30 min):
  - [X] pure, bind (>>=), signature from the monad type class. Diagram!
  - [X] relate pure to `return` :
        return = pure + short-circuit + implicit `return unit`),
  - [X] relate `>>=` to `<-` : `ma >>= f` is `f (← ma)`!
  - [X] explicit their semantics for `Id`, `State` and `Option`
        (implement the functions)
  - [X] desugar printing the timestamp and returning 0
  - [X] monadic laws (diagram only)

-/
