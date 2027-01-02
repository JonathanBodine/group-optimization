module

public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer

/-!
# Deterministic programs (Section 2.3 and Appendix A)

Keep the integer machine of Papers I and II. Appendix A also allows a loop whose
test is computed at each iteration. This matters when the iteration count is
bounded in terms of a quantity that is neither a dimension nor supplied as an index.

A binary primitive reads a packed pair, including its tag, in `Cost.step`. Forming
that pair is a separate operation on the two unpacked operands (`Cost.formPair`).
The earlier papers' `Value.signedBinary` uses two's complement. Appendix A instead
records the sign and the low-to-high bits of the absolute value.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open GroupSFM.Machine

/-- Appendix A supplies 0 and 1 as both registers and indices. `start` stores register 1 and
index 1 alongside the input. Subtracting each unit from itself gives zero of the same type.
See “Initial values” in `Lemmas/ModelOfComputation.lean`. -/
def start (input : Value) : Value := .pair (.pair (.idx 1) (.rat 1)) input

/-- Appendix A. Integer code and the usual control operations, closed also under
loops that run until a computed test fails. -/
inductive Program where
  | code (p : ICode)
  | pair (left right : Program)
  | comp (first second : Program)
  | branch (test yes no : Program)
  | tab (count body : Program)
  | loop (count init body : Program)
  | whileLoop (test body : Program)

/-- Appendix A. Successful execution, with the costs of Model.lean. The last rule runs
the test on the current state, runs the body only on true, and charges also the final
false test. The witness n counts completed iterations and is never an input. -/
inductive Program.Exec : Program → Value → Cost → Value → Prop
  | code {p x a y} (run : IExec p x a y) : Exec (.code p) x a y
  | pair {p q x a b y z} (hp : Exec p x a y) (hq : Exec q x b z) :
      Exec (.pair p q) x (.pair a b y z) (.pair y z)
  | comp {p q x a b y z} (hp : Exec p x a y) (hq : Exec q y b z) :
      Exec (.comp p q) x (.join a b) z
  | branchT {p q r x a b y} (hp : Exec p x a (.bit true)) (hq : Exec q x b y) :
      Exec (.branch p q r) x (.join a b) y
  | branchF {p q r x a b y} (hp : Exec p x a (.bit false)) (hr : Exec r x b y) :
      Exec (.branch p q r) x (.join a b) y
  | tab {p q x a n b y} (hp : Exec p x a (.idx n))
      (hq : ∀ i : Fin n, Exec q (.pair x (.idx i.val)) (b i) (y i)) :
      Exec (.tab p q) x (.join a (.many b)) (.vec n y)
  | loop {p q r x a b n c} {y : ℕ → Value} (hp : Exec p x a (.idx n)) (hq : Exec q x b (y 0))
      (hr : ∀ i : Fin n, Exec r (.pair x (.pair (.idx i.val) (y i.val))) (c i)
        (y (i.val + 1))) :
      Exec (.loop p q r) x (.join a (.join b (.many c))) (y n)
  | whileLoop {test body n last} {y : ℕ → Value} {a b : Fin n → Cost}
      (tests : ∀ i : Fin n, Exec test (y i.val) (a i) (.bit true))
      (steps : ∀ i : Fin n, Exec body (y i.val) (b i) (y (i.val + 1)))
      (stop : Exec test (y n) last (.bit false)) :
      Exec (.whileLoop test body) (y 0)
        (.join (.many fun i : Fin n ↦ (a i).join (b i)) last) (y n)

/-- Section 2.3. One oracle-free run satisfies the operation bound and the register
bound. Only the latter uses the maximum bit length of a numerical input. -/
def StrongRun (q : Program) (d e s : ℕ) (input : Value) (accept : Value → Prop) : Prop :=
  ∃ t out, q.Exec (start input) t out ∧ t.calls = 0 ∧
    t.time ≤ (s + 2)^d ∧ t.bits ≤ (s + (start input).width + 2)^e ∧ accept out

/-- Section 2.3. Polynomial bit time on arrays of polynomially many entries.
Both operations and operand lengths must be polynomial in dimensions plus input
width. Their product, including the cost of register arithmetic, is polynomial too. -/
def BitRun (q : Program) (d e s : ℕ) (input : Value) (accept : Value → Prop) : Prop :=
  ∃ t out, q.Exec (start input) t out ∧ t.calls = 0 ∧
    t.time ≤ (s + (start input).width + 2)^d ∧
    t.bits ≤ (s + (start input).width + 2)^e ∧ accept out

/-- Theorem 1.3(i) and Appendix A. Only the work bound uses the values of W and B.
With `work = n + W + B + v + p` and `dimensions = n + v + p`, the register bound is
`(n + v + p + (start input).width + 2)^e`. Neither bound is supplied to the program.
An index i costs i + 1 words, so the word charge bounds computed indices. Section 4.2
counts points in a box to get `B ≤ (W + 1)^n`. Since W comes from the endpoints or the
supplied circuit bound, all index lengths are polynomial in the input encoding length. -/
def OperationRun (q : Program) (d e work dimensions : ℕ) (input : Value)
    (accept : Value → Prop) : Prop :=
  ∃ t out, q.Exec (start input) t out ∧ t.calls = 0 ∧
    t.time ≤ (work + 2)^d ∧ t.bits ≤ (dimensions + (start input).width + 2)^e ∧ accept out

/-- Section 2.3. Decode one of the three integer optimization replies of Paper II,
checking it against the stated maximization problem. -/
def Returns {n : ℕ} (correct : IP.Answer n → Prop) (out : Value) : Prop :=
  ∃ a, out = .ipAnswer a ∧ correct a

namespace StableBox

/-- Proposition 18.5 and Appendix A. Allow oracle calls in a loop with a computed test.
The recursion bound witnesses termination and is invisible to the program. Record
the cost of each test and body together and the cost of the final false test. -/
def loopRequests (test body : RunSpec) :
    ℕ → Value → ((l : ℕ) → (Fin l → Cost) → Cost → Value → Prop) → Prop
  | 0, _, _ => False
  | fuel + 1, x, post => test x fun a flag ↦
      match flag with
      | .bit false => post 0 Fin.elim0 a x
      | .bit true => body x fun b y ↦
        loopRequests test body fuel y fun l steps last z ↦
          post (l + 1) (Fin.cons (α := fun _ ↦ Cost) (a.join b) steps) last z
      | _ => False

/-- Proposition 18.5. Use Appendix A programs with the integer machine's request
semantics. Every legal choice among tied maximizers must work, even on repeat
queries. Loop charges agree with Program.Exec. -/
def withOracle (call : Value → Cost → Value → Prop) : Program → RunSpec
  | .code p => IWithRequests call p
  | .pair p q => RunSpec.pair (withOracle call p) (withOracle call q)
  | .comp p q => RunSpec.comp (withOracle call p) (withOracle call q)
  | .branch p q r => RunSpec.branch (withOracle call p) (withOracle call q) (withOracle call r)
  | .tab p q => RunSpec.tab (withOracle call p) (withOracle call q)
  | .loop p q r => RunSpec.loop (withOracle call p) (withOracle call q) (withOracle call r)
  | .whileLoop p q => fun x post ↦ ∃ fuel,
      loopRequests (withOracle call p) (withOracle call q) fuel x fun _ steps last z ↦
        post ((Cost.many steps).join last) z

/-- Proposition 18.5. Expose one control instruction of an integer or rational block.
`IWithRequests` and `WithRequests` use the same control rules as `withOracle`, so the
expanded program runs the same subprograms on the same inputs in the same order. -/
def pricingControl : ICode → Option Program
  | .pair p q => some (.pair (.code p) (.code q))
  | .comp p q => some (.comp (.code p) (.code q))
  | .branch p q r => some (.branch (.code p) (.code q) (.code r))
  | .tab p q => some (.tab (.code p) (.code q))
  | .loop p q r => some (.loop (.code p) (.code q) (.code r))
  | .rational (.pair p q) => some (.pair (.code (.rational p)) (.code (.rational q)))
  | .rational (.comp p q) => some (.comp (.code (.rational p)) (.code (.rational q)))
  | .rational (.branch p q r) =>
    some (.branch (.code (.rational p)) (.code (.rational q)) (.code (.rational r)))
  | .rational (.tab p q) => some (.tab (.code (.rational p)) (.code (.rational q)))
  | .rational (.loop p q r) =>
    some (.loop (.code (.rational p)) (.code (.rational q)) (.code (.rational r)))
  | .rational (.prim _) | .rational .ask | .divide => none

end StableBox

/-- Appendix A. Both counting conventions use the same control rules. With no oracle
each code leaf must be a primitive or a division. Pricing also admits calls and expands
composite code blocks, recursively keeping the same oracle. -/
inductive OperationCount :
    Option (Value → Cost → Value → Prop) → Program → Value → ℕ → Value → Prop
  | prim {p x y} (run : Prim.eval p x = some y) :
      OperationCount none (.code (.rational (.prim p))) x 1 y
  | divide {x a y} (run : IExec .divide x a y) : OperationCount none (.code .divide) x 1 y
  | instruction {call p x a y} (run : OperationCount none (.code p) x a y) :
      OperationCount (some call) (.code p) x a y
  | ask {call : Value → Cost → Value → Prop} {x t y} (reply : call x t y) :
      OperationCount (some call) (.code (.rational .ask)) x 0 y
  | control {call p q x a y} (expand : StableBox.pricingControl p = some q)
      (run : OperationCount (some call) q x a y) :
      OperationCount (some call) (.code p) x a y
  | pair {mode p q x y z a b} (hp : OperationCount mode p x a y)
      (hq : OperationCount mode q x b z) :
      OperationCount mode (.pair p q) x (a + b + 1) (.pair y z)
  | comp {mode p q x y z a b} (hp : OperationCount mode p x a y)
      (hq : OperationCount mode q y b z) :
      OperationCount mode (.comp p q) x (a + b) z
  | branch {mode p q r x y a b d} (test : OperationCount mode p x a (.bit d))
      (run : OperationCount mode (if d then q else r) x b y) :
      OperationCount mode (.branch p q r) x (a + b) y
  | tab {mode p q x n a} {b : Fin n → ℕ} {y : Fin n → Value}
      (hp : OperationCount mode p x a (.idx n))
      (hq : ∀ i : Fin n, OperationCount mode q (.pair x (.idx i.val)) (b i) (y i)) :
      OperationCount mode (.tab p q) x (a + ∑ i, b i) (.vec n y)
  | loop {mode p q r x n a b} {y : ℕ → Value} {c : Fin n → ℕ}
      (hp : OperationCount mode p x a (.idx n)) (hq : OperationCount mode q x b (y 0))
      (hr : ∀ i : Fin n, OperationCount mode r (.pair x (.pair (.idx i.val) (y i.val)))
        (c i) (y (i.val + 1))) :
      OperationCount mode (.loop p q r) x (a + b + ∑ i, c i) (y n)
  | stop {mode p q x a} (test : OperationCount mode p x a (.bit false)) :
      OperationCount mode (.whileLoop p q) x a x
  | step {mode p q x y z a b c} (test : OperationCount mode p x a (.bit true))
      (run : OperationCount mode q x b y)
      (rest : OperationCount mode (.whileLoop p q) y c z) :
      OperationCount mode (.whileLoop p q) x (a + b + c) z

/-- Lemma 3.3 (Interface) and Appendix A. Count operations before the quadratic word charges. Use
the shared program syntax with one primitive per code leaf. Charge pair formation, all body runs
and every test including the terminating test. The statement also requires an execution with the
ordinary word charges. The primitive syntax lets Lemma 12.2(iv) inspect every intermediate result,
even one subsequently discarded. -/
abbrev Interface.Operations := OperationCount none

/-- Proposition 18.5 and Appendix A. Each successful oracle run has an arithmetic count.
Expand code blocks by `pricingControl` down to primitives and division (one operation)
or requests (zero, charged separately by `withOracle`). For each choice of legal replies,
sum the counts of the executed subprograms, adding one for each pair formation.
The `step` and `stop` rules count every loop test, including the final false one. -/
abbrev StableBox.PricingOperations (call : Value → Cost → Value → Prop) :=
  OperationCount (some call)

end GroupOptimization.DeltaModularIP
