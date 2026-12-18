module

public import Challenges.Model

/-!
# Auxiliary expressions with literals

The compositional bounds for expressions use input projection, literal bits, indices and
rational constants. Pairing here charges only the join of the operand runs. This syntax
shares values, scalar queries and costs with Appendix D. Execution of these expressions
does not imply execution on the machine of Appendix D, whose programs have no literals
and must also pay for forming a pair. Statements about that machine use `Code`, `Exec`
and their integer counterparts directly.
-/

@[expose] public section
namespace GroupOptimization.GroupSFM.Machine.WithLiterals

inductive Prim where
  | arg | fst | snd | len | get
  | yes | no | not | and | or
  | zero | one | add | sub | mul | lt | eq
  | zeroQ | oneQ | addQ | subQ | mulQ | divQ | leQ

def Prim.eval : Prim → Value → Option Value
  | .arg, x => some x
  | .fst, .pair x _ => some x
  | .snd, .pair _ y => some y
  | .len, .vec n _ => some (.idx n)
  | .get, .pair (.vec n f) (.idx i) =>
    if h : i < n then some (f ⟨i, h⟩) else none
  | .yes, _ => some (.bit true)
  | .no, _ => some (.bit false)
  | .not, .bit x => some (.bit (!x))
  | .and, .pair (.bit x) (.bit y) => some (.bit (x && y))
  | .or, .pair (.bit x) (.bit y) => some (.bit (x || y))
  | .zero, _ => some (.idx 0)
  | .one, _ => some (.idx 1)
  | .add, .pair (.idx i) (.idx j) => some (.idx (i + j))
  | .sub, .pair (.idx i) (.idx j) => some (.idx (i - j))
  | .mul, .pair (.idx i) (.idx j) => some (.idx (i * j))
  | .lt, .pair (.idx i) (.idx j) => some (.bit (decide (i < j)))
  | .eq, .pair (.idx i) (.idx j) => some (.bit (decide (i = j)))
  | .zeroQ, _ => some (.rat 0)
  | .oneQ, _ => some (.rat 1)
  | .addQ, .pair (.rat p) (.rat q) => some (.rat (p + q))
  | .subQ, .pair (.rat p) (.rat q) => some (.rat (p - q))
  | .mulQ, .pair (.rat p) (.rat q) => some (.rat (p * q))
  | .divQ, .pair (.rat p) (.rat q) => if q = 0 then none else some (.rat (p / q))
  | .leQ, .pair (.rat p) (.rat q) => some (.bit (decide (p ≤ q)))
  | _, _ => none

inductive Code where
  | prim (op : Prim)
  | ask
  | pair (left right : Code)
  | comp (first second : Code)
  | branch (test yes no : Code)
  | tab (count body : Code)
  | loop (count init body : Code)

inductive Exec (o : Oracle) : Code → Value → Cost → Value → Prop
  | prim {p x y} (h : Prim.eval p x = some y) : Exec o (.prim p) x (.step x y) y
  | ask {A x} (h : o.legal A) (hx : x = .mask A) :
    Exec o .ask x (.query x (o.reply A)) (.rat (o.reply A))
  | pair {p q x a b y z} (hp : Exec o p x a y) (hq : Exec o q x b z) :
    Exec o (.pair p q) x (.join a b) (.pair y z)
  | comp {p q x a b y z} (hp : Exec o p x a y) (hq : Exec o q y b z) :
    Exec o (.comp p q) x (.join a b) z
  | branchT {p q r x a b y} (hp : Exec o p x a (.bit true)) (hq : Exec o q x b y) :
    Exec o (.branch p q r) x (.join a b) y
  | branchF {p q r x a b y} (hp : Exec o p x a (.bit false)) (hr : Exec o r x b y) :
    Exec o (.branch p q r) x (.join a b) y
  | tab {p q x a n b y} (hp : Exec o p x a (.idx n))
      (hq : ∀ i : Fin n, Exec o q (.pair x (.idx i.val)) (b i) (y i)) :
    Exec o (.tab p q) x (.join a (.many b)) (.vec n y)
  | loop {p q r x a b n c} {y : ℕ → Value} (hp : Exec o p x a (.idx n)) (hq : Exec o q x b (y 0))
      (hr : ∀ i : Fin n, Exec o r (.pair x (.pair (.idx i.val) (y i.val))) (c i)
        (y (i.val + 1))) :
    Exec o (.loop p q r) x (.join a (.join b (.many c))) (y n)

inductive ICode where
  | rational (p : Code)
  | divide
  | pair (left right : ICode)
  | comp (first second : ICode)
  | branch (test yes no : ICode)
  | tab (count body : ICode)
  | loop (count init body : ICode)

inductive IExec : ICode → Value → Cost → Value → Prop
  | rational {p x a y} (h : Exec silent p x a y) : IExec (.rational p) x a y
  | divide {a b : ℤ} {x y : Value} (hb : 0 < b) (hx : x = .integerPair a b)
      (hy : y = .integerPair (a / b) (a % b)) : IExec .divide x (.step x y) y
  | pair {p q x a b y z} (hp : IExec p x a y) (hq : IExec q x b z) :
    IExec (.pair p q) x (.join a b) (.pair y z)
  | comp {p q x a b y z} (hp : IExec p x a y) (hq : IExec q y b z) :
    IExec (.comp p q) x (.join a b) z
  | branchT {p q r x a b y} (hp : IExec p x a (.bit true)) (hq : IExec q x b y) :
    IExec (.branch p q r) x (.join a b) y
  | branchF {p q r x a b y} (hp : IExec p x a (.bit false)) (hr : IExec r x b y) :
    IExec (.branch p q r) x (.join a b) y
  | tab {p q x a n b y} (hp : IExec p x a (.idx n))
      (hq : ∀ i : Fin n, IExec q (.pair x (.idx i.val)) (b i) (y i)) :
    IExec (.tab p q) x (.join a (.many b)) (.vec n y)
  | loop {p q r x a b n c} {y : ℕ → Value} (hp : IExec p x a (.idx n)) (hq : IExec q x b (y 0))
      (hr : ∀ i : Fin n, IExec r (.pair x (.pair (.idx i.val) (y i.val))) (c i)
        (y (i.val + 1))) :
    IExec (.loop p q r) x (.join a (.join b (.many c))) (y n)

end GroupOptimization.GroupSFM.Machine.WithLiterals
