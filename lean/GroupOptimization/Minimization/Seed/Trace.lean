import GroupOptimization.Minimization.Restrictions

namespace GroupOptimization.GroupSFM.Machine.Seed

/-- The first component holds the discrete unit. The second component is
a placeholder until a nonzero value has been found by legal scalar reads. -/
def seed (full : Bool) : Value :=
  .pair (.idx 1) (if full then .rat 1 else .idx 1)

def left : Code := .prim .fst
def right : Code := .prim .snd

def binary (p : Code) (op : Prim) : Code := .comp (.pair p p) (.prim op)

/-- Generate discrete constants from the input size and rational constants from
a separately computed unit. -/
def instruction : WithLiterals.Prim → Code
  | .arg => right
  | .one => left.comp left
  | .zero => binary (left.comp left) .sub
  | .yes => binary (left.comp left) .eq
  | .no => binary (left.comp left) .lt
  | .oneQ => left.comp right
  | .zeroQ => binary (left.comp right) .subQ
  | .fst => right.comp (.prim .fst)
  | .snd => right.comp (.prim .snd)
  | .len => right.comp (.prim .len)
  | .get => right.comp (.prim .get)
  | .not => right.comp (.prim .not)
  | .and => right.comp (.prim .and)
  | .or => right.comp (.prim .or)
  | .add => right.comp (.prim .add)
  | .sub => right.comp (.prim .sub)
  | .mul => right.comp (.prim .mul)
  | .lt => right.comp (.prim .lt)
  | .eq => right.comp (.prim .eq)
  | .addQ => right.comp (.prim .addQ)
  | .subQ => right.comp (.prim .subQ)
  | .mulQ => right.comp (.prim .mulQ)
  | .divQ => right.comp (.prim .divQ)
  | .leQ => right.comp (.prim .leQ)

/-- Move the loop index and state inside the argument, leaving the units outside. -/
def move : Code := .pair (left.comp left) (.pair (left.comp right) right)

def seq (p q : Code) : Code := .comp (.pair left p) q

def restart (p : Code) : Code :=
  .comp (.pair (.pair (left.comp left) (right.comp left)) (right.comp right)) p

def compile : WithLiterals.Code → Code
  | .prim p => instruction p
  | .ask => right.comp .ask
  | .pair p q => .pair (compile p) (compile q)
  | .comp p q => seq (compile p) (compile q)
  | .branch p q r => .branch (compile p) (compile q) (compile r)
  | .tab p q => .tab (compile p) (.comp move (compile q))
  | .loop p q r => .loop (compile p) (compile q) (.comp move (compile r))

def Allowed (full : Bool) (p : WithLiterals.Prim) :=
  p ≠ .zeroQ ∧ p ≠ .oneQ ∨ full = true

/-- Traces with the auxiliary costs. The program index already records the
translation to the machine without literals. Only the restart rule can pass
from discrete control to unrestricted arithmetic. -/
inductive Trace (o : Oracle) : Bool → Code → Value → Cost → Value → Prop
  | prim {f p x y} (ok : Allowed f p) (h : WithLiterals.Prim.eval p x = some y) : Trace o f (instruction p) x (.step x y) y
  | ask {f A x} (h : o.legal A) (hx : x = .mask A) :
    Trace o f (right.comp .ask) x (.query x (o.reply A)) (.rat (o.reply A))
  | pair {f p q x a b y z} (hp : Trace o f p x a y) (hq : Trace o f q x b z) :
    Trace o f (.pair p q) x (.join a b) (.pair y z)
  | comp {f p q x a b y z} (hp : Trace o f p x a y) (hq : Trace o f q y b z) :
    Trace o f (seq p q) x (.join a b) z
  | branchT {f p q r x a b y} (hp : Trace o f p x a (.bit true)) (hq : Trace o f q x b y) :
    Trace o f (.branch p q r) x (.join a b) y
  | branchF {f p q r x a b y} (hp : Trace o f p x a (.bit false)) (hr : Trace o f r x b y) :
    Trace o f (.branch p q r) x (.join a b) y
  | tab {f p q x a n b y} (hp : Trace o f p x a (.idx n))
      (hq : ∀ i : Fin n, Trace o f q (.pair x (.idx i.val)) (b i) (y i)) :
    Trace o f (.tab p (.comp move q)) x (.join a (.many b)) (.vec n y)
  | loop {f p q r x a b n c} {y : ℕ → Value} (hp : Trace o f p x a (.idx n)) (hq : Trace o f q x b (y 0))
      (hr : ∀ i : Fin n, Trace o f r (.pair x (.pair (.idx i.val) (y i.val))) (c i)
        (y (i.val + 1))) :
    Trace o f (.loop p q (.comp move r)) x (.join a (.join b (.many c))) (y n)

  | start {p x a y} (h : Trace o true p x a y) :
    Trace o false (restart p) (.pair (.rat 1) x) (.join (.step (.rat 1) (.rat 1)) a) y

variable {o : Oracle} {f : Bool} {p : Code} {x y : Value} {a : Cost}

theorem translated {q : WithLiterals.Code} (h : WithLiterals.Exec o q x a y) :
    Trace o true (compile q) x a y := by
  induction h with
  | prim e => exact .prim (.inr rfl) e
  | ask l e => exact .ask l e
  | pair _ _ ih jh => exact .pair ih jh
  | comp _ _ ih jh => exact .comp ih jh
  | branchT _ _ ih jh => exact .branchT ih jh
  | branchF _ _ ih jh => exact .branchF ih jh
  | tab _ _ ih jh => exact .tab ih jh
  | @loop _ _ _ _ _ _ _ _ v _ _ _ ih jh kh => exact .loop (y := v) ih jh kh

private theorem sq_le (k : ℕ) : k ≤ k^2 := Nat.le_self_pow (by decide) _

theorem Trace.sized (h : Trace o f p x a y) :
    a.calls ≤ a.time ∧ x.words ≤ a.time ∧ x.width ≤ a.bits ∧
      y.words ≤ a.time ∧ y.width ≤ a.bits := by
  induction h with
  | @prim _ _ x y _ h =>
    have := sq_le (x.words + y.words + 1)
    simp only [Cost.step]
    omega
  | @ask _ _ x _ _ =>
    have := sq_le (x.words + 1 + 1)
    simp only [Cost.query, Cost.answer, Cost.step, Value.words, Value.width]
    omega
  | pair _ _ ih jh =>
    simp only [Cost.join, Value.words, Value.width]
    omega
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    simp only [Cost.join]
    omega
  | @tab _ _ _ _ _ n b y _ _ ih jh =>
    have h1 := Cost.many_calls (a := b) fun i ↦ (jh i).1
    have h2 : (Value.vec n y).words ≤ (Cost.many b).time := by
      have hs : ∑ i, (y i).words ≤ ∑ i, (b i).time :=
        Finset.sum_le_sum fun i _ ↦ (jh i).2.2.2.1
      have := sq_le (n + 1)
      simp only [Value.words, Cost.many]
      omega
    have h3 : (Value.vec n y).width ≤ (Cost.many b).bits :=
      Finset.sup_le fun i _ ↦ (jh i).2.2.2.2.trans (Cost.many_le (a := b) i).2.2
    simp only [Cost.join]
    omega
  | @loop _ _ _ _ _ _ b n c y _ _ _ ih jh kh =>
    have h1 := Cost.many_calls (a := c) fun i ↦ (kh i).1
    have h2 : (y n).words ≤ (b.join (.many c)).time ∧
        (y n).width ≤ (b.join (.many c)).bits := by
      cases n with
      | zero => simp only [Cost.join]; omega
      | succ n =>
        have ht := kh ⟨n, Nat.lt_succ_self n⟩
        have hm := Cost.many_le (a := c) ⟨n, Nat.lt_succ_self n⟩
        simp only [Cost.join] at *
        omega
    simp only [Cost.join] at *
    omega

  | start _ ih =>
    simp only [Cost.join, Cost.step, Value.words, Value.width, RationalTape.ratSize_one]
    omega

end GroupOptimization.GroupSFM.Machine.Seed
