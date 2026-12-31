import GeneralDeltaChallenges.FlowScalarMesh

/-! # Binary arc flows and open boundaries on a split grid -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

variable {E V : Type} [DecidableEq V]

def unit (v u : V) : ℤ := if v = u then 1 else 0

def inc (t h : E → V) (e : E) (u : V) := unit (h e) u - unit (t e) u

def net [Fintype E] (t h : E → V) (x : E → ℤ) (u : V) := ∑ e, inc t h e u * x e

def BinaryExchange : Prop :=
  ∀ {E V : Type} [Fintype E] [DecidableEq V] (t h : E → V) (x y : E → ℤ) (u : V),
    (∀ e, Bit (x e)) → (∀ e, Bit (y e)) → net t h y u < net t h x u →
    ∃ v a b, net t h x v < net t h y v ∧ (∀ e, Bit (a e)) ∧ (∀ e, Bit (b e)) ∧
      (∀ e, a e + b e = x e + y e) ∧
      (∀ w, net t h a w = net t h x w - unit u w + unit v w) ∧
      (∀ w, net t h b w = net t h y w + unit u w - unit v w)

abbrev Node := ℕ ⊕ (Bool × ℕ × ℕ)
abbrev Arc (p m : ℕ) := Fin p × Fin m × Fin 3

variable {p m : ℕ}

def west (p r a : ℕ) : Node :=
  if a = 0 then .inl (p-1-r) else .inr (true,r,a-1)

def south (r a p : ℕ) : Node :=
  if r = 0 then .inl (p+a) else .inr (false,r-1,a)

def tail (e : Arc p m) : Node :=
  ![west p e.1 e.2.1, .inr (true,e.1.val,e.2.1.val), .inr (false,e.1.val,e.2.1.val)] e.2.2

def head (e : Arc p m) : Node :=
  ![.inr (false,e.1.val,e.2.1.val), south e.1 e.2.1 p, .inr (true,e.1.val,e.2.1.val)] e.2.2

def wire (H : Height) (e : Arc p m) : ℤ :=
  let r := e.1.val
  let a := e.2.1.val
  ![H r a - H (r+1) a,H r a - H r (a+1),H r a - H (r+1) (a+1)] e.2.2

def demand (p : ℕ) (S : Finset ℕ) : Node → ℤ
  | .inl i => (if i ∈ S then 1 else 0) - (if i < p then 1 else 0)
  | .inr _ => 0

def GridFlows : Prop :=
  ∀ {p m : ℕ} {S : Finset ℕ} (x : Arc p m → ℤ), Slots p m S →
    ((∀ e, Bit (x e)) ∧ net tail head x = demand p S ↔
      ∃ H, Admissible p m S H ∧ wire H = x)

end GroupOptimization.GeneralDeltaIP.FlowScalar
