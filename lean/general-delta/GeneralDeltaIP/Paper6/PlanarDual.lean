import GeneralDeltaChallenges.Paper6Planar

/-! # Integral circulations and their orthogonal complements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Graph

variable {E V W : Type} [Fintype E] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (D : Graph E V)

theorem pair (x : E → ℤ) (a : V → ℤ) :
    ∑ e, x e * D.gradient a e = ∑ v, D.balance x v * a v := by
  simp only [balance,net,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun e _ ↦ ?_
  simp [gradient,inc,unit,sub_mul,mul_sub,ite_mul]

theorem total (x : E → ℤ) : ∑ v, D.balance x v = 0 := by
  simpa [gradient] using (D.pair x (fun _ ↦ 1)).symm

theorem orthogonal (x : E → ℤ) :
    D.balance x = 0 ↔ ∀ a, ∑ e, x e * D.gradient a e = 0 := by
  constructor
  · intro eq a
    simp [pair,eq]
  intro h
  funext v
  simpa [pair,unit,mul_ite] using h (unit v)

theorem sub (x y : E → ℤ) (v) :
    D.balance (x-y) v = D.balance x v - D.balance y v := by
  simp [balance,net,mul_sub,sum_sub_distrib]

theorem add (x y : E → ℤ) (v) :
    D.balance (x+y) v = D.balance x v + D.balance y v := by
  simp [balance,net,mul_add,sum_add_distrib]

def one (e : E) (j : E) : ℤ := if j = e then 1 else 0

theorem single (e : E) (v : V) :
    D.balance (one e) v = unit (D.h e) v - unit (D.t e) v := by
  simp [balance,net,one,mul_ite,inc]

theorem route (conn : D.connected) (base u : V) :
    ∃ x, D.balance x = fun v ↦ unit u v - unit base v := by
  let A := fun i ↦ ∃ x, D.balance x = fun v ↦ unit i v - unit base v
  have ha : A base := ⟨0,by ext; simp [balance,net]⟩
  have eq (e : E) : A (D.h e) ↔ A (D.t e) := by
    constructor
    · rintro ⟨x,h⟩
      exact ⟨x-one e,by funext v; rw [D.sub,h,single]; ring⟩
    rintro ⟨x,h⟩
    exact ⟨x+one e,by funext v; rw [D.add,h,single]; ring⟩
  have h := conn (fun v ↦ if A v then 1 else 0) (by
    funext e
    simp [gradient,eq]) u base
  by_contra bad
  have ne : ¬ A u := bad
  simp [ha,ne] at h

theorem exact_gradient (conn : D.connected) (base : V) (w : E → ℤ) :
    (∃ a, D.gradient a = w) ↔ ∀ x, D.balance x = 0 → ∑ e, x e * w e = 0 := by
  constructor
  · rintro ⟨a,rfl⟩ x h
    exact (D.orthogonal x).mp h a
  intro h
  choose f hf using D.route conn base
  refine ⟨fun v ↦ ∑ e, f v e * w e,?_⟩
  funext e
  have zero : D.balance (f (D.h e) - f (D.t e) - one e) = 0 := by
    funext v
    rw [D.sub,D.sub,hf,hf,single,Pi.zero_apply]
    ring
  have a := h _ zero
  simpa [gradient,one,sub_mul,sum_sub_distrib,ite_mul,sub_eq_zero] using a

variable {D} {F : Graph E W}

theorem duality (b : V) (c : D.connected) (g : F.connected)
    (size : Fintype.card V + Fintype.card W = Fintype.card E + 2)
    (direct : ∀ x, D.balance x = 0 ↔ ∃ a, F.gradient a = x) : D.dual F := by
  refine ⟨c,g,size,direct,?_⟩
  intro x
  rw [F.orthogonal,D.exact_gradient c b]
  constructor
  · intro h y hy
    obtain ⟨a,rfl⟩ := (direct y).mp hy
    simpa [mul_comm] using h a
  intro h a
  simpa [mul_comm] using h (F.gradient a) ((direct _).mpr ⟨a,rfl⟩)

theorem dual.symm (h : D.dual F) : F.dual D :=
  ⟨h.2.1,h.1,(Nat.add_comm _ _).trans h.2.2.1,h.2.2.2.2,h.2.2.2.1⟩

theorem dual.planar (h : D.dual F) : D.planar := ⟨W,_,_,F,h⟩

end Graph
end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
