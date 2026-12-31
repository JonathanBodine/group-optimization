import GeneralDeltaIP.FlowTariff.Control

/-! # Dual probes for balances and the individual cut inequalities -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

theorem bare (h : (model f c true).Cert Z) (p : V → ℤ) (r : ℤ) (hr : r ≤ 0) :
    (Z.q:ℤ) * r ≤ r * gain (usage Z.y) + p ⬝ᵥ flux f (usage Z.y) := by
  have w := probe (x := point r p 0 0) h
    ⟨fun _ ↦ le_rfl,fun _ ↦ by simp [charge,level,point],fun _ _ _ ↦ by simp [charge,level,point]⟩ hr
  rw [dot_flux,gain,Finset.mul_sum,← sum_add_distrib]
  refine w.trans (sum_le_sum fun i _ ↦ ?_)
  simp [lhs,rate,point,charge,dotProduct_comm (Values f i)]
  ring_nf
  exact le_rfl

theorem usage_flow (h : (model f c true).Cert Z) : flux f (usage Z.y) = 0 := by
  let y := flux f (usage Z.y)
  have a := bare h (-y) 0 le_rfl
  rw [mul_zero,zero_mul,zero_add,neg_dotProduct] at a
  apply dotProduct_self_eq_zero.mp
  exact le_antisymm (neg_nonneg.mp a) (sum_nonneg fun _ _ ↦ mul_self_nonneg _)

theorem usage_bound (h : (model f c true).Cert Z) : gain (usage Z.y) ≤ Z.q := by
  simpa using bare h 0 (-1) (by decide)

def flag (S : Finset V) (v : V) : ℤ := if v ∈ S then 1 else 0

omit [Fintype V] in
theorem cross_axis (S : Finset V) (d : Dart V) :
    crosses S d ↔ ¬(low d ∈ S ↔ high d ∈ S) := by
  rcases le_total d.tail.1 d.head.1 with a|a
  · simp [crosses,low,high,min_eq_left a,max_eq_right a]
  simp [crosses,low,high,min_eq_right a,max_eq_left a,iff_comm]

omit [Fintype V] in
theorem flag_abs (S : Finset V) (d : Dart V) :
    |flag S (low d) - flag S (high d)| = if crosses S d then 1 else 0 := by
  rw [cross_axis]
  by_cases a : low d ∈ S <;> by_cases b : high d ∈ S <;> simp [flag,a,b]

def bill (S : Finset V) (f : I → Dart V) (e j : I) : ℤ :=
  (if crosses S (f j) then 1 else 0) - if j = e then 2 else 0

theorem cut_probe (h : (model f c true).Cert Z) (S : Finset V) (e : I)
    (lo : low (f e) ∈ S) (hi : high (f e) ∉ S) :
    2 * usage Z.y e ≤ load f (usage Z.y) S := by
  let x := point 0 (0 : V → ℤ) (fun i ↦ if i = e then flag S else 0)
    (fun i ↦ if i = e then bill S f e else 0)
  have he : crosses S (f e) := by simp [cross_axis,lo,hi]
  have val (j) : lhs f x j = bill S f e j := by
    have hz : price x = 0 := rfl
    rw [lhs,hz,dotProduct_zero]
    simp [x,point,charge,rate,ite_apply]
  have ok : Control f x := by
    constructor
    · intro i
      by_cases a : i = e <;> simp [x,point,charge,a,bill,he]
    · intro i
      by_cases a : i = e <;> simp [x,point,charge,level,a,bill,he,flag,lo,hi]
    intro i j ne
    by_cases a : i = e
    · subst i
      simp [x,point,charge,level,bill,ne.symm,flag_abs]
    simp [x,point,charge,level,a]
  have test := probe h ok le_rfl
  rw [show rate x = 0 from rfl,mul_zero,dotProduct] at test
  simp_rw [val] at test
  simp [bill,mul_sub,mul_ite,sum_sub_distrib] at test
  rw [mul_comm]
  exact test

theorem usage_ok (h : (model f c true).Cert Z) : Feasible f (usage Z.y) := by
  refine ⟨fun i ↦ h.nonneg (.inr (.inl i)),usage_flow h,?_⟩
  intro S e hit
  rw [cross_axis] at hit
  by_cases a : low (f e) ∈ S
  · exact cut_probe h S e a fun b ↦ hit (iff_of_true a b)
  have eq : load f (usage Z.y) Sᶜ = load f (usage Z.y) S := by
    apply sum_congr rfl
    intro j _
    have t : crosses Sᶜ (f j) ↔ crosses S (f j) := by simp [crosses]; tauto
    simp [t]
  rw [← eq]
  exact cut_probe h Sᶜ e (by simp [a]) (by simp; tauto)

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
