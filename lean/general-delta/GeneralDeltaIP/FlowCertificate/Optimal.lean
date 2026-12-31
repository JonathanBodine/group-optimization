import GeneralDeltaIP.FlowCertificate.Lower

/-! # A balanced shore contradicts optimality of the secondary program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ} {e : I} {a : ℤ} {p : V → ℤ}

omit [Fintype I] in
theorem lower_charge (f : I → Dart V) (x : Col V I → ℤ) (e : I) (a : ℤ)
    (p : V → ℤ) (i j : I) :
    charge (lower f x e a p) i j =
      charge x i j - if i = e then bill (cut x e a) f e j else 0 := by
  by_cases eq : i = e <;> simp [lower,charge,point,eq]

theorem lower_objective (hit : crosses (cut x e a) (f e)) (p : V → ℤ) :
    (∑ i, charge (lower f x e a p) i i) = (∑ i, charge x i i) + 1 := by
  simp_rw [lower_charge]
  rw [sum_sub_distrib]
  simp [bill,hit]

theorem lower_lhs (cost : ∀ j, Values f j ⬝ᵥ p ≤ bill (cut x e a) f e j) (j : I) :
    lhs f (lower f x e a p) j ≤ lhs f x j := by
  have eq : price (lower f x e a p) = price x + p := rfl
  simp only [lhs,eq,dotProduct_add,lower_charge,sum_sub_distrib]
  rw [sum_ite_eq',ite_eq_left (mem_univ _)]
  change rate x + _ ≤ _
  linarith [cost j]

theorem maximal {A B : Type} [Fintype A] [Fintype B] {L : Problem A B}
    {Y : Witness A B} (h : L.Cert Y) (w : B → ℤ)
    (ok : L.A *ᵥ w ≤ (Y.p:ℤ) • L.b) : L.c ⬝ᵥ w ≤ L.c ⬝ᵥ Y.x := by
  apply le_of_mul_le_mul_left _ (show 0 < (Y.q:ℤ) by exact_mod_cast h.denom)
  rw [h.tight,← smul_eq_mul,← smul_dotProduct,← h.dual,mulVec_transpose,← dotProduct_mulVec,
    dotProduct_comm Y.y,← smul_eq_mul,← smul_dotProduct]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ok i) (h.nonneg i)

theorem both_hard (H : (model f c false).Cert Z)
    (pos : 0 < height Z.x e) (hit : crosses (cut Z.x e a) (f e)) :
    ¬balanced f (cut Z.x e a) ∧ ¬balanced f (cut Z.x e a)ᶜ := by
  obtain ⟨r,ctl,main⟩ := (primal_iff _).mp H.primal
  have lo : low (f e) ∈ cut Z.x e a ∧ high (f e) ∉ cut Z.x e a := by
    have := ctl.gap e
    have bad := (cross_axis _ _).mp hit
    simp [cut] at bad ⊢
    unfold height at pos
    omega
  apply not_or.mp
  intro b
  obtain ⟨p,hp⟩ := absorb b hit
  have bound := maximal H (lower f Z.x e a p) ((primal_iff _).mpr
    ⟨r,lower_control ctl pos lo.1 lo.2 p,fun j ↦ (lower_lhs hp j).trans (main j)⟩)
  simp only [obj_int,Bool.false_eq_true,ite_false,lower_objective hit] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
