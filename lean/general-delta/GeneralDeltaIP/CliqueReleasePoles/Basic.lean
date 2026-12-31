import GeneralDeltaChallenges.CliquePlace
import GeneralDeltaIP.CliquePlaceCell.Results
import GeneralDeltaIP.CliqueRead.Results

/-! # Combining independent pins and reading a single spoke -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Placement

open Relations Block Matrix Function
open scoped Classical

variable {E M : Type} {X : Space E} {t : E → E} {J : E → Set E}

theorem together (split : Independent X t)
    (indep : ∀ i, ∀ x ∈ privateSpace X t i, support x ⊆ J i → x = 0)
    (x : Bits E) (hx : x ∈ X) (sub : support x ⊆ {e | e ∈ J (t e)}) : x = 0 := by
  funext e
  let S := t ⁻¹' {t e}
  have mem : S.indicator x ∈ privateSpace X t (t e) :=
    Wing.mem_center_iff.mpr ⟨split {t e} x hx,fun _ hi ↦ Set.indicator_of_notMem hi x⟩
  have small : support (S.indicator x) ⊆ J (t e) := by
    intro v hv
    have inside : v ∈ S := Set.support_indicator_subset hv
    have nz : x v ≠ 0 := fun zero ↦ hv ((Set.indicator_of_mem inside x).trans zero)
    have eq : t v = t e := inside
    exact eq ▸ (show v ∈ J (t v) from sub nz)
  have zero := indep _ _ mem small
  exact (Set.indicator_of_mem (show e ∈ S from rfl) x).symm.trans (congrFun zero e)

theorem evaluate [Fintype E] {x w : Bits E} {D : Set E} {e : E}
    (zero : ∀ j ∈ D, x j = 0) (sub : support w ⊆ insert e D) (one : w e = 1) :
    x e = w ⬝ᵥ x := by
  symm
  rw [dotProduct,Finset.sum_eq_single_of_mem e (Finset.mem_univ _),one,one_mul]
  intro j _ ne
  by_cases off : w j = 0
  · rw [off,zero_mul]
  rw [zero j ((sub off).resolve_left ne),mul_zero]

variable [Fintype M] {k : ℕ} {R Y : Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)} {w : Bits E} {v : M}

theorem spoke_price (vis : Visible X t f g R Y) (hw : w ∈ X) (one : Single R v (f w))
    (p : Bits M) (u : Bits (Fin k)) :
    f w ⬝ᵥ p + g w ⬝ᵥ u = p v + price (hub Y f g w) p u := by
  have sum : (fun y : Y ↦ f w y.val) ⬝ᵥ (fun y ↦ p y.val) =
      Y.indicator (f w) ⬝ᵥ p := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro j out
      rw [Set.indicator_of_notMem (show j ∉ Y from fun hj ↦ out ⟨⟨j,hj⟩,rfl⟩),zero_mul]
    intro j
    rw [Set.indicator_of_mem j.property]
  have parts : f w = Pi.single v 1 + Y.indicator (f w) := by
    rw [← one.2]
    funext j
    by_cases hj : j ∈ R
    · simp [hj,Set.disjoint_left.mp vis.apart hj]
    by_cases hy : j ∈ Y
    · simp [hj,hy]
    have off : f w j = 0 := by_contra fun nz ↦ hy ((vis.live _ hw nz).resolve_left hj)
    simp [hj,hy,off]
  unfold price hub
  rw [← add_assoc,sum]
  conv_lhs => lhs; rw [parts,add_dotProduct,single_dotProduct,one_mul]

end GroupOptimization.GeneralDeltaIP.Clique.Placement
