import GeneralDeltaIP.Cap.CutList
import GeneralDeltaIP.Saturation.RankLoss

/-!
# Powers of two in normalized minors respecting a cut

The projected coordinates of the restricted rows contribute at most the
binary projection rank. The remaining positions each contribute at most one
dimension. Therefore the whole projected rank loss divides every such minor
as a power of two, including after normalization.
-/

set_option autoImplicit false

open Module Matrix Submodule

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Binary Cap

variable {ι : Type} [Fintype ι] {r p q : ℕ} {S : Set ι} {L : Submodule ℚ (ι → ℚ)}
  {A : Matrix (Fin r) ι ℤ}

/-- Arbitrary right-hand coordinates together with a restricted binary word. -/
private def assemble (U : Submodule (ZMod 2) (↥(Sᶜ : Set ι) → ZMod 2))
    (e : (Fin p ⊕ Fin q) ≃ Fin r) (I : Fin p → ↥(Sᶜ : Set ι)) :
    (U × (Fin q → ZMod 2)) →ₗ[ZMod 2] (Fin r → ZMod 2) where
  toFun z := Sum.elim (fun i => z.1.val (I i)) z.2 ∘ e.symm
  map_add' _ _ := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp
  map_smul' _ _ := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp

theorem pow_two_dvd_cut_magnitude (hA : Presents A L)
    (e : (Fin p ⊕ Fin q) ≃ Fin r) (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S)
    (hp : finrank ℚ (project L Sᶜ) = p) :
    2 ^ (p - finrank (ZMod 2) (project (modTwo L) Sᶜ)) ∣ magnitude A (cutList e I J) := by
  classical
  let U := project (modTwo L) Sᶜ
  let F := assemble U e I
  let B := A.submatrix id (cutList e I J)
  have h (i : Fin r) : (fun j => (B i j : ZMod 2)) ∈ LinearMap.range F := by
    have hi : (fun j => (A i j : ℚ)) ∈ L := by
      rw [← hA.2]
      exact subset_span ⟨i, rfl⟩
    have hm : (fun j => (A i j : ZMod 2)) ∈ modTwo L := mem_modTwo.mpr ⟨A i, hi, rfl⟩
    let z : U := ⟨_, mem_project.mpr ⟨_, hm, rfl⟩⟩
    refine ⟨(z, fun j => (A i (J j) : ZMod 2)), ?_⟩
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    cases j <;> simp [F, assemble, B, z]
  have hu := LinearMap.finrank_range_le F
  rw [Module.finrank_prod, finrank_pi, Fintype.card_fin] at hu
  have hr : p + q = r := by simpa using Fintype.card_congr e
  have hs : finrank (ZMod 2) U ≤ p := (finrank_project_modTwo_le L Sᶜ).trans_eq hp
  have hd : p - finrank (ZMod 2) U + finrank (ZMod 2) (LinearMap.range F) ≤
      Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  simpa [magnitude, B, U] using Int.natAbs_dvd_natAbs.mpr (pow_two_dvd_det B _ h hd)

/-- The same divisibility holds for any presentation after dividing by the
content, by switching to a basis whose content is odd. -/
theorem pow_two_dvd_cut_normalized (hA : Presents A L)
    (e : (Fin p ⊕ Fin q) ≃ Fin r) (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S)
    (hp : finrank ℚ (project L Sᶜ) = p) :
    2 ^ (p - finrank (ZMod 2) (project (modTwo L) Sᶜ)) ∣ normalized A (cutList e I J) := by
  obtain ⟨s, B, hB, hc⟩ := exists_presentation_odd_content L
  have he : s = r := hB.dim.symm.trans hA.dim
  subst s
  rw [hA.normalized_eq hB]
  exact pow_two_dvd_normalized hc _ (pow_two_dvd_cut_magnitude hB e I J hp)

end GroupOptimization.GeneralDeltaIP.Saturation
