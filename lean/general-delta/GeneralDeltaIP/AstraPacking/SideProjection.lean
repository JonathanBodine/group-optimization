import GeneralDeltaChallenges.Arms
import GeneralDeltaIP.AstraPacking.Eliminate
import GeneralDeltaIP.PinSystem.Results

/-! # Inheriting a packing estimate on a projection with private coordinates -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
open private cast_kernel from GeneralDeltaIP.ThinTransport.Results

def Below (S : Set G) (H : AddSubgroup G) (b : ℕ) : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), T.IsTotallyUnimodular →
    ∀ γ : (Fin N → ℤ) →+ G, spectrum T γ ⊂ S →
      Packed (fun x ↦ BinaryKernel T x ∧ γ x ∉ H) b

/-- Eliminate the hidden columns. Any two lifts differ in label by an element
of H, since every multiple of a motion invisible at binary positions is legal. -/
theorem projected {S : Set G} {H : AddSubgroup G} (groups : ContainsGroups S H)
    (ih : Below S H b) (tu : T.IsTotallyUnimodular)
    (F J : Finset (Fin N)) (γ : (Fin N → ℤ) →+ G)
    (proper : γ '' {x | ArmLift T F J x} ⊂ S)
    {I : Type} [Fintype I] (x : I → Fin N → ℤ) (w : I → ℝ)
    (ok : ∀ i, ArmLift T F J (x i)) (mark : ∀ i, γ (x i) ∉ H)
    (nn : ∀ i, 0 ≤ w i) (load : ∀ j ∈ F, ∑ i, w i * (x i j : ℝ) ≤ 1) :
    ∑ i, w i ≤ (b : ℝ) := by
  obtain ⟨s,A,tuA,_,ker⟩ := pinSystem T tu J
  have int (u : Fin N → ℤ) : A *ᵥ u = 0 ↔ T *ᵥ u = 0 ∧ ∀ j ∈ J, u j = 0 := by
    rw [← cast_kernel, ker, cast_kernel]
    simp [realGain]
  obtain ⟨U,f,tuU,fix,down,up⟩ := eliminate tuA Fᶜ
  have fixes (u : Fin N → ℤ) (j) (hj : j ∈ F) : f u j = u j :=
    fix _ _ (by simpa using hj)
  have good (y) (hy : BinaryKernel U y) : ArmLift T F J (f y) := by
    obtain ⟨hk,hp⟩ := (int _).mp (up _ hy.1)
    exact ⟨hk, fun j hj ↦ by rw [fixes _ j hj]; exact hy.2 j, hp⟩
  have sub : spectrum U (γ.comp f) ⊆ γ '' {x | ArmLift T F J x} := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨f y,good _ hy,rfl⟩
  let y (i : I) (j : Fin N) := if j ∈ F then x i j else 0
  have bin (i) : BinaryKernel U (y i) := by
    refine ⟨down (x i) _ ((int _).mpr ⟨(ok i).ker,(ok i).pins⟩) ?_, ?_⟩
    · intro j hj
      exact ite_eq_left (by simpa using hj)
    · intro j
      by_cases hj : j ∈ F
      · simpa [y,hj] using (ok i).bits j hj
      · simp [y,hj]
  refine ih U tuU (γ.comp f) (lt_of_le_of_lt sub proper) y w ?_ nn ?_
  · intro i
    refine ⟨bin i, fun v ↦ mark i ?_⟩
    have a := good _ (bin i)
    let d := x i - f (y i)
    have z : γ d ∈ H := by
      apply groups (AddSubgroup.zmultiples (γ d)) _ (AddSubgroup.mem_zmultiples _)
      rintro _ ⟨m,rfl⟩
      refine proper.1 ⟨m • d, ?_, map_zsmul γ m d⟩
      refine ⟨?_,?_,?_⟩
      · rw [mulVec_smul]
        simp [d,mulVec_sub,(ok i).ker,a.ker]
      · intro j hj
        left
        simp [d,fixes _ _ hj,y,hj]
      · intro j hj
        simp [d,(ok i).pins _ hj,a.pins _ hj]
    change γ (f (y i)) ∈ H at v
    simpa [d] using H.add_mem z v
  · intro j
    by_cases hj : j ∈ F
    · simpa [y,hj] using load j hj
    · simp [y,hj]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
