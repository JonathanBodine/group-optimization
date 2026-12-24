import TrimodularIP.RepresentativeCode.Labels

/-! # Executing one switch on the recorded list

Circuits are stored by their lifts, with unused rows zero in projection.
Consequently all exchange evaluations can be computed before descent.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

variable {V : Submodule ℝ (Fin n → ℝ)} {I : Finset (Fin n)} {S : Set (Fin n)}
    {r h : Fin n → ℤ} {c : Fin n → Fin p} {a b d : Fin p}
    {L : Fin n → Fin n} {σ : Fin n → ℤ} {G : Fin p → Fin n → ℤ}
    {b₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ} {Z : Mat ℤ m n}


def projected (I : Finset (Fin n)) (Z : Mat ℤ m n) : Mat ℤ m n :=
  Matrix.of fun i ↦ hide I (Z i)

def Listed (V : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n)) (S : Set (Fin n))
    (b₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (Z : Mat ℤ m n) :=
  ∀ i, realVec (Z i) ∈ V ∧
    (projected I Z i = 0 ∨ Cheap (inside (project V I) S) b₀ δ (projected I Z i))

theorem lift_readings {F : Fin n → Fin n → ℤ} (hf : ExchangeForms V I c a b L F)
    (hz : Listed V I S b₀ δ Z) :
    readings (Matrix.of (exchangeRow I c a b L)) Z =
      readings (Matrix.of F) (projected I Z) := by
  ext i j
  rw [readings_apply,readings_apply]
  exact ((hf j).eval (hz i).1).symm

variable (P : ColoringProblem V I p r h S b₀ δ β)
include P

theorem list_signs (hc : Valid V I c) (hl : Labels V I c a b L)
    (hab : a ≠ b) (hd : p = 3 → d ≠ a ∧ d ≠ b)
    (hz : Listed V I S b₀ δ Z) (he : p = 3 → ∀ i, colorRow I r c d ⬝ᵥ Z i = 0) :
    let M := readings (Matrix.of (exchangeRow I c a b L)) Z
    (∃ σ, SignedSolution M σ) ∧ TwoTerms M := by
  obtain ⟨G,hg,_⟩ := colorForms P.toColoringSetup hc
  obtain ⟨F,hf⟩ := hl.descend P.toColoringSetup hc hab
  have ctrl := hl.control P.toColoringSetup hc hab hf hg hd P.zero
  dsimp only
  rw [lift_readings hf hz]
  apply recorded_system (unit_inside (unit_project P.unit _) _) (P.working_color hg d)
    ctrl (P.color_prices hg d)
  intro i
  rcases (hz i).2 with h0|hh
  · exact .inl h0
  exact .inr ⟨hh,fun hp ↦ ((hg d).eval (hz i).1).trans (he hp i)⟩

theorem switch_list (hc : Valid V I c) (hl : Labels V I c a b L)
    (hab : a ≠ b) (hd : p = 3 → d ≠ a ∧ d ≠ b)
    (hz : Listed V I S b₀ δ Z) (he : p = 3 → ∀ i, colorRow I r c d ⬝ᵥ Z i = 0)
    (hs : SignedSolution (readings (Matrix.of (exchangeRow I c a b L)) Z) σ) :
    let c' := switched c a b L σ
    Change V I c c' ∧ ∀ i j, colorRow I r c' j ⬝ᵥ Z i = 0 := by
  obtain ⟨F,hf⟩ := hl.descend P.toColoringSetup hc hab
  rw [lift_readings hf hz] at hs
  obtain ⟨hs,hσ⟩ := hs
  have hc' := hl.switch_valid hc σ
  obtain ⟨G',hg',_⟩ := colorForms P.toColoringSetup hc'
  refine ⟨⟨hc,hc',a,b,L,σ,hab,hl,hs,rfl⟩,fun i j ↦ ?_⟩
  rw [← (hg' j).eval (hz i).1]
  change G' j ⬝ᵥ projected I Z i = 0
  rcases (hz i).2 with h0|hv
  · rw [h0,dotProduct_zero]
  have hm := (circuit_inside hv.circuit).elementary.mem
  apply P.corrected (d := d) hg' hab hv.circuit.elementary.mem _ _ j
  · rw [(hf.switch hab hs).difference hab P.toColoringSetup hg' hm]
    have hq := congrFun hσ i
    change ∑ j, readings (Matrix.of F) (projected I Z) i j * σ j = 0 at hq
    rw [sum_congr rfl (fun j _ ↦ by rw [readings_apply,mul_comm])] at hq
    change ∑ j, σ j * (F j ⬝ᵥ projected I Z i) = 0 at hq
    simp only [smul_dotProduct,smul_eq_mul]
    rw [hq,mul_zero]
  · intro hp
    obtain ⟨hda,hdb⟩ := hd hp
    refine ⟨hda,hdb,?_⟩
    exact ((hg' d).eval (hz i).1).trans (by rw [third_row I r c hda hdb,he hp i])

end GroupOptimization.TrimodularIP.RepresentativeCode
