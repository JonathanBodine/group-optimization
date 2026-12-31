import GeneralDeltaChallenges.CutPrice
import GeneralDeltaChallenges.ZeroExtend
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Complement.Results
import GeneralDeltaIP.Sum.Basic

/-! # Computing an independent presentation on one shore

Zero the other columns before selecting rows. Starting the greedy scan
with an empty block gives a basis even when all masked rows vanish.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open GroupSFM GroupSFM.Machine TrimodularIP.Margin Cap

section

variable {n p : ℕ} (H : Matrix (Fin p) (Fin n) ℤ) (s : Fin n → Bool) (d : Bool)

private def masked : Matrix (Fin p) (Fin n) ℤ :=
  Matrix.of fun r j ↦ if s j = d then H r j else 0

private def retain : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun x j := if s j = d then x j else 0
  map_add' x y := by funext j; by_cases h : s j = d <;> simp [h]
  map_smul' a x := by funext j; by_cases h : s j = d <;> simp [h]

private theorem masked_space : rowSpace (masked H s d) =
    Binary.padded (shore s d) (Binary.project (rowSpace H) (shore s d)) := by
  have rows : rowSpace (masked H s d) = (rowSpace H).map (retain s d) := by
    rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext r j
    by_cases h : s j = d <;> simp [retain, masked, h]
  rw [rows]
  ext x
  rw [Binary.padded, Binary.mem_cutSum, Submodule.mem_bot]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨Binary.mem_project.mpr ⟨y,hy,?_⟩,?_⟩
    · funext j
      simp [retain,show s j.val = d from j.property]
    funext j
    simp [retain,show s j.val ≠ d from j.property]
  rintro ⟨⟨y,hy,he⟩,hz⟩
  refine ⟨y,hy,?_⟩
  funext j
  by_cases h : s j = d
  · simpa [retain,h] using (show y j = x j from congrFun he ⟨j,h⟩)
  simpa [retain,h] using (show x j = 0 from congrFun hz ⟨j,h⟩).symm

private theorem supported {U : Submodule ℚ (shore s d → ℚ)}
    (h : rowSpace H = Binary.padded (shore s d) U) :
    ∀ r j, s j ≠ d → H r j = 0 := by
  intro r j hj
  have hr : (fun i ↦ (H r i : ℚ)) ∈ rowSpace H := Submodule.subset_span ⟨r,rfl⟩
  rw [h] at hr
  have hz := (Binary.mem_cutSum.mp hr).2
  rw [Submodule.mem_bot] at hz
  exact Int.cast_eq_zero.mp (show (H r j : ℚ) = 0 from congrFun hz ⟨j,hj⟩)

end

variable {Ω : Type} {src : Ω → Value} {n p : Ω → ℕ}
  {H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ} {s : ∀ i, Fin (n i) → Bool}

private theorem maskedCode {E : Env Ω} (d : Bool)
    (data : SP E (fun i ↦ .integerMatrix (H i))) (bits : SP E (fun i ↦ mask (s i))) :
    SP E (fun i ↦ .integerMatrix (masked (H i) (s i) d)) := by
  refine data.len.vec fun _ l r ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) r
  refine row.len.vector fun F k j ↦ ?_
  have test := (bits.pull (k.trans l)).get (i := fun i ↦ i.2) j
  have entry := (row.pull k).entry j
  cases d with
  | false =>
    exact (test.falsity.ite entry (Run.zeroQ F)).congr fun i ↦ by
      cases h : s i.1.1 i.2 <;> simp [masked, h]
  | true =>
    exact (test.holds.ite entry (Run.zeroQ F)).congr fun i ↦ by
      cases h : s i.1.1 i.2 <;> simp [masked, h]

theorem shoreCode (d : Bool) (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ .integerMatrix (H i)))
    (bits : Binary src (fun i ↦ mask (s i))) :
    ∃ B : ∀ i, Block (n i), Binary src (fun i ↦ (B i).input) ∧
      ∀ i, LinearIndependent ℚ (overQ (B i).T).row ∧
        rowSpace (B i).T =
          Binary.padded (shore (s i) d) (Binary.project (rowSpace (H i)) (shore (s i) d)) ∧
        ∀ r j, s i j ≠ d → (B i).T r j = 0 := by
  let Z := fun i ↦ (0 : Matrix (Fin 0) (Fin (n i)) ℤ)
  have empty : Binary src (fun i ↦ .integerMatrix (Z i)) := by
    refine Binary.map seed bits fun E h ↦ (Run.zero E).vec fun _ l _ ↦ ?_
    exact (h.len.pull l).vector fun F _ _ ↦ (Run.zero F).castQ
  have zero (i) : rowSpace (Z i) = ⊥ := by simp [rowSpace]
  have indep (i) : LinearIndependent ℚ (overQ (Z i)).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank]
    change Fintype.card (Fin 0) = Module.finrank ℚ (rowSpace (Z i))
    rw [zero]
    simp
  have code := Binary.map seed (data.pair bits) fun _ a ↦
    maskedCode (H := H) (s := s) d a.fst a.snd
  obtain ⟨r,P,pc,hp⟩ := complementCode seed empty code indep
  refine ⟨fun i ↦ ⟨0 + r i,stack (Z i) (P i),Seed.seed true⟩,
    (stackCode seed empty pc).pair seed,fun i ↦ ?_⟩
  have span := (hp i).span
  rw [zero, sup_eq_right.mpr bot_le, masked_space] at span
  exact ⟨(hp i).full, span, supported _ (s i) d span⟩

end GroupOptimization.GeneralDeltaIP.Gain.Cut
