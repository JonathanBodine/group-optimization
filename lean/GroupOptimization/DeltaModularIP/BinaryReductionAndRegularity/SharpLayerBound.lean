import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.DropInequality
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SharpLayerBoundHelpers
import GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section Minors

private theorem sharpLayerBound_aux_cap : μ (row witnessMatrix) ≤ 2 := by
  apply μ_le_iff.mpr
  exact ⟨7,witnessMatrix,sharpLayerBound_aux_pres,fun J ↦ (Nat.div_le_self _ _).trans
    (sharpLayerBound_aux_bound _ 2 (fun K h ↦ (sharpLayerBound_aux_tested K h).1) J)⟩

end Minors
open Binary Flag in
private theorem sharpLayerBound_aux_tail (V : BinarySpace E) (G : ℕ → Set E)
    (mono : Monotone G) (k : ℕ)
    (bad : ∀ i, i < k + 1 → ¬ Binary.Regular (grade V (G i) (G (i+1)))) :
    k ≤ nonregularity (sectionSpace V (G 1)ᶜ) := by
  let A := G 1
  let f : ↥(Set.univ \ A) → ↥(Aᶜ) := fun i ↦ ⟨i.val, i.property.2⟩
  have eq : grade V A Set.univ = Replication.copies (sectionSpace V Aᶜ) f := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, ha, he⟩ := mem_grade.mp hz
      refine ⟨_, mem_sectionSpace.mpr ⟨x, hx, ?_, rfl⟩, funext he⟩
      exact funext fun i ↦ ha _ (not_not.mp i.property)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, ha, rfl⟩ := mem_sectionSpace.mp hy
      exact mem_grade.mpr ⟨x, hx, fun i hi ↦ congrFun ha ⟨i, fun h ↦ h hi⟩, fun _ ↦ rfl⟩
  have h := Device.Reading.injective (sectionSpace V Aᶜ)
    (show Injective f from fun _ _ e ↦ Subtype.ext (congrArg (Subtype.val : ↥(Aᶜ) → E) e))
  rw [← eq] at h
  refine le_trans (chain_le _ (fun i ↦ Subtype.val ⁻¹' G (i+1)) k
    (fun _ _ hij ↦ Set.preimage_mono (mono (Nat.succ_le_succ hij))) ?_) h
  intro i hi
  exact nonregular_grade_grade V (mono (by omega : 1 ≤ i+1)) (mono (Nat.le_succ _))
    (Set.subset_univ _) (bad (i+1) (by omega))

open Binary Flag Saturation in
private theorem sharpLayerBound_aux_upper (t : ℕ) (L : RationalSpace E) (ht : spread L ≤ t) :
    nonregularity (modTwo L) ≤ 2 * t := by
  induction t using Nat.strong_induction_on generalizing E with
  | ind t ih =>
    cases t with
    | zero =>
      have reg : Binary.Regular (modTwo L) :=
        (reductionAndDuality L).2.2.2.2.2.1 (Nat.eq_zero_of_le_zero ht)
      rw [(vanishing _).mpr reg]
    | succ t =>
      refine bound_of_chains _ ?_ _ (nonregularity_mem _)
      intro G n mono bad
      cases n with
      | zero => exact Nat.zero_le _
      | succ k =>
      let S := G 1
      have hn : ¬ Binary.Regular (project (modTwo L) S) :=
        fun h ↦ bad 0 (Nat.succ_pos _) (regular_grade_of_regular_project _ (mono (by decide)) h)
      obtain ⟨pos, drop, _⟩ := dropInequality L S
      have spent : 1 ≤ (spread (proj L S) : ℤ) + rankDrop L S := by
        by_contra! low
        apply hn
        have eq := (project_modTwo_eq_iff L S).mpr (by
          unfold rankDrop at pos low
          rw [bin_eq, proj_eq, proj_eq] at pos low
          omega)
        rw [eq]
        exact (reductionAndDuality (proj L S)).2.2.2.2.2.1 (by omega)
      have tail := sharpLayerBound_aux_tail (modTwo L) G mono k bad
      change k ≤ nonregularity (sectionSpace (modTwo L) Sᶜ) at tail
      have recur := ih (spread (sect L Sᶜ)) (by omega) (sect L Sᶜ) le_rfl
      have changeCost := Flag.lipschitz (sectionSpace (modTwo L) Sᶜ)
        (modTwo (sectionSpace L Sᶜ))
      rw [codimSum_comm, codimSum_of_le (modTwo_sectionSpace_le L Sᶜ), finrank_modTwo,
        sectionSpace_gain_eq_project_loss, compl_compl] at changeCost
      have loss : finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) =
          (rankDrop L S).toNat := by
        unfold rankDrop
        simp [bin_eq, proj_eq]
        rfl
      change nonregularity (sectionSpace (modTwo L) Sᶜ) ≤
        nonregularity (modTwo (sectionSpace L Sᶜ)) +
          (finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S)) at changeCost
      rw [loss] at changeCost
      change nonregularity (modTwo (sectionSpace L Sᶜ)) ≤ 2 * spread (sect L Sᶜ) at recur
      omega

private theorem sharpLayerBound_aux_log (L : RationalSpace E) : 2 ^ spread L ≤ μ L := by
  obtain ⟨x, hx, val⟩ := spread_attained L
  have pos := (Cap.pos_of_mem_spectrum hx).ne'
  rw [← val, Nat.padicValNat_def]
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero pos) ((multiplicity_dvd_iff_le pos).mpr le_rfl)).trans
    (le_csSup (Cap.spectrum_finite L).bddAbove hx)

omit [Fintype E] in
private theorem sharpLayerBound_aux_reduction {X : Type} (U : RationalSpace E)
    (V : RationalSpace X) : bin (directSum U V) = directSum (bin U) (bin V) := by
  ext x
  rw [bin_eq, directSum_eq, directSum_eq, Binary.mem_directSum]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z ∘ Sum.inl,hz.1,rfl⟩,⟨z ∘ Sum.inr,hz.2,rfl⟩⟩
  · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    refine Saturation.mem_modTwo.mpr ⟨Sum.elim a b, Binary.mem_directSum.mpr ⟨ha,hb⟩,?_⟩
    funext i
    cases i with
    | inl j => exact congrFun ea j
    | inr j => exact congrFun eb j

private theorem sharpLayerBound_aux_copies (t : ℕ) :
    ∃ W : RationalSpace (Fin (14 * t)), μ W ≤ 2 ^ t ∧ 2 * t ≤ layers (bin W) := by
  induction t with
  | zero => exact ⟨⊥, Cap.rho_bot.le, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨U,hu,h⟩ := ih
    let W := directSum U (row witnessMatrix)
    let e : Fin (14 * (t + 1)) ≃ (Fin (14 * t) ⊕ Fin 14) :=
      Fintype.equivOfCardEq (by simp [Nat.mul_add])
    refine ⟨Replication.copies W e,?_,?_⟩
    · rw [μ_eq_rho, Replication.rho_copies e.surjective, pow_succ]
      exact (Cap.DisjointCap.upper U (row witnessMatrix)).trans
        (Nat.mul_le_mul hu sharpLayerBound_aux_cap)
    · have back := Device.Reading.relabel (Replication.copies (bin W) e) e.symm
      rw [Replication.copies_leftInverse _ (show RightInverse e.symm e from e.apply_symm_apply)]
        at back
      rw [bin_eq, Replication.modTwo_copies e.surjective, layers_eq, Nat.mul_succ]
      apply le_trans _ back
      unfold W
      rw [sharpLayerBound_aux_reduction]
      exact (Nat.add_le_add h sharpLayerBound_aux_layers).trans (sharpLayerBound_aux_plus _ _)

/-- Theorem 5.6 (Sharp layer bound). Twice the spread bounds the number of nonregular
layers and is bounded by twice the binary logarithm of μ rounded down. Equality is
attained for each t on 14t elements, including the empty ground set. -/
theorem sharpLayerBound (L : RationalSpace E) :
    (layers (bin L) ≤ 2 * spread L ∧ 2 * spread L ≤ 2 * Nat.log 2 (μ L)) ∧
    ∀ t : ℕ, ∃ W : RationalSpace (Fin (14 * t)),
      μ W = 2 ^ t ∧ spread W = t ∧ layers (bin W) = 2 * t := by
  refine ⟨⟨sharpLayerBound_aux_upper _ L le_rfl, Nat.mul_le_mul_left _
    (Nat.le_log_of_pow_le (by decide) (sharpLayerBound_aux_log L))⟩, ?_⟩
  intro t
  obtain ⟨W,hu,hl⟩ := sharpLayerBound_aux_copies t
  have upper : layers (bin W) ≤ 2 * spread W := sharpLayerBound_aux_upper _ W le_rfl
  have log := sharpLayerBound_aux_log W
  have s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (log.trans hu)
  have eq : spread W = t := by omega
  rw [eq] at log
  exact ⟨W,le_antisymm hu log,eq,by omega⟩

end GroupOptimization.DeltaModularIP
end
