import GeneralDeltaChallenges.Paper3Width
import GeneralDeltaIP.Paper3.Valuation
import GeneralDeltaIP.FlagChain.Results
import GeneralDeltaIP.Width.Basic

/-!
# The sharp flag estimate and the branch-width comparison (Theorem 3.2)

After absorbing regular layers into the nonregular ones, split a chain
after its first nonregular interval. If there are at least two intervals,
both sides are nonregular. Proposition 2.3 then gives strict descent on
both sides, even when the projected rank loss is zero.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Saturation Cap Module GroupOptimization.GeneralDeltaIP.Flag Replication

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem bad_in_section (U : Submodule (ZMod 2) (ι → ZMod 2))
    {S A B : Set ι} (hs : S ⊆ A) (hb : ¬ Regular (grade U A B)) :
    ¬ Regular (grade (sectionSpace U Sᶜ) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)) := by
  intro h
  let p : ↥(B \ A) → ↥(((Subtype.val : ↥Sᶜ → ι) ⁻¹' B) \ (Subtype.val ⁻¹' A)) :=
    fun i ↦ ⟨⟨i.val, fun hi ↦ i.2.2 (hs hi)⟩, i.2.1, i.2.2⟩
  have eq : grade U A B =
      copies (grade (sectionSpace U Sᶜ) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)) p := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,hA,hxy⟩ := mem_grade.mp hy
      have mem : restrictCoords _ Sᶜ x ∈ sectionSpace U Sᶜ :=
        mem_sectionSpace.mpr ⟨x, hx, funext fun i ↦ hA _ (hs (not_not.mp i.property)), rfl⟩
      exact mem_copies.mpr ⟨_, mem_grade.mpr
        ⟨_, mem, fun i hi ↦ hA _ hi, fun _ ↦ rfl⟩, funext hxy⟩
    intro hy
    obtain ⟨v, hv, rfl⟩ := mem_copies.mp hy
    obtain ⟨z, hz, ha, he⟩ := mem_grade.mp hv
    obtain ⟨x, hx, hs', rfl⟩ := mem_sectionSpace.mp hz
    refine mem_grade.mpr ⟨x, hx, ?_, fun i ↦ he (p i)⟩
    intro i hi
    by_cases h' : i ∈ S
    · exact congrFun hs' ⟨i, fun hn ↦ hn h'⟩
    exact ha ⟨i, h'⟩ hi
  exact hb (eq.symm ▸ Replication.regular p h)

/-- If at least two layers contribute, there is a split for which both
contributions are positive and concatenation is tight. -/
theorem split_flag (U : Submodule (ZMod 2) (ι → ZMod 2)) (hk : 2 ≤ nonregularity U) :
    ∃ S : Set ι, 0 < nonregularity (project U S) ∧
      0 < nonregularity (sectionSpace U Sᶜ) ∧
      nonregularity U ≤ nonregularity (project U S) + nonregularity (sectionSpace U Sᶜ) := by
  classical
  obtain ⟨k, F, _, hm, _, _, he⟩ := nonregularity_mem U
  obtain ⟨G, hg, hb⟩ := chain_of_bad U hm k
  rw [he] at hb
  have hp : 0 < nonregularity (project U (G 1)) := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hb 0 (by omega) (regular_grade_of_regular_project U
      (hg (Nat.zero_le 1)) ((vanishing _).mp hz))
  have hq : nonregularity U - 1 ≤ nonregularity (sectionSpace U (G 1)ᶜ) := by
    refine chain_le _ (fun i ↦ Subtype.val ⁻¹' G (i+1)) _
      (fun i j hij ↦ Set.preimage_mono (hg (Nat.add_le_add_right hij 1))) ?_
    intro i hi
    exact bad_in_section U (hg (by omega : 1 ≤ i+1)) (hb (i+1) (by omega))
  exact ⟨G 1, hp, by omega, by omega⟩

theorem flag_estimates (L : Submodule ℚ (ι → ℚ)) (S : Set ι) :
    nonregularity (project (modTwo L) S) ≤
      nonregularity (modTwo (project L S)) + rankLoss L S ∧
    nonregularity (sectionSpace (modTwo L) Sᶜ) ≤
      nonregularity (modTwo (sectionSpace L Sᶜ)) + rankLoss L S := by
  classical
  obtain ⟨hp, hs, he, he', _⟩ := valuationDrop L S
  constructor
  · refine (lipschitz _ (modTwo (project L S))).trans (Nat.add_le_add_left ?_ _)
    rw [codimSum_of_le hp, ← he, Nat.add_sub_cancel_left]
  · refine (lipschitz _ (modTwo (sectionSpace L Sᶜ))).trans (Nat.add_le_add_left ?_ _)
    rw [codimSum_comm, codimSum_of_le hs, ← he', Nat.add_sub_cancel_left]

theorem flag_bound_at (t : ℕ) : ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    nu L = t → nonregularity (modTwo L) ≤ 2 * t := by
  classical
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro E _ L ht
    by_cases hz : nu L = 0
    · rw [(vanishing _).mpr (regular_of_nu_zero hz)]
      exact Nat.zero_le _
    by_cases hk : 2 ≤ nonregularity (modTwo L)
    · obtain ⟨S, hp, hs, hf⟩ := split_flag _ hk
      obtain ⟨ha, hb⟩ := flag_estimates L S
      have hd := drop L S
      have a : nu (project L S) < t := by
        by_contra! hn
        have hreg := regular_of_nu_zero (L := sectionSpace L Sᶜ) (by omega)
        have := (vanishing _).mpr hreg
        omega
      have b : nu (sectionSpace L Sᶜ) < t := by
        by_contra! hn
        have hreg := regular_of_nu_zero (L := project L S) (by omega)
        have := (vanishing _).mpr hreg
        omega
      have hp' := ih _ a (project L S) rfl
      have hs' := ih _ b (sectionSpace L Sᶜ) rfl
      omega
    omega

theorem cut_bound (L : Submodule ℚ (ι → ℚ)) (S : Set ι) :
    cutOrder (modTwo L) S ≤ cutOrder L S ∧
    cutOrder L S ≤ cutOrder (modTwo L) S + 2 * nu L := by
  classical
  have h := cutOrder_add_finrank L S
  have h' := cutOrder_add_finrank (modTwo L) S
  rw [finrank_modTwo] at h'
  have hp := finrank_project_modTwo_le L S
  have hq := finrank_project_modTwo_le L Sᶜ
  have hs := drop L S
  have ht := drop L Sᶜ
  unfold rankLoss at hs ht
  omega

theorem compare_layout {K K' : Type} [Field K] [Field K']
    (X : Submodule K (ι → K)) (Y : Submodule K' (ι → K')) (c : ℕ)
    (h : ∀ S, cutOrder X S ≤ cutOrder Y S + c) :
    branchWidth X ≤ branchWidth Y + c := by
  suffices ∀ S, Layout Y (branchWidth Y) S → Layout X (branchWidth Y + c) S from
    branchWidth_le_of_layout (this _ (branchAtMost_width Y))
  intro S hs
  induction hs with
  | leaf hl hc => exact .leaf hl ((h _).trans (Nat.add_le_add_right hc _))
  | fork hd _ _ hc ha hb => exact .fork hd ha hb ((h _).trans (Nat.add_le_add_right hc _))

theorem valuationBounds : ValuationBounds := by
  intro E _ L
  refine ⟨flag_bound_at _ L rfl, Nat.mul_le_mul_left 2 (nu_log L), cut_bound L, ?_,
    compare_layout L (modTwo L) _ (fun S ↦ (cut_bound L S).2)⟩
  exact compare_layout (modTwo L) L 0 (fun S ↦ (cut_bound L S).1)

end GroupOptimization.GeneralDeltaIP.Paper.S3
