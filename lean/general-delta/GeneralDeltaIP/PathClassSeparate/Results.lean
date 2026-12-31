import GeneralDeltaChallenges.PathClass

/-! # Combining the small witnesses for each column class -/

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix PathCube PathTest
open scoped Classical

private theorem select (one : OneClass) {r n s : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (path : IsPath Y) (shift : sameShift F Y R)
    (x : Bits s) :
    ∃ (B : Finset (Fin r)) (E : Finset (Fin n)), B.card ≤ 4 ∧ E.card ≤ 3 ∧
      (∀ j ∈ E, R.col j = x) ∧
      ∀ j, R.col j = x → ¬ PathHit.hits Y B j → vote F E = F.col j - Y.col j := by
  let J := univ.filter (fun j ↦ R.col j = x)
  have mem (j) : j ∈ J ↔ R.col j = x := by simp [J]
  by_cases h : J.Nonempty
  · obtain ⟨j,hj⟩ := h
    have eq (i) (hi : i ∈ J) : F.col i - Y.col i = F.col j - Y.col j :=
      shift i j (((mem i).mp hi).trans ((mem j).mp hj).symm)
    rcases one F Y path J _ eq with ⟨E,sub,size,hE⟩ | ⟨B,size,hB⟩
    · exact ⟨∅,E,by simp,size,fun i hi ↦ (mem i).mp (sub hi),
        fun i hi _ ↦ hE.trans (eq i ((mem i).mpr hi)).symm⟩
    exact ⟨B,∅,size,by simp,by simp,
      fun i hi miss ↦ (miss (hB i ((mem i).mpr hi))).elim⟩
  exact ⟨∅,∅,by simp,by simp,by simp,fun i hi _ ↦ (h ⟨i,(mem i).mpr hi⟩).elim⟩

theorem separate_of (one : OneClass) : Separate := by
  intro r n s t F Y R st path shift
  choose B E smallB smallE sub rule using select one F Y R path shift
  have count : (univ : Finset (Bits s)).card ≤ 2^t := by
    simpa [Bits, Fintype.card_fun, ZMod.card] using
      (Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) st)
  refine ⟨univ.biUnion B, univ.biUnion E, ?_, ?_, ?_⟩
  · unfold height
    rw [Nat.mul_comm 4]
    exact (card_biUnion_le_card_mul univ B 4 (fun x _ ↦ smallB x)).trans
      (Nat.mul_le_mul_right _ count)
  · rw [Nat.mul_comm 3]
    exact (card_biUnion_le_card_mul univ E 3 (fun x _ ↦ smallE x)).trans
      (Nat.mul_le_mul_right _ count)
  intro j zero
  have miss : ¬ PathHit.hits Y (B (R.col j)) j := by
    rintro ⟨i,hi,nz⟩
    have h : i ∈ univ.biUnion B := mem_biUnion.mpr ⟨_,mem_univ _,hi⟩
    exact nz (by simpa [keep,h] using congrFun zero i)
  have eq : univ.biUnion E ∩ family R j = E (R.col j) := by
    ext i
    simp only [family,mem_inter,mem_biUnion,mem_univ,mem_filter,true_and]
    constructor
    · rintro ⟨⟨x,hx⟩,same⟩
      rw [← same,sub x i hx]
      exact hx
    exact fun hi ↦ ⟨⟨_,hi⟩,sub _ _ hi⟩
  rw [fixCol,eq,rule _ j rfl miss,sub_sub_cancel]

end GroupOptimization.GeneralDeltaIP.PathClass
