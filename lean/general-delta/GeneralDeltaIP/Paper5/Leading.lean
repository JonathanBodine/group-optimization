import GeneralDeltaIP.Paper5.Small
import GeneralDeltaIP.MixedDifference.Support

/-! # A leading squarefree term and the minimum support bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
variable [AddCommGroup K] {f : Finset V → K}

omit [Fintype V] in
theorem vanishAlt (deg : Degree d f) {S : Finset V} (large : d < S.card) (B : Finset V) :
    alternating S (fun X ↦ f (B \ X)) = 0 := by
  have ap : Apart S (fun i ↦ {i}) := by
    intro i _ j _ ne
    simpa using ne
  have h := extraSlot (B := B) deg large ap
  simpa [sieve,biUnion_singleton] using h

theorem leading (deg : Degree d f) (zero : f ∅ ≠ 0) :
    ∃ (S : Finset V) (c : K), S.card ≤ d ∧ c ≠ 0 ∧
      ∀ B, S ⊆ B → alternating S (fun X ↦ f (B \ X)) = c := by
  obtain ⟨w,hw,he⟩ := deg
  have e : w ∅ ≠ 0 := by simpa [he,evaluate] using zero
  let W := univ.filter (fun T ↦ w T ≠ 0)
  obtain ⟨S,hs,largest⟩ := W.exists_max_image card ⟨∅,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have c := (mem_filter.mp hs).2
  refine ⟨S,w S,le_of_not_gt (fun h ↦ c (hw S h)),c,?_⟩
  intro B sub
  have eq : f = evaluate w := funext he
  rw [eq]
  have h := sift w S B (fun i ↦ {i})
  have simpHit (T : Finset V) : Hits S (fun i ↦ {i}) T ↔ S ⊆ T := by
    simp [Hits,Finset.subset_iff]
  have bi (A : Finset V) : (A.biUnion fun i ↦ {i}) = A := by ext; simp
  simp only [sieve,bi,simpHit] at h
  rw [h,sum_eq_single S]
  · simp
  · intro T ht ne
    split
    next st =>
      by_contra nz
      exact ne (eq_of_subset_of_card_le st (largest T (mem_filter.mpr ⟨mem_univ _,nz⟩))).symm
    rfl
  exact fun h ↦ (h (mem_powerset.mpr sub)).elim

theorem denseCube (deg : Degree d f) (zero : f ∅ ≠ 0) :
    2 ^ Fintype.card V ≤ 2 ^ d * (univ.filter fun X ↦ f X ≠ 0).card := by
  obtain ⟨S,c,lim,nz,h⟩ := leading deg zero
  have hit (Y : Finset V) : ∃ X ⊆ S, f ((S ∪ Y) \ X) ≠ 0 := by
    by_contra! a
    exact nz ((h (S ∪ Y) subset_union_left).symm.trans
      (sum_eq_zero (fun X hx ↦ by simp only [a X (mem_powerset.mp hx),smul_zero])))
  choose X sub val using hit
  let g (Y : Finset V) := (S ∪ Y) \ X Y
  have undo (Y : Finset V) (hy : Y ∈ (univ \ S).powerset) : g Y \ S = Y := by
    have free (v : V) (hv : v ∈ Y) := (mem_sdiff.mp (mem_powerset.mp hy hv)).2
    ext v
    have u : v ∈ X Y → v ∈ S := fun m ↦ sub Y m
    have n := free v
    simp only [g,mem_sdiff,mem_union]
    tauto
  have size : (univ \ S).powerset.card ≤ (univ.filter fun X ↦ f X ≠ 0).card := by
    apply card_le_card_of_injOn g (fun Y _ ↦ mem_filter.mpr ⟨mem_univ _,val Y⟩)
    intro Y hy Z hz he
    rw [← undo Y hy,he,undo Z hz]
  rw [card_powerset,card_sdiff_of_subset (subset_univ S),card_univ] at size
  have card : S.card ≤ Fintype.card V := card_le_univ _
  calc
    _ = 2 ^ S.card * 2 ^ (Fintype.card V - S.card) := by
        rw [← pow_add,Nat.add_sub_of_le card]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) lim) size

end GroupOptimization.GeneralDeltaIP.Paper.S5
