import GeneralDeltaChallenges.ClassSpan
import Mathlib.Tactic.Linarith

/-! # An additive test for the span of the membership classes

Split the overlap of each set with all the others into its intersections
with earlier and later sets. The two submodular estimates telescope in
opposite directions. This avoids sorting the family by lattice operations.
-/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V K : Type} [DecidableEq V] [AddCommGroup K]
  {L : Finset (Finset V)} {c : Finset V → ℚ}

private structure CostLaws (L : Finset (Finset V)) (c : Finset V → ℚ) : Prop where
  empty : ∅ ∈ L
  join : ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L
  meet : ∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L
  nn : ∀ A ∈ L, 0 ≤ c A
  sub : ∀ A ∈ L, ∀ B ∈ L, c (A ∪ B) + c (A ∩ B) ≤ c A + c B

private theorem CostLaws.cover (h : CostLaws L c) {F : Finset (Finset V)} (hF : F ⊆ L) :
    F.biUnion id ∈ L := by
  induction F using Finset.induction_on with
  | empty => simpa using h.empty
  | @insert X F _ ih =>
    rw [biUnion_insert, id_eq]
    exact h.join _ (hF (mem_insert_self ..)) _ (ih (Subset.trans (subset_insert ..) hF))

/-- The union of the preceding sets is carried as `B`. If every remaining
overlap costs more than twice its set, the two final union costs together
are strictly less than the initial cost of `B`. -/
private theorem CostLaws.telescope (h : CostLaws L c) {F : Finset (Finset V)}
    (hF : F ⊆ L) (ne : F.Nonempty) {B : Finset V} (hB : B ∈ L)
    (bad : ∀ X ∈ F, 2 * c X < c (X ∩ (B ∪ (F.erase X).biUnion id))) :
    c (B ∪ F.biUnion id) + c (F.biUnion id) < c B := by
  induction F using Finset.induction_on generalizing B with
  | empty => simp at ne
  | @insert A F fresh ih =>
    have hA := hF (mem_insert_self A F)
    have sub : F ⊆ L := Subset.trans (subset_insert ..) hF
    have first := bad A (mem_insert_self ..)
    rw [erase_insert fresh] at first
    rw [biUnion_insert, id_eq, ← union_assoc]
    have fwd := h.sub _ hB _ hA
    rw [inter_comm B A] at fwd
    rcases F.eq_empty_or_nonempty with rfl | rest
    · simp at first ⊢
      linarith
    have tail := ih sub rest (h.join _ hB _ hA) (by
      intro X hX
      have step := bad X (mem_insert_of_mem hX)
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hX fresh).symm, biUnion_insert, id_eq,
        ← union_assoc] at step
      exact step)
    have hU := h.cover sub
    have left := h.meet _ hA _ hB
    have right := h.meet _ hA _ hU
    rw [inter_union_distrib_left] at first
    linarith only [tail, first, fwd, h.sub _ hA _ hU, h.sub _ left _ right,
      h.nn _ (h.meet _ left _ right)]

/-- Some set meets the union of the others in an affordable set. -/
private theorem CostLaws.overlap (h : CostLaws L c) {F : Finset (Finset V)}
    (hF : F ⊆ L) (ne : F.Nonempty) {t : ℚ} (ht : c ∅ ≤ t)
    (small : ∀ X ∈ F, c X ≤ t) :
    ∃ X ∈ F, c (X ∩ (F.erase X).biUnion id) ≤ 2 * t := by
  obtain ⟨A, hA⟩ := ne
  have pos := (h.nn _ h.empty).trans ht
  rcases (F.erase A).eq_empty_or_nonempty with empty | rest
  · refine ⟨A, hA, ?_⟩
    simp [empty]
    linarith
  by_contra! bad
  have tail := h.telescope (Subset.trans (erase_subset ..) hF) rest (hF hA) (by
    intro X hX
    obtain ⟨diff, mem⟩ := mem_erase.mp hX
    rw [← id_eq A, ← biUnion_insert, id_eq, erase_right_comm,
      insert_erase (mem_erase.mpr ⟨diff.symm, hA⟩)]
    linarith only [small X mem, bad X mem])
  have hU := h.cover (Subset.trans (erase_subset A F) hF)
  linarith only [tail, h.sub _ (hF hA) _ hU, h.nn _ (h.join _ (hF hA) _ hU),
    bad A hA, small A hA]

private theorem CostLaws.sum_union_zero (h : CostLaws L c) {t : ℚ} (ht : c ∅ ≤ t)
    (f : V → K) (zero : ∀ S ∈ L, c S ≤ 2 * t → ∑ x ∈ S, f x = 0)
    {F : Finset (Finset V)} (hF : F ⊆ L) (small : ∀ X ∈ F, c X ≤ t) :
    ∑ x ∈ F.biUnion id, f x = 0 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨A, mem, bound⟩ := h.overlap hF ne ht small
    have sub := Subset.trans (erase_subset A F) hF
    have tail := ih _ (erase_ssubset mem) sub (fun X hx ↦ small X (mem_of_mem_erase hx))
    have left := zero _ (hF mem) (by linarith [small A mem, h.nn _ h.empty])
    have right := zero _ (h.meet _ (hF mem) _ (h.cover sub)) bound
    rw [← insert_erase mem, biUnion_insert, id_eq]
    calc
      _ = (∑ x ∈ A ∪ (F.erase A).biUnion id, f x) +
          ∑ x ∈ A ∩ (F.erase A).biUnion id, f x := by rw [right, add_zero]
      _ = 0 := by rw [sum_union_inter, left, tail, add_zero]

/-- Keep a list of forbidden sets in addition to the membership tests.
Each positive membership test can be imposed by subtracting a forbidden
case from an unrestricted case. -/
private theorem sum_classes {D : Finset V} {P : Finset (Finset V)} (f : V → K)
    (avoid : ∀ U ⊆ P, ∑ x ∈ D.filter (fun x ↦ x ∉ U.biUnion id), f x = 0)
    (v : V) {H : Finset (Finset V)} (tests : H ⊆ P) {U : Finset (Finset V)}
    (forbid : U ⊆ P) :
    ∑ x ∈ D.filter (fun x ↦ x ∉ U.biUnion id ∧ ∀ S ∈ H, x ∈ S ↔ v ∈ S), f x = 0 := by
  induction H using Finset.induction_on generalizing U with
  | empty => simpa using avoid U forbid
  | @insert A H _ ih =>
    have sub : H ⊆ P := Subset.trans (subset_insert ..) tests
    have outside := ih sub (insert_subset (tests (mem_insert_self ..)) forbid)
    let E := D.filter (fun x ↦ x ∉ U.biUnion id ∧ ∀ S ∈ H, x ∈ S ↔ v ∈ S)
    have out : ∑ x ∈ E.filter (fun x ↦ x ∉ A), f x = 0 := by
      convert outside using 2
      ext x
      simp only [E, mem_filter, biUnion_insert, id_eq, mem_union]
      tauto
    by_cases hv : v ∈ A
    · have both := sum_filter_add_sum_filter_not E (fun x ↦ x ∈ A) f
      rw [out, add_zero, show ∑ x ∈ E, f x = 0 from ih sub forbid] at both
      convert both using 2
      ext x
      simp only [E, mem_filter, forall_mem_insert, hv, iff_true]
      tauto
    · convert out using 2
      ext x
      simp only [E, mem_filter, forall_mem_insert, hv, iff_false]
      tauto

theorem classSpan : ClassSpan := by
  intro V K _ _ D L c t empty full sub join meet nn sm low high f zero v _
  have h : CostLaws L c := ⟨empty, join, meet, nn, sm⟩
  let P := L.filter (fun S ↦ c S ≤ t)
  have avoid : ∀ U ⊆ P, ∑ x ∈ D.filter (fun x ↦ x ∉ U.biUnion id), f x = 0 := by
    intro U hU
    have inL : U ⊆ L := Subset.trans hU (filter_subset ..)
    have unionZero := h.sum_union_zero low f zero inL (fun _ hx ↦ (mem_filter.mp (hU hx)).2)
    have total := sum_filter_add_sum_filter_not D (fun x ↦ x ∈ U.biUnion id) f
    have eq : D.filter (fun x ↦ x ∈ U.biUnion id) = U.biUnion id := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hx ↦ sub _ (h.cover inL) hx))
    rw [eq, unionZero, zero_add, zero _ full (by linarith [nn _ empty])] at total
    exact total
  simpa [P] using sum_classes f avoid v (Subset.refl P) (empty_subset P)

end GroupOptimization.GeneralDeltaIP.PolyHit
