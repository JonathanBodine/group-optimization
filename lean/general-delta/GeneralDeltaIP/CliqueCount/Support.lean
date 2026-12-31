import GeneralDeltaChallenges.CliquePoints

/-! # Unit projections and active coordinates outside the repair set -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Counting

open Finset Matrix Function
open scoped Classical

variable {M T ι : Type} [Fintype M] [DecidableEq M] {A : Matrix M ι (ZMod 2)}
    {p : T → M → ZMod 2} {S : Set M}

theorem sparse (pts : Points A p) (small : ∀ e, (support (A.col e) \ S).ncard ≤ 2)
    (many : 2 < Sᶜ.ncard) (t : T) : (support (p t) \ S).Subsingleton := by
  obtain ⟨o,ho⟩ := pts.origin
  have le : (support (p t) \ S).ncard ≤ 2 := by
    by_cases h : t = o
    · simp [h,ho]
    obtain ⟨e,he⟩ := pts.all t o h
    rw [ho,add_zero] at he
    simpa only [he] using small e
  have miss : ¬ Sᶜ ⊆ support (p t) \ S :=
    fun h ↦ many.not_ge ((Set.ncard_le_ncard h).trans le)
  obtain ⟨j,out,bad⟩ := Set.not_subset.mp miss
  have zero : p t j = 0 := by_contra fun ne ↦ bad ⟨ne,out⟩
  obtain ⟨u,hu⟩ := pts.units j
  have ne : t ≠ u := by
    rintro rfl
    simp [hu] at zero
  obtain ⟨e,he⟩ := pts.all t u ne
  rw [hu] at he
  have strict : support (p t) \ S ⊂ support (A.col e) \ S := by
    constructor
    · rintro i ⟨hi,away⟩
      have diff : i ≠ j := fun h ↦ hi (h.symm ▸ zero)
      exact ⟨by simpa [he,Pi.single_eq_of_ne diff] using (show p t i ≠ 0 from hi),away⟩
    intro back
    exact bad (back ⟨by simp [he,zero],out⟩)
  exact Set.ncard_le_one_iff_subsingleton.mp (by
    have := Set.ncard_lt_ncard strict
    have := small e
    omega)

def shifted (p : T → M → ZMod 2) (z : M → ZMod 2) : Set M :=
  {j | z j = 0 ∧ ∃ i, p i = Pi.single j 1 + z}

theorem extra (pts : Points A p) (small : ∀ e, (support (A.col e) \ S).ncard ≤ 2)
    (many : 2 < Sᶜ.ncard) {t : T} {j : M} (hit : p t j ≠ 0) (out : j ∉ S) :
    p t = Pi.single j 1 + S.indicator (p t) := by
  funext k
  by_cases same : k = j
  · subst k
    simp [out, (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hit]
  by_cases hk : k ∈ S
  · simp [hk,Pi.single_eq_of_ne same]
  have zero : p t k = 0 := by_contra fun ne ↦ same
    (sparse pts small many t (show k ∈ support (p t) \ S from ⟨ne,hk⟩) ⟨hit,out⟩)
  simp [hk,zero,Pi.single_eq_of_ne same]

theorem repeated [DecidableEq T] (pts : Points A p)
    (small : ∀ e, (support (A.col e) \ S).ncard ≤ 2) (many : 2 < Sᶜ.ncard)
    {t : T} (act : t ∈ Active p) {j : M} (hit : p t j ≠ 0) (out : j ∉ S) :
    ∃ z : M → ZMod 2, support z ⊆ S ∧ z ≠ 0 ∧ j ∈ shifted p z := by
  by_contra fail
  have unit (i : T) (ne : p i j ≠ 0) : p i = Pi.single j 1 := by
    have eq := extra pts small many ne out
    have zero : S.indicator (p i) = 0 := by
      by_contra nz
      exact fail ⟨_,Set.support_indicator_subset ..,nz,Set.indicator_of_notMem out _,i,eq⟩
    rwa [zero,add_zero] at eq
  apply act
  refine ⟨Pi.single j 1,0,fun i ↦ ?_⟩
  rw [single_dotProduct,one_mul,add_zero]
  split
  · subst i
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hit
  next h => exact by_contra fun ne ↦ h (pts.inj ((unit i ne).trans (unit t hit).symm))

end GroupOptimization.GeneralDeltaIP.Clique.Counting
