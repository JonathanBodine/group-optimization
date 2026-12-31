import GeneralDeltaChallenges.CriticalCover

/-! # Preserving a difference of values under local replacement

Where a scope sees a switch, carry both tags to the new cuts. Where
it sees no switch, choose identical tags within each pair. This keeps
the difference of the two total values unchanged.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CriticalSpacing

open Finset CutSystem
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V}

private theorem extend (hy : Y ∈ D.L) {a : I → Tag G} (ha : D.Admits X a) :
    ∃ b, D.Admits Y b ∧ ∀ i, D.A i X = D.A i Y → a i = b i := by
  have pick (i) : ∃ u ∈ D.A i Y, D.A i X = D.A i Y → a i = u := by
    by_cases eq : D.A i X = D.A i Y
    · exact ⟨a i, eq ▸ ha i, fun _ ↦ rfl⟩
    obtain ⟨u, hu⟩ := D.offers i Y hy
    exact ⟨u, hu, fun h ↦ (eq h).elim⟩
  choose b hb same using pick
  exact ⟨b, hb, same⟩

variable [Fintype I]

private theorem unequal (hx : X ∈ D.L) (hy : Y ∈ D.L)
    (crit : ¬ (D.Effective X ↔ D.Effective Y)) :
    ∃ a b, D.Admits X a ∧ D.Admits Y b ∧ (∀ i, D.A i X = D.A i Y → a i = b i) ∧
      (∑ i, (a i).2) ≠ ∑ i, (b i).2 := by
  by_cases left : D.Effective X
  · have no : ¬ D.Effective Y := fun right ↦ crit (iff_of_true left right)
    obtain ⟨a, ha, ne⟩ := left
    obtain ⟨b, hb, same⟩ := extend hy ha
    have eq : (∑ i, (b i).2) = 0 := by_contra fun nz ↦ no ⟨b, hb, nz⟩
    exact ⟨a, b, ha, hb, same, ne_of_ne_of_eq ne eq.symm⟩
  have right : D.Effective Y := by_contra fun no ↦ crit (iff_of_false left no)
  obtain ⟨b, hb, ne⟩ := right
  obtain ⟨a, ha, same⟩ := extend hx hb
  have eq : (∑ i, (a i).2) = 0 := by_contra fun nz ↦ left ⟨a, ha, nz⟩
  exact ⟨a, b, ha, hb, fun i h ↦ (same i h.symm).symm, ne_of_eq_of_ne eq ne.symm⟩

theorem retain {U W : Finset V} (hx : X ∈ D.L) (hy : Y ∈ D.L) (hu : U ∈ D.L)
    (crit : ¬ (D.Effective X ↔ D.Effective Y))
    (same : ∀ i, (D.A i X = D.A i U ∧ D.A i Y = D.A i W) ∨
      (D.A i X = D.A i Y ∧ D.A i U = D.A i W)) :
    D.Effective U ∨ D.Effective W := by
  obtain ⟨a, b, ha, hb, agree, ne⟩ := unequal hx hy crit
  have local_pair (i) : ∃ u ∈ D.A i U, ∃ w ∈ D.A i W, u.2 - w.2 = (a i).2 - (b i).2 := by
    rcases same i with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨a i, p ▸ ha i, b i, q ▸ hb i, rfl⟩
    obtain ⟨u, mem⟩ := D.offers i U hu
    exact ⟨u, mem, u, q ▸ mem, by rw [agree i p, sub_self, sub_self]⟩
  choose u memU w memW diff using local_pair
  by_contra! none
  have zu : (∑ i, (u i).2) = 0 := by_contra fun nz ↦ none.1 ⟨u, memU, nz⟩
  have zw : (∑ i, (w i).2) = 0 := by_contra fun nz ↦ none.2 ⟨w, memW, nz⟩
  have eq := sum_congr (s₁ := univ) rfl (fun i _ ↦ diff i)
  rw [sum_sub_distrib, sum_sub_distrib, zu, zw, sub_self] at eq
  exact ne (sub_eq_zero.mp eq.symm)

end GroupOptimization.GeneralDeltaIP.Packing.CriticalSpacing
