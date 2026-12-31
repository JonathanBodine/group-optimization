import GeneralDeltaIP.IntervalPins.Cover
import GeneralDeltaIP.LocalTransversal.Results

/-!
# Useful pins at the lower endpoint

Apply the local transversal to the shifted domain. To hit an effective
Z, it suffices to hit a minimal effective W between the lower endpoint
and Z. Every pin found in the canonical difference of W is useful.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.IntervalPins

open Finset GroupOptimization.Positive
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype I]
  {D : CutSystem I V G} {X Y Z W U : Finset V}

theorem retain (hx : X ∈ D.L) (Z : Finset V) (hz : Z ∈ D.L)
    (xz : X ⊆ Z) (zy : Z ⊆ Y) (eff : D.Effective Z)
    (P : Finset V)
    (hit : ∀ W ∈ D.L, X ⊆ W → W ⊆ Y → D.Effective W → ((W \ X) ∩ P).Nonempty) :
    ∃ v ∈ P.filter (D.Useful X Y), v ∈ Z := by
  let candidates := D.L.filter fun W ↦ X ⊆ W ∧ W ⊆ Z ∧ D.Effective W
  obtain ⟨W, hw, min⟩ := candidates.exists_min_image card
    ⟨Z, mem_filter.mpr ⟨hz, xz, Subset.rfl, eff⟩⟩
  obtain ⟨mw, xw, wz, active⟩ := mem_filter.mp hw
  have minimal (B) (hb : B ∈ D.L) (xb : X ⊆ B) (bw : B ⊂ W) (eb : D.Effective B) :
      False :=
    (card_lt_card bw).not_ge (min B (mem_filter.mpr ⟨hb, xb, bw.1.trans wz, eb⟩))
  obtain ⟨v, hv⟩ := hit W mw xw (wz.trans zy) active
  obtain ⟨vw, vp⟩ := mem_inter.mp hv
  exact ⟨v, mem_filter.mpr ⟨vp, useful hx mw xw (wz.trans zy) active minimal vw⟩,
    wz (mem_sdiff.mp vw).1⟩

theorem bottom (q : ℕ) : ∃ k : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ (D : CutSystem I V G) (X Y : Finset V), X ∈ D.L → X ⊆ Y → D.Safe X Y X →
      ∃ P : Finset V, P.card ≤ k ∧ (∀ v ∈ P, D.Useful X Y v) ∧
        ∀ Z ∈ D.L, X ⊆ Z → Z ⊆ Y → D.Effective Z → ∃ v ∈ P, v ∈ Z := by
  obtain ⟨k, transversal⟩ := localTransversal q
  refine ⟨k, ?_⟩
  intro G V I _ _ _ _ _ size D X Y hx xy safe
  obtain ⟨quiet, a, ha, zero⟩ := safe
  have empty : ∅ ∈ shifted D X Y := mem_shift.mpr ⟨by simpa using hx, empty_subset _⟩
  have adm (i) : a i ∈ D.A i (X ∪ ∅) := by simpa using ha i
  have fixed' (i b) (hb : b ∈ D.A i (X ∪ ∅)) : b.2 = (a i).2 :=
    fixed quiet ha i b (by simpa using hb)
  obtain ⟨P, bound, hit⟩ := transversal size (shifted D X Y) shift_ring empty
    D.scope D.size (fun i U ↦ D.A i (X ∪ U))
    (fun i _ hu ↦ D.offers i _ (mem_shift.mp hu).1)
    (fun i _ hu _ hw ↦ shift_depends i hu hw)
    (fun i _ hu _ hw _ ha _ hb ↦ shift_uncross i hu hw ha hb)
    a adm fixed' (fun _ hu ↦ zero _ (mem_shift.mp hu).1 subset_union_left
      (union_subset xy (mem_shift.mp hu).2))
  refine ⟨P.filter (D.Useful X Y), (card_filter_le _ _).trans bound,
    fun _ hv ↦ (mem_filter.mp hv).2, ?_⟩
  intro Z hz xz zy eff
  apply retain hx Z hz xz zy eff P
  intro W hw xw wy active
  obtain ⟨b, hb, nz⟩ := active
  have repr := union_sdiff_of_subset xw
  exact hit _ (mem_shift.mpr ⟨by rwa [repr], sdiff_subset.trans wy⟩)
    b (fun i ↦ by rw [repr]; exact hb i) nz

end GroupOptimization.GeneralDeltaIP.Packing.IntervalPins
