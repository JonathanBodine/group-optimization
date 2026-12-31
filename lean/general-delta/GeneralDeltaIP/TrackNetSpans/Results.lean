import GeneralDeltaChallenges.TrackNetSpans
import GeneralDeltaIP.TrackRamsey.Results

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Track Packet
open scoped Classical

theorem thinSpans : ThinSpans := by
  intro m t pos
  obtain ⟨r, select⟩ := thin t (Fintype.card (Fin m → Bool))
  refine ⟨r, ?_⟩
  intro P _ k x y big
  let lo (j i) := min (x j i) (y j i)
  let hi (j i) := max (x j i) (y j i)
  let sep (j i l) := hi j i < lo j l ∨ hi j l < lo j i
  let color (i l : Fin k) (j : Fin m) := decide (sep j i l)
  obtain ⟨e, same⟩ := select big (le_refl (Fintype.card (Fin m → Bool))) color
  refine ⟨e.toEmbedding, ?_⟩
  by_cases all : ∀ j i l, i < l → sep j (e i) (e l)
  · left
    intro j i l ne
    exact (lt_or_gt_of_ne ne).elim (all j i l) (fun gt ↦ (all j l i gt).symm)
  right
  push Not at all
  obtain ⟨j, i, l, il, overlap⟩ := all
  have meet (a b) (ab : a < b) : ¬ sep j (e a) (e b) := by
    have eq : decide (sep j (e a) (e b)) = decide (sep j (e i) (e l)) :=
      congrFun (same a b i l ab il) j
    exact of_decide_eq_false (eq.trans (decide_eq_false overlap))
  obtain ⟨u, _, greatest⟩ := univ.exists_max_image (fun a ↦ lo j (e a))
    ⟨⟨0, pos⟩, mem_univ _⟩
  refine ⟨j, lo j (e u), fun a ↦ ⟨greatest a (mem_univ _), ?_⟩⟩
  change lo j (e u) ≤ hi j (e a)
  rcases lt_trichotomy u a with lt | rfl | gt
  · exact le_of_not_gt fun bad ↦ meet u a lt (.inr bad)
  · exact (min_le_left _ _).trans (le_max_left _ _)
  · exact le_of_not_gt fun bad ↦ meet a u gt (.inl bad)

theorem across : Across := by
  intro R C S T K n k b A L U a D v x y cap apart cl points span
  let E := {j | point a v ∉ D j}
  have small : Eᶜ.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro i hi j hj
    exact by_contra fun ne ↦ Set.disjoint_left.mp (apart ne) (by_contra hi) (by_contra hj)
  have join (j) (hj : j ∈ E) :
      joins (net L U) (D j) (early (point a) v.val) (late (point a) v.val) := by
    have low : point a (min (x j) (y j)) ∈ D j := by
      rcases min_choice (x j) (y j) with eq | eq
      · rw [eq]; exact (points j).1
      · rw [eq]; exact (points j).2
    have high : point a (max (x j) (y j)) ∈ D j := by
      rcases max_choice (x j) (y j) with eq | eq
      · rw [eq]; exact (points j).1
      · rw [eq]; exact (points j).2
    have lt := lt_of_le_of_ne (span j).1 (fun eq ↦ hj (eq ▸ low))
    exact ⟨_, ⟨_, rfl, lt⟩, _, ⟨_, rfl, (span j).2⟩, cl j _ low _ high⟩
  have rest : E.ncard ≤ b := by
    let e := (Fintype.equivFin E).symm
    have packing : pack (net L U) (early (point a) v.val) (late (point a) v.val)
        (fun j ↦ D (e j).val) :=
      ⟨fun _ _ ne ↦ apart ((Subtype.val_injective.comp e.injective).ne ne),
        fun j ↦ join _ (e j).property⟩
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using cap _ packing
  have total := Set.ncard_add_ncard_compl E
  rw [Nat.card_fin] at total
  exact total ▸ Nat.add_le_add rest small

end GroupOptimization.GeneralDeltaIP.TrackNet
