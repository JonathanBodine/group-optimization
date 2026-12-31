import GeneralDeltaChallenges.Obstruction
import GeneralDeltaIP.Connections.Results
import GeneralDeltaIP.SheetWord.Results
import GeneralDeltaIP.DirectedFeedback.Results
import GeneralDeltaIP.Topological.Results

/-! # Clearing the states reachable from the given terminals

If no terminal reaches the mate of another, the reachable states
form a sheet. Project a directed feedback set on this sheet to
physical sites. Each remaining advance from the sheet increases
the topological index strictly.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Packing
open scoped Classical

variable {I V : Type} {f : I → Dart V} {A : Set V} {R : Finset (State V)}
    {t : State V → ℕ} {x y : State V}

private theorem advance_order
    (closed : ∀ ⦃v w⦄, v ∈ R → (directed f).Adj v w → w.1 ∈ A → w ∈ R)
    (order : ∀ v ∈ R, ∀ w ∈ R, (directed f).Adj v w → t v < t w)
    (start : x ∈ R) (step : Advance f A x y) : y ∈ R ∧ t x < t y := by
  have along {v w} (hv : v ∈ R) (path : Transit f A v w) :
      w ∈ R ∧ (v = w ∨ t v < t w) := by
    induction path with
    | refl => exact ⟨hv, .inl rfl⟩
    | tail _ e ih =>
      have hw := closed ih.1 e.1 e.2
      have lt := order _ ih.1 _ hw e.1
      exact ⟨hw, .inr (ih.2.elim (fun eq ↦ eq.symm ▸ lt) (fun h ↦ h.trans lt))⟩
  obtain ⟨z, ne, go, back | next⟩ := step
  · obtain ⟨hz, a⟩ := along start go.2
    exact ((a.resolve_left ne).asymm ((along hz back.2).2.resolve_left ne.symm)).elim
  obtain ⟨hz, a⟩ := along start go.2
  obtain ⟨hy, b⟩ := along hz next.2
  have lt := a.resolve_left ne
  exact ⟨hy, b.elim (fun eq ↦ eq ▸ lt) (fun h ↦ lt.trans h)⟩

theorem clearApproach : ClearApproach := by
  intro a
  obtain ⟨l, bound⟩ := directedFeedback a
  refine ⟨l, ?_⟩
  intro I V _ _ f lim A T avoid
  let R := univ.filter fun x ↦ ∃ v ∈ T, Connect f A v x
  have sheet : Sheet R := by
    intro x hx hm
    obtain ⟨v, hv, mem⟩ := (mem_filter.mp hx).2
    obtain ⟨w, hw, rev⟩ := (mem_filter.mp hm).2
    exact avoid w hw v hv (rev.trans mem.flip)
  obtain ⟨X, small, hit⟩ := bound _ _ (sheetLimit f a lim R sheet)
  have acyclic (B) (sub : B ⊆ R \ X) (live : Live (directed f) B) : False :=
    hit B (subset_sdiff.mp sub).1 live (subset_sdiff.mp sub).2
  obtain ⟨t, _, order⟩ := topological (directed f) _ acyclic
  let Y := sites X
  have outside {v : State V} (h : v.1 ∉ Y) : v ∉ X :=
    fun m ↦ h (mem_image_of_mem _ m)
  have closed : ∀ ⦃v w⦄, v ∈ R \ X → (directed f).Adj v w →
      w.1 ∈ A \ (Y : Set V) → w ∈ R \ X := by
    intro v w hv e hw
    obtain ⟨u, hu, c⟩ := (mem_filter.mp (mem_sdiff.mp hv).1).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, u, hu, c.1, c.2.tail ⟨e, hw.1⟩⟩,
      outside hw.2⟩
  refine ⟨Y, card_image_le.trans small, ?_⟩
  rintro x hx y ⟨go, back⟩
  have mem : x.1 ∈ A \ (Y : Set V) := go.choose_spec.2.1.1
  have start : x ∈ R \ X := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, x, hx, Connect.refl f mem.1⟩, outside mem.2⟩
  obtain ⟨hy, lt⟩ := advance_order closed order start go
  exact lt.asymm (advance_order closed order hy back).2

end GroupOptimization.GeneralDeltaIP.Flow
