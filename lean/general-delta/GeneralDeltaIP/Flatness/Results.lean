import GeneralDeltaIP.Flatness.Tail
import GeneralDeltaIP.FlatTurn.Results
import GeneralDeltaIP.FlatShort.Results
import GeneralDeltaIP.FlatSlice.Results
import GeneralDeltaIP.FlatPull.Results

/-!
# A finite hull of large integer width contains a lattice point

Choose a primitive row with width less than three halves of a common
width bound. Turn it into the first coordinate, take a central integral
slice and recurse on the remaining coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Flat

theorem Wide.lower {n : ℕ} {S : Set (Fin n → ℝ)} {K D : ℝ} (h : Wide S D)
    (le : K ≤ D) : Wide S K := by
  intro a ha
  obtain ⟨x,hx,y,hy,b⟩ := h a ha
  exact ⟨x,hx,y,hy,le.trans b⟩

theorem flatness : Flatness := by
  intro r
  induction r with
  | zero =>
    refine ⟨1,zero_lt_one,fun S _ ne _ ↦ ?_⟩
    obtain ⟨x,hx⟩ := ne
    exact ⟨0,subset_convexHull ℝ _ (show realGain (0 : Fin 0 → ℤ) ∈ S by rw [Subsingleton.elim (realGain (0 : Fin 0 → ℤ)) x]; exact hx)⟩
  | succ n ih =>
    obtain ⟨K,hK,inside⟩ := ih
    refine ⟨4 + 16 * K,by positivity,?_⟩
    intro S fin _ wide
    obtain ⟨D,le,bound,a,b,prim,short⟩ := short_row fin (by positivity) wide
    obtain ⟨R,finite,hw,first,back⟩ := turn prim bound short
    have hr := finite fin
    obtain ⟨t,e,p,hp,diff⟩ := slice hr (hw.lower (by linarith))
    have width := tail_width hw first diff
    have ne : R.Nonempty := by
      obtain ⟨x,hx,_⟩ := hw 1 (by simp)
      exact ⟨x,hx⟩
    obtain ⟨z,hz⟩ := inside _ (hr.image _) (ne.image _) (width.lower (by linarith))
    exact back (slice_pull hp hz)

end GroupOptimization.GeneralDeltaIP.Gain
