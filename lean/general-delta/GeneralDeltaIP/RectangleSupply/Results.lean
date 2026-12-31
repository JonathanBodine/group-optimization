import GeneralDeltaChallenges.RectangleSupply
import GeneralDeltaIP.RectangleWindow.Results
import GeneralDeltaIP.RoomsRect.Results

/-! # Nested windows with square grid models on both sides -/

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Rooms

private theorem square_in {E V : Type} {n : ℕ} {a b : E → V} {H : Set E}
    {P : ℕ → ℕ → Set V} (layout : Layout a b H P n) (x k : ℕ) (bound : x+k ≤ n)
    {S : Set V} (sub : rect P x x (x+k) (x+k) ⊆ S) : Tiers.Square a b H S k := by
  obtain ⟨T,model,inside⟩ := square layout x x k bound bound
  exact ⟨T,model,fun i ↦ (inside i).trans sub⟩

theorem supply_of : Below → Supply := by
  intro below E V F _ m k N a b H p c d q Z P tab
  have windows (i : ℕ) (pos : 0 < i) (hi : i ≤ 2*N+2) :
      ∃ R A, Window a b H p c d q Z P (size N k)
        (k+i) (k+i) (size N k-i) (size N k-i) R A := by
    apply find tab
    unfold Fits size
    omega
  choose! R A win using windows
  refine ⟨R,A,⟨⟨?_,?_,?_⟩,fun i pos hi ↦ (win i pos hi).page,
    fun i pos hi ↦ (win i pos hi).tied⟩,?_,?_⟩
  · intro i pos hi
    obtain ⟨_,_,_,_,eq,page⟩ := (win i pos hi).page
    rw [← eq]
    exact page.reg.dis.symm
  · intro i pos hi
    obtain ⟨_,_,_,_,eq,page⟩ := (win i pos hi).page
    rw [← eq,Set.disjoint_union_right]
    exact ⟨page.sep,page.base⟩
  · intro i j pos lt hi
    apply below tab.layout (win i pos (by omega)) (win j (by omega) hi)
    unfold beneath size
    omega
  · have last := win (2*N+2) (by omega) le_rfl
    apply square_in tab.layout (k+(2*N+2)+1) k (by unfold size; omega)
    apply Set.Subset.trans _ last.inner
    rintro w ⟨i,j,xi,iu,yj,jv,hw⟩
    exact ⟨i,j,xi,by unfold size; omega,yj,by unfold size; omega,hw⟩
  have last := win (2*N+2) (by omega) le_rfl
  apply square_in tab.layout 0 k (by unfold size; omega)
  rintro w ⟨i,j,xi,iu,yj,jv,hw⟩
  apply Set.disjoint_left.mp last.aside
  have big : k ≤ size N k := by unfold size; omega
  refine ⟨⟨i,j,xi,by omega,yj,by omega,hw⟩,?_⟩
  rintro ⟨r,s,xr,ru,ys,sv,h⟩
  have eq := tab.layout.apart i j r s (by omega) (by omega) (by omega) (by omega) w hw h
  omega

end GroupOptimization.GeneralDeltaIP.Rectangle
