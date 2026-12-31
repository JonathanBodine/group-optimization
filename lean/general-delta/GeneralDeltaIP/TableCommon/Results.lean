import GeneralDeltaIP.TableOne.Results
import GeneralDeltaIP.TableMerge.Results

/-! # One edit respecting every surviving group test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCluster

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut

variable {E I W J : Type} {U : Space E} {p : I → E} {P S T A B X Y : Set E}
    {k m n : ℕ} {s : W → Set E} {L D : Set W} {i : W} {f : Chart I E}

theorem allTests : AllTests := by
  intro E I W J _ _ _ _ p f P s L k id pivots lay bound
  choose D t g few assigned _ fixed ok using
    fun j ↦ oneTest p f P (s j) (L j) k id pivots (lay j) (bound j)
  let X := fun j ↦ checked P (s j) (D j)
  have each (j) : ∃ g, loss f g ≤ 4*k ∧
      ∀ i e, Denied p X t j i e → entry g i e = 0 :=
    ⟨g j,fixed j,fun i e h ↦ ok j i e h.1 h.2⟩
  obtain ⟨h,ident,all,rank⟩ := TableEdit.merge p X t f (4*k) id each
  have same (j i e) (he : e ∈ X j) (nz : entry h i e ≠ 0) :
      t j (p i) = t j e := by
    by_contra ne
    exact nz (all j i e ⟨he,ne⟩)
  refine ⟨D,fun e j ↦ t j e,h,ident,rank,?_,few,?_⟩
  · exact fun i e he nz ↦ funext fun j ↦ same j i e (.inl he) nz
  intro j i live e he r nz
  exact (same j r e (.inr (Set.mem_iUnion₂.mpr ⟨i,live,he⟩)) nz).trans
    (assigned j i live e he)

end GroupOptimization.GeneralDeltaIP.TableCluster
