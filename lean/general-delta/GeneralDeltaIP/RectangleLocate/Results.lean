import GeneralDeltaChallenges.RectangleSupply
import GeneralDeltaIP.RectangleWindow.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Access to the original rim and simultaneous placement of an array -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem feed : Feed := by
  intro E V _ a b H Z B four x hx
  have live : Tied a b H {x} := by
    rintro w _ u rfl v rfl
    rfl
  let T := sector a b H Z {x}
  have comp := makeComponent a b H Z {x} (Set.singleton_subset_iff.mpr hx) live
  have here : x ∈ T := comp.contains (Set.mem_singleton _)
  refine ⟨T,comp.within,comp.tied,here,?_⟩
  by_contra bad
  have away : T ⊆ Z \ B := fun v hv ↦ ⟨comp.within hv,fun h ↦ bad ⟨v,hv,h⟩⟩
  have size := four T away ⟨x,here⟩
  have eq : Torso.fringe a b H (Z \ T) T = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro u ⟨⟨hu,hout⟩,v,hv,h⟩
    exact hout (comp.extend _ hv _ hu h)
  simp [eq] at size

theorem locate : Locate := by
  intro E V F _ m k n a b H p c d q Z P grid ends feeds sub dis disk big
  obtain ⟨x,hx,anchor⟩ := narrow grid _ _ k big feeds dis sub
  obtain ⟨arr,eq⟩ := move grid x 0 k hx (by omega)
  have small : area (shift P x 0) k ⊆ area P n := by
    rw [eq]
    rintro w ⟨i,j,_,hi,_,hj,hw⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega,hw⟩
  exact ⟨x,hx,arr,ends,feeds,small.trans sub,dis.mono_left small,anchor,disk⟩

end GroupOptimization.GeneralDeltaIP.Rectangle
