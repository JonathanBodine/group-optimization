import GeneralDeltaIP.CellMinor.Clear
import GeneralDeltaIP.CellMinor.Factor

/-! # Small cells survive arbitrary coordinate minors

A section first pins the omitted coordinates inside the private domain.
For projection, eliminate the public pairs obtained from omitted labels
and descend the resulting map. No retained cell acquires new labels.
-/

namespace GroupOptimization.GeneralDeltaIP.Pair

open Function Binary CellMinor

variable {ι : Type} {J : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}

theorem SmallCells.onSet (h : SmallCells J d) (S : Set ι) :
    SmallCells (Pair.onSet J S) d := by
  obtain ⟨C,V,hC,hV,tag,A,f,rfl,hf,card⟩ := h
  refine ⟨C,V,hC,hV,tag,Pair.onSet A S,f,?_,?_,card⟩
  · rw [Pair.onSet,Pair.onSet,inf_right_comm]
  refine ⟨?_,fun x hx ↦ hf.2.1 x (mem_onSet.mp hx).1,?_⟩
  · intro T x hx
    obtain ⟨ha,hs⟩ := mem_onSet.mp hx
    refine mem_onSet.mpr ⟨hf.1 T x ha,fun i hi ↦ hs ?_⟩
    by_cases mem : i ∈ tag ⁻¹' T
    · exact fun hz ↦ hi ((Set.indicator_of_mem mem x).trans hz)
    exact (hi (Set.indicator_of_notMem mem x)).elim
  intro c
  obtain ⟨W,hw,sub⟩ := hf.2.2 c
  exact ⟨W,hw,fun x hx ↦ sub x (mem_onSet.mp hx).1⟩

theorem SmallCells.project [Finite ι] (h : SmallCells J d) (S : Set ι) :
    SmallCells (Binary.project J S) d := by
  obtain ⟨C,V,hC,hV,tag,A,f,rfl,hf,card⟩ := h
  obtain ⟨g,hg,kill,eq⟩ := CellMinor.clear hf S
  obtain ⟨p,hp⟩ := factor kill
  refine ⟨C,V,hC,hV,tag ∘ Subtype.val,Binary.project A S,p,
    eq.symm.trans (factor_project hp),cells_factor hg hp,?_⟩
  intro c
  let e : ↥((tag ∘ (Subtype.val : S → ι)) ⁻¹' {c}) → ↥(tag ⁻¹' {c}) :=
    fun i ↦ ⟨i.val.val,i.property⟩
  exact (Nat.card_le_card_of_injective e
    (fun _ _ h ↦ Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : ↥(tag ⁻¹' {c}) → ι) h)))).trans (card c)

theorem SmallCells.sectionSpace [Finite ι] (h : SmallCells J d) (S : Set ι) :
    SmallCells (Binary.sectionSpace J S) d :=
  (h.onSet S).project S

theorem cellMinor : CellMinor := by
  intro ι κ _ J Y d h minor
  suffices Finite κ ∧ SmallCells Y d from this.2
  induction minor with
  | refl => exact ⟨inferInstance,h⟩
  | project _ S ih =>
    obtain ⟨_,hs⟩ := ih
    exact ⟨inferInstance,hs.project S⟩
  | sectionSpace _ S ih =>
    obtain ⟨_,hs⟩ := ih
    exact ⟨inferInstance,hs.sectionSpace S⟩

end GroupOptimization.GeneralDeltaIP.Pair
