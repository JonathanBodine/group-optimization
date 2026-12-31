import GeneralDeltaChallenges.RuralExit
import GeneralDeltaIP.WallGraphSector.Results

/-! # Every cut of the directed exit graph pays for four vertices -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset WallGraph Torso
open scoped Classical

theorem noCut : NoCut := by
  rintro E V _ a b H A Z X q four inside size ⟨R,dis,exits⟩ P C start stop step
  have initial (v) (hv : v ∈ Set.range q) : some v ∈ C :=
    start (Or.inr (Set.mem_image_of_mem some hv))
  have off (v) (hv : v ∈ Z) : some v ∉ P :=
    Set.disjoint_right.mp stop (Set.mem_image_of_mem some hv)
  by_cases hp : none ∈ P
  · have all (v) (hx : v ∈ X) : some v ∈ C := by
      by_cases hq : v ∈ Set.range q
      · exact initial _ hq
      exact step none hp (some v) ⟨hx,hq⟩
    have count (Y : Set V) (large : 4 ≤ Y.ncard) (maps : ∀ x ∈ Y, some x ∈ C \ P) :
        4 ≤ (C \ P).card := by
      have h : Y.ncard ≤ (↑(C \ P) : Set (Option V)).ncard :=
        Set.ncard_le_ncard_of_injOn some (fun x hx ↦ maps x hx)
          (fun _ _ _ _ eq ↦ Option.some.inj eq)
      rw [Set.ncard_coe_finset] at h
      exact large.trans h
    let D := {v ∈ A | some v ∈ P}
    by_cases live : D.Nonempty
    · have sub : D ⊆ A \ Z := fun v h ↦ ⟨h.1,fun hz ↦ off v hz h.2⟩
      apply count _ (four D sub live)
      rintro x ⟨⟨ha,hd⟩,v,hv,edge⟩
      apply mem_sdiff.mpr
      refine ⟨?_,fun h ↦ hd ⟨ha,h⟩⟩
      by_cases hx : x ∈ X
      · exact all x hx
      exact step (some v) hv.2 (some x) ⟨⟨ha,hx⟩,edge⟩
    exact count X size fun x hx ↦ mem_sdiff.mpr
      ⟨all x hx,fun h ↦ live ⟨x,inside hx,h⟩⟩
  have spare : none ∈ C \ P := mem_sdiff.mpr ⟨start (Or.inl rfl),hp⟩
  have hit (i : Fin 3) : ∃ x ∈ R i, some x ∈ C \ P := by
    obtain ⟨sub,tied,eq,y,hy,hz⟩ := exits i
    have first : q i ∈ R i :=
      (show q i ∈ R i ∩ X by rw [eq]; exact Set.mem_singleton _).1
    by_contra miss
    have push (x) (hx : x ∈ R i) (mem : some x ∈ C) : some x ∈ P :=
      by_contra fun hn ↦ miss ⟨x,hx,mem_sdiff.mpr ⟨mem,hn⟩⟩
    have cover : R i ⊆ {x | some x ∈ P} := by
      apply tied.closed _ first (push _ first (initial _ (Set.mem_range_self i)))
      intro u _ hu v hv edge
      apply push v hv
      by_cases hx : v ∈ X
      · have hvq : v ∈ R i ∩ X := ⟨hv,hx⟩
        rw [eq,Set.mem_singleton_iff] at hvq
        exact initial _ ⟨i,hvq.symm⟩
      exact step (some u) hu (some v) ⟨⟨sub hv,hx⟩,edge⟩
    exact off y hz (cover hy)
  choose x hx mem using hit
  let f (i : Fin 3) : ↥((C \ P).erase none) :=
    ⟨some (x i),mem_erase.mpr ⟨by simp,mem i⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same : x i = x j := Option.some.inj (congrArg Subtype.val eq)
    exact by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) (hx i) (same.symm ▸ hx j)
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe,card_erase_of_mem spare] at le
  omega

end GroupOptimization.GeneralDeltaIP.Rural
