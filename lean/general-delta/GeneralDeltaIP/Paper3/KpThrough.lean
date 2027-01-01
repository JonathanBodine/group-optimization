import GeneralDeltaIP.Paper3.KpThroughBase

/-!
# Lemma 3.14, realizing all selected gains after the outside equations
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


namespace Through

variable {E M : Type} {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {R O : Set M} {i : E} {h : M → Gain.Word k}
  {r v : M} {x : Bits E}

/-- Expose one slot of the selected elementary word. -/
theorem single (elem : Pair.Elementary (privateSpace (fold A f O) tag i) x)
    (eq : f x = pair r v) {T : Set M} (hit : v ∈ T) (only : ∀ u ∈ T, u ≠ r → u = v)
    (val : g x = h r + h v) :
    ∃ J slot, Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g T r
      (fun u ↦ h r + h u) J slot := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  have live : e ∈ support x := he
  let J := support x \ {e}
  have sub : support x ⊆ tag ⁻¹' {i} := (Pair.mem_onSet.mp elem.1).2
  refine ⟨J,fun _ ↦ e,Set.sdiff_subset.trans sub,fun _ ↦ ⟨v,hit⟩,?_,?_⟩
  · intro y hy small
    by_contra nz
    have back := elem.2.2 _ hy nz (small.trans Set.sdiff_subset)
    exact (small (back live)).2 rfl
  intro u hu ne
  rw [only u hu ne]
  refine ⟨sub live,fun h ↦ h.2 rfl,x,elem.1,?_,?_,eq,val⟩
  · intro j hj
    by_cases je : j = e
    · exact .inl je
    exact .inr ⟨hj,je⟩
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ he

variable [Fintype E] [Fintype M]

/-- With both contacts retained and a third outside, an equal pair of
readings has a cleared lift. Otherwise use its prescribed folded word. -/
theorem two (disp : SplitDisplay U Q l tag A W f g) (clear : Cleared A tag f g R)
    (dis : Disjoint R O) (ok : Good A tag f g R O i h)
    (hr : r ∈ inners (boundary A tag f) R i) (hv : v ∈ inners (boundary A tag f) R i)
    (ne : r ≠ v) (sub : ¬ boundary A tag f i ⊆ R) :
    ∃ J slot, Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
      (inners (boundary A tag f) R i) r (fun u ↦ h r + h u) J slot := by
  have part := small disp sub (inside hr) (inside hv) ne
  have only (u) (hu : u ∈ inners (boundary A tag f) R i) (nr : u ≠ r) : u = v :=
    (part (inside hu)).resolve_left nr
  by_cases eq : h r = h v
  · obtain ⟨comp,size,even⟩ := disp.local_data i (boundary_fiber ⟨r,(inside hr).1⟩)
    obtain ⟨w,elem,fw⟩ := (contactPairs A _ comp f even size).2.2 r (inside hr).1 v (inside hv).1 ne
    have lift : Pair.Elementary (privateSpace (fold A f O) tag i) w :=
      ⟨ThroughSlots.keep elem.1 fw dis (inside hr).2 (inside hv).2,elem.2.1,
        fun y hy ↦ elem.2.2 y (ThroughSlots.old hy)⟩
    refine single lift fw hv only ?_
    rw [clear.through i r (inside hr).2 v (inside hv).2 ne w elem fw,eq]
    exact funext fun _ ↦ (CharTwo.add_self_eq_zero _).symm
  obtain ⟨w,elem,fw,gw⟩ := ok r hr v hv eq
  exact single elem fw hv only gw

/-- A fully retained cell has zero gain throughout. Release one public
section of the original cell. Its links survive folding. -/
theorem full [Nonempty E] (disp : SplitDisplay U Q l tag A W f g)
    (clear : Cleared A tag f g R) (dis : Disjoint R O)
    (ok : Good A tag f g R O i h) (hr : r ∈ inners (boundary A tag f) R i)
    (hv : v ∈ inners (boundary A tag f) R i) (ne : r ≠ v)
    (sub : boundary A tag f i ⊆ R) :
    ∃ J slot, Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
      (inners (boundary A tag f) R i) r (fun u ↦ h r + h u) J slot := by
  have hit : (boundary A tag f i).Nonempty := ⟨r,(inside hr).1⟩
  have van := clear.whole i hit sub
  obtain ⟨comp,size,even⟩ := disp.local_data i (boundary_fiber hit)
  obtain ⟨rank,_,pairs⟩ := contactPairs A _ comp f even size
  have rule : LabelRule (privateSpace A tag i) f r := by
    refine ⟨fun _ ↦ (inside hr).1,even,fun u hu nr ↦ ?_⟩
    obtain ⟨w,hw,eq⟩ := pairs r (inside hr).1 u hu nr.symm
    exact ⟨w,hw.1,eq⟩
  obtain ⟨w,elem,fw⟩ := pairs r (inside hr).1 v (inside hv).1 ne
  have live : f w ≠ 0 := by
    rw [fw]
    exact fun eq ↦ (mem_pair.mpr (.inl ⟨rfl,ne⟩) : r ∈ support (pair r v)) (congrFun eq r)
  obtain ⟨D,sd,sect⟩ := findSection A _ comp f rank w elem live
  have gain : SectionGain (privateSpace A tag i) (tag ⁻¹' {i}) D f g 0 :=
    ⟨sd,sect.equal,sect.faithful,sect.slot,fun y hy ↦ van y hy.1⟩
  obtain ⟨J,slot,rel⟩ := Clique.release _ _ D f g r 0 rule gain
  refine ⟨J,slot,rel.inside,fun _ ↦ ⟨r,hr⟩,fun y hy ↦ rel.indep y (ThroughSlots.old hy),?_⟩
  intro u hu nr
  obtain ⟨here,off,y,hy,supp,one,fy,_⟩ := rel.link u (inside hu).1 nr
  refine ⟨here,off,y,ThroughSlots.keep hy fy dis (inside hr).2 (inside hu).2,supp,one,fy,?_⟩
  rw [van y hy]
  by_cases eq : h r = h u
  · rw [eq]
    exact funext fun _ ↦ (CharTwo.add_self_eq_zero _).symm
  obtain ⟨z,hz,_,gz⟩ := ok r hr u hu eq
  exact (van z (ThroughSlots.old hz.1)).symm.trans gz

theorem slots [Nonempty E] (disp : SplitDisplay U Q l tag A W f g)
    (clear : Cleared A tag f g R) (dis : Disjoint R O) (ok : Good A tag f g R O i h)
    (root : (inners (boundary A tag f) R i).Nonempty → r ∈ inners (boundary A tag f) R i) :
    ∃ J slot, Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
      (inners (boundary A tag f) R i) r (fun u ↦ h r + h u) J slot := by
  by_cases active : (boundary A tag f i ∩ R).Nontrivial
  · have eq : inners (boundary A tag f) R i = boundary A tag f i ∩ R := ite_eq_left active
    have hr := root (eq.symm ▸ active.nonempty)
    obtain ⟨v,hv,ne⟩ := active.exists_ne r
    have hv' : v ∈ inners (boundary A tag f) R i := eq.symm ▸ hv
    by_cases sub : boundary A tag f i ⊆ R
    · exact full disp clear dis ok hr hv' ne.symm sub
    exact two disp clear dis ok hr hv' ne.symm sub
  have eq : inners (boundary A tag f) R i = ∅ := ite_eq_right active
  rw [eq]
  refine ⟨∅,fun _ ↦ i,Set.empty_subset _,fun ⟨_,h⟩ ↦ h.elim,?_,fun _ hv ↦ hv.elim⟩
  intro y _ sub
  exact funext fun e ↦ by_contra fun nz ↦ sub (show e ∈ support y from nz)

end Through

/-- Local gain choices in the second, folded case. Every projected bit
lifts to a single valid vector choice, and any simultaneous choice releases
the requested physical links with independent pins. -/
theorem through_supply {E M : Type} [Fintype E] [Fintype M] [Nonempty E] [Nonempty M]
    {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)} {R O : Set M}
    (disp : SplitDisplay U Q l tag A W f g) (clear : Cleared A tag f g R)
    (dis : Disjoint R O) (unique : SeparateEnds (boundary A tag f) R O)
    (proj : Space (Fin k) → Bits (Fin k) →ₗ[ZMod 2] Bits (Fin k))
    (ker : ∀ Γ, LinearMap.ker (proj Γ) = Γ) :
    ∃ good, Gain.Supply (inners (boundary A tag f) R) good proj
      (fun Γ β ↦ ThroughBit A tag f ((proj Γ).comp g) R O β) ∧
      Extract.Releases (fold A f O) tag f g (inners (boundary A tag f) R) good := by
  refine ⟨Through.Good A tag f g R O,Through.supply disp clear O proj ker,?_⟩
  intro r h roots valid
  choose J slot rel using fun i ↦ Through.slots disp clear dis (valid i) (roots i)
  exact ⟨J,slot,rel,FoldList.independent disp.cells.1 unique rel⟩

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
