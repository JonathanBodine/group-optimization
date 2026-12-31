import GeneralDeltaIP.TerminalAlign.Amalgamate
import GeneralDeltaIP.TerminalStar.Results
import GeneralDeltaIP.TerminalBranch.Vertices
import GeneralDeltaIP.TerminalLift.Weak

/-! # Aligning the public clique

The pairs through one public vertex span the whole public space. Their
images are a star, so matching the other ends determines a vertex map.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Relations Function
open scoped Classical

private theorem pair_cancel {N : Type} {a b c : N} (eq : pair a c = pair b c) : a = b := by
  unfold pair at eq
  have same := add_right_cancel eq
  by_contra ne
  simpa [Pi.single_apply,ne,Ne.symm ne] using congrFun same a

private theorem spoke_sum {N : Type} (a b c : N) :
    pair a c + pair b c = pair a b := by
  rw [show pair b c = pair c b from add_comm ..,pair_chain]

theorem align : Align := by
  intro K _ _ _ N W _ _ B v h pub inj simple
  have : Nonempty N := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) pub.large)
  let b : N := Classical.arbitrary N
  have pairs (a : N) : pair a b ∈ B.map v := by
    rw [pub.full]
    exact LinearMap.mem_ker.mpr (parity_pair_zero.mpr (by simp))
  choose w mem read using pairs
  have span : lin (Set.range w) = B := by
    have sub : lin (Set.range w) ≤ B := Submodule.span_le.mpr (by
      rintro _ ⟨a,rfl⟩
      exact mem a)
    have full : even N ≤ (lin (Set.range w)).map v := by
      apply even_le_of_pairs
      intro i j
      refine ⟨w i + w j,Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self i))
        (Submodule.subset_span (Set.mem_range_self j)),?_⟩
      rw [map_add,read,read,spoke_sum]
    refine le_antisymm sub ?_
    intro x hx
    obtain ⟨y,hy,eq⟩ := full (pub.full.le (show v x ∈ B.map v from ⟨x,hx,rfl⟩))
    exact pub.inj (sub hy) hx eq ▸ hy
  let D := h '' Set.range w
  have big : 3 ≤ finrank (ZMod 2) (lin D) := by
    have hi : Injective (h.domRestrict B) := fun x y eq ↦
      Subtype.ext (inj x.property y.property eq)
    have dim := LinearMap.finrank_range_of_inj hi
    rw [LinearMap.range_domRestrict] at dim
    have im : B.map h = lin D := by rw [← span,lin,Submodule.map_span]
    rw [← im,dim]
    exact pub.lower
  have one : ∀ z ∈ D, Simple z := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact simple _ (mem i) (.inr ⟨i,b,read i⟩)
  have two : ∀ z ∈ D, ∀ y ∈ D, Simple (z+y) := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨_,⟨j,rfl⟩,rfl⟩
    rw [← map_add]
    exact simple _ (B.add_mem (mem i) (mem j))
      (.inr ⟨i,j,by rw [map_add,read,read,spoke_sum]⟩)
  obtain ⟨c,center⟩ := star D one two big
  choose f hit using fun i ↦ center _ ⟨w i,Set.mem_range_self _,rfl⟩
  have fb : f b = c := by
    have zero := pub.inj (mem b) B.zero_mem ((read b).trans
      ((self_pair b).trans (map_zero v).symm))
    apply pair_cancel (c := c)
    rw [← hit,zero,map_zero,self_pair]
  refine ⟨f,?_,?_⟩
  · intro i j eq
    have same := inj (mem i) (mem j) (by rw [hit,hit,eq])
    exact pair_cancel ((read i).symm.trans ((congrArg v same).trans (read j)))
  have agree : B ≤ LinearMap.ker ((collapse f).comp v - h) := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,LinearMap.comp_apply,read,collapse_pair,fb,hit,sub_self]
  exact fun x hx ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp (agree hx))

end GroupOptimization.GeneralDeltaIP.Terminal
