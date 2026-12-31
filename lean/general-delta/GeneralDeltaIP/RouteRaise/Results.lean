import GeneralDeltaChallenges.RouteOffers
import GeneralDeltaIP.RouteOrdinary.Results
import GeneralDeltaIP.RouteRare.Outside

/-! # Saturating the first side and enclosing the neighbors of marked vertices -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed
open scoped Classical

theorem saturate : Saturate := by
  intro V I _ _ G C Z R A B full ord zr least room
  obtain ⟨L,D,best,sep⟩ := moveBoundary G C Z R A B full ord zr least room
  let family := {U : Set V | ∃ W, Least G C Z U W ∧ U ∩ W ⊆ R}
  obtain ⟨X,⟨Y,opt,good⟩,maximal⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨L,D,best,sep⟩
  refine ⟨X,Y,opt,good,?_⟩
  intro v _ neighbors
  by_contra out
  have space := lt_of_le_of_lt (Nat.add_le_add_right (opt.2 A B least.1) 1) room
  have miss : Misses C (insert v X) := by
    apply Moving.misses hitBound full opt.1 space (N := {v})
    · rintro x (e|h)
      · exact .inr e
      exact .inl h
    simp
  have cut : Cut G (insert v X) (Y \ {v}) := by
    constructor
    · intro x
      by_cases eq : x = v
      · exact .inl (.inl eq)
      exact (opt.1.1.cover x).imp Or.inr (fun h ↦ ⟨h,eq⟩)
    rintro x y b edge (rfl|hx) away
    · exact .inr (neighbors ⟨b,edge⟩)
    have ne : x ≠ v := fun e ↦ out (e ▸ hx)
    exact .inr (opt.1.1.edge edge hx (fun h ↦ away ⟨h,ne⟩))
  have smaller : insert v X ∩ (Y \ {v}) ⊆ X ∩ Y := by
    rintro x ⟨h,hy,ne⟩
    exact ⟨h.resolve_left ne,hy⟩
  have enc : Encloses G C Z (insert v X) (Y \ {v}) :=
    ⟨cut,opt.1.2.1.trans (Set.subset_insert _ _),miss⟩
  have larger : insert v X ∈ family :=
    ⟨_,⟨enc,fun U W h ↦ (Set.ncard_le_ncard smaller).trans (opt.2 U W h)⟩,smaller.trans good⟩
  have bad := maximal _ larger
  rw [Set.ncard_insert_of_notMem out] at bad
  omega

private theorem neighbors_size {V : Type} [Fintype V] (G : Net V) (S : Set V)
    (small : ∀ v ∈ S, (near G v).ncard ≤ 2) :
    (⋃ v ∈ S, near G v).ncard ≤ 2*S.ncard := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert v S out _ ih =>
    have tail := ih (fun x hx ↦ small x (Set.mem_insert_of_mem v hx))
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem out]
    apply (Set.ncard_union_le _ _).trans
    have := small v (Set.mem_insert _ _)
    omega

theorem raise : Raise := by
  rintro V I K _ _ G C Z R A B tag k r full least ordinary mark room ⟨X,Y,enc,size⟩
  let S := {v | v ∈ X ∩ Y ∧ tag k v}
  let N := ⋃ v ∈ S, near G v
  have small : N.ncard ≤ 2*r :=
    (neighbors_size G S (fun v hv ↦ (mark k v hv.2).2)).trans
      (Nat.mul_le_mul_left _ ((Set.ncard_le_ncard (show S ⊆ X ∩ Y from fun _ h ↦ h.1)).trans size))
  have large : Low G C (X ∪ A) (r+(A ∩ B).ncard) :=
    (outsideModel G C Z A B full least).2.2.2 X r ⟨X,Y,⟨enc.1,Set.Subset.rfl,enc.2.2⟩,size⟩
  have more : Low G C N N.ncard := selfLow full (by omega)
  obtain ⟨U,W,wide,order⟩ := lowUnion G C _ _ _ _ full large more (by omega)
  refine ⟨U,W,⟨wide.1,?_,wide.2.2⟩,by omega⟩
  intro x hx
  obtain ⟨v,h⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hv,adj⟩ := Set.mem_iUnion.mp h
  obtain ⟨b,edge⟩ := adj
  apply wide.2.1
  by_cases va : v ∈ A
  · have off : v ∉ B := fun vb ↦ (mark k v hv).1 (ordinary ⟨va,vb⟩)
    exact .inl (.inr (least.1.1.edge edge va off))
  have vx := enc.2.1 (show v ∈ {v | v ∉ A ∧ tag k v} from ⟨va,hv⟩)
  by_cases vy : v ∈ Y
  · exact .inr (Set.mem_biUnion ⟨⟨vx,vy⟩,hv⟩ ⟨b,edge⟩)
  exact .inl (.inl (enc.1.edge (b := b) ⟨edge,fun both ↦ va both.1⟩ vx vy))

end GroupOptimization.GeneralDeltaIP.Routing
