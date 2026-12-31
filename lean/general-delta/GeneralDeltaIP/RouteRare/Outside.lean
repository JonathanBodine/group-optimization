import GeneralDeltaChallenges.RouteRare
import GeneralDeltaIP.RouteCorner.Results

/-! # Safe branches on the outside of a least enclosure -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {A B X Y T : Set V}

theorem safe_full (full : Full G C) (A : Set V) :
    Full (outside G A) (safe C A) := by
  refine ⟨fun i ↦ full.1 i.val,fun i j ne ↦ full.2.1 (fun eq ↦ ne (Subtype.ext eq)),?_,?_⟩
  · intro i x hx y hy
    obtain ⟨b,S,sub,path⟩ := full.2.2.1 i.val x hx y hy
    exact ⟨b,S,sub,path.transfer fun _ hu _ _ _ h ↦
      ⟨h,fun both ↦ Set.disjoint_left.mp i.property (sub hu) both.1⟩⟩
  intro i j ne
  obtain ⟨b,x,hx,y,hy,h⟩ := full.2.2.2 i.val j.val (fun eq ↦ ne (Subtype.ext eq))
  exact ⟨b,x,hx,y,hy,h,fun both ↦ Set.disjoint_left.mp i.property hx both.1⟩

theorem Cut.outside_extend (cut : Cut G A B)
    (enc : Encloses (outside G A) (safe C A) T X Y) :
    Encloses G C (T ∪ A) (A ∪ X) (B ∩ Y) := by
  obtain ⟨next,sub,i,miss⟩ := enc
  refine ⟨⟨?_,?_⟩,Set.union_subset (sub.trans Set.subset_union_right) Set.subset_union_left,
    i.val,i.property.sup_right miss⟩
  · intro v
    rcases cut.cover v with h|h
    · exact .inl (.inl h)
    exact (next.cover v).imp Or.inr (fun hy ↦ ⟨h,hy⟩)
  intro v w b edge _ out
  by_cases inA : w ∈ A
  · exact .inl inA
  have notY : v ∉ Y := fun h ↦ out ⟨cut.right (G.symm edge) inA,h⟩
  exact .inr (next.edge (b := b) ⟨edge,fun both ↦ inA both.2⟩
    ((next.cover v).resolve_right notY) notY)

theorem outsideModel : OutsideModel := by
  intro V I _ _ G C Z A B full least
  refine ⟨safe_full full A,?_,?_,?_⟩
  · have bound := hitBound G C Z A B full least.1
    let S : Set I := {i | Disjoint (C i) A}
    have size := Set.ncard_add_ncard_compl S
    have safeCard : S.ncard = Fintype.card (Safe C A) := by
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
      rfl
    change Sᶜ.ncard ≤ _ at bound
    rw [Nat.card_eq_fintype_card] at size
    omega
  · intro X Y enc
    have larger := least.1.1.outside_extend enc
    have enclosed : Encloses G C Z (A ∪ X) (B ∩ Y) :=
      ⟨larger.1,least.1.2.1.trans Set.subset_union_left,larger.2.2⟩
    apply (least.2 _ _ enclosed).trans
    refine Set.ncard_le_ncard ?_
    rintro v ⟨a|x,b,y⟩
    · exact ⟨enc.2.1 ⟨a,b⟩,y⟩
    exact ⟨x,y⟩
  rintro T r ⟨X,Y,enc,small⟩
  have sub : (A ∪ X) ∩ (B ∩ Y) ⊆ (X ∩ Y) ∪ (A ∩ B) := by
    rintro v ⟨a|x,b,y⟩
    · exact .inr ⟨a,b⟩
    exact .inl ⟨x,y⟩
  exact ⟨_,_,least.1.1.outside_extend enc,(Set.ncard_le_ncard sub).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right small _))⟩

end GroupOptimization.GeneralDeltaIP.Routing
