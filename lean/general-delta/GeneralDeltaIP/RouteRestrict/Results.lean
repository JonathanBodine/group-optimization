import GeneralDeltaIP.RouteRestrict.Basic

/-! # Restriction to the second shore of a tight enclosure -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

theorem Encloses.free (enc : Encloses G C Z A B) (ready : Ready G C Z)
    (eq : (A ∩ B).ncard = Z.ncard) [Fintype V] :
    Free (mask G B) (fun i ↦ C i ∩ B) (A ∩ B) := by
  rintro X Y ⟨cut,sub,i,miss⟩
  have avoid := enc.avoids ready (miss.mono_right sub)
  have all : Disjoint (C i) (A ∪ X) := by
    refine Disjoint.sup_right avoid (Set.disjoint_left.mpr ?_)
    intro x hx hit
    have bx := (enc.1.cover x).resolve_left (Set.disjoint_left.mp avoid hx)
    exact Set.disjoint_left.mp miss ⟨hx,bx⟩ hit
  rw [eq]
  refine (ready.free _ _ ⟨enc.1.extend cut,enc.2.1.trans Set.subset_union_left,i,all⟩).trans
    (Set.ncard_le_ncard ?_)
  rintro x ⟨ha|hx,hb,hy⟩
  · exact ⟨sub ⟨ha,hb⟩,hy⟩
  exact ⟨hx,hy⟩

theorem Encloses.retained (enc : Encloses G C Z A B) (ready : Ready G C Z)
    (i : I) (miss : Disjoint (C i) A) : Connected (mask G B) (C i ∩ B) := by
  have inside : C i ⊆ B := fun _ hx ↦ (enc.1.cover _).resolve_left
    (Set.disjoint_left.mp miss hx)
  intro x hx y hy
  rcases ready.branch i with conn|all
  · obtain ⟨b,S,sub,path⟩ := conn x hx.1 y hy.1
    exact ⟨b,S,Set.subset_inter sub (sub.trans inside),path.transfer
      (fun _ a _ d _ edge ↦ ⟨edge,inside (sub a),inside (sub d)⟩)⟩
  obtain ⟨z,hz,path⟩ := all x hx.1
  exact (Set.disjoint_left.mp miss path.right (enc.2.1 hz)).elim

theorem Tight.in_domain [Fintype V] (sep : Tight G C Z A B) (free : Free G C Z)
    (supported : Covers D G C Z) : A ∩ B ⊆ D := by
  intro x hx
  by_contra outside
  let L := ({x} : Set V)ᶜ
  have sub : D ⊆ L := by
    intro y hy eq
    exact outside ((show y = x from eq) ▸ hy)
  have cut : Cut G (A ∩ L) B := by
    refine ⟨?_,fun _ _ _ e ha nb ↦ ⟨sep.1.1.edge e ha.1 nb,sub (supported.2.2 (G.symm e))⟩⟩
    intro v
    by_cases hb : v ∈ B
    · exact .inr hb
    left
    exact ⟨(sep.1.1.cover v).resolve_right hb,fun eq ↦ hb ((show v = x from eq).symm ▸ hx.2)⟩
  obtain ⟨i,miss⟩ := sep.1.2.2
  have low := free _ _ ⟨cut,Set.subset_inter sep.1.2.1 (supported.1.trans sub),i,
    miss.mono_right Set.inter_subset_left⟩
  have lt : (A ∩ L ∩ B).ncard < (A ∩ B).ncard := by
    refine Set.ncard_lt_ncard ?_
    exact ⟨fun _ e ↦ ⟨e.1.1,e.2⟩,fun eq ↦ (eq hx).1.2 rfl⟩
  exact (not_lt.mpr low) (lt.trans_eq sep.2)

theorem restrict : Restrict := by
  intro V I _ G C Z D A B ready supported tight
  have enc := tight.1
  refine ⟨⟨enc.cross ready,?_,?_,?_,enc.free ready tight.2⟩,?_,?_,?_⟩
  · exact fun _ _ h ↦ (ready.apart h).mono Set.inter_subset_left Set.inter_subset_left
  · intro i
    by_cases miss : Disjoint (C i) A
    · exact .inl (enc.retained ready i miss)
    exact .inr (ready.reach enc i (Set.not_disjoint_iff.mp miss))
  · intro i no j ne
    have clear := enc.avoids ready no
    obtain ⟨a,x,hx,y,hy,e⟩ := ready.link i (clear.mono_right enc.2.1) j ne
    have na := Set.disjoint_left.mp clear hx
    have bx := (enc.1.cover x).resolve_left na
    have by' := enc.1.right e na
    exact ⟨a,x,⟨hx,bx⟩,y,⟨hy,by'⟩,e,bx,by'⟩
  · exact Set.subset_inter (tight.in_domain ready.free supported) Set.inter_subset_right
  · exact fun i ↦ fun _ x ↦ ⟨supported.2.1 i x.1,x.2⟩
  exact fun _ _ _ e ↦ ⟨supported.2.2 e.1,e.2.1⟩

end GroupOptimization.GeneralDeltaIP.Routing
