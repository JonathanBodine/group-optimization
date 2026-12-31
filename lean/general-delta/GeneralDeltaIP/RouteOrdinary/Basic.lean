import GeneralDeltaChallenges.RouteOrdinary
import GeneralDeltaIP.RouteRestrict.Basic
import GeneralDeltaIP.SignedIntact.Results

/-! # Moving a low-degree vertex off a minimum separator -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed
open scoped Classical

namespace Moving

variable {V I : Type} {G : Net V} {C : I → Set V} {Z R A B X : Set V} {v : V}

/-- Dropping a separator vertex from the first side requires adding
only its neighbors that are not already on the second side. -/
theorem shift (cut : Cut G A B) (vb : v ∈ B) :
    Cut G (A \ {v}) (B ∪ (near G v \ B)) := by
  constructor
  · intro x
    by_cases xb : x ∈ B
    · exact .inr (.inl xb)
    exact .inl ⟨(cut.cover x).resolve_right xb,fun eq ↦ xb ((show x = v from eq).symm ▸ vb)⟩
  intro x y b edge hx out
  have xb : x ∉ B := fun h ↦ out (.inl h)
  refine ⟨cut.edge edge hx.1 xb,?_⟩
  intro eq
  obtain rfl : y = v := eq
  exact out (.inr ⟨⟨b,G.symm edge⟩,xb⟩)

variable [Fintype V]

theorem step (cut : Cut G A B) (ord : Ordinary G R) (sub : Z ⊆ A) (zr : Z ⊆ R)
    (hit : v ∈ A ∩ B) (bad : v ∉ R) :
    ∃ X Y N, Cut G X Y ∧ Z ⊆ X ∧ X ⊆ A ∪ N ∧ N ⊆ R ∧ N.ncard ≤ 1 ∧
      X ∩ Y ⊆ ((A ∩ B) \ {v}) ∪ N := by
  obtain ⟨size,good⟩ := ord v bad
  have apart : Disjoint (near G v \ A) (near G v \ B) :=
    Set.disjoint_left.mpr fun x h k ↦ (cut.cover x).elim h.2 k.2
  have sum := Set.ncard_le_ncard (Set.union_subset
    (show near G v \ A ⊆ near G v from Set.sdiff_subset)
    (show near G v \ B ⊆ near G v from Set.sdiff_subset))
  rw [Set.ncard_union_eq apart] at sum
  by_cases low : (near G v \ A).ncard ≤ 1
  · refine ⟨A ∪ (near G v \ A),B \ {v},near G v \ A,(shift cut.flip hit.1).flip,
      sub.trans Set.subset_union_left,Set.Subset.rfl,Set.sdiff_subset.trans good,low,?_⟩
    rintro _ ⟨ha|hn,hb,nv⟩
    · exact .inl ⟨⟨ha,hb⟩,nv⟩
    exact .inr hn
  refine ⟨A \ {v},B ∪ (near G v \ B),near G v \ B,shift cut hit.2,?_,
    Set.sdiff_subset.trans Set.subset_union_left,Set.sdiff_subset.trans good,by omega,?_⟩
  · intro x hx
    exact ⟨sub hx,fun eq ↦ bad ((show x = v from eq) ▸ zr hx)⟩
  rintro _ ⟨⟨ha,nv⟩,hb|hn⟩
  · exact .inl ⟨⟨ha,hb⟩,nv⟩
  exact .inr hn

theorem misses [Fintype I] (bound : HitBound) (full : Full G C) (enc : Encloses G C Z A B)
    (space : (A ∩ B).ncard + 1 < Fintype.card I) {N : Set V} (sub : X ⊆ A ∪ N)
    (small : N.ncard ≤ 1) : Misses C X := by
  by_contra none
  have all : Set.univ ⊆ {i | ¬ Disjoint (C i) A} ∪ {i | ¬ Disjoint (C i) N} := by
    intro i _
    obtain ⟨x,hx,hit⟩ := Set.not_disjoint_iff.mp (show ¬ Disjoint (C i) X from fun dis ↦
      none ⟨i,dis⟩)
    exact (sub hit).imp (fun h ↦ Set.not_disjoint_iff.mpr ⟨x,hx,h⟩)
      (fun h ↦ Set.not_disjoint_iff.mpr ⟨x,hx,h⟩)
  have le := (Set.ncard_le_ncard all).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (bound _ _ _ _ _ full enc) ((touched C full.2.1 N).trans small)))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at le
  exact space.not_ge le

end Moving

theorem moveBoundary_of_hit (bound : HitBound) : MoveBoundary := by
  intro V I _ _ G C Z R A B full ord zr least room
  let F := {p : Set V × Set V | Least G C Z p.1 p.2}
  let cost := fun p : Set V × Set V ↦ ((p.1 ∩ p.2) \ R).ncard
  obtain ⟨⟨X,Y⟩,mem,minimal⟩ := Set.exists_min_image F cost F.toFinite ⟨(A,B),least⟩
  change Least G C Z X Y at mem
  refine ⟨X,Y,mem,?_⟩
  intro v hit
  by_contra bad
  obtain ⟨L,D,N,cut,sub,add,good,small,sep⟩ :=
    Moving.step mem.1.1 ord mem.1.2.1 zr hit bad
  have space := lt_of_le_of_lt (Nat.add_le_add_right (mem.2 A B least.1) 1) room
  have enc : Encloses G C Z L D := ⟨cut,sub,Moving.misses bound full mem.1 space add small⟩
  have le := (Set.ncard_le_ncard sep).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_sdiff_singleton_of_mem hit] at le
  have pos := (Set.ncard_pos (X ∩ Y).toFinite).mpr ⟨v,hit⟩
  have new : Least G C Z L D := ⟨enc,fun U W h ↦
    le_trans (show (L ∩ D).ncard ≤ (X ∩ Y).ncard by omega) (mem.2 U W h)⟩
  have less : (L ∩ D) \ R ⊂ (X ∩ Y) \ R := by
    refine ⟨?_,fun back ↦ ?_⟩
    · intro x hx
      exact ⟨((sep hx.1).resolve_right (fun h ↦ hx.2 (good h))).1,hx.2⟩
    exact (sep (back ⟨hit,bad⟩).1).elim (fun h ↦ h.2 rfl) (fun h ↦ bad (good h))
  exact (Set.ncard_lt_ncard less).not_ge (minimal (L,D) new)

end GroupOptimization.GeneralDeltaIP.Routing
