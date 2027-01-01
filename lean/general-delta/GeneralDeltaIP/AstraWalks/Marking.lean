import GeneralDeltaIP.AstraWalks.ChooseWalk

/-! # Adding one piece per slot without ever reusing an endpoint atom -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns.Atoms
open Finset
open scoped Classical

variable {V A W H K : Type} {g m t M P T : ℕ}

variable {D : Data V A W} {C : Clan D g P} {B : Finset A} {η : Piece W A}

theorem Piece.more (a : η.good C B) {B' : Finset A} (h : B ⊆ B') : η.good C B' :=
  ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,
    fun i l r b e ↦ h (a.2.2.2.2.2.2 i l r b e)⟩

theorem Piece.subset (a : η.good C B) : η.ends ⊆ B := by
  obtain ⟨_,l,_,_,s,f,h⟩ := a
  exact insert_subset (h _ le_rfl l.le _ s) (singleton_subset_iff.mpr (h _ l.le le_rfl _ f))

private theorem fill (C : Fin t → Clan D g P) (big : (2*(t*M))*(2*g)+t*M < P)
    (J : Finset (Fin t × Fin M)) :
    ∃ (B : Finset A) (z : Fin t × Fin M → Piece W A),
      (∀ a ∈ B, D.marking a) ∧ B.card ≤ 2*J.card ∧
      (∀ i ∈ J, (z i).good (C i.1) B) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (z i).walk ≠ (z j).walk ∧ Disjoint (z i).ends (z j).ends := by
  induction J using Finset.induction_on with
  | empty =>
    have any (i : Fin t) : Nonempty (Piece W A) := by
      have c := (C i).many
      obtain ⟨w,m⟩ := card_pos.mp (show 0 < (C i).walks.card by omega)
      obtain ⟨a,_⟩ := ((C i).terminal w m).2.1
      exact ⟨w,0,0,a,a⟩
    exact ⟨∅,fun i ↦ Classical.choice (any i.1),by simp⟩
  | @insert i J hi ih =>
    obtain ⟨B,z,marks,sz,good,dis⟩ := ih
    have bound : J.card ≤ t*M := by simpa using card_le_univ J
    let Z := J.image fun j ↦ (z j).walk
    have enough : B.card*(2*g)+Z.card < P :=
      lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (sz.trans (Nat.mul_le_mul_left _ bound)))
        (card_image_le.trans bound)) big
    obtain ⟨p,fresh,a,b,c,d⟩ := pick (C i.1) B Z enough
    have sep (j) (hj : j ∈ J) : p.walk ≠ (z j).walk ∧ Disjoint p.ends (z j).ends :=
      ⟨fun e ↦ fresh (mem_image.mpr ⟨j,hj,e.symm⟩),b.mono_right (Piece.subset (good j hj))⟩
    let v := Function.update z i p
    have prev (j) (hj : j ∈ J) : v j = z j :=
      Function.update_of_ne (fun e : j = i ↦ hi (e ▸ hj)) _ _
    have curr : v i = p := Function.update_self ..
    refine ⟨B ∪ p.ends,v,?_,?_,?_,?_⟩
    · intro a h
      exact (mem_union.mp h).elim (marks a) (c a)
    · rw [card_insert_of_notMem hi]
      exact (card_union_le ..).trans (by omega)
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rwa [curr]
      rw [prev _ h]
      exact Piece.more (good j h) subset_union_left
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|h
    · have l := (mem_insert.mp hk).resolve_left ne.symm
      rw [curr,prev _ l]
      exact sep k l
    rw [prev _ h]
    rcases mem_insert.mp hk with rfl|l
    · rw [curr]
      exact ⟨(sep _ h).1.symm,(sep _ h).2.symm⟩
    rw [prev _ l]
    exact dis j h k l ne

theorem marking : Marking := by
  intro V A W g m t hg ht D C
  let M := pieces g m
  have big : (2*(t*M))*(2*g)+t*M < budget g m := by
    calc
      _ ≤ (2*(rules g*M))*(2*g)+rules g*M := by gcongr
      _ < 10*g*(rules g+1)*(M+1) := by
        nlinarith [Nat.mul_le_mul_right (rules g * M) hg]
  obtain ⟨B,z,h,s,p,q⟩ := fill C big univ
  refine ⟨B,fun i k ↦ z (i,k),h,by simpa [mul_assoc] using s,fun _ _ ↦ p _ (mem_univ _),?_,
    fun _ _ _ _ ne ↦ (q _ (mem_univ _) _ (mem_univ _) ne).2⟩
  intro i k l e
  by_contra ne
  exact (q (i,k) (mem_univ _) (i,l) (mem_univ _) (fun a ↦ ne (congrArg Prod.snd a))).1 e

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns.Atoms
