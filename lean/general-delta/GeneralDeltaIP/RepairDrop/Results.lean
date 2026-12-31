import GeneralDeltaChallenges.RepairBlocks
import GeneralDeltaIP.RepairPins.Results

/-! # Releasing the unique pins of two unused blocks -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Module Function
open scoped Classical

variable {I J : Type} {U V W : Space I} {O H D A C : Set I}
    {P : J → Set I} {d e : I} {u : ℕ}

/-- Dropping two distinct free pins adds two dimensions before intersecting with U. -/
private theorem release_dim [Fintype I] (free : onto W D)
    (dim : finrank (ZMod 2) (center W D) = u) (hd : d ∈ D) (he : e ∈ D)
    (ne : d ≠ e) : finrank (ZMod 2) (center W (D \ {d,e})) = u + 2 := by
  have rest : onto W (D \ {d,e}) := by
    intro x
    obtain ⟨y,hy,eq⟩ := free x
    exact ⟨y,hy,fun i hi ↦ eq i hi.1⟩
  have sub : {d,e} ⊆ D := Set.insert_subset hd (Set.singleton_subset_iff.mpr he)
  have count := Set.ncard_sdiff_add_ncard_of_subset sub
  rw [Set.ncard_pair ne] at count
  have before := (rankRules W D).2.2
  have after := (rankRules W (D \ {d,e})).2.2
  rw [(rankRules _ _).2.1.mp free,dim] at before
  rw [(rankRules _ _).2.1.mp rest] at after
  omega

/-- On words invisible to one old list, only the two flags can contribute.
Their sum is detected by every mark in either block. -/
private theorem add_mark {B : Set I} {p : I}
    (detect : sees (center W D) B)
    (fa : flag A ∈ W) (fc : flag C ∈ W)
    (na : flag A ∉ U) (nc : flag C ∉ U)
    (dis : Disjoint A C) (ab : Disjoint A B) (cb : Disjoint C B)
    (da : d ∈ A) (ec : e ∈ C)
    (onlyA : ∀ j ∈ D, j ∈ A → j = d) (onlyC : ∀ j ∈ D, j ∈ C → j = e)
    (mark : p ∈ A ∪ C) :
    sees (U ⊓ center W (D \ {d,e})) (insert p B) := by
  intro x hx zero
  obtain ⟨hu,hv⟩ := Submodule.mem_inf.mp hx
  obtain ⟨hw,pin⟩ := mem_cut.mp hv
  let z := x d • flag A + x e • flag C
  have member : z ∈ W := W.add_mem (W.smul_mem _ fa) (W.smul_mem _ fc)
  have read (j) (hj : j ∈ D) : x j = z j := by
    by_cases ja : j ∈ A
    · have jc := Set.disjoint_left.mp dis ja
      simp [z,flag,ja,jc,← onlyA j hj ja]
    by_cases jc : j ∈ C
    · simp [z,flag,ja,jc,← onlyC j hj jc]
    have off : j ∉ ({d,e} : Set I) := by
      rintro (rfl|rfl)
      · exact ja da
      exact jc ec
    simp [z,flag,ja,jc,pin j ⟨hj,off⟩]
  have same : x = z := by
    apply sub_eq_zero.mp
    apply detect _ (mem_cut.mpr ⟨W.sub_mem hw member,fun j hj ↦ sub_eq_zero.mpr (read j hj)⟩)
    intro j hj
    have ja := Set.disjoint_right.mp ab hj
    have jc := Set.disjoint_right.mp cb hj
    simp [z,flag,ja,jc,zero j (.inr hj)]
  have v : z p = 0 := same ▸ zero p (Set.mem_insert _ _)
  have inside : z ∈ U := same ▸ hu
  rw [same]
  rcases mark with pa|pc
  · have pc := Set.disjoint_left.mp dis pa
    have xd : x d = 0 := by simpa [z,flag,pa,pc] using v
    by_cases xe : x e = 0
    · simp [z,xd,xe]
    have one := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ xe
    exact (nc (by simpa [z,xd,one] using inside)).elim
  have pa := Set.disjoint_right.mp dis pc
  have xe : x e = 0 := by simpa [z,flag,pa,pc] using v
  by_cases xd : x d = 0
  · simp [z,xd,xe]
  have one := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ xd
  exact (na (by simpa [z,xe,one] using inside)).elim

theorem dropTwo : DropTwo := by
  intro I J _ _ U V O P old opened sub dim u H D few Y B listsY a b ne ha hb
  obtain ⟨avoidA,d,hd,da,onlyA⟩ := ha
  obtain ⟨avoidB,e,he,eb,onlyB⟩ := hb
  have dis := old.apart ne
  have diff : d ≠ e := fun h ↦ Set.disjoint_left.mp dis da (h.symm ▸ eb)
  let W := center V H
  let L := center W (D \ {d,e})
  have rank : finrank (ZMod 2) L = u + 2 :=
    release_dim (freePins V O _ u H D few) few.valid.2.2.2 hd he diff
  refine ⟨U ⊓ L,?_,?_,?_⟩
  · refine ⟨H ∪ (D \ {d,e}),?_⟩
    ext x
    simp only [L,W,cut_union,Submodule.mem_inf,mem_cut]
    exact ⟨fun h ↦ ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩,fun h ↦ ⟨h.1.1,⟨sub h.1.1,h.1.2⟩,h.2⟩⟩
  · have flags (j) : flag (P j) ∈ W := by
      refine mem_cut.mpr ⟨opened.singles j,fun i hi ↦ ?_⟩
      have miss : i ∉ P j := fun hit ↦ few.valid.1 hi (Set.mem_iUnion.mpr ⟨j,hit⟩)
      simp [flag,miss]
    let T := (P a ∩ O) ∪ (P b ∩ O)
    have card : T.ncard = 4 := by
      unfold T
      rw [Set.ncard_union_eq
        (dis.mono Set.inter_subset_left Set.inter_subset_left),old.pair,old.pair]
    obtain ⟨f⟩ : Nonempty (Fin 3 ↪ T) := by
      apply Embedding.nonempty_of_card_le
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
      decide
    have whereF (i) : (f i).val ∈ P a ∪ P b ∧ (f i).val ∈ O := by
      rcases (f i).property with h|h
      · exact ⟨.inl h.1,h.2⟩
      exact ⟨.inr h.1,h.2⟩
    have miss (i j) : (f i).val ∉ B j := by
      intro hj
      have hit := Set.mem_iUnion.mpr ⟨j,hj⟩
      exact (whereF i).1.elim (fun h ↦ Set.disjoint_left.mp avoidA h hit)
        (fun h ↦ Set.disjoint_left.mp avoidB h hit)
    refine ⟨fun i ↦ insert (f i).val (B i),?_,?_⟩
    · intro i j ij
      apply Set.disjoint_left.mpr
      rintro k (ki|ki) (kj|kj)
      · exact ij (f.injective (Subtype.ext (ki.symm.trans kj)))
      · exact miss i j (ki ▸ kj)
      · exact miss j i (kj ▸ ki)
      exact Set.disjoint_left.mp (listsY.1 ij) ki kj
    intro i
    refine ⟨Set.insert_subset (whereF i).2 (listsY.2 i).1,?_⟩
    exact add_mark (listsY.2 i).2 (flags a) (flags b) (old.missing a) (old.missing b)
      dis (avoidA.mono_right (Set.subset_iUnion B i)) (avoidB.mono_right (Set.subset_iUnion B i))
      da eb onlyA onlyB (whereF i).1
  have inside : L ≤ V := (cut_le W _).trans (cut_le V H)
  have high := Submodule.finrank_mono (sup_le sub inside)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U L
  rw [rank] at eq
  rw [dim] at high
  omega

end GroupOptimization.GeneralDeltaIP.PairRepair
