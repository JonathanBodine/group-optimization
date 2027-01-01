import GeneralDeltaIP.AstraRegular.GProject

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

def Alive (C : I → Set V) (X : Set V) : Set I := {i | Disjoint (C i) X}

variable [Fintype I] [Fintype V] {X B : Set V} {k : ℕ}

theorem alive_size (sep : Pairwise fun i j ↦ Disjoint (C i) (C j)) (X : Set V) :
    Fintype.card I ≤ Nat.card (Alive C X) + X.ncard := by
  have cost := touched C sep X
  have card := Set.ncard_add_ncard_compl (Alive C X)
  change (Alive C X)ᶜ.ncard ≤ X.ncard at cost
  rw [Nat.card_coe_set_eq]
  rw [Nat.card_eq_fintype_card] at card
  omega

theorem Links.majority [Fintype E] [Finite Γ] (l : Links G p C R L)
    (br : Branches (G.net p).zeros C) (m : Fintype.card I = 32*k)
    (few : X.ncard < 8*k) (size : R.ncard = 32*k * (32*k-1) * Nat.card L) :
    ∃ B, Majority G Xᶜ B R ∧
      ∀ i ∈ Alive C X, ∀ j ∈ Alive C X, i ≠ j →
      ∀ x ∈ C i, ∀ y ∈ C j, ∀ b, (G.net p).adj x y b → x ∈ B := by
  let J := Alive C X
  let f : J ↪ I := Function.Embedding.subtype _
  let T := C ∘ f
  have bound := alive_size br.apart X
  have big : 24*k < Nat.card J := by change 24*k < Nat.card (Alive C X); omega
  have : Nontrivial J := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [Fintype.card_eq_nat_card]
    omega
  have sub (i : J) : T i ⊆ Xᶜ := fun _ mem ↦ Set.disjoint_left.mp i.property mem
  have small := br.reindex f
  have links := l.reindex f
  have linked : Linked (G.net 0) T := by
    refine ⟨⟨small.active,small.apart,fun i ↦ (small.conn i).under ?_⟩,?_⟩
    · exact fun _ _ _ e ↦ G.parallel p 0 e.1
    intro i j ne
    obtain ⟨x,hx,y,hy,e⟩ := (links.model small).link _ _ ne
    exact ⟨x,hx,y,hy,G.parallel p 0 e⟩
  obtain ⟨U,s,h⟩ := (linked.solid sub).extend
  have inside (i j : J) (ne : i ≠ j) (x) (hx : x ∈ T i) (y) (hy : y ∈ T j) (b)
      (e : (G.net p).adj x y b) : x ∈ U :=
    s ⟨i,j,ne,hx,y,hy,G.parallel p 0 e⟩
  refine ⟨U,⟨h,?_⟩,fun i hi j hj ne ↦
    inside ⟨i,hi⟩ ⟨j,hj⟩ (fun e ↦ ne (congrArg Subtype.val e))⟩
  let A := {e ∈ R | G.tail e ∈ U ∧ G.head e ∈ U ∧ G.tail e ≠ G.head e}
  have all : Links G p T A L := by
    intro i j ne b hb
    obtain ⟨e,mem,ht,hh,val⟩ := links i j ne b hb
    have diff : G.tail e ≠ G.head e :=
      fun eq ↦ ne (apart_inj small.apart ht (eq.symm ▸ hh))
    have adj : (G.net p).adj (G.tail e) (G.head e) b := ⟨diff,e,.inl ⟨rfl,rfl,val⟩⟩
    exact ⟨e,⟨mem,inside i j ne _ ht _ hh _ adj,
      inside j i ne.symm _ hh _ ht _ ((G.net p).symm adj),diff⟩,ht,hh,val⟩
  obtain ⟨S,sa,_,exactSize⟩ := all.exactSet small.apart
  have le := Set.ncard_le_ncard sa
  rw [exactSize] at le
  rw [size]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 le)
  rw [← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ Nat.card_pos
  have pos : 0 < k := by omega
  calc
    32*k * (32*k-1) ≤ (32*k)*(32*k) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 * (24*k * (24*k)) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul big.le (by omega))

omit [Fintype I] in
theorem rootInside {T : I × Bool → Set V}
    {r : I → V} (root : Rooted (G.net p) (fun i ↦ T (i,false) ∪ T (i,true)) r)
    (block : IsBlock (G.net 0) Xᶜ B)
    (inside : ∀ i ∈ Alive T X, ∀ j ∈ Alive T X, i ≠ j →
      ∀ x ∈ T i, ∀ y ∈ T j, ∀ b, (G.net p).adj x y b → x ∈ B)
    {i j l : I} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hi : Disjoint (T (i,false) ∪ T (i,true)) X)
    (hj : Disjoint (T (j,false) ∪ T (j,true)) X)
    (hl : Disjoint (T (l,false) ∪ T (l,true)) X) : r i ∈ B := by
  have member (a x) (d : Disjoint (T (a,false) ∪ T (a,true)) X)
      (h : x ∈ T (a,false) ∪ T (a,true)) :
      ∃ t : Bool, (a,t) ∈ Alive T X ∧ x ∈ T (a,t) := by
    rcases h with h|h
    · exact ⟨false,d.mono_left Set.subset_union_left,h⟩
    exact ⟨true,d.mono_left Set.subset_union_right,h⟩
  obtain ⟨x,y,S,q,s,hit,⟨u,hu,left⟩,v,hv,right⟩ := root.cross i j l ij il jl
  obtain ⟨a,ha,hx⟩ := member i x hi (s q.left)
  obtain ⟨b,hb,hy⟩ := member i y hi (s q.right)
  obtain ⟨c,hc,hu⟩ := member j u hj hu
  obtain ⟨d,hd,hv⟩ := member l v hl hv
  have xb := inside _ ha _ hc (by simp [ij]) _ hx _ hu _ ((G.net p).symm left)
  have yb := inside _ hb _ hd (by simp [il]) _ hy _ hv _ right
  obtain ⟨_,path⟩ := q.under (G.parallel p 0)
  exact block.closed _ xb _ yb _ _ path (fun _ h ↦ Set.disjoint_left.mp hi (s h)) hit

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
