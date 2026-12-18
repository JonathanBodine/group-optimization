module

public import GroupOptimization.Wall.Common

/-!
# Local gain generation in a return layout

This is the WallAccess.block_pieces and WallAccess.bandReturns assembly
argument with the generation hypothesis localized to cores in the
specified return band. The layout and assembly theorems are reused
for either choice of direction and for an empty through linkage.
-/

@[expose] public section

namespace GroupOptimization.Wall

open GainGraphs WallAccess
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {w : ℕ} [AddCommGroup G]

private theorem local_pieces [Fintype V] [Fintype E] [Fintype G] (W : InteriorWall D w)
    (K : AddSubgroup G) {h : ℕ} (hk : ∀ e∈wallArcs W,D.gain e∈K)
    (block : BlockLaw W K h) {d} (Z : Zone w d)
    (height : Z.height=blockHeight (Fintype.card (G ⧸ K)-1) h)
    (hgen : cycleGroup (Window W (Z.low + (Fintype.card (G ⧸ K)-1)) h) = K)
    (C : Finset (Col w)) (hc : C.card≤Fintype.card (G ⧸ K)-1) (hd : Spaced d C) :
    (pieceGains W Z C).Nonempty ∧ pieceGains W Z C ⊆ K ∧
      K ≤ AddSubgroup.closure (totalDifferences (pieceGains W Z C)) := by
  classical
  let l := Fintype.card (G ⧸ K)-1
  let b := Z.low
  have hb : b+blockHeight l h≤w := height ▸ Z.bounds
  have incl : pieceGains W Z C ⊆ K := by rintro _ ⟨F,rfl⟩; exact F.gain_mem hk
  rcases C.eq_empty_or_nonempty with rfl | hne
  · let F := BandPiece.empty W Z.low Z.height
    have emptyN (r : Fin w) (t : Bool) : atNails W r t ∅=∅ := by simp [atNails]
    have zero : 0∈pieceGains W Z ∅ := by
      exact ⟨F.reindex rfl rfl (emptyN ..).symm (emptyN ..).symm,by simp [BandPiece.reindex,F,BandPiece.empty,Wiring.empty,Wiring.gain]⟩
    refine ⟨⟨0,zero⟩,incl,?_⟩
    rw [←hgen]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨T,rfl⟩
    obtain ⟨P,hP⟩ := single_cycle_piece W b Z.height (b+l) h (height ▸ core_subset W b l h) T
    apply AddSubgroup.subset_closure
    exact ⟨_,⟨P.reindex rfl rfl (emptyN ..).symm (emptyN ..).symm,hP⟩,0,zero,(sub_zero _).symm⟩
  · let J := ports W b (blockHeight l h) false C
    let I := ports W b (blockHeight l h) true C
    let Λ := linkageTotals (onArcs D (bandArcs W b (blockHeight l h))) J I
    have hj : J=atNails W Z.firstRow false C := by simpa only [J,b,l,←height,Bool.false_eq_true,ite_false] using Z.port_eq W C hd.1 false
    have hi : I=atNails W Z.lastRow true C := by simpa only [I,b,l,←height,ite_true] using Z.port_eq W C hd.1 true
    have sub : Λ ⊆ pieceGains W Z C := by
      rintro _ ⟨L,hs,ht,rfl⟩
      obtain ⟨F,hF⟩ := bandFlow_of_linkage W _ _ (port_disjoint W ..) L hs ht
      exact ⟨F.piece.reindex rfl height.symm hj hi,hF⟩
    obtain ⟨_,_,_,_,_,hU⟩ := block b hb hgen d C hne hc hd
    have hp : C.card≤Z.height := by rw [height]; dsimp [blockHeight]; omega
    obtain ⟨F⟩ := Z.forwardFlow W hd.1 hd.1 rfl hp
    refine ⟨⟨_,F.piece,rfl⟩,incl,?_⟩
    rw [←hU]
    apply AddSubgroup.closure_mono
    rintro _ ⟨a,ha,b,hb,he⟩
    exact ⟨a,sub ha,b,sub hb,he⟩

private theorem in_block {d : Bool} (L : ReturnLayout w d) (i : Fin L.count) :
    L.whole.low ≤ (L.block i).low ∧
      (L.block i).low + (L.block i).height ≤ L.whole.low + L.whole.height := by
  have hb := Nat.mul_le_mul_right L.size i.isLt
  rw [Nat.succ_mul] at hb
  have hf := L.fits
  cases d <;> simp [ReturnLayout.whole,ReturnLayout.block,Zone.low] <;> omega

def Returns [Fintype V] [Fintype E] [Fintype G] (W : InteriorWall D w)
    (K : AddSubgroup G) (b n : ℕ) : Prop :=
  RealizesReturns (Window W b n) (ports W b n true Finset.univ)
    (ports W b n false Finset.univ) (Fintype.card (G ⧸ K)-1) K

theorem local_returns [Fintype V] [Fintype E] [Fintype G] (W : InteriorWall D w) (K : AddSubgroup G)
    (hK : K≠⊤) {h : ℕ} (hh : K ≠ ⊥ → 2 ≤ h) (room : 2*(Fintype.card (G ⧸ K)-1)+5 ≤ w)
    (hk : ∀ e∈wallArcs W,D.gain e∈K) {b : ℕ}
    (hb : b + returnHeight K h ≤ w) (gen : Uniform W b (returnHeight K h) h K) :
    Returns W K b (returnHeight K h) := by
  classical
  by_cases trivial : K=⊥
  · subst K; exact bandReturns_bot W hK h hk b hb
  have hh := hh trivial
  let l := Fintype.card (G ⧸ K)-1
  let size := blockHeight l h
  let k := Fintype.card K-1
  let n := l+k*size+l
  have hl : 0<l := by have := quotient_card_gt_one hK; dsimp [l]; omega
  have hsize : 0<size := by dsimp [size,blockHeight]; omega
  have hn : 0<n := by dsimp [n]; omega
  have len : returnHeight K h=n := by simp [returnHeight,trivial,n,k,size,l]
  rw [len] at gen hb ⊢
  intro I hI J hJ hc hle g hg
  change I.card≤l at hle
  let jp d := portPart W J false d
  let ip d := portPart W I true d
  have jcard (d : Bool) : (jp d).card+(jp (!d)).card=J.card := by
    obtain ⟨hd,hp⟩ := portPart_partition W hJ d
    exact (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hp)
  have icard (d : Bool) : (ip d).card+(ip (!d)).card=I.card := by
    obtain ⟨hd,hp⟩ := portPart_partition W hI d
    exact (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hp)
  obtain ⟨d,up⟩ : ∃ d : Bool, (ip (!d)).card≤(jp d).card := by
    by_cases hz : (ip false).card≤(jp true).card
    · exact ⟨true,hz⟩
    · refine ⟨false,?_⟩
      have h₁ : (jp true).card+(jp false).card=J.card := jcard true
      have h₂ : (ip true).card+(ip false).card=I.card := icard true
      change (ip true).card≤(jp false).card; omega
  let J₁ := jp d
  let J₂ := jp (!d)
  let I₁ := ip (!d)
  let I₂ := ip d
  have cj : J₁.card+J₂.card=J.card := jcard d
  have ci : I₂.card+I₁.card=I.card := icard d
  have ule : I₁.card≤J₁.card := up
  let t := J₁.card-I₁.card
  have htl : t≤l := by dsimp [t]; omega
  obtain ⟨C,hC,sp⟩ := spaced_columns (w := w) d t (by change 2*l+5≤w at room; omega)
  have pc (r : Fin w) (u : Bool) : (atNails W r u C).card=t := (atNails_card W r u C).trans hC
  let WZ := Zone.ofPhysical d b n hn hb
  let L : ReturnLayout w d := ⟨WZ.offset,l,size,k,hl,hsize,WZ.fits⟩
  let Z := L.pre 0 (Nat.zero_le _)
  let Y := L.last
  have eqWhole : L.whole=WZ := Zone.eq_of_endpoints _ _ rfl rfl
  have low : L.whole.low=b := (congrArg Zone.low eqWhole).trans (Zone.low_physical d b n hn hb)
  have hJ' : J⊆ports W L.whole.low L.whole.height false Finset.univ := by rw [low]; exact hJ
  have hI' : I⊆ports W L.whole.low L.whole.height true Finset.univ := by rw [low]; exact hI
  have cols (j : Col w) (hj : j∈columns w d) := columns_spec.mp hj
  have j₁ : J₁ ⊆ atNails W L.whole.firstRow false (columns w d) := by
    have hh := portPart_sub W hJ' d
    rw [L.whole.port_eq W _ cols] at hh; exact hh
  have j₂ : J₂ ⊆ atNails W L.whole.lastRow false (columns w (!d)) := by
    have hh := portPart_sub W hJ' (!d)
    rw [L.whole.reverse_ports] at hh; exact hh
  have i₁ : I₁ ⊆ atNails W L.whole.firstRow true (columns w (!d)) := by
    have hh := portPart_sub W hI' (!d)
    rw [L.whole.reverse_ports] at hh; exact hh
  have i₂ : I₂ ⊆ atNails W L.whole.lastRow true (columns w d) := by
    have hh := portPart_sub W hI' d
    rw [L.whole.port_eq W _ cols] at hh; exact hh
  have sepI (r : Fin w) : Disjoint I₁ (atNails W r true C) := reverse_part_disjoint W I true d C sp.1 r
  have sepJ (r : Fin w) : Disjoint J₂ (atNails W r false C) := reverse_part_disjoint W J false d C sp.1 r
  have sz : Z.height=l := by simp [Z,L,ReturnLayout.pre]
  have sy : Y.height=l := rfl
  obtain ⟨A⟩ := zoneFlow W Z J₁ (I₁ ∪ atNails W Z.lastRow true C)
    (j₁.trans (Z.forward_sub W false _ cols))
    (Finset.union_subset (i₁.trans (Z.reverse_sub W true)) (Z.forward_sub W true _ sp.1))
    (by rw [Finset.card_union_of_disjoint (sepI _),pc]; dsimp [t]; omega)
    (by rw [sz]; omega)
  have yl : Y.lastRow=L.whole.lastRow := L.last_last
  have jY : J₂⊆atNails W Y.lastRow false (columns w (!d)) := by rw [yl]; exact j₂
  have iY : I₂⊆atNails W Y.lastRow true (columns w d) := by rw [yl]; exact i₂
  obtain ⟨B⟩ := zoneFlow W Y (J₂ ∪ atNails W Y.firstRow false C) I₂
    (Finset.union_subset (jY.trans (Y.reverse_sub W false)) (Y.forward_sub W false _ sp.1))
    (iY.trans (Y.forward_sub W true _ cols))
    (by rw [Finset.card_union_of_disjoint (sepJ _),pc]; dsimp [t]; omega)
    (by rw [sy,Finset.card_union_of_disjoint (sepJ _),pc]; dsimp [t]; omega)
  have localGen (i : Fin L.count) :
      cycleGroup (Window W ((L.block i).low+l) h) = K := by
    obtain ⟨hlo,hhi⟩ := in_block L i
    rw [low] at hlo hhi
    change (L.block i).low + blockHeight l h ≤ b+n at hhi
    unfold blockHeight at hhi
    exact gen _ (by omega) (by omega)
  obtain ⟨F,hF⟩ := L.assemble W K hk rfl C sp.1 J₁ I₁ J₂ I₂ sepI sepJ A.piece B.piece
    (fun i ↦ local_pieces W K hk (blockLaw W K h hh room hk) (L.block i) rfl
      (localGen i) C (hC ▸ htl) sp) g hg
  let F' := F.reindex low (show L.whole.height=n from rfl) (portPart_partition W hJ d).2 (portPart_partition W hI d).2
  obtain ⟨H,hs,ht,hgain⟩ := F'.realizes hc
  exact ⟨H,hs,ht,hgain.trans hF⟩

end GroupOptimization.Wall
