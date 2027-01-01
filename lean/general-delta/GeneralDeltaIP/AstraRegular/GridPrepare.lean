import GeneralDeltaIP.AstraRegular.GridDirect

/-! # Serial and simultaneous links and preparation of an ordered common basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

private theorem restrict_common {E : Type} [Fintype E] {U : Space 𝕜 E}
    {A B : Set E} {P Q : Set (Set E)} (links : CommonLinks U P A)
    (sub : Q ⊆ P) (inside : B ⊆ A) : CommonLinks U Q B := by
  refine ⟨links.1.mono (Set.sUnion_mono sub) inside,fun C c ↦ ?_⟩
  exact (links.2 C (sub c)).restrict_full
    (links.1.mono_left (Set.subset_sUnion_of_mem (sub c))) inside

theorem firstPass_of_step (step : SelectionStep 𝕜) : FirstPass 𝕜 := by
  intro n b l hn hb
  induction l with
  | zero =>
    refine ⟨b,3,le_rfl,le_rfl,?_⟩
    intro E _ U A P _ size p many _
    obtain ⟨R,r⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
    refine ⟨R,r,∅,Set.empty_subset _,A,Set.Subset.rfl,Set.ncard_empty _,size,
      (oneReserve U P R p r).subset (Set.empty_subset _),?_⟩
    exact ⟨by simp,fun _ ↦ 0,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨a,d,ba,hd,prev⟩ := ih
    obtain ⟨t,r,at',dr,choose⟩ := step n a d hn (hb.trans ba) hd
    refine ⟨t,r+1,ba.trans at',by omega,?_⟩
    intro E _ U A P exc size p many links
    obtain ⟨C,c⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
    have off := links.1.mono_left (Set.subset_sUnion_of_mem c)
    have rest : Disjoint (C ∪ A) (⋃₀ (P \ {C})) :=
      Set.disjoint_union_left.mpr ⟨p.toPieces.rest c,
        links.1.symm.mono_right (Set.sUnion_mono Set.sdiff_subset)⟩
    have left : r ≤ (P \ {C}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    obtain ⟨T,ts,H,ha,num,numH,survive⟩ := choose U C A (P \ {C}) exc off size
      (by rw [← size]; exact links.2 C c) (p.subset Set.sdiff_subset) rest left
    have tp := ts.trans Set.sdiff_subset
    obtain ⟨R,res,Q,sub,B,bh,count,term,_,serial⟩ := prev U H T exc numH
      (p.subset tp) num.ge (restrict_common links tp ha)
    have fresh : C ∉ Q := fun cq ↦ (ts (sub cq).1).2 rfl
    have inc : insert C Q ⊆ P \ {R} := by
      refine Set.insert_subset ⟨c,?_⟩ fun _ m ↦ ⟨tp (sub m).1,(sub m).2⟩
      exact fun eq ↦ (ts res).2 (Eq.symm eq)
    refine ⟨R,tp res,insert C Q,inc,B,bh.trans ha,?_,term,
      (oneReserve U P R p (tp res)).subset inc,
      serial.append fresh (off.mono_right (bh.trans ha)) ?_⟩
    · rw [Set.ncard_insert_of_notMem fresh,count]
    rw [← center_union]
    exact (survive.restrict_full (off.mono_right ha) bh).fewer
      (Set.union_subset (Set.subset_sUnion_of_mem res) (Set.sUnion_mono (sub.trans Set.sdiff_subset)))

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B C : Set E} {P Q : Set (Set E)}

/-- The first strand can be pinned before any later test. When restricting
the family, unpin the other predecessors that are no longer needed. -/
theorem SerialLinks.first (s : SerialLinks U P A) (ne : P.Nonempty) :
    ∃ C ∈ P, Connects U C A A.ncard ∧
      ∀ Q ⊆ P \ {C}, ∀ B ⊆ A, SerialLinks (center U C) Q B := by
  obtain ⟨off,f,inj,links⟩ := s
  obtain ⟨C,c,first⟩ := Set.exists_min_image P f P.toFinite ne
  refine ⟨C,c,(links C c).unpin,?_⟩
  intro Q sub B small
  have qp : Q ⊆ P := sub.trans Set.sdiff_subset
  refine ⟨off.mono (Set.sUnion_mono qp) small,f,inj.mono qp,?_⟩
  intro D d
  have dp := qp d
  have lt : f C < f D :=
    lt_of_le_of_ne (first D dp) fun eq ↦ (sub d).2 (inj dp c eq.symm)
  have inc : C ∪ ⋃₀ {R ∈ Q | f R < f D} ⊆ ⋃₀ {R ∈ P | f R < f D} :=
    Set.union_subset (Set.subset_sUnion_of_mem ⟨c,lt⟩)
      (Set.sUnion_mono fun _ h ↦ ⟨qp h.1,h.2⟩)
  rw [← center_union]
  exact ((links D dp).fewer inc).restrict_full
    (off.mono_left (Set.subset_sUnion_of_mem dp)) small

theorem AllLinks.prepend (h : AllLinks (center U C) Q B) (dis : Disjoint C B)
    (ready : Connects (center U (⋃₀ Q)) C B B.ncard) :
    AllLinks U (insert C Q) B := by
  refine ⟨by rw [Set.sUnion_insert]; exact Set.disjoint_union_left.mpr ⟨dis,h.1⟩,?_⟩
  rintro D (rfl|d)
  · apply ready.fewer (Set.sUnion_mono _)
    rintro R ⟨mem,ne⟩
    exact mem.resolve_left ne
  have old := h.2 D d
  rw [← center_union] at old
  apply old.fewer
  rintro i ⟨R,⟨(rfl|r),ne⟩,hi⟩
  · exact .inl hi
  exact .inr ⟨R,⟨r,ne⟩,hi⟩

theorem secondPass_of_step (step : SelectionStep 𝕜) : SecondPass 𝕜 := by
  intro n b l hn hb
  induction l with
  | zero =>
    refine ⟨b,3,le_rfl,le_rfl,?_⟩
    intro E _ U A P _ size dir _ _
    exact ⟨∅,Set.empty_subset _,A,Set.Subset.rfl,Set.ncard_empty _,size,
      dir.subset (Set.empty_subset _),by simp [AllLinks]⟩
  | succ l ih =>
    obtain ⟨t,r,bt,hr,finish⟩ := ih
    obtain ⟨t',r',tt,rr,choose⟩ := step n t r hn (hb.trans bt) hr
    refine ⟨t',r'+1,bt.trans tt,by omega,?_⟩
    intro E _ U A P exc size dir many serial
    obtain ⟨C,c,linked,keep⟩ := serial.first ((Set.ncard_pos P.toFinite).mp (by omega))
    have dis := serial.1.mono_left (Set.subset_sUnion_of_mem c)
    have off : Disjoint (C ∪ A) (⋃₀ (P \ {C})) :=
      Set.disjoint_union_left.mpr ⟨dir.toPieces.rest c,
        serial.1.symm.mono_right (Set.sUnion_mono Set.sdiff_subset)⟩
    have enough : r' ≤ (P \ {C}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    rw [size] at linked
    obtain ⟨R,sub,B,small,num,len,ready⟩ := choose U C A (P \ {C}) exc dis size linked
      (dir.bundle.subset Set.sdiff_subset) off enough
    have after : Direct (center U C) R := (oneReserve U P C dir.bundle c).subset sub
    obtain ⟨Q,qr,Y,yb,count,card,_,all⟩ := finish (center U C) B R
      (paddedExclusion n U C exc).1 len after num.ge (keep R sub B small)
    have left := qr.trans sub
    have inside := Set.insert_subset c (left.trans Set.sdiff_subset)
    have fresh : C ∉ Q := fun hit ↦ (left hit).2 rfl
    refine ⟨insert C Q,inside,Y,yb.trans small,by rw [Set.ncard_insert_of_notMem fresh,count],
      card,dir.subset inside,all.prepend (dis.mono_right (yb.trans small)) ?_⟩
    exact (ready.fewer (Set.sUnion_mono qr)).restrict_full (dis.mono_right small) yb

end

section

theorem circuitReduction_of_pass [Fintype 𝕜] (pass : PassReduction 𝕜) : CircuitReduction 𝕜 := by
  intro whole obstruction n g hn mono _
  obtain ⟨first,second⟩ := pass whole
  obtain ⟨m,h,hm,hh,forbid⟩ := obstruction n hn
  obtain ⟨a,l,large,many,back⟩ := second n (2*h) m hn (by omega)
  obtain ⟨t,r,need,hr,forward⟩ := first n a l hn (by omega)
  obtain ⟨k,w,hk,hw,start⟩ := beginSelection (𝕜 := 𝕜) g t r mono (by omega) (by omega)
  obtain ⟨b,force⟩ := forceBundle (𝕜 := 𝕜) n k w hn hk hw
  refine ⟨b,?_⟩
  intro E _ U T exc control linked
  rw [Nat.card_coe_set_eq]
  by_contra! big
  obtain ⟨V,choice,P,size,bundle,long⟩ := force U T exc linked big.le
  have omits : OmitBoth n V ∧ Controlled V g := by
    rcases choice with rfl|rfl
    · exact ⟨exc,control⟩
    · exact ⟨exc.dual,fun X ↦ by rw [cutOrder_dual]; exact control X⟩
  obtain ⟨Q,sub,A,count,card,common⟩ := start V P omits.2 bundle size long
  obtain ⟨R,_,F,_,B,_,sz,base,dir,links⟩ :=
    forward V A Q omits.1 card (bundle.subset sub) count.ge common
  have ok := (paddedExclusion n V R omits.1).1
  obtain ⟨G,_,C,_,length,term,direct,all⟩ :=
    back (center V R) B F ok base dir sz.ge links
  exact forbid _ G ok direct length (pairSelection _ C G h direct all term.ge)

end

section

theorem passReduction : PassReduction 𝕜 := fun whole ↦
  ⟨firstPass_of_step (selectionStep_of_whole whole),
   secondPass_of_step (selectionStep_of_whole whole)⟩

theorem circuitReduction [Fintype 𝕜] : CircuitReduction 𝕜 := circuitReduction_of_pass passReduction

end

section

variable {E : Type} [Fintype E]

/-- All positions remain in the ground type. Both the contracted and
deleted positions are given independent free coordinates. -/
def cleared (U : Space 𝕜 E) (J D : Set E) := free (center U J) (J ∪ D)

def ordinary (X Y : Set E) (P : Set (Set E)) := (X ∪ Y ∪ ⋃₀ P)ᶜ

def Collectible (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (b d : ℕ) : Prop :=
  ∃ Q ⊆ P, Q.ncard = d ∧ Connects (center U (⋃₀ Q)) X Y b

structure LinkedBundle (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) : Prop where
  sep : Disjoint X Y
  left : X.ncard = t
  right : Y.ncard = t
  link : Connects U X Y t
  bundle : Bundle U P
  off : Disjoint (X ∪ Y) (⋃₀ P)

structure Prepared (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) : Prop
    extends LinkedBundle U X Y P t where
  pin : ∀ e ∈ ⋃₀ P, ¬ Connects (center U {e}) X Y t
  drop : ∀ e ∈ ordinary X Y P, Connects (free U {e}) X Y t →
    rk U {e}ᶜ < rk U Set.univ

def ClearLaws (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (J D : Set E),
    (Disjoint J D → center (free U D) J = free (center U J) D) ∧
    (∀ S, cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S) ∧
    (∀ e ∈ J ∪ D, rk (cleared U J D) {e}ᶜ < rk (cleared U J D) Set.univ)

def Prepare (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n t b d : ℕ) (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)),
    b ≤ t → OmitBoth n U → LinkedBundle U X Y P t → ¬ Collectible U X Y P b d →
    ∃ (V : Space 𝕜 E) (Q : Set (Set E)), OmitBoth n V ∧ Prepared V X Y Q t ∧
      P.ncard < Q.ncard + d ∧ ¬ Collectible V X Y Q b d

end

section

variable {E : Type}

def Spans (U : Space 𝕜 E) (S : Set E) := rk U S = rk U Set.univ

def IsBasis (U : Space 𝕜 E) (S : Set E) := rk U S = S.ncard ∧ Spans U S

structure BasisOrder [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) : Prop extends LinkedBundle U X Y P t where
  first : IsBasis U (X ∪ ordinary X Y P)
  last : IsBasis U (Y ∪ ordinary X Y P)
  inj : Set.InjOn f (X ∪ Y)ᶜ
  tight : ∀ i, Tight U X Y t (prefixSet X Y f i)

def PrepareOrder (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ),
    Prepared U X Y P t → ∃ f, BasisOrder U X Y P t f

def SpanPrefix (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) (f : E → ℕ),
    BasisOrder U X Y P t f → ∀ i,
    let S := prefixSet X Y f i
    let R := ordinary X Y P
    S ⊆ hull U (X ∪ (R ∩ S)) ∧ Sᶜ ⊆ hull U (Y ∪ (R \ S))

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y J D F : Set E} {P : Set (Set E)} {t : ℕ}

theorem cleared_empty (U : Space 𝕜 E) : cleared U ∅ ∅ = U := by
  have z (V : Space 𝕜 E) : center V ∅ = V := by
    ext x
    simp [mem_center_iff]
  rw [cleared,free,Set.empty_union,z,z,dual_dual]

theorem cleared_pin (laws : ClearLaws 𝕜) (U : Space 𝕜 E) (off : Disjoint F (J ∪ D)) (S : Set E) :
    cutOrder (cleared U (J ∪ F) D) S = cutOrder (center (cleared U J D) F) S := by
  have eq : cleared U (J ∪ F) D = cleared U (J ∪ F) (J ∪ D) := by
    unfold cleared
    rw [← Set.union_assoc (J ∪ F) J D,
      Set.union_eq_self_of_subset_right Set.subset_union_left]
  rw [eq,(laws U (J ∪ F) (J ∪ D)).2.1,cleared,(laws (center U J) F (J ∪ D)).1 off,
    center_union]

theorem LinkedBundle.shorten_at (net : LinkedBundle U X Y P t)
    (pins : J ⊆ ⋃₀ P) (delete : D ⊆ ordinary X Y P)
    (link : Connects (cleared U J D) X Y t) :
    LinkedBundle (cleared U J D) X Y (shorten P J) t := by
  obtain ⟨b,labels,_⟩ := pinBundle U P J net.bundle pins
  have dis : Disjoint (⋃₀ (shorten P J)) (J ∪ D) := by
    rw [labels]
    exact Set.disjoint_left.mpr fun _ hx h ↦ h.elim hx.2
      (fun hd ↦ delete hd (.inr hx.1))
  refine ⟨net.sep,net.left,net.right,link,deleteBundle _ _ _ b dis,?_⟩
  rw [labels]
  exact net.off.mono_right Set.sdiff_subset

end

section

variable {E : Type} [Fintype E] (U : Space 𝕜 E)

theorem free_union (D B : Set E) : free U (D ∪ B) = free (free U D) B := by
  simp only [free,dual_dual,center_union]

namespace Clearing

theorem membership {x : Bits 𝕜 E} {D : Set E} :
    x ∈ free U D ↔ ∃ y ∈ U, ∀ i ∉ D, y i = x i := by
  rw [free,dual_center,dual_dual]

theorem commute {J D : Set E} (dis : Disjoint J D) :
    center (free U D) J = free (center U J) D := by
  ext x
  rw [mem_center_iff,membership,membership]
  constructor
  · rintro ⟨⟨y,hy,same⟩,zero⟩
    refine ⟨y,mem_center_iff.mpr ⟨hy,?_⟩,same⟩
    intro i hi
    exact (same i (Set.disjoint_left.mp dis hi)).trans (zero i hi)
  rintro ⟨y,hy,same⟩
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hy
  refine ⟨⟨y,mem,same⟩,fun i hi ↦ ?_⟩
  exact (same i (Set.disjoint_left.mp dis hi)).symm.trans (zero i hi)

theorem rank (J D S : Set E) :
    rk (cleared U J D) S = rk (free (center U J) D) S + ((J \ D) ∩ S).ncard := by
  have join : (S \ (J ∪ D)) ∪ J = (S \ D) ∪ J := by
    ext i
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have same : rk (center U J) (S \ (J ∪ D)) = rk (center U J) (S \ D) := by
    apply Nat.add_right_cancel (m := rk U J)
    rw [Outside.pin_rank,Outside.pin_rank,join]
  have split : S ∩ (J ∪ D) = (S ∩ D) ∪ (J \ D) ∩ S := by
    ext i
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  have dis : Disjoint (S ∩ D) ((J \ D) ∩ S) := Set.disjoint_left.mpr fun _ l r ↦ r.1.2 l.2
  rw [cleared,freeRank,freeRank,same,split,Set.ncard_union_eq dis,add_assoc]

theorem order (J D S : Set E) :
    cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S := by
  have cut (V : Space 𝕜 E) : cutOrder V S + rk V Set.univ = rk V S + rk V Sᶜ := by
    rw [rank_univ]
    exact cutOrder_add_finrank V S
  have left := cut (cleared U J D)
  rw [rank,rank,rank,Set.inter_univ] at left
  have right := cut (free (center U J) D)
  have split := Set.ncard_inter_add_ncard_sdiff_eq_ncard (J \ D) S
  rw [Set.sdiff_eq (J \ D)] at split
  omega

theorem coloop {D : Set E} {e : E} (mem : e ∈ D) :
    rk (free U D) {e}ᶜ < rk (free U D) Set.univ := by
  have strict : {e}ᶜ ∩ D ⊂ (Set.univ ∩ D) :=
    ⟨Set.inter_subset_inter_left D (Set.subset_univ _),
      fun le ↦ (le ⟨Set.mem_univ e,mem⟩).1 rfl⟩
  rw [freeRank,freeRank]
  exact Nat.add_lt_add_of_le_of_lt
    (Linking.mono U (fun _ m ↦ ⟨Set.mem_univ _,m.2⟩)) (Set.ncard_lt_ncard strict)

end Clearing

theorem clearLaws : ClearLaws 𝕜 :=
  fun U J D ↦ ⟨Clearing.commute U,Clearing.order U J D,fun _ mem ↦ Clearing.coloop _ mem⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y J D : Set E} {P : Set (Set E)} {t : ℕ}

theorem LinkedBundle.maximal (net : LinkedBundle U X Y P t) (laws : ClearLaws 𝕜) :
    ∃ J ⊆ ⋃₀ P, ∃ D ⊆ ordinary X Y P, Prepared (cleared U J D) X Y (shorten P J) t := by
  let choices := {p : Set E × Set E | p.1 ⊆ ⋃₀ P ∧ p.2 ⊆ ordinary X Y P ∧
    Connects (cleared U p.1 p.2) X Y t}
  have init : (∅,∅) ∈ choices :=
    ⟨Set.empty_subset _,Set.empty_subset _,by simpa only [cleared_empty] using net.link⟩
  obtain ⟨⟨J,D⟩,⟨pins,del,con⟩,best⟩ :=
    Set.exists_max_image choices (fun p ↦ p.1.ncard + p.2.ncard) choices.toFinite ⟨_,init⟩
  dsimp only at pins del con best
  refine ⟨J,pins,D,del,net.shorten_at pins del con,?_,?_⟩
  · intro e he good
    rw [sUnion_shorten] at he
    have dis : Disjoint {e} (J ∪ D) := Set.disjoint_singleton_left.mpr
      fun m ↦ m.elim he.2 (fun d ↦ del d (.inr he.1))
    have ok : Connects (cleared U (J ∪ {e}) D) X Y t := by
      intro S sub sep
      rw [cleared_pin laws U dis]
      exact good S sub sep
    have size := best (J ∪ {e},D) ⟨Set.union_subset pins (Set.singleton_subset_iff.mpr he.1),del,ok⟩
    dsimp only at size
    rw [Set.union_comm J,Set.singleton_union,Set.ncard_insert_of_notMem he.2] at size
    omega
  · intro e he good
    by_cases hit : e ∈ J ∪ D
    · exact (laws U J D).2.2 _ hit
    have was : e ∈ ordinary X Y P := by
      unfold ordinary at he
      rw [sUnion_shorten] at he
      exact fun m ↦ he (m.imp_right fun mem ↦ ⟨mem,fun j ↦ hit (.inl j)⟩)
    have ok : Connects (cleared U J (D ∪ {e})) X Y t := by
      rw [cleared,← Set.union_assoc,free_union _ (J ∪ D)]
      exact good
    have size := best (J,D ∪ {e}) ⟨pins,Set.union_subset del (Set.singleton_subset_iff.mpr was),ok⟩
    dsimp only at size
    have miss : e ∉ D := fun d ↦ hit (.inr d)
    rw [Set.union_comm D,Set.singleton_union,Set.ncard_insert_of_notMem miss] at size
    omega

end

section

theorem collect_lift (laws : ClearLaws 𝕜) {E : Type} [Fintype E] {U : Space 𝕜 E}
    {X Y J D : Set E} {P : Set (Set E)} {b d : ℕ}
    (p : Pieces P) (sub : J ⊆ ⋃₀ P) (off : Disjoint D (⋃₀ P))
    (h : Collectible (cleared U J D) X Y (shorten P J) b d) :
    Collectible U X Y P b d := by
  obtain ⟨Q,short,size,link⟩ := h
  let R := {C ∈ P | ¬ C ⊆ J ∧ C \ J ∈ Q}
  have rp : R ⊆ P := fun _ c ↦ c.1
  have image : (fun C ↦ C \ J) '' R = Q := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨C,c,rfl⟩
      exact c.2.2
    intro S s
    obtain ⟨C,⟨c,live⟩,rfl⟩ := short s
    exact ⟨C,⟨c,live,s⟩,rfl⟩
  have inj := (p.shorten_inj J).mono
    (show R ⊆ {C ∈ P | ¬ C ⊆ J} from fun _ c ↦ ⟨c.1,c.2.1⟩)
  refine ⟨R,rp,by rw [← inj.ncard_image,image,size],?_⟩
  have labels : ⋃₀ Q ⊆ (⋃₀ P) \ J := (Set.sUnion_mono short).trans
    (sUnion_shorten P J).subset
  have safe := off.mono_right (Set.union_subset sub (labels.trans Set.sdiff_subset))
  have avoid : Disjoint (⋃₀ Q) (J ∪ D) := by
    refine Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr fun _ hi ↦ (labels hi).2,?_⟩
    exact safe.symm.mono_left Set.subset_union_right
  have pins : ⋃₀ R ⊆ J ∪ ⋃₀ Q := by
    rintro i ⟨C,c,ic⟩
    by_cases hit : i ∈ J
    · exact .inl hit
    exact .inr ⟨C \ J,c.2.2,ic,hit⟩
  rw [cleared,(laws _ _ _).1 avoid,← center_union] at link
  exact (outward _ _ _ _ _ link).fewer pins

theorem collect_full (laws : ClearLaws 𝕜) {E : Type} [Fintype E] {U : Space 𝕜 E}
    {X Y J D : Set E} {P : Set (Set E)} {b d t : ℕ} (bt : b ≤ t)
    (h : Connects (cleared U J D) X Y t) (many : d ≤ {C ∈ P | C ⊆ J}.ncard) :
    Collectible U X Y P b d := by
  obtain ⟨Q,sub,size⟩ := Set.exists_subset_card_eq many
  refine ⟨Q,fun _ c ↦ (sub c).1,size,?_⟩
  have pins : ⋃₀ Q ⊆ J := by
    rintro i ⟨C,c,ic⟩
    exact (sub c).2 ic
  have link : Connects (free (center U J) D) X Y b := fun A xa dis ↦
    (bt.trans (h A xa dis)).trans_eq ((laws U J D).2.1 A)
  exact (outward _ _ _ _ _ link).fewer pins

end

section

theorem prepare : Prepare 𝕜 := by
  intro E _ n t b d U X Y P bt exc net bad
  obtain ⟨J,pins,D,del,h⟩ := net.maximal clearLaws
  have off : Disjoint D (⋃₀ P) := Set.disjoint_left.mpr fun _ m hit ↦ del m (.inr hit)
  have few : {C ∈ P | C ⊆ J}.ncard < d := lt_of_not_ge fun many ↦
    bad (collect_full clearLaws bt h.link many)
  have size := net.bundle.toPieces.ncard_shorten J
  have omits := (paddedExclusion n _ (J ∪ D) (paddedExclusion n U J exc).1).2
  exact ⟨_,_,omits,h,by omega,fun yes ↦
    bad (collect_lift clearLaws net.bundle.toPieces pins off yes)⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y C : Set E} {P : Set (Set E)} {t : ℕ}

/-- Contracting a common basis extension leaves the two terminals spanning
the same space of dimension equal to the terminal size. -/
theorem common_capacity (off : Disjoint (X ∪ Y) C)
    (first : IsBasis U (X ∪ C)) (last : IsBasis U (Y ∪ C)) :
    capacity U X Y C = X.ncard := by
  have ind := Capacity.sub_ind first.1 (show C ⊆ X ∪ C from Set.subset_union_right)
  have left := first.1
  rw [Set.ncard_union_eq (off.mono_left Set.subset_union_left)] at left
  have span : rk U (Y ∪ C) = rk U Set.univ := last.2
  have both := Linking.mono U (show Y ∪ C ⊆ X ∪ Y ∪ C from
    Set.union_subset_union_left _ Set.subset_union_right)
  have bound := Linking.mono U (Set.subset_univ (X ∪ Y ∪ C))
  have := Outside.pin_rank U C X
  have := Outside.pin_rank U C Y
  have := Outside.pin_rank U C (X ∪ Y)
  unfold capacity overlap
  omega

/-- Each extension label can be pinned. Every exterior nonmember can be
deleted and leaves a whole basis. Preparedness therefore fixes the extension. -/
theorem Prepared.extension_eq (p : Prepared U X Y P t) (off : Disjoint (X ∪ Y) C)
    (first : IsBasis U (X ∪ C)) (last : IsBasis U (Y ∪ C)) :
    C = ordinary X Y P := by
  have cap := (common_capacity off first last).trans p.left
  apply Set.Subset.antisymm
  · intro e he
    rintro (xy|strand)
    · exact Set.disjoint_left.mp off xy he
    apply p.pin e strand
    have con := Capacity.connects_overlap (center U C) X Y
    rw [show overlap (center U C) X Y = t from cap] at con
    have same : center (center U {e}) C = center U C := by
      rw [← center_union,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr he)]
    exact Connects.unpin (J := C) (by rwa [same])
  intro e he
  by_contra miss
  have absent : e ∉ X ∪ Y ∪ C := fun m ↦ m.elim (fun xy ↦ he (.inl xy)) miss
  have dis : Disjoint (X ∪ Y ∪ C) {e} := Set.disjoint_singleton_right.mpr absent
  have con := connects_capacity (free U {e}) X Y C
  rw [Sample.retained_capacity U dis,cap] at con
  have sub : X ∪ C ⊆ {e}ᶜ := fun _ h ↦ Set.disjoint_left.mp dis
    (Set.union_subset_union_left _ Set.subset_union_left h)
  exact (p.drop e he con).not_ge ((show rk U (X ∪ C) = rk U Set.univ from first.2).symm.trans_le
    (Linking.mono U sub))

theorem Prepared.bases (p : Prepared U X Y P t) :
    IsBasis U (X ∪ ordinary X Y P) ∧ IsBasis U (Y ∪ ordinary X Y P) := by
  obtain ⟨C,off,ix,iy,sx,sy⟩ := commonBasis U X Y p.sep (p.left.trans p.right.symm)
    (by rw [p.left]; exact p.link)
  have first : IsBasis U (X ∪ C) := ⟨ix,by rw [Spans,rank_univ,sx]⟩
  have last : IsBasis U (Y ∪ C) := ⟨iy,by rw [Spans,rank_univ,sy]⟩
  rw [← p.extension_eq off first last]
  exact ⟨first,last⟩

theorem prepareOrder : PrepareOrder 𝕜 := by
  intro E _ U X Y P t p
  obtain ⟨first,last⟩ := p.bases
  suffices OrderedCuts U X Y t by
    obtain ⟨f,inj,tight⟩ := this
    exact ⟨f,p.toLinkedBundle,first,last,inj,tight⟩
  apply paddedOrder U X Y t p.sep p.link p.left p.right
  intro e he
  by_cases mem : e ∈ ⋃₀ P
  · exact Or.inr (Or.inl (p.pin e mem))
  by_cases con : Connects (free U {e}) X Y t
  · left
    have low := p.drop e (fun h ↦ h.elim he mem) con
    have one := Capacity.card U {e}
    rw [Set.ncard_singleton] at one
    have eq : cutOrder U {e} + rk U Set.univ = rk U {e} + rk U {e}ᶜ := by
      rw [rank_univ]
      exact cutOrder_add_finrank U _
    omega
  exact Or.inr (Or.inr con)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y S R : Set E}
    {P : Set (Set E)} {t : ℕ} {f : E → ℕ}

/-- The two independent sets on a tight cut have total size equal to the
sum of the two ranks. Thus both lower bounds are attained. -/
theorem BasisOrder.rank_split (b : BasisOrder U X Y P t f) (tight : Tight U X Y t S) :
    let R := ordinary X Y P
    rk U (X ∪ (R ∩ S)) = rk U S ∧ rk U (Y ∪ (R \ S)) = rk U Sᶜ := by
  let R := ordinary X Y P
  have left : Disjoint X R := Set.disjoint_left.mpr fun _ x r ↦ r (.inl (.inl x))
  have right : Disjoint Y R := Set.disjoint_left.mpr fun _ y r ↦ r (.inl (.inr y))
  have first : rk U (X ∪ R) = (X ∪ R).ncard := b.first.1
  have total : rk U (X ∪ R) = rk U Set.univ := b.first.2
  have last : rk U (Y ∪ R) = (Y ∪ R).ncard := b.last.1
  have l := Capacity.sub_ind first (Set.union_subset_union_right X
    (show R ∩ S ⊆ R from Set.inter_subset_left))
  have r := Capacity.sub_ind last (Set.union_subset_union_right Y
    (show R \ S ⊆ R from Set.sdiff_subset))
  have lsub : X ∪ (R ∩ S) ⊆ S := Set.union_subset tight.1 Set.inter_subset_right
  have rsub : Y ∪ (R \ S) ⊆ Sᶜ :=
    Set.union_subset (fun _ y ↦ Set.disjoint_left.mp tight.2.1.symm y) (fun _ h ↦ h.2)
  have cut : cutOrder U S + rk U Set.univ = rk U S + rk U Sᶜ := by
    rw [rank_univ]
    exact cutOrder_add_finrank U _
  rw [tight.2.2] at cut
  rw [Set.ncard_union_eq left,b.left] at first
  rw [Set.ncard_union_eq (left.mono_right Set.inter_subset_left),b.left] at l
  rw [Set.ncard_union_eq (right.mono_right Set.sdiff_subset),b.right] at r
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard R S
  have := Linking.mono U lsub
  have := Linking.mono U rsub
  change rk U (X ∪ (R ∩ S)) = rk U S ∧ rk U (Y ∪ (R \ S)) = rk U Sᶜ
  omega

theorem spanPrefix : SpanPrefix 𝕜 := by
  intro E _ U X Y P t f b i
  have tight := b.tight i
  obtain ⟨left,right⟩ := b.rank_split tight
  have span {A B : Set E} (eq : rk U A = rk U B) (inc : A ⊆ B) : B ⊆ hull U A := by
    intro e he
    exact le_antisymm ((Linking.mono U (Set.insert_subset he inc)).trans_eq eq.symm)
      (Linking.mono U (Set.subset_insert _ _))
  exact ⟨span left (Set.union_subset tight.1 Set.inter_subset_right),
    span right (Set.union_subset (fun _ y ↦ Set.disjoint_left.mp tight.2.1.symm y)
      (fun _ h ↦ h.2))⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
