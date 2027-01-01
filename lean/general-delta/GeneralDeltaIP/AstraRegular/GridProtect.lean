import GeneralDeltaIP.AstraRegular.GridPath

/-! # Protecting links against contraction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

theorem edgeSize : EdgeSize 𝕜 := edgeSize_of_rows rowDensity

theorem degree : Degree 𝕜 := degree_of_size columnDensity edgeSize

theorem repeat_limit [Fintype 𝕜] (long : LongPath) (grid : PathGrid 𝕜) (n : ℕ) (hn : 4 ≤ n) :
    ∃ m : ℕ, ∀ t b d : ℕ, b + m ≤ t → ∃ k : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ),
        OmitBoth n U → BasisOrder U X Y P t f → k ≤ P.ncard → Collectible U X Y P b d := by
  obtain ⟨a,ha,sparse⟩ := sparseBound (𝕜 := 𝕜) n hn
  obtain ⟨m,_,path⟩ := long n ((2*a)^2) (by omega)
  refine ⟨m+1,?_⟩
  intro t b d margin
  let l := max (max d t) (max (n+1) (2*a+1))
  obtain ⟨k,get⟩ := getRepeat (𝕜 := 𝕜) t l (by unfold l; omega)
  refine ⟨k,?_⟩
  intro E _ U X Y P f exc order count
  obtain ⟨Q,w,z,H,W,Z,σ,F,size,h⟩ := get U X Y P f order count
  have enough : d ≤ l := by unfold l; omega
  by_cases small : (⋃₀ F).ncard < m
  · obtain ⟨L,sub,num⟩ := Set.exists_subset_card_eq (enough.trans_eq size.symm)
    have all := fewTypes U X Y P Q t f w z H W Z σ F h
    refine ⟨L,sub.trans h.win.sub,num,?_⟩
    exact fun S x y ↦ le_trans (by omega : b ≤ t - (⋃₀ F).ncard - 1)
      (all.fewer (Set.sUnion_mono sub) S x y)
  obtain ⟨J,r,c,levels⟩ :=
    makeLevels U X Y P Q t f w z H W Z σ F l h size (by unfold l; omega)
  have pin := (paddedExclusion n U J exc).1
  have bound := degree n a ha sparse _ _ _ _ _ _ pin levels
    (by rw [order.right]; unfold l; omega) (by unfold l; omega)
  obtain ⟨p,steps⟩ := path F h.connected bound (le_of_not_gt small)
  exact (grid _ _ _ _ _ _ p levels steps (by unfold l; omega) pin).elim

theorem wholeStrands_of_path [Fintype 𝕜] (long : LongPath) (grid : PathGrid 𝕜) : WholeStrands 𝕜 := by
  intro n b hn _
  obtain ⟨m,limit⟩ := repeat_limit long grid n hn
  let t := b + m
  have bt : b ≤ t := by unfold t; omega
  refine ⟨t,bt,?_⟩
  intro d _
  obtain ⟨k,collect⟩ := limit t b d le_rfl
  refine ⟨k + d,by omega,?_⟩
  intro E _ U X Y P exc dis link bundle off size
  obtain ⟨A,ax,left,l⟩ := shrink U X Y t dis link
  obtain ⟨B,by',right,both⟩ := shrink U Y A t (dis.symm.mono_right ax) l.symm
  have net : LinkedBundle U A B P t :=
    ⟨dis.mono ax by',left,right,both.symm,bundle,off.mono_left (Set.union_subset_union ax by')⟩
  suffices yes : Collectible U A B P b d by
    obtain ⟨Q,sub,num,ok⟩ := yes
    exact ⟨Q,sub,num,ok.mono ax by'⟩
  by_contra bad
  obtain ⟨V,Q,omits,prepared,large,fail⟩ := prepare n t b d U A B P bt exc net bad
  obtain ⟨f,order⟩ := prepareOrder _ _ _ _ _ prepared
  exact fail (collect V A B Q f omits order (by omega))

end

section

theorem wholeStrands [Fintype 𝕜] : WholeStrands 𝕜 := wholeStrands_of_path longPath pathGrid

theorem selectionStep [Fintype 𝕜] : SelectionStep 𝕜 := selectionStep_of_whole wholeStrands

theorem firstPass [Fintype 𝕜] : FirstPass 𝕜 := firstPass_of_step selectionStep

theorem secondPass [Fintype 𝕜] : SecondPass 𝕜 := secondPass_of_step selectionStep

theorem linkedBound_of_obstruction [Fintype 𝕜] (obstruction : NoCircuitFamily 𝕜) : LinkedBound 𝕜 :=
  circuitReduction wholeStrands obstruction

end

section

variable {E : Type}

def ExactLink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → overlap U S T ≤ k → Connects U S T k →
    ∃ J : Set E, LinkingSet U S T J ∧ capacity U S T J = k

def Keep (U : Space 𝕜 E) (S T J : Set E) (k : ℕ) :=
  ∃ X ⊆ S, ∃ Y ⊆ T, X.ncard = k ∧ Y.ncard = k ∧
    let W := center U ((S \ X) ∪ (T \ Y))
    LinkingSet W X Y J ∧ capacity W X Y J = k ∧ Connects W X Y k

def KeepLink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T J : Set E) (k : ℕ),
    Disjoint S T → rk U (S ∪ T) = (S ∪ T).ncard →
    LinkingSet U S T J → capacity U S T J = k → Keep U S T J k

def PinShrink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → rk U (S ∪ T) = (S ∪ T).ncard → Connects U S T k →
    ∃ J : Set E, LinkingSet U S T J ∧ capacity U S T J = k ∧ Keep U S T J k

end

section

variable {E : Type}

/-- Earlier pins are kept on the ground set as zeros. -/
def PairTest (U : Space 𝕜 E) (Y C D : Set E) (k : ℕ) : Prop :=
  Connects (center U (Y \ (C ∪ D))) C D k

def TestShrink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C D : Set E) (t : ℕ),
    Disjoint C D → nullity U (C ∪ D) ≤ 2 → Connects U C D (t+2) →
      ∃ X ⊆ C, ∃ Y ⊆ D, ∃ I ⊆ C ∪ D,
        X.ncard = t ∧ Y.ncard = t ∧ Connects (center U I) X Y t ∧
        center (center U I) (X ∪ Y) = center U (C ∪ D)

def PreserveOne (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C D Z : Set E),
      OmitBoth n U → Disjoint C D → Disjoint (C ∪ D) Z →
      nullity U (C ∪ D) ≤ 2 → Connects U C D t →
      h ≤ nullity (center U (C ∪ D)) Z →
      ∃ S ⊆ Z, u ≤ nullity (center U (C ∪ D)) S ∧ Connects (center U S) C D b

/-- A set of ordered pairs. This avoids choosing representatives of
unordered pairs. -/
def tests (P : Set (Set E)) := {p : Set E × Set E | p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2}

def TestPair (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (C D : Set E),
    Direct U P → (C,D) ∈ tests P →
    let A := (⋃₀ P) \ (C ∪ D)
    (A = ⋃₀ (P \ {C,D})) ∧ nullity (center U A) (C ∪ D) = 2 ∧
      overlap (center U A) C D = 0

def PreserveMany (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ p u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (K : Set (Set E × Set E))
      (Z : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
      Disjoint (⋃₀ P) Z → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 t) →
      h ≤ nullity (center U (⋃₀ P)) Z →
      ∃ S ⊆ Z, u ≤ nullity (center U (⋃₀ P)) S ∧
        ∀ q ∈ K, PairTest (center U S) (⋃₀ P) q.1 q.2 b

end

section

variable {E : Type}

/-- Coordinates outside Y in its span, with independent images on
each endpoint after quotienting out all the other summands. -/
structure PairColumns (U : Space 𝕜 E) (Y C D L : Set E) : Prop where
  off : Disjoint Y L
  span : L ⊆ hull U Y
  first : rk (center U (Y \ C)) L = L.ncard
  last : rk (center U (Y \ D)) L = L.ncard

def MakeLink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (C D : Set E) (k : ℕ),
    Direct U P → (C,D) ∈ tests P → PairTest U (⋃₀ P) C D k →
    ∃ J : Set E, Disjoint (⋃₀ P) J ∧ k ≤ nullity (center U (⋃₀ P)) J ∧
      rk (center U ((⋃₀ P) \ C)) J = J.ncard ∧ rk (center U ((⋃₀ P) \ D)) J = J.ncard

def ChooseColumns (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (Y C D J : Set E) (c : ℕ),
    Disjoint Y J → c ≤ nullity (center U Y) J →
    rk (center U (Y \ C)) J = J.ncard → rk (center U (Y \ D)) J = J.ncard →
    ∃ B ⊆ J, ∃ L ⊆ J, overlap U B Y = 0 ∧ L.ncard = c ∧
      PairColumns (center U B) Y C D L

def KeepColumns (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (B : Set E),
    Direct U P → overlap U B (⋃₀ P) = 0 →
    Direct (center U B) P ∧ ∀ C D L : Set E,
      PairColumns U (⋃₀ P) C D L → PairColumns (center U B) (⋃₀ P) C D L

structure Assigned (U : Space 𝕜 E) (Y : Set E) (K : Set (Set E × Set E))
    (L : Set E × Set E → Set E) (c : ℕ) : Prop where
  cols : ∀ q ∈ K, PairColumns U Y q.1 q.2 (L q)
  size : ∀ q ∈ K, (L q).ncard = c
  apart : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → Disjoint (L p) (L q)

def AssignPairs (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n c p s : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (K : Set (Set E × Set E))
      (D : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
      D.ncard ≤ s → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 h) →
      ∃ B L, overlap U B (⋃₀ P) = 0 ∧ Assigned (center U B) (⋃₀ P) K L c ∧
        ∀ q ∈ K, Disjoint (L q) D

def AllPairs (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n c m : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space 𝕜 E) (L : Set E × Set E → Set E), OmitBoth n V ∧ Direct V P ∧ Assigned V (⋃₀ P) (tests P) L c

end

section

namespace Protect

variable {E : Type} [Fintype E]

/-- Pinning labels increases nullity by at most the number of pins. -/
theorem pin_nullity (U : Space 𝕜 E) (A Z : Set E) :
    nullity U Z ≤ nullity (center U A) Z ∧
    nullity (center U A) Z ≤ nullity U Z + A.ncard := by
  have lo := Linking.mono U (show Z ⊆ Z ∪ A from Set.subset_union_left)
  have pin := Outside.pin_rank U A Z
  have hi := Capacity.subadd U Z A
  have size := Capacity.card U A
  unfold nullity
  omega

/-- Apply bundle extraction in a restriction. The padded positions are
free, so none can belong to one of the resulting strands. -/
theorem extract_inside [Fintype 𝕜] {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    ∃ a : ℕ, ∀ {E : Type} [Fintype E] (V : Space 𝕜 E) (Z : Set E),
      OmitBoth n V → a ≤ nullity V Z →
      ∃ P : Set (Set E), P.ncard = d ∧ Bundle V P ∧ ⋃₀ P ⊆ Z := by
  obtain ⟨a,_,extract⟩ := bundleExtraction (𝕜 := 𝕜) n d hn (by omega)
  refine ⟨a,?_⟩
  intro E _ V Z excluded big
  have same : nullity (free V Zᶜ) Z = nullity V Z := by
    rw [nullity,freeRank,Set.sdiff_eq,compl_compl,Set.inter_self,
      Set.inter_compl_self,Set.ncard_empty,add_zero]
    rfl
  have high := (big.trans_eq same.symm).trans
    (nullity_mono (free V Zᶜ) (Set.subset_univ Z))
  obtain ⟨P,size,p⟩ := extract _ (paddedExclusion n V Zᶜ excluded).2 high
  have many := hd.trans_eq size.symm
  exact ⟨P,size,Series.lift p many,fun i hi ↦ not_not.mp
    (Set.disjoint_left.mp (Series.avoid p many) hi)⟩

end Protect

theorem preserveOne_of_shrink [Fintype 𝕜] (shrinkBase : TestShrink 𝕜) : PreserveOne 𝕜 := by
  intro n b hn hb
  obtain ⟨t,high,strands⟩ := wholeStrands (𝕜 := 𝕜) n b hn hb
  refine ⟨t+2,by omega,?_⟩
  intro u hu
  obtain ⟨r,large,take⟩ := strands (u+1) (by omega)
  obtain ⟨a,extract⟩ := Protect.extract_inside (𝕜 := 𝕜) hn (show 3 ≤ r by omega)
  refine ⟨max u (a + 2*t),le_max_left _ _,?_⟩
  intro E _ U C D Z excluded sep off small con many
  obtain ⟨X,xc,Y,yd,I,_,sx,sy,link,same⟩ := shrinkBase U C D t sep small con
  let V := center U I
  have big : a ≤ nullity V Z := by
    rw [← same] at many
    have count := Set.ncard_union_le X Y
    have loss := (Protect.pin_nullity (center U I) (X ∪ Y) Z).2
    unfold V
    omega
  have exc : OmitBoth n V := (paddedExclusion n U I excluded).1
  obtain ⟨P,size,p,sub⟩ := extract V Z exc big
  have dis := off.mono (Set.union_subset_union xc yd) sub
  obtain ⟨Q,qp,num,keep⟩ := take V X Y P exc (sep.mono xc yd) link p dis size.ge
  refine ⟨⋃₀ Q,(Set.sUnion_mono qp).trans sub,?_,?_⟩
  · have enough := (p.subset qp).size
    rw [num] at enough
    rw [← same]
    have lower := (Protect.pin_nullity V (X ∪ Y) (⋃₀ Q)).1
    exact (Nat.le_of_succ_le_succ enough).trans lower
  unfold V at keep
  rw [← center_union,Set.union_comm,center_union] at keep
  exact keep.unpin.mono xc yd

end

section

namespace Reserve

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {J C X : Set E}

/-- Independent labels on both sides of the contraction of J keep J independent. -/
theorem ind (hj : rk U J = J.ncard) (a : rk U C = C.ncard)
    (b : rk (center U J) C = C.ncard) : rk (center U C) J = J.ncard := by
  have left := Outside.pin_rank U C J
  rw [Set.union_comm] at left
  have right := Outside.pin_rank U J C
  omega

theorem skew (hj : rk U J = J.ncard) (a : rk U (X ∪ C) = (X ∪ C).ncard)
    (b : rk (center U J) (X ∪ C) = (X ∪ C).ncard) :
    rk (center U C) (X ∪ J) = rk (center U C) X + J.ncard := by
  have left := Outside.pin_rank U C (X ∪ J)
  rw [Set.union_right_comm] at left
  have right := Outside.pin_rank U J (X ∪ C)
  have := Outside.pin_rank U C X
  omega

theorem twice (U : Space 𝕜 E) (C J X : Set E) :
    rk (center (center U C) J) X + rk (center U J) C = rk (center U J) (X ∪ C) := by
  have a := Outside.pin_rank (center U C) J X
  have b := Outside.pin_rank U C (X ∪ J)
  have c := Outside.pin_rank U C J
  have d := Outside.pin_rank U J C
  have e := Outside.pin_rank U J (X ∪ C)
  rw [Set.union_right_comm] at b
  rw [Set.union_comm] at c
  omega

end Reserve

theorem keepLink : KeepLink 𝕜 := by
  intro E _ U S T J k dis ind link cap
  let L := center U J
  have ls : rk L S = S.ncard := by
    have := Capacity.sub_ind ind (Set.subset_union_left (s := S) (t := T))
    have eq := Outside.pin_rank U J S
    rw [link.left,link.ind] at eq
    exact (Nat.add_right_cancel eq).trans this
  have lt : rk L T = T.ncard := by
    have := Capacity.sub_ind ind (Set.subset_union_right (s := S) (t := T))
    have eq := Outside.pin_rank U J T
    rw [link.right,link.ind] at eq
    exact (Nat.add_right_cancel eq).trans this
  obtain ⟨A,asub,ta,afull,aadd⟩ := rank_extend L T S
  obtain ⟨B,bsub,sb,bfull,badd⟩ := rank_extend L S T
  rw [Set.union_comm T S] at afull
  have ia : rk L (T ∪ A) = (T ∪ A).ncard := by rw [aadd,lt,Set.ncard_union_eq ta]
  have ib : rk L (S ∪ B) = (S ∪ B).ncard := by rw [badd,ls,Set.ncard_union_eq sb]
  let C := A ∪ B
  have cl : rk L C = C.ncard :=
    Capacity.sub_ind ib (Set.union_subset_union asub (Set.Subset.refl _))
  have cu : rk U C = C.ncard := Capacity.sub_ind ind (Set.union_subset_union asub bsub)
  have xc : (S \ A) ∪ C = S ∪ B := by
    rw [show C = A ∪ B from rfl,← Set.union_assoc,Set.sdiff_union_of_subset asub]
  have yc : (T \ B) ∪ C = T ∪ A := by
    rw [show C = A ∪ B from rfl,Set.union_comm A B,← Set.union_assoc,Set.sdiff_union_of_subset bsub]
  have xy : ((S \ A) ∪ (T \ B)) ∪ C = S ∪ T := by
    ext i
    have a := @asub i
    have b := @bsub i
    simp only [C,Set.mem_union,Set.mem_sdiff]
    tauto
  have link' : LinkingSet (center U C) (S \ A) (T \ B) J := by
    refine ⟨link.off.mono_left (Set.union_subset_union Set.sdiff_subset Set.sdiff_subset),
      Reserve.ind link.ind cu cl,Reserve.skew link.ind ?_ ?_,Reserve.skew link.ind ?_ ?_⟩
    · rw [xc]
      exact Capacity.sub_ind ind (Set.union_subset_union (Set.Subset.refl _) bsub)
    · rw [xc]
      exact ib
    · rw [yc,Set.union_comm T A]
      exact Capacity.sub_ind ind (Set.union_subset_union asub (Set.Subset.refl _))
    · rw [yc]
      exact ia
  change rk L S + rk L T - rk L (S ∪ T) = k at cap
  have cx := Set.ncard_inter_add_ncard_sdiff_eq_ncard S A
  have cy := Set.ncard_inter_add_ncard_sdiff_eq_ncard T B
  rw [Set.inter_eq_right.mpr asub] at cx
  rw [Set.inter_eq_right.mpr bsub] at cy
  have cap' : capacity (center U C) (S \ A) (T \ B) J = k := by
    have x := Reserve.twice U C J (S \ A)
    have y := Reserve.twice U C J (T \ B)
    have z := Reserve.twice U C J ((S \ A) ∪ (T \ B))
    rw [xc,← show L = center U J from rfl,bfull] at x
    rw [yc,← show L = center U J from rfl,afull] at y
    rw [xy,← show L = center U J from rfl] at z
    have cc : C.ncard = A.ncard + B.ncard :=
      Set.ncard_union_eq ((dis.mono_left asub).mono_right bsub)
    unfold capacity overlap
    omega
  refine ⟨S \ A,Set.sdiff_subset,T \ B,Set.sdiff_subset,by omega,by omega,?_⟩
  rw [Set.sdiff_sdiff_cancel_left asub,Set.sdiff_sdiff_cancel_left bsub]
  exact ⟨link',cap',cap' ▸ connects_capacity (center U C) (S \ A) (T \ B) J⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem exactLink : ExactLink 𝕜 := by
  intro E _ U S T k sep low high
  obtain ⟨J,link,big⟩ := maximumLink U S T k sep high
  let choices := {H : Set E | H ⊆ J ∧ k ≤ capacity U S T H}
  obtain ⟨H,⟨sub,enough⟩,best⟩ :=
    Set.exists_min_image choices Set.ncard choices.toFinite ⟨J,Set.Subset.rfl,big⟩
  have good := link.subset sub
  refine ⟨H,good,le_antisymm ?_ enough⟩
  rw [good.formula]
  rcases H.eq_empty_or_nonempty with empty|⟨e,he⟩
  · rw [empty]
    simpa [nullity] using low
  let L := H \ {e}
  have lt : L.ncard < H.ncard :=
    Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun h ↦ (h he).2 rfl⟩
  have sl : L ⊆ H := Set.sdiff_subset
  have small : capacity U S T L < k :=
    lt_of_not_ge fun h ↦ lt.not_ge (best L ⟨sl.trans sub,h⟩)
  rw [(good.subset sl).formula] at small
  have cover : H ⊆ insert e L := by
    intro i hi
    by_cases eq : i = e
    · exact .inl eq
    exact .inr ⟨hi,eq⟩
  have count := (Set.ncard_le_ncard cover).trans (Set.ncard_insert_le _ _)
  have rank := Linking.mono (center U (S ∪ T)) sl
  unfold nullity at *
  omega

theorem pinShrink : PinShrink 𝕜 := by
  intro E _ U S T k sep ind high
  have low : overlap U S T ≤ k := by
    have := Capacity.card U S
    have := Capacity.card U T
    rw [Set.ncard_union_eq sep] at ind
    unfold overlap
    omega
  obtain ⟨J,link,eq⟩ := exactLink U S T k sep low high
  exact ⟨J,link,eq,keepLink U S T J k sep ind link eq⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {C D B : Set E}

/-- A separating cut on the retained labels can be repaired by moving
each omitted terminal to its own side at cost at most one. -/
private theorem retain {t : ℕ} (off : Disjoint C D) (small : ((C ∪ D) \ B).ncard ≤ 2)
    (link : Connects U C D (t+2)) : Connects U (C ∩ B) (D ∩ B) t := by
  intro S left right
  have first : C ⊆ (S ∪ (C \ B)) \ (D \ B) := by
    intro x xc
    refine ⟨?_,fun xd ↦ Set.disjoint_left.mp off xc xd.1⟩
    by_cases xb : x ∈ B
    · exact .inl (left ⟨xc,xb⟩)
    exact .inr ⟨xc,xb⟩
  have second : Disjoint ((S ∪ (C \ B)) \ (D \ B)) D := by
    apply Set.disjoint_left.mpr
    rintro x ⟨(xs|xc),out⟩ xd
    · by_cases xb : x ∈ B
      · exact Set.disjoint_left.mp right xs ⟨xd,xb⟩
      exact out ⟨xd,xb⟩
    exact Set.disjoint_left.mp off xc.1 xd
  have eq : (C ∪ D) \ B = (C \ B) ∪ (D \ B) := by
    ext i
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [eq,Set.ncard_union_eq (off.mono Set.sdiff_subset Set.sdiff_subset)] at small
  have := link _ first second
  have := cutOrder_diff_le U (S ∪ (C \ B)) (D \ B)
  have := cutOrder_union_le U S (C \ B)
  have := Grid.Many.order_le U (C \ B)
  have := Grid.Many.order_le U (D \ B)
  omega

theorem center_eq_of_rank (sub : B ⊆ C) (eq : rk U B = rk U C) :
    center U B = center U C := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    exact ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,sub i.property⟩)⟩
  have h := Padded.dimension U C
  rw [← eq,← Padded.dimension U B] at h
  exact Nat.add_left_cancel h

theorem testShrink : TestShrink 𝕜 := by
  intro E _ U C D t off low link
  obtain ⟨B,sub,_,span,ind⟩ := rank_extend U ∅ (C ∪ D)
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  have few : ((C ∪ D) \ B).ncard ≤ 2 := by
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (C ∪ D) B
    rw [Set.inter_eq_right.mpr sub] at count
    unfold nullity at low
    omega
  have union : C ∩ B ∪ D ∩ B = B := by
    rw [← Set.union_inter_distrib_right,Set.inter_eq_right.mpr sub]
  obtain ⟨_,_,_,X,x,Y,y,xn,yn,_,_,kept⟩ := pinShrink U (C ∩ B) (D ∩ B) t
    (off.mono Set.inter_subset_left Set.inter_subset_left) (by rwa [union])
    (retain off few link)
  let I := ((C ∩ B) \ X) ∪ ((D ∩ B) \ Y)
  have pins : I ∪ (X ∪ Y) = B := by
    unfold I
    rw [Set.union_union_union_comm,Set.sdiff_union_of_subset x,Set.sdiff_union_of_subset y,union]
  have inside : I ⊆ C ∪ D := Set.subset_union_left.trans (pins.subset.trans sub)
  refine ⟨X,x.trans Set.inter_subset_left,Y,y.trans Set.inter_subset_left,
    I,inside,xn,yn,kept,?_⟩
  rw [← center_union,pins]
  exact center_eq_of_rank sub span

end

section

theorem preserveOne [Fintype 𝕜] : PreserveOne 𝕜 := preserveOne_of_shrink testShrink

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S Z Y C D : Set E} {b : ℕ}

theorem PairTest.fewer (link : PairTest (center U Z) Y C D b) (sub : S ⊆ Z) :
    PairTest (center U S) Y C D b := by
  unfold PairTest at *
  rw [← center_union] at link ⊢
  exact link.fewer (Set.union_subset_union_left _ sub)

theorem preserveMany_of_test [Fintype 𝕜] (test : TestPair 𝕜) : PreserveMany 𝕜 := by
  intro n b hn hb
  obtain ⟨t,high,step⟩ := preserveOne (𝕜 := 𝕜) n b hn hb
  refine ⟨t,high,?_⟩
  intro p u hu
  induction p with
  | zero =>
    refine ⟨u,le_rfl,?_⟩
    intro E _ U P K Z _ _ _ size _ _ many
    have empty : ¬ K.Nonempty := fun ne ↦ ((Set.ncard_pos K.toFinite).mpr ne).ne' size
    exact ⟨Z,Set.Subset.rfl,many,fun q mem ↦ (empty ⟨q,mem⟩).elim⟩
  | succ p ih =>
    obtain ⟨v,uv,rest⟩ := ih
    obtain ⟨h,vh,one⟩ := step v (hu.trans uv)
    refine ⟨h,uv.trans vh,?_⟩
    intro E _ U P K Z excluded direct sub size off linked many
    obtain ⟨q,mem⟩ := (Set.ncard_pos K.toFinite).mp (show 0 < K.ncard by omega)
    have pair := sub mem
    let A := (⋃₀ P) \ (q.1 ∪ q.2)
    have inside : q.1 ∪ q.2 ⊆ ⋃₀ P :=
      Set.union_subset (Set.subset_sUnion_of_mem pair.1) (Set.subset_sUnion_of_mem pair.2.1)
    have all : center (center U A) (q.1 ∪ q.2) = center U (⋃₀ P) := by
      rw [← center_union,Set.sdiff_union_of_subset inside]
    have low : nullity (center U A) (q.1 ∪ q.2) = 2 :=
      (test U P q.1 q.2 direct pair).2.1
    obtain ⟨R,rz,big,first⟩ := one (center U A) q.1 q.2 Z
      (paddedExclusion n U A excluded).1 (direct.apart _ pair.1 _ pair.2.1 pair.2.2)
      (off.mono_left inside) low.le (linked q mem) (by rwa [all])
    rw [all] at big
    have firstTest : PairTest (center U R) (⋃₀ P) q.1 q.2 b := by
      change Connects (center (center U R) A) q.1 q.2 b
      rwa [← center_union,Set.union_comm,center_union]
    have count : (K \ {q}).ncard = p := by
      rw [Set.ncard_sdiff_singleton_of_mem mem,size]
      omega
    obtain ⟨S,sr,large,keep⟩ := rest U P (K \ {q}) R excluded direct
      (Set.sdiff_subset.trans sub) count (off.mono_right rz) (fun i hi ↦ linked i hi.1) big
    refine ⟨S,sr.trans rz,large,?_⟩
    intro i hi
    by_cases eq : i = q
    · subst i
      exact firstTest.fewer sr
    exact keep i ⟨hi,eq⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
