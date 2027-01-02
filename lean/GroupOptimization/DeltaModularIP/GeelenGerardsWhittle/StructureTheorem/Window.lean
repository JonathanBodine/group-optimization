import GroupOptimization.DeltaModularIP.GeelenGerardsWhittle.StructureTheorem.LinkedBundle

noncomputable section

/- The argument follows GGW (2007), Theorems 1.1 and 2.2.
All contractions are given by setting coordinates to zero. A restriction
can retain discarded positions as loops, or as free coordinates in the
dual. The two exclusions below are expressed by equality of projection
ranks with a binary representation of the grid.

The reduction to fully linked sets comes first. The density estimate
and the extraction of bundles give the inputs for the linking argument.
The last two steps are the selection of skew circuits and the density
contradiction from the two possible types of incidences. -/

namespace GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW

open Binary Module Function
open scoped Classical

variable {𝕜 : Type} [Field 𝕜]

open Finset Matrix
open Grid (FullyLinked)
open Grid (FullyLinked)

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

variable [Fintype 𝕜]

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

variable [Fintype 𝕜]

variable {E : Type} {P : Set (Set E)} {C D : Set E}

theorem Pieces.omit_pair (p : Pieces P) (c : C ∈ P) (d : D ∈ P) :
    (⋃₀ P) \ (C ∪ D) = ⋃₀ (P \ {C,D}) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro i ⟨⟨S,s,hi⟩,off⟩
    refine ⟨S,⟨s,?_⟩,hi⟩
    rintro (rfl|rfl)
    · exact off (.inl hi)
    exact off (.inr hi)
  rintro i ⟨S,⟨s,ne⟩,hi⟩
  refine ⟨⟨S,s,hi⟩,?_⟩
  rintro (ic|id)
  · exact Set.disjoint_left.mp (p.apart S s C c (fun eq ↦ ne (.inl eq))) hi ic
  exact Set.disjoint_left.mp (p.apart S s D d (fun eq ↦ ne (.inr eq))) hi id

theorem testPair : TestPair 𝕜 := by
  rintro E _ U P C D dir ⟨c,d,ne⟩
  change C ∈ P at c
  change D ∈ P at d
  change C ≠ D at ne
  have removed := dir.toPieces.omit_pair c d
  have pair := (pinDirect U P dir).2 (P \ {C,D}) Set.sdiff_subset
  have sub : ({C,D} : Set (Set E)) ⊆ P :=
    Set.insert_subset c (Set.singleton_subset_iff.mpr d)
  rw [Set.sdiff_sdiff_cancel_left sub,← removed] at pair
  have left : C ∈ ({C,D} : Set (Set E)) := .inl rfl
  have right : D ∈ ({C,D} : Set (Set E)) := .inr rfl
  have eq : ({C,D} : Set (Set E)) \ {C} = {D} := by
    ext S
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  have skew := pair.skew C left
  rw [eq,Set.sUnion_singleton] at skew
  refine ⟨removed,?_,skew⟩
  rw [nullity,Set.ncard_union_eq (dir.apart C c D d ne),
    (overlap_zero_iff _ _ _).mp skew,(pair.circuit C left).card_eq,
    (pair.circuit D right).card_eq]
  omega

theorem makeLink : MakeLink 𝕜 := by
  intro E _ U P C D k dir pair test
  let A := (⋃₀ P) \ (C ∪ D)
  have c : C ∈ P := pair.1
  have d : D ∈ P := pair.2.1
  have dis := dir.apart C c D d pair.2.2
  have incl : C ∪ D ⊆ ⋃₀ P :=
    Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d)
  have total : A ∪ (C ∪ D) = ⋃₀ P := Set.sdiff_union_of_subset incl
  obtain ⟨J,link,capacity⟩ := maximumLink (center U A) C D k dis test
  have skew : overlap (center U A) C D = 0 := (testPair U P C D dir pair).2.2
  rw [link.formula,skew,zero_add,← center_union,total] at capacity
  refine ⟨J,?_,capacity,?_,?_⟩
  · have avoid : Disjoint A J := by
      apply Set.disjoint_left.mpr
      intro i ha hj
      have one := Capacity.sub_ind link.ind (Set.singleton_subset_iff.mpr hj)
      have zero := Outside.pin_rank U A {i}
      rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr ha)] at zero
      rw [Set.ncard_singleton] at one
      omega
    exact total ▸ Set.disjoint_union_left.mpr ⟨avoid,link.off⟩
  · have eq : (⋃₀ P) \ C = A ∪ D := by
      ext i
      have inside : i ∈ D → i ∈ ⋃₀ P := fun hi ↦ Set.subset_sUnion_of_mem d hi
      have no : i ∈ D → i ∉ C := fun hi ↦ Set.disjoint_right.mp dis hi
      simp only [A,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [eq,center_union]
    have pin := Outside.pin_rank (center U A) D J
    rw [Set.union_comm,link.right,add_comm] at pin
    exact Nat.add_left_cancel pin
  · have eq : (⋃₀ P) \ D = A ∪ C := by
      ext i
      have inside : i ∈ C → i ∈ ⋃₀ P := fun hi ↦ Set.subset_sUnion_of_mem c hi
      have no : i ∈ C → i ∉ D := fun hi ↦ Set.disjoint_left.mp dis hi
      simp only [A,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [eq,center_union]
    have pin := Outside.pin_rank (center U A) C J
    rw [Set.union_comm,link.left,add_comm] at pin
    exact Nat.add_left_cancel pin

end

section

namespace ColumnChoice

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {B L J : Set E}

theorem independent (ind : rk U J = J.ncard) (sub : B ⊆ J) (inc : L ⊆ J \ B) :
    rk (center U B) L = L.ncard := by
  have dis : Disjoint L B := Set.disjoint_left.mpr fun _ h ↦ (inc h).2
  have joint := Capacity.sub_ind ind (Set.union_subset (inc.trans Set.sdiff_subset) sub)
  rw [Set.ncard_union_eq dis,← Outside.pin_rank,Capacity.sub_ind ind sub] at joint
  exact Nat.add_right_cancel joint

end ColumnChoice

variable [Fintype 𝕜]

theorem chooseColumns : ChooseColumns 𝕜 := by
  intro E _ U Y C D J c off many first last
  obtain ⟨B,sub,_,span,add⟩ := rank_extend U Y J
  have skew : overlap U B Y = 0 := by
    rw [overlap_comm,overlap_zero_iff]
    have := Capacity.card U B
    have := Capacity.subadd U Y B
    omega
  have enough : c ≤ (J \ B).ncard := by
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard J B
    rw [Set.inter_eq_right.mpr sub] at count
    have rank := Outside.pin_rank U Y J
    rw [Set.union_comm] at rank
    unfold nullity at many
    omega
  obtain ⟨L,inc,size⟩ := Set.exists_subset_card_eq enough
  have lj := inc.trans Set.sdiff_subset
  refine ⟨B,sub,L,lj,skew,size,off.mono_right lj,?_,?_,?_⟩
  · rw [hull_center]
    intro i hi
    change rk U (insert i (Y ∪ B)) = rk U (Y ∪ B)
    have inside : insert i (Y ∪ B) ⊆ Y ∪ J :=
      Set.insert_subset (.inr (lj hi)) (Set.union_subset_union_right _ sub)
    exact le_antisymm ((Linking.mono U inside).trans_eq span.symm)
      (Linking.mono U (Set.subset_insert _ _))
  · rw [← center_union,Set.union_comm B,center_union]
    exact ColumnChoice.independent first sub inc
  · rw [← center_union,Set.union_comm B,center_union]
    exact ColumnChoice.independent last sub inc

end

section

namespace ColumnChoice

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {Y B S L : Set E}

theorem keep (skew : overlap U B Y = 0) (sub : S ⊆ hull U Y) :
    rk (center U B) S = rk U S := by
  have zero : overlap U (hull U Y) B = 0 := by
    have lo := Linking.mono U (Set.union_subset_union_left B (sub_hull U Y))
    rw [overlap_comm,overlap_zero_iff] at skew
    rw [overlap,rank_hull]
    exact Nat.sub_eq_zero_of_le (skew.symm.trans_le lo)
  have localZero := Nat.eq_zero_of_le_zero ((overlap_mono U sub Set.Subset.rfl).trans_eq zero)
  have eq := (overlap_zero_iff _ _ _).mp localZero
  rw [← Outside.pin_rank] at eq
  exact Nat.add_right_cancel eq

theorem quotient (skew : overlap U B Y = 0) (span : L ⊆ hull U Y) (sub : S ⊆ Y) :
    rk (center (center U B) S) L = rk (center U S) L := by
  have ss := sub.trans (sub_hull U Y)
  have before := Outside.pin_rank U S L
  have after := Outside.pin_rank (center U B) S L
  rw [keep skew ss,keep skew (Set.union_subset span ss)] at after
  exact Nat.add_right_cancel (after.trans before.symm)

end ColumnChoice

variable [Fintype 𝕜]

theorem keepColumns : KeepColumns 𝕜 := by
  intro E _ U P B dir skew
  have rank {S : Set E} (sub : S ⊆ ⋃₀ P) : rk (center U B) S = rk U S :=
    ColumnChoice.keep skew (sub.trans (sub_hull U _))
  constructor
  · refine ⟨dir.toPieces,?_,?_⟩
    · intro C c
      have inc := Set.subset_sUnion_of_mem c
      refine ⟨(rank inc).trans_lt (dir.circuit C c).dep,fun S ss ↦ ?_⟩
      exact (rank (ss.1.trans inc)).trans ((dir.circuit C c).minimal S ss)
    intro C c
    have left := Set.subset_sUnion_of_mem c
    have right : ⋃₀ (P \ {C}) ⊆ ⋃₀ P := Set.sUnion_mono Set.sdiff_subset
    rw [overlap, rank left, rank right, rank (Set.union_subset left right)]
    exact dir.skew C c
  intro C D L pair
  refine ⟨pair.off,?_,?_,?_⟩
  · rw [hull_center]
    exact pair.span.trans (hull_mono U Set.subset_union_left)
  · exact (ColumnChoice.quotient skew pair.span Set.sdiff_subset).trans pair.first
  · exact (ColumnChoice.quotient skew pair.span Set.sdiff_subset).trans pair.last

end

/- GGW (2007), §5 and Lemma 6.1. The entries on the final terminal
set specify a row type. Rows of the same type have identical entries
on each subsequent strand. -/

section

variable [Fintype 𝕜]

variable {E : Type}

def Axes (U : Space 𝕜 E) (B : Set E) (w : E → (E → 𝕜)) : Prop :=
  ∀ r ∈ B, w r ∈ U ∧ ∀ i ∈ B, w r i = if i = r then 1 else 0

abbrev RowType (𝕜 : Type) [Fintype 𝕜] (t : ℕ) := Fin (Fintype.card 𝕜 ^ t)

structure RowTable [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → (E → 𝕜)) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜) : Prop
    extends BasisOrder U X Y P t f where
  axes : Axes U (X ∪ ordinary X Y P) w
  tag : ∀ r ∈ ordinary X Y P, ∀ s ∈ ordinary X Y P,
    z r = z s ↔ ∀ i ∈ Y, w r i = w s i
  entry : ∀ r ∈ ordinary X Y P, ∀ e ∈ ⋃₀ P,
    w r e = if f r < f e then H e (z r) else 0

def ReadRows (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) (f : E → ℕ),
    BasisOrder U X Y P t f →
    ∃ w z H, RowTable U X Y P t f w z H

end

section

variable [Fintype 𝕜]

variable {E : Type}

def region (f : E → ℕ) (a b : ℕ) := {e | a ≤ f e ∧ f e < b}

def Slots (P : Set (Set E)) (f : E → ℕ) (g : ℕ → ℕ) (l : ℕ) :=
  StrictMono g ∧ ∀ i < l, ∃ C ∈ P, C ⊆ region f (g i) (g (i+1))

def palette {t : ℕ} (R : Set E) (f : E → ℕ) (z : E → RowType 𝕜 t) (a b : ℕ) :=
  z '' (R ∩ region f a b)

def BroadSlots : Prop :=
  ∀ t l : ℕ, ∃ k : ℕ, ∀ {E : Type} [Fintype E] (P : Set (Set E)) (f : E → ℕ),
    Pieces P → Set.InjOn f (⋃₀ P) →
    (∀ i, (straddling P {e | f e < i}).ncard ≤ t+1) →
    k ≤ P.ncard → ∃ g, Slots P f g l

def SamePalette (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ t l : ℕ, ∃ k : ℕ, ∀ {E : Type} (P : Set (Set E)) (R : Set E)
    (f : E → ℕ) (z : E → RowType 𝕜 t) (g : ℕ → ℕ),
    Slots P f g k → ∃ g' Z, Slots P f g' l ∧
      ∀ i < l, palette R f z (g' i) (g' (i+1)) = Z

end

section

variable [Fintype 𝕜]

variable {E : Type} {t : ℕ}

/-- W are the rows in the chosen interval. The extra strand before W
witnesses zero sums on these rows. -/
structure Window (P Q : Set (Set E)) (R W : Set E) (f : E → ℕ)
    (z : E → RowType 𝕜 t) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ) : Prop where
  sub : Q ⊆ P
  rows : W ⊆ R
  types : z '' W = Z
  early : ∃ C ∈ P, ∀ r ∈ W, ∀ e ∈ C, f e < f r
  before : ∀ r ∈ R, r ∉ W →
    (∀ e ∈ ⋃₀ Q, f r < f e) ∨ (∀ e ∈ ⋃₀ Q, f e < f r)
  inj : Set.InjOn σ Q
  order : ∀ C ∈ Q, ∀ D ∈ Q, σ C < σ D → ∀ e ∈ C, ∀ i ∈ D, f e < f i
  gap : ∀ C ∈ Q, ∀ a ∈ Z, ∃ r ∈ W, z r = a ∧
    ∀ D ∈ Q, ∀ e ∈ D, (f r < f e ↔ σ C ≤ σ D)

def ChooseWindow (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ t l : ℕ, 1 ≤ l → ∃ k : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ)
      (z : E → RowType 𝕜 t), BasisOrder U X Y P t f → k ≤ P.ncard →
      ∃ Q W Z σ, Q.ncard = l ∧ Window P Q (ordinary X Y P) W f z Z σ

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {B : Set E} {w : E → (E → 𝕜)}

theorem IsBasis.unique (h : IsBasis U B) {x y : E → 𝕜} (hx : x ∈ U) (hy : y ∈ U)
    (same : ∀ i ∈ B, x i = y i) : x = y := by
  have pin : x - y ∈ center U B := by
    refine ⟨U.sub_mem hx hy,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact sub_eq_zero.mpr (same i i.property)
  funext e
  have mem : e ∈ hull U B := by
    have top : rk U B = rk U Set.univ := h.2
    exact le_antisymm ((Linking.mono U (Set.subset_univ (insert e B))).trans_eq top.symm)
      (Linking.mono U (Set.subset_insert e B))
  exact sub_eq_zero.mp ((mem_hull U B e).mp mem _ pin)

theorem IsBasis.axes (h : IsBasis U B) : ∃ w, Axes U B w := by
  have full : project U B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact h.1
  have lift (r : E) : ∃ x ∈ U, restrictCoords 𝕜 B x =
      fun i ↦ if i.val = r then 1 else 0 :=
    mem_project.mp (full.ge Submodule.mem_top)
  choose w mem eval using lift
  exact ⟨w,fun r _ ↦ ⟨mem r,fun i hi ↦ congrFun (eval r) ⟨i,hi⟩⟩⟩

theorem IsBasis.expand (h : IsBasis U B) (axes : Axes U B w) {x : E → 𝕜} (hx : x ∈ U) :
    x = ∑ r ∈ B.toFinset, x r • w r := by
  apply h.unique hx (U.sum_mem fun r hr ↦ U.smul_mem _ (axes r (Set.mem_toFinset.mp hr)).1)
  intro i hi
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  · simp [Pi.smul_apply,(axes i hi).2 i hi]
  intro r hr diff
  rw [Pi.smul_apply,(axes r (Set.mem_toFinset.mp hr)).2 i hi,ite_eq_right diff.symm,smul_zero]

variable [Fintype 𝕜]

omit [Fintype 𝕜] in
theorem Axes.zero_of_hull (axes : Axes U B w) {S : Set E} {r e : E}
    (hr : r ∈ B) (sub : S ⊆ B) (off : r ∉ S) (mem : e ∈ hull U S) : w r e = 0 := by
  apply (mem_hull U S e).mp mem
  refine ⟨(axes r hr).1,LinearMap.mem_ker.mpr ?_⟩
  funext i
  change w r i = 0
  rw [(axes r hr).2 i (sub i.property),ite_eq_right (show i.val ≠ r from fun eq ↦ off (eq ▸ i.property))]

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y : Set E} {P : Set (Set E)}
    {t : ℕ} {w v : E → (E → 𝕜)} {r s e : E} {f : E → ℕ}

namespace Rows

omit [Fintype 𝕜] in
/-- Two ordinary rows agreeing on the last terminal have identical
differences from their corresponding axes in the last basis. -/
theorem difference (b : BasisOrder U X Y P t f)
    (a : Axes U (X ∪ ordinary X Y P) w) (c : Axes U (Y ∪ ordinary X Y P) v)
    (hr : r ∈ ordinary X Y P) (hs : s ∈ ordinary X Y P)
    (agree : ∀ i ∈ Y, w r i = w s i) : w r - v r = w s - v s := by
  have wr := a r (.inr hr)
  have ws := a s (.inr hs)
  have vr := c r (.inr hr)
  have vs := c s (.inr hs)
  apply b.last.unique (U.sub_mem wr.1 vr.1) (U.sub_mem ws.1 vs.1)
  rintro i (iy|io)
  · have nr : i ≠ r := fun eq ↦ hr (.inl (.inr (eq ▸ iy)))
    have ns : i ≠ s := fun eq ↦ hs (.inl (.inr (eq ▸ iy)))
    rw [Pi.sub_apply,Pi.sub_apply,agree i iy,vr.2 i (.inl iy),vs.2 i (.inl iy),
      ite_eq_right nr,ite_eq_right ns]
  rw [Pi.sub_apply,Pi.sub_apply,wr.2 i (.inr io),ws.2 i (.inr io),
    vr.2 i (.inr io),vs.2 i (.inr io),sub_self,sub_self]

theorem entry (b : BasisOrder U X Y P t f)
    (a : Axes U (X ∪ ordinary X Y P) w) (c : Axes U (Y ∪ ordinary X Y P) v)
    (hr : r ∈ ordinary X Y P) (he : e ∈ ⋃₀ P) :
    w r e = if f r < f e then (w r - v r) e else 0 := by
  have outside : e ∉ X ∪ Y := fun h ↦ Set.disjoint_left.mp b.off h he
  have regular : r ∉ X ∪ Y := fun h ↦ hr (.inl h)
  have ne : f r ≠ f e := by
    intro same
    have eq := b.inj regular outside same
    exact hr (.inr (eq.symm ▸ he))
  rcases lt_or_gt_of_ne ne with lt | gt
  · have after : e ∈ (prefixSet X Y f (f e))ᶜ :=
      fun h ↦ h.elim (fun x ↦ outside (.inl x)) (fun z ↦ (lt_irrefl _) z.2)
    have before : r ∈ prefixSet X Y f (f e) := .inr ⟨regular,lt⟩
    have mem := (spanPrefix U X Y P t f b (f e)).2 after
    have zero := c.zero_of_hull (.inr hr) (Set.union_subset_union_right _ Set.sdiff_subset)
      (fun h ↦ h.elim (fun y ↦ regular (.inr y)) (fun z ↦ z.2 before)) mem
    rw [ite_eq_left lt,Pi.sub_apply,zero,sub_zero]
  have before : e ∈ prefixSet X Y f (f r) := .inr ⟨outside,gt⟩
  have after : r ∉ prefixSet X Y f (f r) :=
    fun h ↦ h.elim (fun x ↦ regular (.inl x)) (fun z ↦ (lt_irrefl _) z.2)
  rw [ite_eq_right gt.not_gt]
  exact a.zero_of_hull (.inr hr) (Set.union_subset_union_right _ Set.inter_subset_left)
    (fun h ↦ h.elim (fun x ↦ regular (.inl x)) (fun z ↦ after z.2))
    ((spanPrefix U X Y P t f b (f r)).1 before)

end Rows

theorem readRows : ReadRows 𝕜 := by
  intro E _ U X Y P t f b
  obtain ⟨w,a⟩ := b.first.axes
  obtain ⟨v,c⟩ := b.last.axes
  let code : (Y → 𝕜) ≃ RowType 𝕜 t := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun,← Nat.card_eq_fintype_card (α := ↥Y),Nat.card_coe_set_eq,b.right])
  let z (r : E) := code (fun i ↦ w r i)
  let H (e : E) (q : RowType 𝕜 t) :=
    if h : ∃ r ∈ ordinary X Y P, z r = q then (w h.choose - v h.choose) e else 0
  have tag (r s : E) : z r = z s ↔ ∀ i ∈ Y, w r i = w s i := by
    unfold z
    rw [code.injective.eq_iff]
    exact ⟨fun eq i hi ↦ congrFun eq ⟨i,hi⟩,fun same ↦ funext fun i ↦ same i i.property⟩
  refine ⟨w,z,H,b,a,fun r _ s _ ↦ tag r s,?_⟩
  intro r hr e he
  have mem : H e (z r) = (w r - v r) e := by
    have ok : ∃ s ∈ ordinary X Y P, z s = z r := ⟨r,hr,rfl⟩
    unfold H
    rw [dite_eq_left ok,Rows.difference b a c ok.choose_spec.1 hr ((tag _ _).mp ok.choose_spec.2)]
  rw [Rows.entry b a c hr he,mem]

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {B D S : Set E} {w : E → (E → 𝕜)}

/-- Pinning a subset of a coordinate basis retains every other axis. -/
theorem Axes.retained (axes : Axes U B w) (basis : IsBasis U B) (sub : D ⊆ B) :
    IsBasis (center U D) (B \ D) ∧ Axes (center U D) (B \ D) w := by
  have pin := Outside.pin_rank U D (B \ D)
  rw [Set.union_comm,Set.union_sdiff_cancel sub] at pin
  have all := Outside.pin_rank U D Set.univ
  rw [Set.univ_union] at all
  have ind := Capacity.sub_ind basis.1 sub
  have span : rk U B = rk U Set.univ := basis.2
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard B D
  rw [Set.inter_eq_right.mpr sub] at count
  have := basis.1
  refine ⟨⟨by omega,by unfold Spans; omega⟩,?_⟩
  rintro r ⟨hr,off⟩
  refine ⟨⟨(axes r hr).1,LinearMap.mem_ker.mpr ?_⟩,fun i hi ↦ (axes r hr).2 i hi.1⟩
  funext i
  have ne : i.val ≠ r := fun eq ↦ off (eq ▸ i.property)
  exact ((axes r hr).2 i (sub i.property)).trans (ite_eq_right ne)

end

section

variable [Fintype 𝕜]

variable {E : Type} {P Q : Set (Set E)} {R W : Set E} {f g : E → ℕ}
    {t l : ℕ} {z : E → RowType 𝕜 t} {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ}

omit [Field 𝕜] in
theorem Window.subset {L : Set (Set E)} (h : Window P Q R W f z Z σ) (sub : L ⊆ Q) :
    Window P L R W f z Z σ := by
  refine ⟨sub.trans h.sub,h.rows,h.types,h.early,?_,h.inj.mono sub,
    fun C c D d ↦ h.order C (sub c) D (sub d),?_⟩
  · intro r hr miss
    exact (h.before r hr miss).imp (fun le e m ↦ le e (Set.sUnion_mono sub m))
      (fun le e m ↦ le e (Set.sUnion_mono sub m))
  intro C c a ha
  obtain ⟨r,hr,eq,atRow⟩ := h.gap C (sub c) a ha
  exact ⟨r,hr,eq,fun D d ↦ atRow D (sub d)⟩

namespace Selection

variable {u : ℕ → ℕ} {C : Fin l → Set E}

def run (R : Set E) (u : ℕ → ℕ) (l : ℕ) (f : E → ℕ) :=
  R ∩ region f (u 1) (u (2*l+1))

def AtSlots (C : Fin l → Set E) (f : E → ℕ) (u : ℕ → ℕ) :=
  ∀ i : Fin l, C i ⊆ region f (u (2*i.val+2)) (u (2*i.val+3))

theorem AtSlots.ordered (h : AtSlots C f u) (mono : StrictMono u)
    {i j : Fin l} (lt : i < j) {x y : E} (hx : x ∈ C i) (hy : y ∈ C j) :
    f x < f y :=
  (h i hx).2.trans_le ((mono.monotone (by omega : 2*i.val+3 ≤ 2*j.val+2)).trans (h j hy).1)

theorem AtSlots.inj (h : AtSlots C f u) (mono : StrictMono u) (ne : ∀ i, (C i).Nonempty) :
    Injective C := by
  intro i j eq
  obtain ⟨x,hx⟩ := ne i
  have hy : x ∈ C j := eq ▸ hx
  rcases lt_trichotomy i j with l|e|r
  · exact (lt_irrefl _ (h.ordered mono l hx hy)).elim
  · exact e
  exact (lt_irrefl _ (h.ordered mono r hy hx)).elim

theorem AtSlots.bound (h : AtSlots C f u) (mono : StrictMono u)
    {x : E} (hx : x ∈ ⋃₀ Set.range C) : x ∈ region f (u 1) (u (2*l+1)) := by
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hx
  exact ⟨(mono.monotone (by omega : 1 ≤ 2*i.val+2)).trans (h i hi).1,
    (h i hi).2.trans_le (mono.monotone (by omega))⟩

omit [Field 𝕜] in
theorem AtSlots.gap (h : AtSlots C f u) (mono : StrictMono u)
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z)
    (i : Fin l) {a : RowType 𝕜 t} (ha : a ∈ Z) :
    ∃ r ∈ run R u l f, z r = a ∧ ∀ j : Fin l, ∀ x ∈ C j, (f r < f x ↔ i ≤ j) := by
  rw [← colors (2*i.val+1) (by omega)] at ha
  obtain ⟨r,⟨rR,lo,hi⟩,code⟩ := ha
  have mem : r ∈ run R u l f := ⟨rR,(mono.monotone (by omega : 1 ≤ 2*i.val+1)).trans lo,
    hi.trans_le (mono.monotone (by omega))⟩
  refine ⟨r,mem,code,fun j x hx ↦ ⟨fun lt ↦ ?_,fun le ↦ ?_⟩⟩
  · by_contra! wrong
    have a := (h j hx).2
    have b : u (2*j.val+3) ≤ u (2*i.val+1) := mono.monotone (by omega)
    exact lt_irrefl _ (lt.trans (a.trans_le (b.trans lo)))
  · exact hi.trans_le ((mono.monotone (by omega : 2*i.val+1+1 ≤ 2*j.val+2)).trans (h j hx).1)

end Selection
end

section

variable [Fintype 𝕜]

namespace Selection

variable {E : Type} {P : Set (Set E)} {R : Set E} {u : ℕ → ℕ}
    {t l : ℕ} {z : E → RowType 𝕜 t} {Z : Set (RowType 𝕜 t)}

omit [Field 𝕜] in
theorem run_palette (f : E → ℕ) (mono : StrictMono u) (hl : 1 ≤ l)
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z) :
    z '' run R u l f = Z := by
  apply Set.Subset.antisymm
  · rintro a ⟨r,⟨rr,lo,hi⟩,rfl⟩
    have first : u 0 ≤ f r := (mono.monotone (by decide : 0 ≤ 1)).trans lo
    have someCut : ∃ i, f r < u i := ⟨_,hi⟩
    let j := Nat.find someCut
    have up : f r < u j := Nat.find_spec someCut
    have last : j ≤ 2*l+1 := Nat.find_min' someCut hi
    have pos : j ≠ 0 := fun eq ↦ first.not_gt (eq ▸ up)
    have low : u (j-1) ≤ f r := le_of_not_gt (Nat.find_min someCut (show j-1 < j by omega))
    rw [← colors (j-1) (by omega)]
    exact ⟨r,⟨rr,low,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩,rfl⟩
  intro a mem
  rw [← colors 1 (by omega)] at mem
  obtain ⟨r,⟨rr,lo,hi⟩,eq⟩ := mem
  exact ⟨r,⟨rr,lo,hi.trans_le (mono.monotone (by omega))⟩,eq⟩

omit [Field 𝕜] in
theorem build_window (f : E → ℕ) (hl : 1 ≤ l) (parts : Pieces P)
    (slots : Slots P f u (2*l+1))
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z) :
    ∃ Q W σ, Q.ncard = l ∧ Window P Q R W f z Z σ := by
  have mono := slots.1
  choose C part take using fun i : Fin l ↦ slots.2 (2*i.val+2) (by omega)
  have ok : AtSlots C f u := take
  have inj := ok.inj mono (fun i ↦ parts.nonempty _ (part i))
  let _ : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  let σ := fun D ↦ (invFun C D).val
  have val (i : Fin l) : σ (C i) = i.val := congrArg Fin.val (leftInverse_invFun inj i)
  refine ⟨Set.range C,run R u l f,σ,by rw [Set.ncard_range_of_injective inj]; simp,
    Set.range_subset_iff.mpr part,Set.inter_subset_left,run_palette f mono hl colors,?_,?_,?_,?_,?_⟩
  · obtain ⟨D,d,prior⟩ := slots.2 0 (by omega)
    exact ⟨D,d,fun _ hr _ he ↦ (prior he).2.trans_le hr.2.1⟩
  · intro r rr out
    by_cases h : f r < u 1
    · exact Or.inl fun _ he ↦ h.trans_le (ok.bound mono he).1
    have late : u (2*l+1) ≤ f r := le_of_not_gt fun small ↦
      out ⟨rr,le_of_not_gt h,small⟩
    exact Or.inr fun _ he ↦ (ok.bound mono he).2.trans_le late
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    rw [val,val] at eq
    exact congrArg C (Fin.ext eq)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ lt _ he _ hj
    rw [val,val] at lt
    exact ok.ordered mono (show i < j from lt) he hj
  rintro _ ⟨i,rfl⟩ a ha
  obtain ⟨r,rw',eq,good⟩ := ok.gap mono colors i ha
  refine ⟨r,rw',eq,?_⟩
  rintro _ ⟨j,rfl⟩ x hx
  rw [val,val]
  exact good j x hx

end Selection
end

section

variable [Fintype 𝕜]

namespace Palettes

variable {E : Type} {P : Set (Set E)} {k l : ℕ}

theorem group {f : E → ℕ} {g : ℕ → ℕ} (s : Slots P f g (l*k)) (pos : 0 < k) :
    Slots P f (fun i ↦ g (i*k)) l := by
  have inc : StrictMono (fun i : ℕ ↦ i*k) := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_right h pos
  refine ⟨s.1.comp inc,?_⟩
  intro i hi
  obtain ⟨C,c,sub⟩ := s.2 _ (inc hi)
  refine ⟨C,c,fun e he ↦ ⟨(sub he).1,?_⟩⟩
  exact (sub he).2.trans_le (s.1.monotone (inc (Nat.lt_succ_self i)))

theorem block {f : E → ℕ} {g : ℕ → ℕ} (s : Slots P f g (l*k)) {i : ℕ} (hi : i < l) :
    Slots P f (fun j ↦ g (i*k+j)) k := by
  refine ⟨fun _ _ h ↦ s.1 (Nat.add_lt_add_left h _),?_⟩
  intro j hj
  have last := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at last
  exact s.2 (i*k+j) ((Nat.add_lt_add_left hj _).trans_le last)

omit [Field 𝕜] in
theorem choose (t l c : ℕ) (pos : 0 < l) :
    ∃ k : ℕ, 0 < k ∧ ∀ {E : Type} (P : Set (Set E)) (R : Set E)
      (f : E → ℕ) (z : E → RowType 𝕜 t) (g : ℕ → ℕ),
      Slots P f g k → (palette R f z (g 0) (g k)).ncard ≤ c →
      ∃ g' Z, Slots P f g' l ∧ ∀ i < l, palette R f z (g' i) (g' (i+1)) = Z := by
  induction c with
  | zero =>
    refine ⟨l,pos,?_⟩
    intro E P R f z g s few
    refine ⟨g,∅,s,?_⟩
    intro i hi
    apply Set.eq_empty_of_subset_empty
    rintro _ ⟨e,⟨mem,lo,up⟩,rfl⟩
    exact (not_lt.mpr few) ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨z e,e,⟨mem,(s.1.monotone (Nat.zero_le i)).trans lo,
        up.trans_le (s.1.monotone hi)⟩,rfl⟩)
  | succ c ih =>
    obtain ⟨k,hk,prev⟩ := ih
    refine ⟨l*k,Nat.mul_pos pos hk,?_⟩
    intro E P R f z g s few
    let Z := palette R f z (g 0) (g (l*k))
    by_cases all : ∀ i < l, palette R f z (g (i*k)) (g ((i+1)*k)) = Z
    · exact ⟨_,Z,group s hk,all⟩
    obtain ⟨i,hi,miss⟩ := not_forall₂.mp all
    have strict : palette R f z (g (i*k)) (g ((i+1)*k)) ⊂ Z := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_,miss⟩
      rintro _ ⟨e,⟨mem,lo,up⟩,rfl⟩
      exact ⟨e,⟨mem,(s.1.monotone (Nat.zero_le _)).trans lo,
        up.trans_le (s.1.monotone (Nat.mul_le_mul_right k hi))⟩,rfl⟩
    apply prev P R f z _ (block s hi)
    rw [Nat.add_zero,← Nat.succ_mul]
    exact Nat.le_of_lt_succ ((Set.ncard_lt_ncard strict).trans_le few)

end Palettes

theorem samePalette : SamePalette 𝕜 := by
  intro t l
  rcases l.eq_zero_or_pos with rfl | pos
  · exact ⟨0,fun _ _ _ _ g s ↦ ⟨g,∅,s,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  obtain ⟨k,_,pick⟩ := Palettes.choose (𝕜 := 𝕜) t l (Fintype.card 𝕜 ^ t) pos
  refine ⟨k,fun P R f z g s ↦ pick P R f z g s ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [RowType])

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P : Set (Set E)} {S : Set E}

theorem Bundle.independent (h : Bundle U P) (sub : S ⊆ ⋃₀ P) (miss : ∀ C ∈ P, ¬ C ⊆ S) :
    rk U S = S.ncard := by
  refine le_antisymm (Capacity.card U S) (le_of_not_gt ?_)
  intro dep
  obtain ⟨T,ts,circ⟩ := find_circuit dep
  obtain ⟨i,hi⟩ := circ.nonempty
  obtain ⟨C,c,ic⟩ := sub (ts hi)
  rcases h.whole T (ts.trans sub) circ.dependency C c with empty|full
  · exact empty.subset ⟨hi,ic⟩
  exact miss C c (full.trans ts)

variable [Fintype 𝕜]

/-- After one strand is present, each additional strand supplies a new
dependency, witnessed by pinning the earlier strands. -/
theorem Bundle.size (h : Bundle U P) : P.ncard ≤ nullity U (⋃₀ P) + 1 := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert C P fresh _ ih =>
    rw [Set.ncard_insert_of_notMem fresh,Set.sUnion_insert]
    rcases P.eq_empty_or_nonempty with rfl | ⟨D,d⟩
    · simp
    have rest := ih (h.subset (Set.subset_insert _ _))
    have c : C ∈ insert C P := Set.mem_insert _ _
    have apart : Disjoint C (⋃₀ P) := by
      apply Set.disjoint_left.mpr
      rintro i ic ⟨T,t,it⟩
      exact Set.disjoint_left.mp (h.apart C c T (Set.mem_insert_of_mem _ t)
        (fun eq ↦ fresh (eq ▸ t))) ic it
    have dep := (h.pair C c D (Set.mem_insert_of_mem _ d)
      (fun eq ↦ fresh (eq ▸ d))).pin (⋃₀ P)
    have eq : (C ∪ D) \ (⋃₀ P) = C := by
      refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨.inl hi,Set.disjoint_left.mp apart hi⟩)
      rintro i ⟨mem,out⟩
      exact mem.resolve_right (fun id ↦ out (Set.subset_sUnion_of_mem d id))
    rw [eq] at dep
    obtain ⟨T,sub,circ⟩ := dep.exists_circuit (h.nonempty C c)
    have pos := nullity_mono (center U (⋃₀ P)) sub
    rw [circ.nullity_eq] at pos
    have rank := Outside.pin_rank U (⋃₀ P) C
    have card := Capacity.card U (⋃₀ P)
    unfold nullity at rest pos ⊢
    rw [Set.ncard_union_eq apart]
    omega

theorem crossCount : CrossCount 𝕜 := by
  intro E _ U P A h
  let Q := straddling P A
  let W := ⋃₀ Q
  have b : Bundle U Q := h.subset fun _ hc ↦ hc.1
  have left : rk U (W ∩ A) = (W ∩ A).ncard := by
    apply b.independent Set.inter_subset_left
    rintro C hc sub
    obtain ⟨i,ic,ia⟩ := hc.2.2
    exact ia (sub ic).2
  have right : rk U (W \ A) = (W \ A).ncard := by
    apply b.independent Set.sdiff_subset
    rintro C hc sub
    obtain ⟨i,ic,ia⟩ := hc.2.1
    exact (sub ic).2 ia
  have rank : overlap U (W ∩ A) (W \ A) = nullity U W := by
    rw [overlap,left,right,Set.inter_union_sdiff,Set.ncard_inter_add_ncard_sdiff_eq_ncard]
    rfl
  refine b.size.trans (Nat.add_le_add_right ?_ 1)
  rw [← rank_cut,← rank]
  exact overlap_mono _ Set.inter_subset_right (fun _ hi ↦ hi.2)

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y : Set E} {P : Set (Set E)}
    {t : ℕ} {f : E → ℕ}

theorem BasisOrder.slots (h : BasisOrder U X Y P t f) (i : ℕ) :
    (straddling P {e | f e < i}).ncard ≤ t+1 := by
  have bound := crossCount U P (prefixSet X Y f i) h.bundle
  rw [(h.tight i).2.2] at bound
  refine (Set.ncard_le_ncard ?_).trans bound
  rintro C ⟨c,⟨e,ec,early⟩,⟨a,ac,late⟩⟩
  have away := h.off.mono_right (Set.subset_sUnion_of_mem c)
  refine ⟨c,⟨e,ec,.inr ⟨Set.disjoint_right.mp away ec,early⟩⟩,a,ac,?_⟩
  rintro (ax|⟨_,al⟩)
  · exact Set.disjoint_left.mp away (.inl ax) ac
  exact late al

namespace Intervals

def remaining (P : Set (Set E)) (f : E → ℕ) (s : ℕ) :=
  {C ∈ P | ∀ e ∈ C, s ≤ f e}

/-- The first strand to finish is the only one that can lie wholly
before the new boundary. All other discarded strands cross it. -/
theorem first (p : Pieces P) (inj : Set.InjOn f (⋃₀ P))
    (small : ∀ i, (straddling P {e | f e < i}).ncard ≤ t+1)
    (s : ℕ) (ne : (remaining P f s).Nonempty) :
    ∃ j > s, (∃ C ∈ P, C ⊆ region f s j) ∧
      (remaining P f s).ncard ≤ (remaining P f j).ncard + (t+2) := by
  have endpoint (C : Set E) : ∃ x : E, C ∈ P → x ∈ C ∧ ∀ y ∈ C, f y ≤ f x := by
    by_cases c : C ∈ P
    · obtain ⟨x,xc,maximal⟩ := Set.exists_max_image C f C.toFinite (p.nonempty C c)
      exact ⟨x,fun _ ↦ ⟨xc,maximal⟩⟩
    obtain ⟨D,d⟩ := ne
    obtain ⟨x,_⟩ := p.nonempty D d.1
    exact ⟨x,fun mem ↦ (c mem).elim⟩
  choose last ok using endpoint
  obtain ⟨C,⟨c,lo⟩,least⟩ := Set.exists_min_image (remaining P f s)
    (fun D ↦ f (last D)) (Set.toFinite _) ne
  obtain ⟨lc,high⟩ := ok C c
  let j := f (last C) + 1
  refine ⟨j,Nat.lt_succ_of_le (lo _ lc),⟨C,c,fun e he ↦
    ⟨lo e he,Nat.lt_succ_of_le (high _ he)⟩⟩,?_⟩
  have cover : remaining P f s ⊆ remaining P f j ∪ insert C (straddling P {e | f e < j}) := by
    intro D d
    by_cases keep : ∀ e ∈ D, j ≤ f e
    · exact .inl ⟨d.1,keep⟩
    push Not at keep
    obtain ⟨e,ed,early⟩ := keep
    by_cases eq : D = C
    · exact .inr (.inl eq)
    have ld := (ok D d.1).1
    have diff : f (last C) ≠ f (last D) := by
      intro same
      have same' := inj (Set.subset_sUnion_of_mem c lc) (Set.subset_sUnion_of_mem d.1 ld) same
      exact Set.disjoint_left.mp (p.apart D d.1 C c eq) ld (same' ▸ lc)
    have late : j ≤ f (last D) := lt_of_le_of_ne (least D d) diff
    exact .inr (.inr ⟨d.1,⟨e,ed,early⟩,last D,ld,not_lt.mpr late⟩)
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_insert_le _ _).trans ?_) _))
  exact Nat.add_le_add_right (small j) _

theorem choose_slots (p : Pieces P) (inj : Set.InjOn f (⋃₀ P))
    (small : ∀ i, (straddling P {e | f e < i}).ncard ≤ t+1)
    (l s : ℕ) (many : l * (t+2) ≤ (remaining P f s).ncard) :
    ∃ g : ℕ → ℕ, g 0 = s ∧ Slots P f g l := by
  induction l generalizing s with
  | zero =>
    exact ⟨fun i ↦ s+i,rfl,fun _ _ lt ↦ Nat.add_lt_add_left lt _,fun _ lt ↦ by omega⟩
  | succ l ih =>
    rw [Nat.succ_mul] at many
    obtain ⟨j,gt,block,count⟩ := first p inj small s
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
    obtain ⟨g,base,mono,rest⟩ := ih j (by omega)
    let next : ℕ → ℕ
      | 0 => s
      | i+1 => g i
    refine ⟨next,rfl,?_,?_⟩
    · intro a b lt
      cases b with
      | zero => omega
      | succ b =>
        cases a with
        | zero => exact (gt.trans_le (base.ge.trans (mono.monotone (Nat.zero_le b))))
        | succ a => exact mono (Nat.lt_of_succ_lt_succ lt)
    intro i hi
    cases i with
    | zero =>
      change ∃ C ∈ P, C ⊆ region f s (g 0)
      rwa [base]
    | succ i => exact rest i (Nat.lt_of_succ_lt_succ hi)

end Intervals

theorem broadSlots : BroadSlots := by
  intro t l
  refine ⟨l*(t+2),?_⟩
  intro E _ P f p inj small many
  have sub : P ⊆ Intervals.remaining P f 0 := fun _ c ↦ ⟨c,fun _ _ ↦ Nat.zero_le _⟩
  obtain ⟨g,_,slots⟩ := Intervals.choose_slots p inj small l 0
    (many.trans (Set.ncard_le_ncard sub))
  exact ⟨g,slots⟩

end

section

variable [Fintype 𝕜]

theorem chooseWindow : ChooseWindow 𝕜 := by
  intro t l hl
  obtain ⟨m,uniform⟩ := samePalette (𝕜 := 𝕜) t (2*l+1)
  obtain ⟨k,spaced⟩ := broadSlots t m
  refine ⟨k,?_⟩
  intro E _ U X Y P f z h many
  have onP : ⋃₀ P ⊆ (X ∪ Y)ᶜ := fun _ hx ↦ Set.disjoint_left.mp h.off.symm hx
  obtain ⟨g,slots⟩ := spaced P f h.bundle.toPieces (h.inj.mono onP) h.slots many
  obtain ⟨u,Z,consec,colors⟩ := uniform P (ordinary X Y P) f z g slots
  obtain ⟨Q,W,σ,size,win⟩ := Selection.build_window f hl h.bundle.toPieces consec colors
  exact ⟨Q,W,Z,σ,size,win⟩

end

/- GGW (2007), Lemmas 5.1 and 6.1. A dependency on a strand
has field-valued coefficients, which must be retained when comparing
the partial sums on different rows. -/
section

variable [Fintype 𝕜] {E : Type} [Fintype E]

def response (d x : E → 𝕜) (S : Set E) : 𝕜 := ∑ i ∈ S.toFinset, x i * d i

def quiet (w : E → E → 𝕜) (W : Set E) (d : E → 𝕜) (S : Set E) : Prop :=
  ∀ r ∈ W, response d (w r) S = 0

def silent (w : E → E → 𝕜) (W S : Set E) : Prop :=
  ∃ d, (∀ i ∈ S, d i ≠ 0) ∧ quiet w W d S

def MinimalSum (w : E → E → 𝕜) (W C : Set E) : Prop :=
  silent w W C ∧ ∀ S ⊂ C, S.Nonempty → ¬ silent w W S

def FullSums (w : E → E → 𝕜) (W : Set E) (Q : Set (Set E)) : Prop :=
  ∀ S ⊆ ⋃₀ Q, silent w W S → ∀ C ∈ Q, S ∩ C = ∅ ∨ C ⊆ S

omit [Fintype 𝕜] in
theorem response_eq_dot (d x : E → 𝕜) (S : Set E) :
    response d x S = x ⬝ᵥ S.indicator d := by
  have eq : S.toFinset = univ.filter (fun i ↦ i ∈ S) := by ext; simp
  rw [response,eq,sum_filter,dotProduct]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]

omit [Fintype 𝕜] in
theorem dep_iff_response (U : Space 𝕜 E) (S : Set E) :
    Dep U S ↔ ∃ d, (∀ i ∈ S, d i ≠ 0) ∧ ∀ x ∈ U, response d x S = 0 := by
  constructor
  · intro dep
    obtain ⟨y,hy,support⟩ := dep.word
    refine ⟨y,fun i hi ↦ (support i).mpr hi,fun x hx ↦ ?_⟩
    have eq : S.indicator y = y := by
      funext i
      by_cases hi : i ∈ S
      · exact Set.indicator_of_mem hi _
      rw [Set.indicator_of_notMem hi,not_ne_iff.mp (mt (support _).mp hi)]
    rw [response_eq_dot,eq,mem_dual.mp hy _ hx]
  rintro ⟨d,live,vanish⟩
  refine ⟨S.indicator d,mem_dual.mpr (fun x hx ↦ (response_eq_dot d x S).symm.trans
    (vanish x hx)),?_⟩
  ext i
  by_cases hi : i ∈ S <;> simp [activeOn,hi,live]

omit [Fintype 𝕜] in
theorem silent_iff {U : Space 𝕜 E} {B : Set E} {w : E → E → 𝕜}
    (basis : IsBasis U B) (axes : Axes U B w) (S : Set E) : Dep U S ↔ silent w B S := by
  rw [dep_iff_response]
  constructor
  · rintro ⟨d,live,zero⟩
    exact ⟨d,live,fun r hr ↦ zero _ (axes r hr).1⟩
  rintro ⟨d,live,zero⟩
  refine ⟨d,live,fun x hx ↦ ?_⟩
  rw [response_eq_dot,basis.expand axes hx,sum_dotProduct]
  apply sum_eq_zero
  intro i hi
  rw [smul_dotProduct,← response_eq_dot,zero i (Set.mem_toFinset.mp hi),smul_zero]

def sumBudget (𝕜 : Type) [Fintype 𝕜] (t : ℕ) :=
  Fintype.card 𝕜 ^ (t + Fintype.card 𝕜 ^ t)

end

section

variable [Fintype 𝕜]

def BadLimit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → (E → 𝕜)) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ),
    RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
    {C ∈ Q | ¬ MinimalSum w W C}.ncard ≤ sumBudget 𝕜 t

def LastStrand (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → (E → 𝕜)) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ),
    RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
    (∀ C ∈ Q, MinimalSum w W C) → FullSums w W Q

end

section

variable [Fintype 𝕜]

namespace Last

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y W S C : Set E} {P Q : Set (Set E)}
    {t : ℕ} {f : E → ℕ} {w : E → (E → 𝕜)} {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜}
    {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ}

variable (δ : E → 𝕜)

omit [Fintype 𝕜] in
theorem split_sum (x : E → 𝕜) (T R : Set E) (eq : S = T ∪ R) (off : Disjoint T R) :
    response δ x S = response δ x T + response δ x R := by
  have un : S.toFinset = T.toFinset ∪ R.toFinset := by ext; simp [eq]
  have dis : Disjoint T.toFinset R.toFinset := Finset.disjoint_left.mpr
    fun _ ht hr ↦ Set.disjoint_left.mp off (Set.mem_toFinset.mp ht) (Set.mem_toFinset.mp hr)
  unfold response
  rw [un,sum_union dis]

omit [Fintype 𝕜] in
theorem decompose (x : E → 𝕜) (S C : Set E) :
    response δ x S = response δ x (S ∩ C) + response δ x (S \ C) :=
  split_sum δ x _ _ (Set.inter_union_sdiff S C).symm
    (Set.disjoint_left.mpr fun _ hi hj ↦ hj.2 hi.2)

omit [Fintype 𝕜] in
theorem equal (x y : E → 𝕜) (T : Set E) (same : ∀ i ∈ T, x i = y i) :
    response δ x T = response δ y T :=
  sum_congr rfl (fun i hi ↦ congrArg (· * δ i) (same i (Set.mem_toFinset.mp hi)))

omit [Fintype 𝕜] in
theorem vanish (x : E → 𝕜) (T : Set E) (zero : ∀ i ∈ T, x i = 0) :
    response δ x T = 0 :=
  sum_eq_zero (fun i hi ↦ by rw [zero i (Set.mem_toFinset.mp hi),zero_mul])

omit [Fintype 𝕜] in
theorem restrict (x : E → 𝕜) (zero : ∀ e ∈ S \ C, x e = 0) :
    response δ x (S ∩ C) = response δ x S := by
  rw [decompose δ x S C,vanish δ x _ zero,add_zero]

variable {δ}

omit [Fintype 𝕜] in
theorem remove (a : quiet w W δ S) (b : quiet w W δ (S ∩ C)) : quiet w W δ (S \ C) := by
  intro r hr
  have x := a r hr
  rwa [decompose δ _ S C,b r hr,zero_add] at x

/-- A row that still sees any earlier strand reads the last strand exactly
as does a row of the same type in the gap preceding that strand. -/
theorem final_sum (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (c : C ∈ Q)
    (last : ∀ D ∈ Q, σ D ≤ σ C) (sub : S ⊆ ⋃₀ Q) (zero : quiet w W δ S) :
    quiet w W δ (S ∩ C) := by
  have prev (e : E) (he : e ∈ S \ C) : ∃ D ∈ Q, e ∈ D ∧ σ D < σ C := by
    obtain ⟨D,d,ed⟩ := sub he.1
    exact ⟨D,d,ed,lt_of_le_of_ne (last D d) fun eq ↦ he.2 ((win.inj d c eq) ▸ ed)⟩
  have inside := sub.trans (Set.sUnion_mono win.sub)
  intro r hr
  by_cases late : ∃ e ∈ S \ C, f r < f e
  · obtain ⟨e,he,after⟩ := late
    obtain ⟨D,d,ed,lt⟩ := prev e he
    have typ : z r ∈ Z := win.types.subset ⟨r,hr,rfl⟩
    obtain ⟨s,hs,same,atGap⟩ := win.gap C c _ typ
    have agree : response δ (w r) (S ∩ C) = response δ (w s) (S ∩ C) := by
      apply equal
      rintro i ⟨is',ic⟩
      have ri := after.trans (win.order D d C c lt e ed i ic)
      have si := (atGap C c i ic).mpr le_rfl
      rw [tab.entry r (win.rows hr) i (inside is'),tab.entry s (win.rows hs) i (inside is'),same]
      simp [ri,si]
    refine agree.trans ((restrict δ _ ?_).trans (zero s hs))
    intro i hi
    obtain ⟨B,b,ib,lt'⟩ := prev i hi
    rw [tab.entry s (win.rows hs) i (inside hi.1)]
    simp [(atGap B b i ib),lt'.not_ge]
  refine (restrict δ _ ?_).trans (zero r hr)
  intro i hi
  have miss : ¬ f r < f i := fun lt ↦ late ⟨i,hi,lt⟩
  rw [tab.entry r (win.rows hr) i (inside hi.1)]
  simp [miss]

theorem all (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ)
    (minimal : ∀ C ∈ Q, MinimalSum w W C) (n : ℕ) (size : Q.ncard ≤ n) :
    FullSums w W Q := by
  induction n generalizing Q with
  | zero =>
    intro S _ _ D d
    have pos := (Set.ncard_pos Q.toFinite).mpr ⟨D,d⟩
    omega
  | succ n ih =>
    rintro S sub ⟨u,live,zero⟩ D d
    obtain ⟨C,c,last⟩ := Set.exists_max_image Q σ Q.toFinite ⟨D,d⟩
    have final := final_sum tab win c last sub zero
    by_cases eq : D = C
    · subst D
      rcases (S ∩ C).eq_empty_or_nonempty with empty|ne
      · exact .inl empty
      right
      by_contra miss
      have proper : S ∩ C ⊂ C :=
        ⟨Set.inter_subset_right,fun le ↦ miss (le.trans Set.inter_subset_left)⟩
      exact (minimal C c).2 _ proper ne ⟨u,fun i hi ↦ live i hi.1,final⟩
    have smaller : (Q \ {C}).ncard ≤ n := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    have rest := ih (win.subset Set.sdiff_subset) (fun T h ↦ minimal T h.1) smaller
    have incl : S \ C ⊆ ⋃₀ (Q \ {C}) := by
      rintro i ⟨hi,miss⟩
      obtain ⟨T,h,it⟩ := sub hi
      exact ⟨T,⟨h,fun same ↦ miss ((show T = C from same) ▸ it)⟩,it⟩
    rcases rest _ incl ⟨u,fun i hi ↦ live i hi.1,remove zero final⟩ D ⟨d,eq⟩ with empty|full
    · have dis := tab.bundle.apart D (win.sub d) C (win.sub c) eq
      left
      apply Set.eq_empty_of_subset_empty
      rintro i ⟨hi,id⟩
      exact empty.subset ⟨⟨hi,Set.disjoint_left.mp dis id⟩,id⟩
    exact .inr (full.trans Set.sdiff_subset)

end Last

theorem lastStrand : LastStrand 𝕜 := by
  intro E _ U X Y P Q t f w z H W Z σ tab win minimal
  exact Last.all tab win minimal _ le_rfl

end

section

variable [Fintype 𝕜]

namespace Bad

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y W C S T : Set E}
    {P Q : Set (Set E)} {t : ℕ} {f : E → ℕ} {w : E → E → 𝕜}
    {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜}
    {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ}

theorem after (d : E → 𝕜) (tab : RowTable U X Y P t f w z H) {r : E} (hr : r ∈ ordinary X Y P)
    (sub : S ⊆ ⋃₀ P) (late : ∀ e ∈ S, f e < f r) : response d (w r) S = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have mem := Set.mem_toFinset.mp he
  rw [tab.entry r hr e (sub mem),ite_eq_right (late e mem).not_gt,zero_mul]

theorem strand (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (c : C ∈ P) : silent w W C := by
  obtain ⟨D,d,early⟩ := win.early
  have before (u) (r) (hr : r ∈ W) :=
    after u tab (win.rows hr) (Set.subset_sUnion_of_mem d) (early r hr)
  by_cases eq : C = D
  · subst C
    exact ⟨fun _ ↦ 1,fun _ _ ↦ one_ne_zero,before _⟩
  obtain ⟨u,nz,zero⟩ := (silent_iff tab.first tab.axes _).mp (tab.bundle.pair C c D d eq)
  refine ⟨u,fun i hi ↦ nz i (.inl hi),fun r hr ↦ ?_⟩
  have both := zero r (.inr (win.rows hr))
  rwa [Last.split_sum _ _ _ _ rfl (tab.bundle.apart C c D d eq),before u r hr,add_zero] at both

def code (X : Set E) (w : E → E → 𝕜) (H : E → RowType 𝕜 t → 𝕜) (S : Set E)
    (u : E → 𝕜) : (X → 𝕜) × (RowType 𝕜 t → 𝕜) :=
  (fun r ↦ response u (w r) S, fun a ↦ response u (fun e ↦ H e a) S)

theorem same (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (sub : S ⊆ ⋃₀ Q) (inc : T ⊆ ⋃₀ Q)
    {u v : E → 𝕜} (live : ∀ i ∈ S, u i ≠ 0) (nv : ∀ i ∈ T, v i ≠ 0)
    (left : quiet w W u S) (right : quiet w W v T) (dis : Disjoint S T)
    (eq : code X w H S u = code X w H T v) : Dep U (S ∪ T) := by
  apply (silent_iff tab.first tab.axes _).mpr
  let y := S.indicator u - T.indicator v
  have rest : (S ∪ T).indicator y = y := by
    ext i
    by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [y,a,b]
  refine ⟨y,?_,?_⟩
  · rintro i (ha|hb)
    · simp [y,ha,Set.disjoint_left.mp dis ha,live i ha]
    simp [y,hb,Set.disjoint_right.mp dis hb,nv i hb]
  intro r hr
  rw [response_eq_dot,rest,show y = S.indicator u - T.indicator v from rfl,dotProduct_sub,
    ← response_eq_dot,← response_eq_dot,sub_eq_zero]
  rcases hr with hx | ho
  · exact congrFun (congrArg Prod.fst eq) ⟨r,hx⟩
  by_cases inside : r ∈ W
  · rw [left r inside,right r inside]
  have qp := Set.sUnion_mono win.sub
  rcases win.before r ho inside with first | last
  · have agrees (e : E) (he : e ∈ ⋃₀ Q) : w r e = H e (z r) := by
      simp only [tab.entry r ho e (qp he),first e he,ite_true]
    refine (Last.equal u _ (fun i ↦ H i (z r)) S (fun i hi ↦ agrees i (sub hi))).trans ?_
    exact (congrFun (congrArg Prod.snd eq) (z r)).trans
      (Last.equal v _ (fun i ↦ H i (z r)) T (fun i hi ↦ agrees i (inc hi))).symm
  rw [after u tab ho (sub.trans qp) (fun e he ↦ last e (sub he)),
    after v tab ho (inc.trans qp) (fun e he ↦ last e (inc he))]

end Bad
end

section

variable [Fintype 𝕜]

theorem badLimit : BadLimit 𝕜 := by
  intro E _ U X Y P Q t f w z H W Z σ tab win
  let bad := {C ∈ Q | ¬ MinimalSum w W C}
  have witness (C : bad) : ∃ S ⊂ C.val, S.Nonempty ∧ silent w W S := by
    by_contra none
    exact C.property.2 ⟨Bad.strand tab win (win.sub C.property.1),
      fun S ss ne silentS ↦ none ⟨S,ss,ne,silentS⟩⟩
  choose S strict ne quiet using witness
  unfold silent at quiet
  choose u live zero using quiet
  have inside (C : bad) : S C ⊆ ⋃₀ Q :=
    (strict C).1.trans (Set.subset_sUnion_of_mem C.property.1)
  have inj : Function.Injective (fun C ↦ Bad.code X w H (S C) (u C)) := by
    intro C D same
    apply Subtype.ext
    by_contra diff
    have c := win.sub C.property.1
    have d := win.sub D.property.1
    have dis := tab.bundle.apart C c D d diff
    have dep := Bad.same tab win (inside C) (inside D) (live C) (live D) (zero C) (zero D)
      (dis.mono (strict C).1 (strict D).1) same
    have sub := (Set.union_subset (inside C) (inside D)).trans (Set.sUnion_mono win.sub)
    rcases tab.bundle.whole _ sub dep C c with empty | full
    · obtain ⟨i,hi⟩ := ne C
      exact empty.subset ⟨.inl hi,(strict C).1 hi⟩
    exact (strict C).2 fun i hi ↦ (full hi).resolve_right
      (fun hit ↦ Set.disjoint_left.mp dis hi ((strict D).1 hit))
  have bound := Fintype.card_le_of_injective _ inj
  change bad.ncard ≤ sumBudget 𝕜 t
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine bound.trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    ← Nat.card_eq_fintype_card (α := ↥X), Nat.card_coe_set_eq, tab.left, sumBudget, pow_add]
  simp [RowType]

end

section

variable [Fintype 𝕜]

variable {E : Type} {t : ℕ}

def pattern (H : E → RowType 𝕜 t → 𝕜) (Z : Set (RowType 𝕜 t)) (C : Set E) :=
  (fun e ↦ support (H e) ∩ Z) '' C

def ConnectedEdges {T : Type} (F : Set (Set T)) : Prop :=
  ∀ A ⊂ ⋃₀ F, A.Nonempty → ∃ D ∈ F, (D ∩ A).Nonempty ∧ (D \ A).Nonempty

structure Repeated [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → (E → 𝕜)) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ) (F : Set (Set (RowType 𝕜 t))) : Prop where
  table : RowTable U X Y P t f w z H
  win : Window P Q (ordinary X Y P) W f z Z σ
  one : ∀ C ∈ Q, MinimalSum w W C
  same : ∀ C ∈ Q, pattern H Z C = F
  values : ∀ C ∈ Q, ∀ D ∈ Q, ∀ i ∈ C, ∃ j ∈ D, H i = H j
  sums : FullSums w W Q
  connected : ConnectedEdges F

def PatternConnection (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → (E → 𝕜)) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W C : Set E),
    RowTable U X Y P t f w z H → W ⊆ ordinary X Y P → C ∈ P →
      MinimalSum w W C → ConnectedEdges (pattern H (z '' W) C)

def GetRepeat (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ t l : ℕ, 1 ≤ l → ∃ k : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ),
    BasisOrder U X Y P t f → k ≤ P.ncard →
    ∃ Q w z H W Z σ F, Q.ncard = l ∧ Repeated U X Y P Q t f w z H W Z σ F

def FewTypes (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → (E → 𝕜)) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ) (F : Set (Set (RowType 𝕜 t))),
    Repeated U X Y P Q t f w z H W Z σ F →
      Connects (center U (⋃₀ Q)) X Y (t - (⋃₀ F).ncard - 1)

end

section

variable [Fintype 𝕜]

theorem patternConnection : PatternConnection 𝕜 := by
  intro E _ U X Y P t f w z H W C tab rows c minimal A ss ne
  by_contra no
  let L := {e | ((support (H e) ∩ z '' W) ∩ A).Nonempty}
  have contained (e : E) (he : e ∈ C) (hit : e ∈ L) : support (H e) ∩ z '' W ⊆ A := by
    intro a ha
    by_contra out
    exact no ⟨_,⟨e,he,rfl⟩,hit,a,ha,out⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨_,⟨e,he,rfl⟩,inc⟩ := ss.1 ha
  have part : (C ∩ L).Nonempty := ⟨e,he,a,inc,ha⟩
  have strict : C ∩ L ⊂ C := by
    refine ⟨Set.inter_subset_left,fun sub ↦ ss.2 ?_⟩
    rintro b ⟨_,⟨i,hi,rfl⟩,mem⟩
    exact contained i hi (sub hi).2 mem
  apply minimal.2 _ strict part
  obtain ⟨u,live,vanish⟩ := minimal.1
  refine ⟨u,fun i hi ↦ live i hi.1,?_⟩
  intro r hr
  have typ : z r ∈ z '' W := ⟨r,hr,rfl⟩
  have read (i : E) (hi : i ∈ C) (miss : z r ∉ support (H i)) : w r i = 0 := by
    rw [tab.entry r (rows hr) i (Set.subset_sUnion_of_mem c hi)]
    simp [notMem_support.mp miss]
  by_cases hit : z r ∈ A
  · refine (Last.restrict u _ ?_).trans (vanish r hr)
    exact fun i hi ↦ read i hi.1 fun mem ↦ hi.2 ⟨z r,⟨mem,typ⟩,hit⟩
  exact Last.vanish u _ _ (fun i hi ↦ read i hi.1 fun mem ↦
    hit (contained i hi.1 hi.2 ⟨mem,typ⟩))

end

section

variable [Fintype 𝕜]

private theorem common_pattern {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
    (color : I → T) (S : Set I) (l : ℕ) (many : Fintype.card T * l ≤ S.ncard) :
    ∃ Q ⊆ S, ∃ F, Q.ncard = l ∧ ∀ x ∈ Q, color x = F := by
  have enough : (univ : Finset T).card * l ≤ S.toFinset.card := by
    rw [card_univ,Set.toFinset_card,← Nat.card_eq_fintype_card (α := ↥S),Nat.card_coe_set_eq]
    exact many
  obtain ⟨F,_,le⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := color)
    (fun i _ ↦ mem_univ (color i)) univ_nonempty enough
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq le
  exact ⟨Q,fun _ h ↦ Set.mem_toFinset.mp (mem_filter.mp (sub h)).1,F,
    by rw [Set.ncard_coe_finset,num],fun _ h ↦ (mem_filter.mp (sub h)).2⟩

theorem getRepeat : GetRepeat 𝕜 := by
  intro t l hl
  let d := Fintype.card (Set (RowType 𝕜 t → 𝕜))
  obtain ⟨k,pick⟩ := chooseWindow (𝕜 := 𝕜) t (sumBudget 𝕜 t + d*l + 1) (by omega)
  refine ⟨k,?_⟩
  intro E _ U X Y P f order many
  obtain ⟨w,z,H,tab⟩ := readRows U X Y P t f order
  obtain ⟨T,W,Z,σ,size,win⟩ := pick U X Y P f z order many
  let bad := {C | ¬ MinimalSum w W C}
  have limit : (T ∩ bad).ncard ≤ sumBudget 𝕜 t :=
    badLimit U X Y P T t f w z H W Z σ tab win
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard T bad
  obtain ⟨Q,sub,G,num,values⟩ := common_pattern (fun C ↦ H '' C) (T \ bad) l
    (show d*l ≤ (T \ bad).ncard by omega)
  have select := win.subset (sub.trans Set.sdiff_subset)
  have minimal (C : Set E) (c : C ∈ Q) : MinimalSum w W C := not_not.mp (sub c).2
  let F := (fun h ↦ support h ∩ Z) '' G
  have same (C) (c : C ∈ Q) : pattern H Z C = F := by
    unfold F
    rw [← values C c,Set.image_image]
    rfl
  have matchH (C) (c : C ∈ Q) (D) (d : D ∈ Q) (i) (hi : i ∈ C) : ∃ j ∈ D, H i = H j := by
    have hit : H i ∈ H '' D := by rw [values D d,← values C c]; exact ⟨i,hi,rfl⟩
    obtain ⟨j,hj,eq⟩ := hit
    exact ⟨j,hj,eq.symm⟩
  refine ⟨Q,w,z,H,W,Z,σ,F,num,tab,select,minimal,same,matchH,
    lastStrand U X Y P Q t f w z H W Z σ tab select minimal,?_⟩
  obtain ⟨C,c⟩ := (Set.ncard_pos Q.toFinite).mp (by omega)
  rw [← same C c,← win.types]
  exact patternConnection U X Y P t f w z H W C tab win.rows (select.sub c) (minimal C c)

end

section

variable [Fintype 𝕜]

namespace Few

variable {E : Type} [Fintype E] {V U : Space 𝕜 E} {K X Y D : Set E}
    {w : E → (E → 𝕜)} {t : ℕ} {z : E → RowType 𝕜 t}

/-- Only one projected basis word is needed per row type. -/
theorem rank_types (basis : IsBasis V K) (axes : Axes V K w)
    (same : ∀ r ∈ K, ∀ s ∈ K, z r = z s → ∀ i ∈ Y, w r i = w s i) :
    rk V Y ≤ (z '' K).ncard := by
  let row (r : E) := restrictCoords 𝕜 Y (w r)
  have span : project V Y ≤ Submodule.span 𝕜 (row '' K) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    rw [basis.expand axes hx,map_sum]
    apply Submodule.sum_mem
    intro r hr
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,Set.mem_toFinset.mp hr,rfl⟩)
  refine (Submodule.finrank_mono span).trans ((finrank_span_le_ncard _ (Set.toFinite _)).trans ?_)
  choose rep inside eq using fun a : ↥(z '' K) ↦
    (show ∃ i ∈ K, z i = a.val from a.property)
  have onto : row '' K ⊆ Set.range (fun a ↦ row (rep a)) := by
    rintro _ ⟨r,hr,rfl⟩
    let a : ↥(z '' K) := ⟨z r,⟨r,hr,rfl⟩⟩
    exact ⟨a,funext fun i ↦ same _ (inside a) r hr (eq a) i i.property⟩
  apply (Set.ncard_le_ncard onto).trans
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective

omit [Fintype 𝕜] in
theorem retained_rank (ind : rk U (Y ∪ D) = (Y ∪ D).ncard) (off : Disjoint Y D) :
    rk (center U D) Y = Y.ncard := by
  have pin := Outside.pin_rank U D Y
  rw [ind,Set.ncard_union_eq off,Capacity.sub_ind ind Set.subset_union_right] at pin
  omega

omit [Fintype 𝕜] in
theorem remaining (R : Set E) (sub : K ⊆ R) (off : Disjoint X R)
    (basis : IsBasis U (X ∪ R)) (axes : Axes U (X ∪ R) w) :
    IsBasis (center (center U (R \ K)) X) K ∧ Axes (center (center U (R \ K)) X) K w := by
  have inc : (R \ K) ∪ X ⊆ X ∪ R := Set.union_subset
    (Set.sdiff_subset.trans Set.subset_union_right) Set.subset_union_left
  have eq : (X ∪ R) \ ((R \ K) ∪ X) = K := by
    ext i
    have : i ∈ K → i ∈ R := fun hi ↦ sub hi
    have : i ∈ X → i ∉ R := fun hi ↦ Set.disjoint_left.mp off hi
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have result := axes.retained basis inc
  rwa [eq,center_union] at result

end Few
end

section

namespace Few

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set (Set E)}

/-- In the application of GGW (2007), Lemma 4.12 in §6, the key rank
estimate comes from keeping whole strands. Once each dependency uses
whole strands, deleting one label per strand leaves an independent set. -/
theorem whole_bound (parts : Pieces Q)
    (whole : ∀ A ⊆ ⋃₀ Q, Dep U A → ∀ C ∈ Q, A ∩ C = ∅ ∨ C ⊆ A) :
    nullity U (⋃₀ Q) ≤ Q.ncard := by
  choose rep hit using fun C : Q ↦ parts.nonempty C.val C.property
  let L := Set.range rep
  have size : L.ncard ≤ Q.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization rep) Set.rangeFactorization_surjective
  have ind : (⋃₀ Q \ L).ncard ≤ rk U (⋃₀ Q \ L) := by
    by_contra! dep
    obtain ⟨B,sub,circ⟩ := find_circuit dep
    obtain ⟨i,hi⟩ := circ.nonempty
    obtain ⟨C,c,ic⟩ := (sub hi).1
    rcases whole B (sub.trans Set.sdiff_subset) circ.dependency C c with empty | full
    · exact empty.subset ⟨hi,ic⟩
    exact (sub (full (hit ⟨C,c⟩))).2 (Set.mem_range_self _)
  have le := ind.trans (Linking.mono U Set.sdiff_subset)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (⋃₀ Q) L
  have bound := Set.ncard_le_ncard (show (⋃₀ Q) ∩ L ⊆ L from Set.inter_subset_right)
  unfold nullity
  omega

variable [Fintype 𝕜]

variable {X Y W A K : Set E} {t : ℕ} {f : E → ℕ} {w : E → (E → 𝕜)}
    {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜} {Z : Set (RowType 𝕜 t)}
    {σ : Set E → ℕ} {F : Set (Set (RowType 𝕜 t))}

/-- A row whose type is absent from the pattern has no response anywhere
on the selected strands. -/
theorem silence (h : Repeated U X Y P Q t f w z H W Z σ F)
    (sub : A ⊆ ⋃₀ Q) (quiet : silent w (W ∩ z ⁻¹' (⋃₀ F)) A) :
    silent w W A := by
  obtain ⟨d,live,rd⟩ := quiet
  refine ⟨d,live,fun r hr ↦ ?_⟩
  by_cases hit : z r ∈ ⋃₀ F
  · exact rd r ⟨hr,hit⟩
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨C,c,ec⟩ := sub (Set.mem_toFinset.mp he)
  rw [h.table.entry r (h.win.rows hr) e ⟨C,h.win.sub c,ec⟩]
  suffices vanish : H e (z r) = 0 by simp [vanish]
  by_contra pair
  have mem : support (H e) ∩ Z ∈ F := by
    rw [← h.same C c]
    exact ⟨e,ec,rfl⟩
  exact hit ⟨_,mem,pair,h.win.types.subset ⟨r,hr,rfl⟩⟩

theorem nullity_bound (h : Repeated U X Y P Q t f w z H W Z σ F) (V : Space 𝕜 E)
    (axes : Axes V (W ∩ z ⁻¹' (⋃₀ F)) w) :
    nullity V (⋃₀ Q) ≤ Q.ncard := by
  apply whole_bound (h.table.bundle.toPieces.subset h.win.sub)
  intro A sub dep
  obtain ⟨d,live,vanish⟩ := (dep_iff_response _ _).mp dep
  exact h.sums A sub (silence h sub ⟨d,live,fun r hr ↦ vanish _ (axes r hr).1⟩)

end Few
end

section

variable [Fintype 𝕜]

namespace Few

variable {E : Type} [Fintype E] {U V : Space 𝕜 E} {X Y S : Set E} {Q : Set (Set E)}

/-- The bundle already supplies all but at most one of the dependencies
seen after pinning the first terminal. -/
theorem overlap_bound (bundle : Bundle U Q) (sub : V ≤ U)
    (low : nullity (center V X) (⋃₀ Q) ≤ Q.ncard) : overlap V (⋃₀ Q) X ≤ 1 := by
  have up : rk V (⋃₀ Q) ≤ rk U (⋃₀ Q) :=
    Submodule.finrank_mono (project_mono sub _)
  have lower := bundle.size
  have pin := Outside.pin_rank V X (⋃₀ Q)
  have := Capacity.card U (⋃₀ Q)
  unfold nullity at low lower
  unfold overlap
  omega

omit [Fintype 𝕜] in
theorem connects {t m : ℕ} (full : rk V Y = t)
    (small : rk (center V X) Y ≤ m) (loss : overlap V S X ≤ 1) :
    Connects (center V S) X Y (t - m - 1) := by
  have left : t - m ≤ overlap V Y X := by
    have pin := Outside.pin_rank V X Y
    unfold overlap
    omega
  have lower := left.trans (Capacity.mono_left V X (show Y ⊆ S ∪ Y from Set.subset_union_right))
  rw [← overlap_pin,overlap_comm (center V S)] at lower
  have bound : t - m - 1 ≤ overlap (center V S) X Y := by omega
  exact fun A sub dis ↦ bound.trans (Capacity.connects_overlap _ _ _ A sub dis)

end Few

theorem fewTypes : FewTypes 𝕜 := by
  intro E _ U X Y P Q t f w z H W Z σ F h
  let R := ordinary X Y P
  let K := W ∩ z ⁻¹' (⋃₀ F)
  let D := R \ K
  let V := center U D
  have sub : K ⊆ R := Set.inter_subset_left.trans h.win.rows
  have xr : Disjoint X R := Set.disjoint_left.mpr fun _ x r ↦ r (.inl (.inl x))
  have yr : Disjoint Y R := Set.disjoint_left.mpr fun _ y r ↦ r (.inl (.inr y))
  obtain ⟨basis,axes⟩ := Few.remaining R sub xr h.table.first h.table.axes
  have full : rk V Y = t := by
    have ind := Capacity.sub_ind h.table.last.1
      (show Y ∪ D ⊆ Y ∪ R from Set.union_subset_union_right _ Set.sdiff_subset)
    have off := yr.mono_right (show D ⊆ R from Set.sdiff_subset)
    exact (Few.retained_rank ind off).trans h.table.right
  have small : rk (center V X) Y ≤ (⋃₀ F).ncard := by
    have cost : rk (center V X) Y ≤ (z '' K).ncard :=
      Few.rank_types basis axes fun r hr s hs ↦ (h.table.tag r (sub hr) s (sub hs)).mp
    apply cost.trans
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨r,hr,rfl⟩
    exact hr.2
  have loss : overlap V (⋃₀ Q) X ≤ 1 :=
    Few.overlap_bound (h.table.bundle.subset h.win.sub) (show V ≤ U from inf_le_left)
      (Few.nullity_bound h (center V X) axes)
  have link := Few.connects full small loss
  unfold V at link
  rw [← center_union,Set.union_comm,center_union] at link
  exact link.unpin

end

section

variable [Fintype 𝕜]

variable {E : Type}

/-- No zero or repeated columns in the given table. -/
def Distinct (w : E → (E → 𝕜)) (B D : Set E) : Prop :=
  (∀ e ∈ D, ∃ r ∈ B, w r e ≠ 0) ∧
    ∀ e ∈ D, ∀ i ∈ D, (∀ r ∈ B, w r e = w r i) → e = i

def Sparse (𝕜 : Type) [Field 𝕜] (n a : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E), ∀ D : Set E, OmitBoth n U → (∀ e ∈ D, ∃ x ∈ U, x e ≠ 0) →
    (∀ e ∈ D, ∀ i ∈ D, (∀ x ∈ U, x e = x i) → e = i) → D.ncard ≤ a * rk U D

def LabelDensity (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ (n a : ℕ), Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (D : Set E),
    OmitBoth n U → (∀ e ∈ D, ∃ x ∈ U, x e ≠ 0) →
    (∀ e ∈ D, ∀ i ∈ D, (∀ x ∈ U, x e = x i) → e = i) →
    D.ncard ≤ a * rk U D

def ColumnDensity (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ (n a : ℕ), Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E)
    (B D : Set E) (w : E → (E → 𝕜)),
    OmitBoth n U → IsBasis U B → Axes U B w → Distinct w B D →
    D.ncard ≤ a * B.ncard

def RowDensity (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ (n a : ℕ), Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E)
    (B D L : Set E) (w : E → (E → 𝕜)),
    OmitBoth n U → IsBasis U B → Axes U B w → D ⊆ B → Disjoint B L →
    Distinct (fun i r ↦ w r i) L D → D.ncard ≤ a * L.ncard

end

/- Count actual distinct column vectors. A projective point contributes
at most one representative per possible evaluation usedRow a fixed word. -/
section

variable [Fintype 𝕜]

theorem vectorDensity (n : ℕ) (hn : 4 ≤ n) : ∃ a : ℕ, 1 ≤ a ∧ Sparse 𝕜 n a := by
  obtain ⟨a,ha,bd⟩ := density (𝕜 := 𝕜) n hn
  refine ⟨Fintype.card 𝕜 * a,Nat.mul_pos Fintype.card_pos ha,?_⟩
  intro E _ U D excluded live sep
  have point (i : D) : hull U {i.val} ∈ Points U D := by
    obtain ⟨x,hx,nz⟩ := live _ i.property
    exact singleton_point (sub_hull U _ i.property) (fun loop ↦ nz
      ((mem_hull U _ _).mp loop x (mem_center_iff.mpr ⟨hx,by simp⟩)))
  let label (i : D) : Points U D := ⟨_,point i⟩
  have detect (P : Points U D) : ∃ z ∈ U, ∀ i : D, label i = P → z i ≠ 0 := by
    obtain ⟨j,hj,live,_⟩ := point_generator P.property
    rw [mem_hull] at live
    push Not at live
    obtain ⟨z,hz,nz⟩ := live
    refine ⟨z,hz.1,fun i h zero ↦ nz ?_⟩
    subst P
    exact (mem_hull U {i.val} j).mp hj z (mem_center_iff.mpr
      ⟨hz.1,by simpa using zero⟩)
  choose z hz hits using detect
  let code (i : D) : 𝕜 × Points U D := (z (label i) i,label i)
  have inj : Injective code := by
    intro i j eq
    have same : label i = label j := congrArg Prod.snd eq
    let y := z (label i)
    have val : y i = y j := (congrArg Prod.fst eq : z (label i) i = z (label j) j).trans
      (congrArg (fun p ↦ z p j) same.symm)
    have nz : y i ≠ 0 := hits _ _ rfl
    apply Subtype.ext
    apply sep _ i.property _ j.property
    intro x hx
    have mem : j.val ∈ hull U {i.val} :=
      (congrArg Subtype.val same).symm.subset (sub_hull _ _ rfl)
    have pin : x - (x i / y i) • y ∈ center U {i.val} := by
      refine mem_center_iff.mpr ⟨U.sub_mem hx (U.smul_mem _ (hz _)),?_⟩
      simp [div_mul_cancel₀ _ nz]
    have zero := (mem_hull U _ _).mp mem _ pin
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← val,div_mul_cancel₀ _ nz] at zero
    exact (sub_eq_zero.mp zero).symm
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,← Nat.card_eq_fintype_card (α := ↥D),Nat.card_coe_set_eq,
    ← Nat.card_eq_fintype_card (α := ↥(Points U D)),Nat.card_coe_set_eq] at le
  rw [mul_assoc]
  exact le.trans (Nat.mul_le_mul_left _ (bd U excluded D))

end

section

/-- The dependency with a prescribed unit coordinate outside the basis. -/
theorem Axes.fundamental {E : Type} [Fintype E] {U : Space 𝕜 E} {B : Set E} {w : E → (E → 𝕜)}
    (axes : Axes U B w) (basis : IsBasis U B) (e : E) (off : e ∉ B) :
    ∃ y ∈ Binary.dual U, (∀ r ∈ B, y r = w r e) ∧ ∀ i ∉ B, y i = if i = e then -1 else 0 := by
  let v := B.indicator (fun r ↦ w r e)
  refine ⟨v - Pi.single e 1,mem_dual.mpr ?_,?_,?_⟩
  · intro x hx
    have read : x ⬝ᵥ v = x e := by
      have eq := congrFun (basis.expand axes hx) e
      rw [Finset.sum_apply] at eq
      refine Eq.trans ?_ eq.symm
      rw [dotProduct,← sum_subset (subset_univ B.toFinset) ?_]
      · apply sum_congr rfl
        intro r hr
        rw [Pi.smul_apply,smul_eq_mul,show v r = w r e from
          Set.indicator_of_mem (Set.mem_toFinset.mp hr) _]
      intro r _ out
      have miss : r ∉ B := fun mem ↦ out (Set.mem_toFinset.mpr mem)
      simp [v,miss]
    rw [dotProduct_sub,dotProduct_single,mul_one,read]
    exact sub_self _
  · intro r hr
    have ne : r ≠ e := fun eq ↦ off (eq ▸ hr)
    simp [v,hr,ne]
  intro i hi
  by_cases same : i = e <;> simp [v,hi,same,off]

variable [Fintype 𝕜]

theorem labelDensity : LabelDensity 𝕜 := by
  intro n a sparse E _ U D excluded live separate
  exact sparse U D excluded live separate

theorem columnDensity : ColumnDensity 𝕜 := by
  intro n a sparse E _ U B D w excluded basis axes diff
  have rank : rk U D ≤ B.ncard := (Linking.mono U (Set.subset_univ D)).trans_eq
    ((show rk U B = rk U Set.univ from basis.2).symm.trans basis.1)
  refine le_trans (labelDensity n a sparse U D excluded ?_ ?_) (Nat.mul_le_mul_left _ rank)
  · intro e he
    obtain ⟨r,hr,nz⟩ := diff.1 e he
    exact ⟨w r,(axes r hr).1,nz⟩
  intro e he i hi eq
  exact diff.2 e he i hi (fun r hr ↦ eq _ (axes r hr).1)

/-- Pinning the dual off the basis and the test labels retains the
fundamental dependencies of the test labels, in dimension at most |L|. -/
theorem rowDensity : RowDensity 𝕜 := by
  intro n a sparse E _ U B D L w excluded basis axes db off diff
  let W := center (Binary.dual U) (B ∪ L)ᶜ
  have exc : OmitBoth n W := (paddedExclusion n _ _ excluded.dual).1
  have rank : rk W D ≤ L.ncard := by
    refine (Linking.mono W (Set.subset_univ D)).trans ?_
    have dim := Outside.pin_rank (Binary.dual U) (B ∪ L)ᶜ Set.univ
    rw [Set.univ_union,← nullity_add_dual_rank U (B ∪ L)] at dim
    have bound := Linking.mono U (show B ⊆ B ∪ L from Set.subset_union_left)
    rw [basis.1] at bound
    rw [nullity,Set.ncard_union_eq off] at dim
    unfold W
    omega
  have read (e : E) (he : e ∈ L) : ∃ y ∈ W, ∀ r ∈ B, y r = w r e := by
    obtain ⟨y,hy,onB,other⟩ := axes.fundamental basis e (Set.disjoint_right.mp off he)
    refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,onB⟩
    funext i
    have miss : i.val ∉ B := fun mem ↦ i.property (.inl mem)
    have ne : i.val ≠ e := fun eq ↦ i.property (.inr (eq.symm ▸ he))
    exact (other _ miss).trans (ite_eq_right ne)
  refine le_trans (labelDensity n a sparse W D exc ?_ ?_) (Nat.mul_le_mul_left _ rank)
  · intro r hr
    obtain ⟨e,he,nz⟩ := diff.1 r hr
    obtain ⟨y,hy,eq⟩ := read e he
    exact ⟨y,hy,by rw [eq r (db hr)]; exact nz⟩
  intro r hr s hs same
  apply diff.2 r hr s hs
  intro e he
  obtain ⟨y,hy,eq⟩ := read e he
  exact (eq r (db hr)).symm.trans ((same y hy).trans (eq s (db hs)))

end

section

variable [Fintype 𝕜]

variable {T E : Type} {l : ℕ}

def levelSet (F : Set (Set T)) (l : ℕ) := (⋃₀ F) ×ˢ (Set.univ : Set (Fin l))

/-- A basis indexed by the used row types and the successive gaps.
Each hyperedge has a reading usedRow the prefix at each level. -/
structure Levels (U : Space 𝕜 E) (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E)
    (c : Set T → Fin l → E) (w : E → (E → 𝕜)) : Prop where
  inj : Set.InjOn r (levelSet F l)
  basis : IsBasis U (r '' levelSet F l)
  axes : Axes U (r '' levelSet F l) w
  off : Disjoint (r '' levelSet F l) Y
  tag : ∀ a ∈ ⋃₀ F, ∀ b ∈ ⋃₀ F, ∀ i j,
    (∀ e ∈ Y, w (r (a,i)) e = w (r (b,j)) e) → a = b
  ext : ∀ D ∈ F, ∀ j, c D j ∉ r '' levelSet F l
  entry : ∀ a ∈ ⋃₀ F, ∀ D ∈ F, ∃ v : 𝕜, (v ≠ 0 ↔ a ∈ D) ∧ ∀ i j,
    w (r (a,i)) (c D j) = if i ≤ j then v else 0

def MakeLevels (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → (E → 𝕜)) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ) (F : Set (Set (RowType 𝕜 t))) (l : ℕ),
    Repeated U X Y P Q t f w z H W Z σ F → Q.ncard = l → 1 ≤ l →
    ∃ (A : Set E) (r : RowType 𝕜 t × Fin l → E) (c : Set (RowType 𝕜 t) → Fin l → E),
      Levels (center U A) Y F r c w

def EdgeSize (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n a : ℕ, Sparse 𝕜 n a →
  ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space 𝕜 E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → (E → 𝕜)), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 1 ≤ l →
    ∀ D ∈ F, D.ncard ≤ 2*a

def adjacentTypes {T : Type} (F : Set (Set T)) (v : T) :=
  {u : T | u ≠ v ∧ ∃ D ∈ F, v ∈ D ∧ u ∈ D}

def Degree (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n a : ℕ, 1 ≤ a → Sparse 𝕜 n a →
  ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space 𝕜 E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → (E → 𝕜)), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 2*a+1 ≤ l →
    ∀ v, (adjacentTypes F v).ncard ≤ (2*a)^2

end

section

variable [Fintype 𝕜]

variable {T : Type}

structure PathEdges (F : Set (Set T)) (n : ℕ) (p : Fin (n+1) → T) : Prop where
  inj : Injective p
  mem : ∀ i, p i ∈ ⋃₀ F
  pairs : ∀ i : Fin n, ∃ D ∈ F, ∀ j, p j ∈ D ↔ j = i.castSucc ∨ j = i.succ

def LongPath : Prop :=
  ∀ n k : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
    ∀ {T : Type} [Fintype T] (F : Set (Set T)),
    ConnectedEdges F → (∀ v, (adjacentTypes F v).ncard ≤ k) → m ≤ (⋃₀ F).ncard →
    ∃ p, PathEdges F n p

def PathGrid (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] {l n : ℕ} (U : Space 𝕜 E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → (E → 𝕜)) (p : Fin (n+1) → T),
    Levels U Y F r c w → PathEdges F n p → n+1 ≤ l → ¬ OmitBoth n U

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y : Set E} {P Q : Set (Set E)} {t l : ℕ}
    {f : E → ℕ} {w : E → (E → 𝕜)} {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜}
    {W : Set E} {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ} {F : Set (Set (RowType 𝕜 t))}

def Schedule (Q : Set (Set E)) (σ : Set E → ℕ) (q : Fin l → Set E) :=
  (∀ i, q i ∈ Q) ∧ StrictMono (σ ∘ q)

omit [Field 𝕜] in
theorem Window.schedule {R : Set E} (win : Window P Q R W f z Z σ)
    (size : Q.ncard = l) : ∃ q : Fin l → Set E, Schedule Q σ q := by
  let S := (σ '' Q).toFinset
  have card : S.card = l := by
    rw [show S = (σ '' Q).toFinset from rfl,Set.toFinset_card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,win.inj.ncard_image,size]
  let seq := S.orderEmbOfFin card
  have get (i : Fin l) : seq i ∈ σ '' Q := Set.mem_toFinset.mp (S.orderEmbOfFin_mem card i)
  choose q sub val using get
  refine ⟨q,sub,?_⟩
  intro i j lt
  simp only [Function.comp_apply,val]
  exact seq.strictMono lt

def GapRows (Q : Set (Set E)) (W : Set E) (f : E → ℕ) (z : E → RowType 𝕜 t)
    (F : Set (Set (RowType 𝕜 t))) (q : Fin l → Set E) (r : RowType 𝕜 t × Fin l → E) : Prop :=
  (∀ i, q i ∈ Q) ∧
    ∀ a ∈ ⋃₀ F, ∀ i, r (a,i) ∈ W ∧ z (r (a,i)) = a ∧
      ∀ j, ∀ e ∈ q j, (f (r (a,i)) < f e ↔ i ≤ j)

theorem Repeated.support (h : Repeated U X Y P Q t f w z H W Z σ F)
    (ne : Q.Nonempty) : ⋃₀ F ⊆ Z := by
  obtain ⟨C,c⟩ := ne
  rw [← h.same C c]
  rintro a ⟨_,⟨e,_,rfl⟩,hit⟩
  exact hit.2

theorem Repeated.gap_rows (h : Repeated U X Y P Q t f w z H W Z σ F)
    {q : Fin l → Set E} (s : Schedule Q σ q) (hl : 1 ≤ l) :
    ∃ r, GapRows Q W f z F q r := by
  have ne : Q.Nonempty := ⟨_,s.1 ⟨0,hl⟩⟩
  obtain ⟨e,_⟩ := h.table.bundle.nonempty _ (h.win.sub (s.1 ⟨0,hl⟩))
  let _ : Nonempty E := ⟨e⟩
  have get (a : RowType 𝕜 t) (ha : a ∈ ⋃₀ F) (i : Fin l) := h.win.gap _ (s.1 i) a (h.support ne ha)
  choose! r mem code cmp using get
  refine ⟨fun p ↦ r p.1 p.2,s.1,?_⟩
  intro a ha i
  refine ⟨mem a ha i,code a ha i,?_⟩
  intro j x hx
  exact (cmp a ha i _ (s.1 j) x hx).trans s.2.le_iff_le

omit [Fintype E] [Field 𝕜] in
theorem GapRows.injective {q : Fin l → Set E} {r : RowType 𝕜 t × Fin l → E}
    (h : GapRows Q W f z F q r) (p : Pieces Q) : Set.InjOn r (levelSet F l) := by
  rintro ⟨a,i⟩ hi ⟨b,j⟩ hj eq
  obtain ⟨_,ca,cmp⟩ := h.2 _ hi.1 i
  obtain ⟨_,cb,cmp'⟩ := h.2 _ hj.1 j
  have read (k : Fin l) : i ≤ k ↔ j ≤ k := by
    obtain ⟨x,hx⟩ := p.nonempty _ (h.1 k)
    rw [← cmp k x hx,← cmp' k x hx,eq]
  exact Prod.ext (ca.symm.trans ((congrArg z eq).trans cb))
    (le_antisymm ((read j).mpr le_rfl) ((read i).mp le_rfl))

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y : Set E} {P Q : Set (Set E)} {t l : ℕ}
    {f : E → ℕ} {w : E → (E → 𝕜)} {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜}
    {W : Set E} {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ} {F : Set (Set (RowType 𝕜 t))}

theorem Repeated.chosen (h : Repeated U X Y P Q t f w z H W Z σ F)
    {q : Fin l → Set E} (s : Schedule Q σ q) (hl : 1 ≤ l) :
    ∃ c : Set (RowType 𝕜 t) → Fin l → E, ∀ D ∈ F, ∀ i,
      c D i ∈ q i ∧ Function.support (H (c D i)) ∩ Z = D ∧ ∀ j, H (c D i) = H (c D j) := by
  obtain ⟨e,_⟩ := h.table.bundle.nonempty _ (h.win.sub (s.1 ⟨0,hl⟩))
  let _ : Nonempty E := ⟨e⟩
  let o : Fin l := ⟨0,hl⟩
  have get (D) (hd : D ∈ F) : ∃ e ∈ q o, Function.support (H e) ∩ Z = D :=
    (h.same _ (s.1 o)).symm.subset hd
  choose! e mem val using get
  choose! c inc matchH using fun D hd (i : Fin l) ↦
    h.values _ (s.1 o) _ (s.1 i) _ (mem D hd)
  refine ⟨c,fun D hd i ↦ ⟨inc D hd i,?_,fun j ↦
    (matchH D hd i).symm.trans (matchH D hd j)⟩⟩
  rw [← matchH D hd i,val D hd]

theorem makeLevels : MakeLevels 𝕜 := by
  intro E _ U X Y P Q t f w z H W Z σ F l h size hl
  obtain ⟨q,s⟩ := h.win.schedule size
  obtain ⟨r,gap⟩ := h.gap_rows s hl
  obtain ⟨c,get⟩ := h.chosen s hl
  let R := ordinary X Y P
  let B := X ∪ R
  let K := r '' levelSet F l
  have row : K ⊆ R := by
    rintro _ ⟨⟨a,i⟩,ai,rfl⟩
    exact h.win.rows (gap.2 _ ai.1 i).1
  have sub : K ⊆ B := row.trans Set.subset_union_right
  obtain ⟨base,axes⟩ := h.table.axes.retained h.table.first
    (show B \ K ⊆ B from Set.sdiff_subset)
  have eq : B \ (B \ K) = K := by
    ext e
    have hsub : e ∈ K → e ∈ B := fun he ↦ sub he
    simp only [Set.mem_sdiff]
    tauto
  rw [eq] at base axes
  have inside (D) (hd : D ∈ F) (j) : c D j ∈ ⋃₀ P :=
    ⟨q j,h.win.sub (s.1 j),(get D hd j).1⟩
  refine ⟨B \ K,r,c,gap.injective (h.table.bundle.toPieces.subset h.win.sub),base,
    axes,Set.disjoint_left.mpr fun _ hk hy ↦ row hk (.inl (.inr hy)),?_,?_,?_⟩
  · intro a ha b hb i j same
    have left := gap.2 a ha i
    have right := gap.2 b hb j
    exact left.2.1.symm.trans (((h.table.tag _ (h.win.rows left.1) _
      (h.win.rows right.1)).mpr same).trans right.2.1)
  · exact fun D hd j mem ↦ row mem (.inr (inside D hd j))
  · intro a ha D hd
    let o : Fin l := ⟨0,hl⟩
    have az := h.support ⟨_,s.1 o⟩ ha
    refine ⟨H (c D o) a,?_,?_⟩
    · exact (and_iff_left az).symm.trans (Set.ext_iff.mp (get D hd o).2.1 a)
    intro i j
    obtain ⟨mem,code,cmp⟩ := gap.2 a ha i
    simp only [h.table.entry _ (h.win.rows mem) _ (inside D hd j),code,
      cmp j _ (get D hd j).1,(get D hd j).2.2 o]

end

section

variable [Fintype 𝕜]

namespace Incidence

theorem range_bound {I E : Type} [Fintype I] (f : I → E) :
    (Set.range f).ncard ≤ Nat.card I := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective

variable {E T : Type} {U : Space 𝕜 E} {Y : Set E} {F : Set (Set T)} {l : ℕ}
    {r : T × Fin l → E} {c : Set T → Fin l → E} {w : E → (E → 𝕜)}

omit [Fintype 𝕜] in
theorem read_iff (tab : Levels U Y F r c w) {D : Set T} (d : D ∈ F) {a : T} (ha : a ∈ D)
    (i j : Fin l) : w (r (a,i)) (c D j) ≠ 0 ↔ i ≤ j := by
  obtain ⟨v,hv,read⟩ := tab.entry a (Set.subset_sUnion_of_mem d ha) D d
  rw [read]
  simp [hv.mpr ha]

omit [Fintype 𝕜] in
theorem rows (tab : Levels U Y F r c w) {D : Set T} (d : D ∈ F) :
    Distinct (fun i x ↦ w x i) (Y ∪ Set.range (c D))
      (r '' (D ×ˢ (Set.univ : Set (Fin l)))) := by
  constructor
  · rintro _ ⟨⟨a,i⟩,⟨ha,_⟩,rfl⟩
    exact ⟨c D i,.inr (Set.mem_range_self i),(read_iff tab d ha i i).mpr le_rfl⟩
  rintro _ ⟨⟨a,i⟩,⟨ha,_⟩,rfl⟩ _ ⟨⟨b,j⟩,⟨hb,_⟩,rfl⟩ eq
  have same := tab.tag a (Set.subset_sUnion_of_mem d ha) b (Set.subset_sUnion_of_mem d hb)
    i j (fun e he ↦ eq e (.inl he))
  have time : i = j := le_antisymm
    ((read_iff tab d ha i j).mp ((eq _ (.inr (Set.mem_range_self j))).trans_ne
      ((read_iff tab d hb j j).mpr le_rfl)))
    ((read_iff tab d hb j i).mp ((eq _ (.inr (Set.mem_range_self i))).symm.trans_ne
      ((read_iff tab d ha i i).mpr le_rfl)))
  rw [same,time]

end Incidence

theorem edgeSize_of_rows (rows : RowDensity 𝕜) : EdgeSize 𝕜 := by
  intro n a sparse E T _ _ l U Y F r c w exc tab small pos D d
  have sub : D ×ˢ (Set.univ : Set (Fin l)) ⊆ levelSet F l :=
    fun _ h ↦ ⟨Set.subset_sUnion_of_mem d h.1,h.2⟩
  have off : Disjoint (r '' levelSet F l) (Y ∪ Set.range (c D)) := by
    refine Set.disjoint_union_right.mpr ⟨tab.off,Set.disjoint_left.mpr ?_⟩
    rintro _ mem ⟨j,rfl⟩
    exact tab.ext D d j mem
  have bound := rows n a sparse U _ _ _ w exc tab.basis tab.axes (Set.image_mono sub) off
    (Incidence.rows tab d)
  rw [(tab.inj.mono sub).ncard_image,Set.ncard_prod,Set.ncard_univ,Nat.card_fin] at bound
  have sz := Incidence.range_bound (c D)
  rw [Nat.card_fin] at sz
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ _ := bound
    _ ≤ a * (l+l) := Nat.mul_le_mul_left _ ((Set.ncard_union_le _ _).trans (Nat.add_le_add small sz))
    _ = 2*a*l := by ring

end

section

variable [Fintype 𝕜]

namespace Incidence

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {w : E → (E → 𝕜)} {B : Set E}
    {n a k : ℕ}

/-- A column indexed by a pair has its own private row and a nonempty
prefix of the common rows. The two tests recover both indices. -/
theorem columns (col : ColumnDensity 𝕜) (sparse : Sparse 𝕜 n a) (exc : OmitBoth n U)
    (basis : IsBasis U B) (axes : Axes U B w)
    (x y : Fin k → E) (p : Fin k × Fin k → E)
    (subx : ∀ i, x i ∈ B) (suby : ∀ i, y i ∈ B)
    (common : ∀ i j h, w (x i) (p (j,h)) ≠ 0 ↔ i ≤ h)
    (privateRow : ∀ i j h, w (y i) (p (j,h)) ≠ 0 ↔ i = j) :
    k*k ≤ a * (k+k) := by
  let R := Set.range x ∪ Set.range y
  let A := B \ (B \ R)
  have left (i) : x i ∈ A := ⟨subx i,fun h ↦ h.2 (.inl (Set.mem_range_self i))⟩
  have right (i) : y i ∈ A := ⟨suby i,fun h ↦ h.2 (.inr (Set.mem_range_self i))⟩
  have recover (i j : Fin k × Fin k) (same : ∀ e ∈ A, w e (p i) = w e (p j)) : i = j := by
    rcases i with ⟨d,h⟩
    rcases j with ⟨b,l⟩
    refine Prod.ext ((privateRow d b l).mp ?_) (le_antisymm ?_ ?_)
    · exact (same _ (right d)).symm.trans_ne ((privateRow d d h).mpr rfl)
    · exact (common h b l).mp ((same _ (left h)).symm.trans_ne ((common h d h).mpr le_rfl))
    · exact (common l d h).mp ((same _ (left l)).trans_ne ((common l b l).mpr le_rfl))
  have distinct : Distinct w A (Set.range p) := by
    constructor
    · rintro _ ⟨⟨i,h⟩,rfl⟩
      exact ⟨x h,left h,(common h i h).mpr le_rfl⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ same
    exact congrArg p (recover i j same)
  have inj : Function.Injective p := fun i j eq ↦ recover i j (fun _ _ ↦ by rw [eq])
  have retain := axes.retained basis (show B \ R ⊆ B from Set.sdiff_subset)
  have bound := col n a sparse _ A _ w (paddedExclusion n U (B \ R) exc).1
    retain.1 retain.2 distinct
  have card : A.ncard ≤ k+k := by
    have sub : A ⊆ R := fun _ h ↦ by_contra fun miss ↦ h.2 ⟨h.1,miss⟩
    have small := (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (range_bound x) (range_bound y)))
    rwa [Nat.card_fin] at small
  rw [Set.ncard_range_of_injective inj,Nat.card_prod,Nat.card_fin] at bound
  exact bound.trans (Nat.mul_le_mul_left _ card)

end Incidence
end

section

variable [Fintype 𝕜]

namespace Incidence

variable {T : Type} [Fintype T] {F : Set (Set T)} {k : ℕ}

private theorem cover_size (P : Set (Set T)) (small : ∀ D ∈ P, D.ncard ≤ k) :
    (⋃₀ P).ncard ≤ k * P.ncard := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert D P fresh _ ih =>
    rw [Set.sUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.mul_succ,Nat.add_comm _ k]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small D (Set.mem_insert _ _))
      (ih (fun C c ↦ small C (Set.mem_insert_of_mem _ c))))

theorem incident (v : T) (small : ∀ D ∈ F, D.ncard ≤ k)
    (many : k^2 < (adjacentTypes F v).ncard) :
    ∃ (D : Fin (k+1) → Set T) (u : Fin (k+1) → T),
      (∀ i, D i ∈ F) ∧ (∀ i, v ∈ D i) ∧ (∀ i, u i ∈ D i) ∧
        ∀ i j, u i ∈ D j → i = j := by
  let candidates := {P : Set (Set T) | P ⊆ {D ∈ F | v ∈ D} ∧ adjacentTypes F v ⊆ ⋃₀ P}
  have existsCover : candidates.Nonempty := by
    refine ⟨{D ∈ F | v ∈ D},Set.Subset.rfl,?_⟩
    rintro x ⟨_,D,d,hv,hx⟩
    exact ⟨D,⟨d,hv⟩,hx⟩
  obtain ⟨P,⟨sub,cov⟩,least⟩ := Set.exists_min_image candidates Set.ncard
    candidates.toFinite existsCover
  have enough : k+1 ≤ P.ncard := by
    by_contra! few
    have bd := cover_size P (k := k) (fun D d ↦ small D (sub d).1)
    rw [pow_two] at many
    exact many.not_ge ((Set.ncard_le_ncard cov).trans (bd.trans
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ few))))
  have witness (D : Set T) (d : D ∈ P) : ∃ u ∈ D, ∀ B ∈ P, u ∈ B → D = B := by
    have miss : ¬ adjacentTypes F v ⊆ ⋃₀ (P \ {D}) := by
      intro cover
      have bound := least (P \ {D}) ⟨Set.sdiff_subset.trans sub,cover⟩
      rw [Set.ncard_sdiff_singleton_of_mem d] at bound
      omega
    obtain ⟨u,hu,out⟩ := Set.not_subset.mp miss
    have unique (B : Set T) (b : B ∈ P) (ub : u ∈ B) : D = B := by
      by_contra ne
      exact out ⟨B,⟨b,Ne.symm ne⟩,ub⟩
    obtain ⟨B,b,ub⟩ := cov hu
    exact ⟨u,by rw [unique B b ub]; exact ub,unique⟩
  obtain ⟨Q,inc,size⟩ := Set.exists_subset_card_eq enough
  let g := (Fintype.equivFinOfCardEq
    (show Fintype.card Q = k+1 by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size])).symm
  have mem (i) := inc (g i).property
  choose u hit uniq using fun i ↦ witness _ (mem i)
  exact ⟨fun i ↦ (g i).val,u,fun i ↦ (sub (mem i)).1,fun i ↦ (sub (mem i)).2,hit,
    fun i j h ↦ g.injective (Subtype.ext (uniq i _ (mem j) h))⟩

end Incidence
end

section

variable [Fintype 𝕜]

theorem degree_of_size (col : ColumnDensity 𝕜) (size : EdgeSize 𝕜) : Degree 𝕜 := by
  intro n a _ sparse E T _ _ l U Y F r c w exc tab small levels v
  by_contra! many
  have edge := size n a sparse U Y F r c w exc tab small (by omega)
  obtain ⟨D,u,mem,centered,hit,unique⟩ := Incidence.incident v edge many
  let k := 2*a+1
  let level : Fin k → Fin l := Fin.castLE levels
  let first : Fin l := ⟨0,by omega⟩
  have usedRow (i : Fin k) : u i ∈ ⋃₀ F := Set.subset_sUnion_of_mem (mem i) (hit i)
  have used : v ∈ ⋃₀ F := Set.subset_sUnion_of_mem (mem 0) (centered 0)
  have bound : k*k ≤ a*(k+k) := by
    apply Incidence.columns col sparse exc tab.basis tab.axes
      (fun i ↦ r (v,level i)) (fun i ↦ r (u i,first))
      (fun p ↦ c (D p.1) (level p.2))
    · exact fun i ↦ ⟨(v,level i),⟨used,Set.mem_univ _⟩,rfl⟩
    · exact fun i ↦ ⟨(u i,first),⟨usedRow i,Set.mem_univ _⟩,rfl⟩
    · exact fun i j h ↦ Incidence.read_iff tab (mem j) (centered j) (level i) (level h)
    intro i j h
    change w (r (u i,first)) (c (D j) (level h)) ≠ 0 ↔ i = j
    have low : first ≤ level h := Nat.zero_le _
    have iff : u i ∈ D j ↔ i = j := ⟨unique i j,fun eq ↦ eq ▸ hit i⟩
    obtain ⟨a,h,read⟩ := tab.entry _ (usedRow i) _ (mem j)
    rw [read,ite_eq_left low,h,iff]
  have lt : a*(k+k) < k*k := by
    calc
      _ = 2*a*k := by ring
      _ < k*k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  exact lt.not_ge bound

end

/- GGW (2007), Lemmas 5.1 and 5.4. Successive levels on a shortest
path of row types give the horizontal edges of the grid. -/
open Grid (Vertex Edge)
open Grid.GridBasis (start finish)

section

variable [Fintype 𝕜]

namespace PathGrid

variable {n : ℕ} {E : Type} {V : Space 𝕜 E} {g : Vertex n → E}

def potential (y : (Vertex n → 𝕜)) (v : Vertex n) : 𝕜 :=
  ∑ k : Fin (n+1), if k ≤ v.2 then y (v.1,k) else 0

omit [Fintype 𝕜] in
theorem start_level (y : (Vertex n → 𝕜)) (i : Fin (n+1)) :
    potential y (i,0) = y (i,0) := by
  unfold potential
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp
  intro j _ ne
  exact ite_eq_right (fun h ↦ ne (le_antisymm h (Fin.zero_le _)))

omit [Fintype 𝕜] in
theorem step (y : (Vertex n → 𝕜)) (i : Fin (n+1)) (j : Fin n) :
    potential y (i,j.succ) = potential y (i,j.castSucc) + y (i,j.succ) := by
  have inc (k : Fin (n+1)) :
      (if k ≤ j.succ then y (i,k) else 0) =
      (if k ≤ j.castSucc then y (i,k) else 0) + (if k = j.succ then y (i,k) else 0) := by
    by_cases eq : k = j.succ
    · have lt : j.castSucc < j.succ := Nat.lt_succ_self _
      simp [eq,lt.not_ge]
    have same : k ≤ j.succ ↔ k ≤ j.castSucc := by
      change k.val ≤ j.val + 1 ↔ k.val ≤ j.val
      have : k.val ≠ j.val + 1 := fun h ↦ eq (Fin.ext h)
      omega
    simp [same,eq]
  simp only [potential,inc,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem onto : Surjective (potential (𝕜 := 𝕜) (n := n)) := by
  apply Finite.injective_iff_surjective.mp
  intro x y eq
  funext ⟨i,j⟩
  induction j using Fin.induction with
  | zero => rw [← start_level x i,← start_level y i,eq]
  | succ k _ =>
    have same := congrFun eq (i,k.succ)
    rw [step,step,eq] at same
    exact add_left_cancel same

theorem realize (inj : Injective g) (basis : IsBasis V (Set.range g)) (q : (Vertex n → 𝕜)) :
    ∃ x ∈ V, potential (x ∘ g) = q := by
  obtain ⟨y,rfl⟩ := onto q
  have full : project V (Set.range g) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact basis.1
  let target (a : Set.range g) := extend g y 0 a.val
  obtain ⟨x,hx,same⟩ := mem_project.mp (show target ∈ project V (Set.range g) from
    full.ge Submodule.mem_top)
  refine ⟨x,hx,congrArg potential (funext fun i ↦ ?_)⟩
  exact (congrFun same ⟨g i,Set.mem_range_self _⟩).trans (inj.extend_apply y 0 i)

/-- Normalize along the path so that every horizontal reading is
zero precisely on equal potentials. There is no compatibility
condition around a cycle because the row types form a path. -/
theorem minor [Fintype E] (inj : Injective g) (basis : IsBasis V (Set.range g))
    (horizontal : ∀ i : Fin n, ∃ a b : 𝕜, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ j : Fin (n+1), ∃ e : E, ∀ x ∈ V,
        x e = potential (x ∘ g) (i.castSucc,j) * a + potential (x ∘ g) (i.succ,j) * b) :
    Contains V (Grid.gradient n) := by
  choose a b ha hb H using horizontal
  let s : Fin (n+1) → 𝕜 := Fin.induction 1 (fun i c ↦ -(b i / a i) * c)
  have recS (i : Fin n) : s i.succ = -(b i / a i) * s i.castSucc := by
    simp [s]
  have nz (i : Fin (n+1)) : s i ≠ 0 := by
    induction i using Fin.induction with
    | zero => simp [s]
    | succ k h => rw [recS]; exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hb _) (ha _))) h
  let p (x : E → 𝕜) (v : Vertex n) := potential (x ∘ g) v * s v.1
  have edge (e : Edge n) : ∃ i : E, ∀ x ∈ V, x i = 0 ↔ p x (Grid.GridBasis.start e) = p x (finish e) := by
    rcases e with ⟨i,j⟩|⟨i,j⟩
    · obtain ⟨h,read⟩ := H i j
      refine ⟨h,fun x hx ↦ ?_⟩
      rw [read x hx]
      change _ ↔ potential (x ∘ g) (i.castSucc,j) * s i.castSucc =
        potential (x ∘ g) (i.succ,j) * s i.succ
      rw [recS,← mul_assoc,mul_left_inj' (nz _),mul_neg,← mul_div_assoc,← neg_div,
        eq_div_iff (ha i),add_eq_zero_iff_eq_neg]
    refine ⟨g (i,j.succ),fun x _ ↦ ?_⟩
    change (x ∘ g) (i,j.succ) = 0 ↔ potential (x ∘ g) (i,j.castSucc) * s i =
      potential (x ∘ g) (i,j.succ) * s i
    rw [step,mul_left_inj' (nz _),eq_comm (a := potential (x ∘ g) (i,j.castSucc)),add_eq_left]
  choose f hf using edge
  refine contains_grid V f ?_ (fun x hx ↦ ⟨p x,fun i ↦ hf i x hx⟩)
  intro q
  obtain ⟨x,hx,eq⟩ := realize inj basis (fun i ↦ q i / s i.1)
  have same : p x = q := by
    funext i
    simp [p,eq,div_mul_cancel₀ _ (nz _)]
  exact ⟨x,hx,fun e ↦ by rw [hf _ x hx,same]⟩

end PathGrid
end

section

namespace PathGrid

variable {n : ℕ} {E : Type} [Fintype E] {V : Space 𝕜 E} {g : Vertex n → E}
    {w : E → E → 𝕜}

theorem horizontal (inj : Injective g) (basis : IsBasis V (Set.range g))
    (axes : Axes V (Set.range g) w) (i : Fin n) (j : Fin (n+1)) (e : E)
    (v : Fin (n+1) → 𝕜) (live : ∀ k, v k ≠ 0 ↔ k = i.castSucc ∨ k = i.succ)
    (reading : ∀ a : Vertex n, w (g a) e = if a.2 ≤ j then v a.1 else 0)
    (x : E → 𝕜) (hx : x ∈ V) :
    x e = potential (x ∘ g) (i.castSucc,j) * v i.castSucc +
      potential (x ∘ g) (i.succ,j) * v i.succ := by
  have all (B : Set E) (eq : B = Set.range g) : B.toFinset = univ.image g := by
    ext a
    simp [eq]
  have val := congrFun (basis.expand axes hx) e
  rw [all _ rfl,sum_image inj.injOn,Finset.sum_apply] at val
  simp only [Pi.smul_apply,smul_eq_mul,reading,Fintype.sum_prod_type] at val
  have ne : i.castSucc ≠ i.succ := (show i.castSucc < i.succ from Nat.lt_succ_self _).ne
  calc
    _ = ∑ a, potential (x ∘ g) (a,j) * v a := by
      simpa only [potential,sum_mul,Function.comp_apply,mul_ite,mul_zero,ite_mul,zero_mul] using val
    _ = ∑ a ∈ ({i.castSucc,i.succ} : Finset _), potential (x ∘ g) (a,j) * v a := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro a _ out
      have zero : v a = 0 := not_ne_iff.mp (mt (live a).mp (by simpa using out))
      rw [zero,mul_zero]
    _ = _ := by rw [sum_pair ne]

end PathGrid
end

section

variable [Fintype 𝕜]

theorem pathGrid : PathGrid 𝕜 := by
  intro E T _ _ l n U Y F r c w p tab path size excluded
  let level := Fin.castLE size
  let g (a : Vertex n) := r (p a.1,level a.2)
  have pos (a : Vertex n) : (p a.1,level a.2) ∈ levelSet F l :=
    ⟨path.mem a.1,Set.mem_univ _⟩
  have inj : Injective g := by
    intro a b same
    have pair := tab.inj (pos a) (pos b) same
    apply Prod.ext
    · exact path.inj (congrArg Prod.fst pair)
    exact Fin.ext (congrArg (fun q : T × Fin l ↦ q.2.val) pair)
  let B := r '' levelSet F l
  let D := B \ Set.range g
  have sub : Set.range g ⊆ B := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,pos a,rfl⟩
  have rest : B \ D = Set.range g := by
    ext i
    have le : i ∈ Set.range g → i ∈ B := fun h ↦ sub h
    simp only [D,Set.mem_sdiff]
    tauto
  obtain ⟨basis,axes⟩ := tab.axes.retained tab.basis (show D ⊆ B from Set.sdiff_subset)
  change IsBasis (center U D) (B \ D) at basis
  change Axes (center U D) (B \ D) w at axes
  rw [rest] at basis axes
  apply (paddedExclusion n U D excluded).1.1
  apply PathGrid.minor inj basis
  intro i
  obtain ⟨A,mem,pairs⟩ := path.pairs i
  choose v live read using fun k ↦ tab.entry _ (path.mem k) A mem
  have nz (k) := (live k).trans (pairs k)
  refine ⟨v i.castSucc,v i.succ,(nz _).mpr (.inl rfl),(nz _).mpr (.inr rfl),?_⟩
  intro j
  refine ⟨c A (level j),PathGrid.horizontal inj basis axes i j _ v nz ?_⟩
  intro a
  exact read a.1 (level a.2) (level j)

end
end GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW
end
