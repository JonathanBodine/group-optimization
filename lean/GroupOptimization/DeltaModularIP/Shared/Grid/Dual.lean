import GroupOptimization.DeltaModularIP.Shared.Grid.FewTypes

/-! # Contracting surplus terminals while retaining a specified link -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

namespace Reserve

variable {E : Type} [Fintype E] {U : Space E} {J C X : Set E}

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

theorem twice (U : Space E) (C J X : Set E) :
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

theorem keepLink :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T J : Set E) (k : ℕ),
      Disjoint S T → rk U (S ∪ T) = (S ∪ T).ncard →
      LinkingSet U S T J → capacity U S T J = k → Keep U S T J k := by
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Selecting an exact capacity between the initial overlap and the minimum cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem exactLink :
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
      Disjoint S T → overlap U S T ≤ k → Connects U S T k →
      ∃ J : Set E, LinkingSet U S T J ∧ capacity U S T J = k := by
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

theorem pinShrink :
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
      Disjoint S T → rk U (S ∪ T) = (S ∪ T).ncard → Connects U S T k →
      ∃ J : Set E, LinkingSet U S T J ∧ capacity U S T J = k ∧ Keep U S T J k := by
  intro E _ U S T k sep ind high
  have low : overlap U S T ≤ k := by
    have := Capacity.card U S
    have := Capacity.card U T
    rw [Set.ncard_union_eq sep] at ind
    unfold overlap
    omega
  obtain ⟨J,link,eq⟩ := exactLink U S T k sep low high
  exact ⟨J,link,eq,keepLink U S T J k sep ind link eq⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Shrinking two terminals of joint nullity at most two -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {C D B : Set E}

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
  have := Many.order_le U (C \ B)
  have := Many.order_le U (D \ B)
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

theorem testShrink :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (C D : Set E) (t : ℕ),
      Disjoint C D → nullity U (C ∪ D) ≤ 2 → Connects U C D (t+2) →
        ∃ X ⊆ C, ∃ Y ⊆ D, ∃ I ⊆ C ∪ D,
          X.ncard = t ∧ Y.ncard = t ∧ Connects (center U I) X Y t ∧
          center (center U I) (X ∪ Y) = center U (C ∪ D) := by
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Linear combinations of the unit face boundaries

Each of the four sides places the coefficient of a square on one grid
edge. At a shared edge only the two adjacent coefficients contribute.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Faces

open Binary Function Finset

variable {I J : Type} [Fintype I] [DecidableEq J]

def scatter (f : I → J) : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
  ∑ i, (LinearMap.proj i).smulRight (Pi.single (f i) 1)

theorem at_image {f : I → J} (inj : Injective f) (x : I → ZMod 2) (i : I) :
    scatter f x (f i) = x i := by
  rw [scatter,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro k _ ne
  simp [show f i ≠ f k from fun eq ↦ ne (inj eq.symm)]

theorem off_image {f : I → J} {j : J} (away : ∀ i, f i ≠ j) (x : I → ZMod 2) :
    scatter f x j = 0 := by
  simp [scatter,LinearMap.sum_apply,Finset.sum_apply,Ne.symm (away _)]

theorem dot [Fintype J] (f : I → J) (x : I → ZMod 2) (y : J → ZMod 2) :
    y ⬝ᵥ scatter f x = ∑ i, x i * y (f i) := by
  simp [scatter,LinearMap.sum_apply,dotProduct_sum,dotProduct_smul,dotProduct_single]

variable {n : ℕ}

abbrev Face (n : ℕ) := Fin n × Fin n

def bottom (x : Face n) : Edge n := .inl (x.1,x.2.castSucc)
def top (x : Face n) : Edge n := .inl (x.1,x.2.succ)
def left (x : Face n) : Edge n := .inr (x.1.castSucc,x.2)
def right (x : Face n) : Edge n := .inr (x.1.succ,x.2)

theorem bottom_inj : Injective (bottom (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [bottom]

theorem top_inj : Injective (top (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [top]

theorem left_inj : Injective (left (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [left]

theorem right_inj : Injective (right (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [right]

def cycle (n : ℕ) : (Face n → ZMod 2) →ₗ[ZMod 2] (Edge n → ZMod 2) :=
  scatter bottom - scatter top - scatter left + scatter right

theorem perpendicular : LinearMap.range (cycle n) ≤ dual (gradient n) := by
  rintro _ ⟨x,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨y,rfl⟩
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,dotProduct_add,dotProduct_sub,dot,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ _
  simp [bottom,top,left,right,difference]
  ring

def across : Edge n → Edge (n+1)
  | .inl (i,j) => right (i.castSucc,j)
  | .inr (i,j) => top (i,j.castSucc)

theorem across_inj : Injective (across (n := n)) := by
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) <;> simp [across,right,top]

theorem value (x : Face (n+1) → ZMod 2) (e : Edge n) :
    cycle (n+1) x (across e) = difference n x e := by
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply]
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · let a := across (Sum.inl (i,j))
    have zero₁ : scatter bottom x a = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    have zero₂ : scatter top x a = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    have l : scatter left x a = x (i.succ,j) := at_image left_inj x (i.succ,j)
    have r : scatter right x a = x (i.castSucc,j) := at_image right_inj x (i.castSucc,j)
    rw [zero₁,zero₂,l,r]
    simp [difference,sub_eq_add_neg,add_comm]
  let a := across (Sum.inr (i,j))
  have zero₁ : scatter left x a = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have zero₂ : scatter right x a = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have b : scatter bottom x a = x (i,j.succ) := at_image bottom_inj x (i,j.succ)
  have t : scatter top x a = x (i,j.castSucc) := at_image top_inj x (i,j.castSucc)
  rw [zero₁,zero₂,b,t,sub_zero,add_zero]
  exact (by decide : ∀ a b : ZMod 2, a-b = b-a) _ _

theorem first (x : Face (n+1) → ZMod 2) :
    cycle (n+1) x (bottom (0,0)) = x (0,0) := by
  have zero₁ : scatter top x (bottom (0,0)) = 0 := off_image (by simp [top,bottom]) x
  have zero₂ : scatter left x (bottom (0,0)) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have zero₃ : scatter right x (bottom (0,0)) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply,
    at_image bottom_inj,zero₁,zero₂,zero₃,sub_zero,add_zero]

end GroupOptimization.DeltaModularIP.Shared.Grid.Faces

end

/-! # The smaller grid in the dual

A potential with zero differences is constant. Applied to the face
coefficients on the smaller grid, this proves independence of the face
boundaries using one exterior edge. Applied to the larger grid, it gives
the dimension bound showing that they span the dual.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Module Function Binary Replication

namespace Faces

variable {n : ℕ}

theorem constant {x : Vertex n → ZMod 2} (zero : difference n x = 0) (i j : Fin (n+1)) :
    x (i,j) = x (0,0) := by
  have along : x (i,j) = x (0,j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have eq : x (k.castSucc,j) - x (k.succ,j) = 0 := congrFun zero (.inl (k,j))
      exact (sub_eq_zero.mp eq).symm.trans ih
  refine along.trans ?_
  clear along
  induction j using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have eq : x (0,k.castSucc) - x (0,k.succ) = 0 := congrFun zero (.inr (0,k))
    exact (sub_eq_zero.mp eq).symm.trans ih

theorem nullity (n : ℕ) : finrank (ZMod 2) (LinearMap.ker (difference n)) ≤ 1 := by
  let t : Vertex n → ZMod 2 := fun _ ↦ 1
  have sub : LinearMap.ker (difference n) ≤ Submodule.span (ZMod 2) {t} := by
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x (0,0),?_⟩
    funext ⟨i,j⟩
    simpa [t] using (constant (LinearMap.mem_ker.mp hx) i j).symm
  have ne : t ≠ 0 := fun eq ↦ one_ne_zero (congrFun eq (0,0))
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton ne)

theorem cycle_inj (n : ℕ) : Injective (cycle (n+1)) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have zero := LinearMap.mem_ker.mp hx
  have flat : difference n x = 0 := funext fun e ↦
    (value x e).symm.trans (congrFun zero (across e))
  have base : x (0,0) = 0 := (first x).symm.trans (congrFun zero _)
  change x = 0
  exact funext fun ⟨i,j⟩ ↦ (constant flat i j).trans base

theorem basis (n : ℕ) : LinearMap.range (cycle (n+1)) = dual (gradient (n+1)) := by
  apply Submodule.eq_of_le_of_finrank_le perpendicular
  have rank := (difference (n+1)).finrank_range_add_finrank_ker
  rw [finrank_pi] at rank
  have ker := nullity (n+1)
  have duality := finrank_add_finrank_dual (gradient (n+1))
  have sizes : Fintype.card (Edge (n+1)) + 1 =
      Fintype.card (Vertex (n+1)) + Fintype.card (Face (n+1)) := by
    simp only [Edge,Vertex,Face,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [LinearMap.finrank_range_of_inj (cycle_inj n),finrank_pi]
  unfold gradient at duality ⊢
  omega

end Faces

theorem dualGrid :
    open Finset Matrix Cap Saturation in
    open scoped Classical in
    ∀ n : ℕ, HasMinor (dual (gradient (n+1))) (gradient n) := by
  intro n
  have eq : Replication.copies (dual (gradient (n+1))) Faces.across = gradient n := by
    rw [← Faces.basis]
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,funext fun e ↦ (Faces.value y e).symm⟩
    rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,funext fun e ↦ Faces.value y e⟩
  rw [← eq]
  exact Minor.refl.has.read_inj Faces.across_inj

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Reading the part of a square boundary on one side of a cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary
open scoped Classical

noncomputable section

variable {n : ℕ} (S : Set (Edge n)) (i j : Fin n)

def weight (e : Edge n) : ZMod 2 := if e ∈ S then 1 else 0

def coordinate (e : Edge n) : (S → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  if h : e ∈ S then LinearMap.proj ⟨e,h⟩ else 0

def boundary : (S → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  coordinate S (.inl (i,j.castSucc)) - coordinate S (.inl (i,j.succ)) -
  coordinate S (.inr (i.castSucc,j)) + coordinate S (.inr (i.succ,j))

theorem read_coordinate (e : Edge n) (x : Edge n → ZMod 2) :
    coordinate S e (restrictCoords _ S x) = weight S e * x e := by
  by_cases h : e ∈ S
  · rw [coordinate,dite_eq_left h,weight,ite_eq_left h,one_mul]
    rfl
  simp [coordinate,h,weight]

theorem on_section (x : S → ZMod 2) (hx : x ∈ sectionSpace (gradient n) S) :
    boundary S i j x = 0 := by
  obtain ⟨u,⟨y,rfl⟩,h₀,rfl⟩ := mem_sectionSpace.mp hx
  have h (e : Edge n) : coordinate S e (restrictCoords _ S (difference n y)) =
      difference n y e := by
    by_cases he : e ∈ S
    · rw [read_coordinate,weight,ite_eq_left he,one_mul]
    · have hz : difference n y e = 0 := congrFun h₀ ⟨e,he⟩
      rw [read_coordinate,hz,mul_zero]
  simp only [boundary,LinearMap.add_apply,LinearMap.sub_apply,h]
  simp [difference]
  abel

def touches (v : Vertex n) : Prop :=
  (v.1 = i.castSucc ∨ v.1 = i.succ) ∧ (v.2 = j.castSucc ∨ v.2 = j.succ)

theorem off_square (v : Vertex n) (hv : ¬ touches i j v) :
    boundary S i j (restrictCoords _ S (difference n (Pi.single v 1))) = 0 := by
  have ha : (i.castSucc,j.castSucc) ≠ v := by rintro rfl; simp [touches] at hv
  have hb : (i.succ,j.castSucc) ≠ v := by rintro rfl; simp [touches] at hv
  have hc : (i.castSucc,j.succ) ≠ v := by rintro rfl; simp [touches] at hv
  have hd : (i.succ,j.succ) ≠ v := by rintro rfl; simp [touches] at hv
  simp [boundary,read_coordinate,difference,Pi.single_apply,ha,hb,hc,hd]

end

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A mixed face has a vertex detecting the cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary

variable {n : ℕ} {S : Set (Edge n)} {i j : Fin n}

theorem witness (h : Mixed S i j) :
    ∃ v, touches i j v ∧
      boundary S i j (restrictCoords _ S (difference n (Pi.single v 1))) = 1 := by
  classical
  by_contra! hf
  have hz (v) (hv : touches i j v) :
      boundary S i j (restrictCoords _ S (difference n (Pi.single v 1))) = 0 :=
    (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ (hf v hv)
  have h₁ := hz (i.castSucc,j.castSucc) (by simp [touches])
  have h₂ := hz (i.succ,j.castSucc) (by simp [touches])
  have h₃ := hz (i.castSucc,j.succ) (by simp [touches])
  have hi : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have hj : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  simp [boundary,read_coordinate,difference,Pi.single_apply,hi,hj,hi.symm,hj.symm] at h₁ h₂ h₃
  have hw (e) (he : e ∈ sides i j) : weight S e = weight S (.inl (i,j.castSucc)) := by
    simp only [sides,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl|rfl|rfl <;> grind
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := h
  have := (hw a ha).trans (hw b hb).symm
  simp [weight,ha',hb'] at this

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Disjoint mixed faces give independent tests on the cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary

variable {n : ℕ}

theorem disjoint_bound {I : Type} [Fintype I] (S : Set (Edge n)) (a b : I → Fin n)
    (hm : ∀ i, Mixed S (a i) (b i))
    (hd : ∀ i j, i ≠ j → ∀ v, touches (a i) (b i) v → ¬ touches (a j) (b j) v) :
    Nat.card I ≤ cutOrder (gradient n) S := by
  classical
  choose v hv he using fun i ↦ witness (hm i)
  refine card_le_cutOrder_of_forms _ _ (fun i ↦ boundary S (a i) (b i))
    (fun x hx i ↦ on_section _ _ _ x hx) ?_
  intro i
  refine ⟨_,⟨Pi.single (v i) 1,rfl⟩,?_⟩
  intro j
  split
  · subst j
    exact he i
  · exact off_square S (a j) (b j) (v i) (hd i j (by assumption) _ (hv i))

/-- Rows with the same parity cannot touch unless they coincide. -/
theorem parity_eq {i j : Fin n} {z : Fin (n+1)}
    (h : i.val % 2 = j.val % 2) (hi : z = i.castSucc ∨ z = i.succ)
    (hj : z = j.castSucc ∨ z = j.succ) : i = j := by
  have hi' : z.val = i.val ∨ z.val = i.val + 1 := hi.imp
    (fun e ↦ congrArg Fin.val e) (fun e ↦ congrArg Fin.val e)
  have hj' : z.val = j.val ∨ z.val = j.val + 1 := hj.imp
    (fun e ↦ congrArg Fin.val e) (fun e ↦ congrArg Fin.val e)
  omega

private theorem by_parity (T : Set (Fin n)) (w : ℕ)
    (h : ∀ k : ℕ, Nat.card {i : Fin n // i ∈ T ∧ i.val % 2 = k} ≤ w) :
    Nat.card T ≤ 2 * w := by
  classical
  let A := {i : Fin n // i ∈ T ∧ i.val % 2 = 0}
  let B := {i : Fin n // i ∈ T ∧ i.val % 2 = 1}
  let f : T → A ⊕ B := fun i ↦ if he : i.val.val % 2 = 0 then
    Sum.inl ⟨i.val,i.property,he⟩ else Sum.inr ⟨i.val,i.property,by omega⟩
  have hi : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    simpa [f,apply_dite (Sum.elim (Subtype.val : A → Fin n) (Subtype.val : B → Fin n))]
      using congrArg (Sum.elim (Subtype.val : A → Fin n) (Subtype.val : B → Fin n)) he
  calc
    Nat.card T ≤ Nat.card (A ⊕ B) := Nat.card_le_card_of_injective _ hi
    _ ≤ 2 * w := by rw [Nat.card_sum,two_mul]; exact Nat.add_le_add (h 0) (h 1)

/-- A cut of order w meets at most 2w mixed lines in each direction. -/
theorem mixedLines :
    ∀ (n : ℕ) (S : Set (Edge n)),
      Nat.card (rows S) ≤ 2 * cutOrder (gradient n) S ∧
      Nat.card (cols S) ≤ 2 * cutOrder (gradient n) S := by
  classical
  intro n S
  constructor
  · apply by_parity
    intro k
    let I := {i : Fin n // i ∈ rows S ∧ i.val % 2 = k}
    choose b hb using fun i : I ↦ (show ∃ j, Mixed S i.val j from i.property.1)
    refine disjoint_bound S (fun i : I ↦ i.val) b hb ?_
    intro i j hn v hvi hvj
    exact hn (Subtype.ext (parity_eq (i.property.2.trans j.property.2.symm) hvi.1 hvj.1))
  · apply by_parity
    intro k
    let I := {j : Fin n // j ∈ cols S ∧ j.val % 2 = k}
    choose a ha using fun j : I ↦ (show ∃ i, Mixed S i j.val from j.property.1)
    refine disjoint_bound S a (fun j : I ↦ j.val) ha ?_
    intro i j hn v hvi hvj
    exact hn (Subtype.ext (parity_eq (i.property.2.trans j.property.2.symm) hvi.2 hvj.2))

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Trimming repeated coordinates in a restricted dual -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Module Finset
open scoped Classical

/-- Each surviving coordinate labels a linear functional on the projection.
No functional labels more than the allowed number of coordinates. -/
theorem coordinateCount :
    open Matrix Function in
    ∀ {E : Type} [Fintype E] (V : Space E) (S : Set E) (h : ℕ),
      (S \ thick V h).ncard ≤ h * 2 ^ rk V S := by
  intro E _ V S h
  let W := project V S
  let col (i : E) : W →ₗ[ZMod 2] ZMod 2 :=
    if hi : i ∈ S then (LinearMap.proj (⟨i,hi⟩ : S)).comp W.subtype else 0
  let _ := Fintype.ofInjective (fun f : W →ₗ[ZMod 2] ZMod 2 ↦ (f : W → ZMod 2))
    DFunLike.coe_injective
  let Y := S \ thick V h
  by_contra! bad
  have size : (univ : Finset (W →ₗ[ZMod 2] ZMod 2)).card * h < Y.toFinset.card := by
    rw [card_univ,Module.card_eq_pow_finrank (K := ZMod 2) (V := W →ₗ[ZMod 2] ZMod 2),
      Module.finrank_linearMap,Module.finrank_self,mul_one,ZMod.card,mul_comm,
      Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact bad
  obtain ⟨f,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := col) (fun _ _ ↦ mem_univ _) size
  obtain ⟨e,he⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  obtain ⟨ey,eq⟩ := mem_filter.mp he
  have live : e ∈ Y := Set.mem_toFinset.mp ey
  apply live.2
  change h ≤ (copies V e).ncard
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Set.toFinset_card]
  refine many.le.trans (card_le_card ?_)
  intro i hi
  obtain ⟨iy,same⟩ := mem_filter.mp hi
  have inside : i ∈ Y := Set.mem_toFinset.mp iy
  have agree := same.trans eq.symm
  simp only [col,dite_eq_left inside.1,dite_eq_left live.1] at agree
  apply Set.mem_toFinset.mpr
  intro x hx
  exact DFunLike.congr_fun agree ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩

/-- The nullity added by the free labels equals their dual rank after
pinning everything outside the two sets. -/
theorem projectedNullity :
    open Matrix Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (A S : Set E), Disjoint A S →
      nullity (center U A) S = rk (center (dual U) (A ∪ S)ᶜ) S := by
  intro E _ U A S dis
  have full := nullity_add_dual_rank U (A ∪ S)
  have base := nullity_add_dual_rank U A
  have pin := Outside.pin_rank U A S
  rw [Set.union_comm] at pin
  have dualPin := Outside.pin_rank (dual U) (A ∪ S)ᶜ S
  have eq : S ∪ (A ∪ S)ᶜ = Aᶜ := by
    ext i
    have : i ∈ A → i ∈ S → False := fun a s ↦ Set.disjoint_left.mp dis a s
    simp only [Set.mem_union,Set.mem_compl_iff]
    tauto
  rw [eq] at dualPin
  have := Capacity.card U A
  have := Capacity.card U (A ∪ S)
  unfold nullity at base full ⊢
  rw [Set.ncard_union_eq dis] at full
  omega

theorem nullity_loss {E : Type} [Fintype E] (U : Space E) {A S Y : Set E}
    (dis : Disjoint A S) (sub : Y ⊆ S) :
    nullity (center U A) S = nullity (center U A) Y +
      rk (center (dual U) (A ∪ S)ᶜ) (S \ Y) := by
  rw [projectedNullity U A S dis,projectedNullity U A Y (dis.mono_right sub)]
  have outside : (A ∪ Y)ᶜ = (A ∪ S)ᶜ ∪ (S \ Y) := by
    ext i
    have : i ∈ A → i ∈ S → False := fun a s ↦ Set.disjoint_left.mp dis a s
    have le : i ∈ Y → i ∈ S := fun iy ↦ sub iy
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_sdiff]
    tauto
  rw [outside,center_union,Outside.pin_rank _ (S \ Y) Y,Set.union_sdiff_cancel sub]

theorem trimming :
    open Matrix Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (d h : ℕ), Thin U d h → Trim U d h := by
  intro E _ U d h thin A S dis
  let V := center (dual U) (A ∪ S)ᶜ
  let Y := S \ thick V h
  have sub : Y ⊆ S := Set.sdiff_subset
  refine ⟨Y,sub,?_,?_⟩
  · rw [projectedNullity U A S dis]
    exact coordinateCount V S h
  rw [nullity_loss U dis sub]
  have small : S \ Y ⊆ thick V h := by
    rintro i ⟨hi,off⟩
    by_contra short
    exact off ⟨hi,short⟩
  exact Nat.add_le_add_left ((Linking.mono V small).trans (thin _)) _

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Counting reserved circuits by the rank of long series classes -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P : Set (Set E)} {C D : Set E} {d h : ℕ}

/-- Each disjoint support supplies a coordinate outside the hull of the
coordinates already counted, as witnessed by the word on that support. -/
theorem Pieces.rank_bound (p : Pieces P) (W : Space E) (T : Set E)
    (hit : ∀ C ∈ P, ∃ e ∈ T ∩ C, ∃ x ∈ W, ∀ i, x i ≠ 0 ↔ i ∈ C) :
    P.ncard ≤ rk W (T ∩ ⋃₀ P) := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert C P fresh _ ih =>
    have old := ih (p.subset (Set.subset_insert _ _))
      (fun B b ↦ hit B (Set.mem_insert_of_mem _ b))
    have c : C ∈ insert C P := Set.mem_insert _ _
    obtain ⟨e,⟨et,ec⟩,x,hx,word⟩ := hit C c
    have live : e ∉ hull W (T ∩ ⋃₀ P) := by
      intro mem
      apply (word e).mpr ec
      refine (mem_hull W _ _).mp mem x ⟨hx,LinearMap.mem_ker.mpr ?_⟩
      funext i
      change x i = 0
      by_contra nz
      obtain ⟨B,b,ib⟩ := i.property.2
      exact Set.disjoint_left.mp (p.apart C c B (Set.mem_insert_of_mem _ b)
        (fun eq ↦ fresh (eq ▸ b))) ((word i).mp nz) ib
    have inc : insert e (T ∩ ⋃₀ P) ⊆ T ∩ ⋃₀ (insert C P) :=
      Set.insert_subset ⟨et,C,c,ec⟩ (Set.inter_subset_inter Set.Subset.rfl
        (Set.sUnion_mono (Set.subset_insert _ _)))
    have up : rk W (T ∩ ⋃₀ P) < rk W (insert e (T ∩ ⋃₀ P)) :=
      lt_of_le_of_ne (Linking.mono W (Set.subset_insert _ _)) (fun eq ↦ live eq.symm)
    rw [Set.ncard_insert_of_notMem fresh]
    exact old.trans_lt (up.trans_le (Linking.mono W inc))

theorem Reserved.meets (r : Reserved U P D (h * 2^(2*d+1)) d) (c : C ∈ P) :
    (thick (center (dual U) D) h ∩ C).Nonempty := by
  have off : Disjoint C D := r.off.symm.mono_left (Set.subset_sUnion_of_mem c)
  have diff : C \ D = C := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp off hi⟩
  have same : rk (free U D) C = rk U C := by
    rw [freeRank,diff,Set.disjoint_iff_inter_eq_empty.mp off,Set.ncard_empty,add_zero]
  have rank : rk (center (dual U) D) C ≤ 2*d + 1 := by
    have eq := cut_add_nullity (free U D) C
    have n : nullity (free U D) C = 1 := by
      rw [nullity,same]
      exact (r.circuit C c).nullity_eq
    rw [n,free,dual_dual] at eq
    rw [← eq]
    exact Nat.add_le_add_right (r.localCut C c) _
  by_contra miss
  have sub : C ⊆ C \ thick (center (dual U) D) h :=
    fun i hi ↦ ⟨hi,fun live ↦ miss ⟨i,live,hi⟩⟩
  exact (r.big C c).not_ge ((Set.ncard_le_ncard sub).trans
    ((coordinateCount _ _ _).trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide) rank))))

theorem countReserved :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (D : Set E) (d h : ℕ),
      Thin U d h → Reserved U P D (h * 2^(2*d+1)) d → P.ncard ≤ d := by
  intro E _ U P D d h thin r
  let W := center (dual U) D
  refine le_trans ?_ (thin D)
  refine (r.toPieces.rank_bound W (thick W h) ?_).trans (Linking.mono W Set.inter_subset_left)
  intro C c
  obtain ⟨e,he⟩ := r.meets c
  have dis : Disjoint C D := r.off.symm.mono_left (Set.subset_sUnion_of_mem c)
  have dep := (Dep.free_iff dis).mpr (r.circuit C c).dependency
  have word := dep.word
  rw [free,dual_dual] at word
  exact ⟨e,he,word⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Rank of the dual readings on a selected family of circuits -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Cells

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q : Set (Set E)} {I : Set E}

/-- Restrict the dual words to the union of the selected circuits and the
test columns. In the primal this pins all other circuit labels. -/
theorem rank (dir : Direct U P) (sub : Q ⊆ P) (off : Disjoint (⋃₀ P) I) :
    rk (center (dual U) ((⋃₀ P) ∪ I)ᶜ) ((⋃₀ Q) ∪ I) ≤ Q.ncard + I.ncard := by
  let A := ⋃₀ (P \ Q)
  have union : A ∪ ⋃₀ Q = ⋃₀ P := by
    unfold A
    rw [← Set.sUnion_union,Set.sdiff_union_of_subset sub]
  have sep : Disjoint A (⋃₀ Q) := by
    apply Set.disjoint_left.mpr
    rintro i ⟨C,⟨c,nq⟩,ic⟩ ⟨D,d,id⟩
    exact Set.disjoint_left.mp (dir.apart C c D (sub d) (fun eq ↦ nq (eq.symm ▸ d))) ic id
  have dis := Set.disjoint_union_right.mpr
    ⟨sep,off.mono_left (show A ⊆ ⋃₀ P from Set.sUnion_mono Set.sdiff_subset)⟩
  have proj := projectedNullity U A ((⋃₀ Q) ∪ I) dis
  rw [← Set.union_assoc,union] at proj
  rw [← proj]
  let V := center U A
  have kept : Direct V Q := by
    have pin := (pinDirect U P dir).2 (P \ Q) Set.sdiff_subset
    have eq : P \ (P \ Q) = Q := by
      ext C
      have : C ∈ Q → C ∈ P := fun c ↦ sub c
      simp only [Set.mem_sdiff]
      tauto
    rwa [eq] at pin
  have base := Few.whole_bound kept.toPieces kept.bundle.whole
  have mono := Linking.mono V (show (⋃₀ Q) ⊆ (⋃₀ Q) ∪ I from Set.subset_union_left)
  have total := Set.ncard_union_le (⋃₀ Q) I
  change nullity V _ ≤ _
  unfold nullity at base ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid.Cells

/-! # Reading the circuit and the cell of each label in the restricted dual -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Cells

open Binary Relations Mark Block Function
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q : Set (Set E)}
    {I A S : Set E} {M : E → Set E} {a : ℕ}

theorem word (dep : Dep U S) (sub : S ⊆ A) :
    ∃ y ∈ center (dual U) Aᶜ, ∀ i, y i ≠ 0 ↔ i ∈ S := by
  obtain ⟨y,hy,support⟩ := dep.word
  refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,support⟩
  funext i
  change y i = 0
  by_contra nz
  exact i.property (sub ((support i).mp nz))

theorem same_signs (desc : Describes U (⋃₀ P) I M) {i j : E}
    (hi : i ∈ ⋃₀ P) (hj : j ∈ ⋃₀ P)
    (same : ∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x i = x j) :
    signsAt M I i = signsAt M I j := by
  ext e
  by_cases he : e ∈ I
  · obtain ⟨off,sub,dep⟩ := desc e he
    obtain ⟨y,hy,atLabel⟩ := word dep
      (Set.insert_subset (show e ∈ (⋃₀ P) ∪ I from .inr he) (sub.trans Set.subset_union_left))
    have ie : i ≠ e := fun eq ↦ off (eq ▸ hi)
    have je : j ≠ e := fun eq ↦ off (eq ▸ hj)
    have iff : i ∈ insert e (M e) ↔ j ∈ insert e (M e) := by
      rw [← atLabel,← atLabel,same y hy]
    simpa [signsAt,he,ie,je] using iff
  simp [signsAt,he]

/-- Pick one label per selected pattern. Equality of dual readings first
identifies the circuit, then the pattern within that circuit. -/
theorem labels (dir : Direct U P) (desc : Describes U (⋃₀ P) I M)
    (sub : Q ⊆ P) (many : ∀ C ∈ Q, a < (patternsAt M I C).ncard) :
    ∃ f : Q × Fin (a+1) → E, (∀ i, f i ∈ i.1.val) ∧
      ∀ i j, (∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x (f i) = x (f j)) → i = j := by
  have choice (C : Q) : Nonempty (Fin (a+1) ↪ ↥(patternsAt M I C.val)) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact many C.val C.property
  let patternOf (C : Q) := Classical.choice (choice C)
  choose rep inside eq using fun (C : Q) (i : Fin (a+1)) ↦
    (show ∃ x ∈ C.val, signsAt M I x = (patternOf C i).val from (patternOf C i).property)
  refine ⟨fun i ↦ rep i.1 i.2,fun i ↦ inside _ _,?_⟩
  rintro ⟨C,i⟩ ⟨D,j⟩ same
  have c := sub C.property
  have d := sub D.property
  obtain ⟨y,hy,hit⟩ := word (dir.circuit _ c).dependency
    (show C.val ⊆ (⋃₀ P) ∪ I from (Set.subset_sUnion_of_mem c).trans Set.subset_union_left)
  have live := (hit _).mpr (inside C i)
  change ∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x (rep C i) = x (rep D j) at same
  rw [same y hy] at live
  have sameCircuit : C = D := by
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (dir.apart _ c _ d ne) ((hit _).mp live) (inside D j)
  subst D
  have signs := same_signs desc (Set.subset_sUnion_of_mem c (inside C i))
    (Set.subset_sUnion_of_mem c (inside C j)) same
  rw [eq,eq] at signs
  have ij := (patternOf C).injective (Subtype.ext signs)
  rw [ij]

end GroupOptimization.DeltaModularIP.Shared.Grid.Cells

/-! # Counting circuits with too many cells -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Function
open scoped Classical

theorem cellDensity :
    open Finset Matrix Module in
    ∀ n a : ℕ, Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E))
      (I : Set E) (M : E → Set E),
      OmitBoth n U → Direct U P → Describes U (⋃₀ P) I M →
      {C ∈ P | a < (patternsAt M I C).ncard}.ncard ≤ a * I.ncard := by
  intro n a sparse E _ U P I M excluded dir desc
  let Q := {C ∈ P | a < (patternsAt M I C).ncard}
  have sub : Q ⊆ P := fun _ c ↦ c.1
  have off : Disjoint (⋃₀ P) I := Set.disjoint_left.mpr fun _ hp hi ↦ (desc _ hi).1 hp
  let W := center (dual U) ((⋃₀ P) ∪ I)ᶜ
  have exc : OmitBoth n W := (paddedExclusion n _ _ excluded.dual).1
  obtain ⟨f,inside,separate⟩ := Cells.labels (a := a) dir desc sub (fun _ c ↦ c.2)
  have inj : Injective f := fun i j eq ↦ separate i j fun x _ ↦ congrArg x eq
  have size : (Set.range f).ncard = Q.ncard * (a + 1) := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ,
      Nat.card_prod,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_fin]
  have inc : Set.range f ⊆ (⋃₀ Q) ∪ I := by
    rintro _ ⟨i,rfl⟩
    exact .inl ⟨_,i.1.property,inside i⟩
  have rank := (Linking.mono W inc).trans (Cells.rank dir sub off)
  have live : ∀ e ∈ Set.range f, ∃ x ∈ W, x e ≠ 0 := by
    rintro _ ⟨i,rfl⟩
    have c := sub i.1.property
    obtain ⟨x,hx,hit⟩ := Cells.word (dir.circuit _ c).dependency
      (show i.1.val ⊆ (⋃₀ P) ∪ I from (Set.subset_sUnion_of_mem c).trans Set.subset_union_left)
    exact ⟨x,hx,(hit _).mpr (inside i)⟩
  have unique : ∀ e ∈ Set.range f, ∀ i ∈ Set.range f, (∀ x ∈ W, x e = x i) → e = i := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ same
    exact congrArg f (separate i j same)
  have bound := (labelDensity n a sparse W _ exc live unique).trans (Nat.mul_le_mul_left a rank)
  rw [size,Nat.mul_succ,mul_comm Q.ncard a,Nat.mul_add] at bound
  exact Nat.le_of_add_le_add_left bound

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Ordered circuits at sufficiently large nullity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem orderedCircuits :
    ∀ n d : ℕ, 4 ≤ n → ∃ r : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (e : E),
        OmitBoth n U → r ≤ nullity U Set.univ → ∃ C : ℕ → Set E, Ordered U C e d := by
  intro n d hn
  induction d with
  | zero =>
    refine ⟨0,fun U e _ _ ↦ ⟨fun _ ↦ ∅,by
      refine ⟨by simp,by simp,by simp,?_⟩
      intro j hj
      rw [band_nil _ (Nat.zero_le _)]
      exact (overlap_right _ _ _).trans ((Capacity.card _ _).trans (by simp))⟩⟩
  | succ d ih =>
    obtain ⟨a,prev⟩ := ih
    obtain ⟨k,hk,sparse⟩ := sparseSuffix n a hn
    obtain ⟨r,select⟩ := selectCircuit n k hn hk
    refine ⟨max r (4*(a+1)),?_⟩
    intro E _ U e exc big
    obtain ⟨C,circ,avoid,low,small⟩ := select U e exc (le_of_max_le_left big)
    obtain ⟨B,dis,large,thin⟩ := sparse U (insert e C) exc (le_of_max_le_right big) low small
    obtain ⟨V,f,omits,h,wide⟩ :=
      compressMark n U (insert e C) B exc (Set.insert_nonempty _ _) dis thin
    obtain ⟨L,list⟩ := prev V f omits (large.trans wide)
    exact appendMarked U V L C B e f d list circ avoid dis h

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Bundles at high nullity in the binary grid class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem bundleExtraction :
    ∀ n d : ℕ, 4 ≤ n → 1 ≤ d → ∃ r : ℕ, 1 ≤ r ∧
      ∀ {E : Type} [Fintype E] (U : Space E),
        OmitBoth n U → r ≤ nullity U Set.univ →
        ∃ P : Set (Set E), P.ncard = d ∧ Bundle U P := by
  intro n d hn hd
  let m := 2*d - 1
  obtain ⟨r,order⟩ := orderedCircuits n (1 + (m-1)*m) hn
  refine ⟨r+1,by omega,?_⟩
  intro E _ U exc big
  have pos : 0 < (Set.univ : Set E).ncard := by unfold nullity at big; omega
  obtain ⟨e,_⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  obtain ⟨C,h⟩ := order U e exc (by omega)
  obtain ⟨A,P,size,p⟩ := extractBlocks U C e m (by unfold m; omega) h
  obtain ⟨Q,_,count,b,ε,_,same⟩ := levelBlocks U A P d p (by unfold m at size; omega)
  exact ⟨Q,count,blockBundle U A Q ε b same⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Bundles of long strands

Pin independent labels complementary to the span of the thick labels
in the dual. Every nonzero dependency of the resulting restriction
meets those labels. Thus at most one strand of a bundle can be short.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Module
open scoped Classical

namespace Series

variable {E : Type} [Fintype E] {U V : Space E} {P : Set (Set E)} {h l : ℕ}

theorem select (sub : dual U ≤ V) (p : Bundle U P) (many : 3 ≤ P.ncard)
    (size : P.ncard = l+2) (detect : center (dual U) (thick V h) = ⊥) :
    ∃ Q ⊆ P, Q.ncard = l ∧ ∀ C ∈ Q, h ≤ C.ncard := by
  let short := {C : Set E | C.ncard < h}
  have one : (P ∩ short).Subsingleton := by
    rintro C ⟨c,sc⟩ D ⟨d,sd⟩
    by_contra ne
    obtain ⟨i,hit,hi⟩ := meets detect (p.pair C c D d ne)
      ((p.nonempty C c).mono Set.subset_union_left)
    rcases hit with ic | id
    · exact (not_lt.mpr (le_trans hi (Set.ncard_le_ncard (contains sub p many c ic)))) sc
    exact (not_lt.mpr (le_trans hi (Set.ncard_le_ncard (contains sub p many d id)))) sd
  have := Set.ncard_le_one_iff_subsingleton.mpr one
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard P short
  obtain ⟨Q,inc,num⟩ := Set.exists_subset_card_eq (show l ≤ (P \ short).ncard by omega)
  exact ⟨Q,inc.trans Set.sdiff_subset,num,fun _ m ↦ not_lt.mp (inc m).2⟩

theorem pin (V : Space E) (T : Set E) :
    ∃ I, rk V T ≤ rk (center V I) Set.univ ∧ center (center V I) T = ⊥ := by
  obtain ⟨I,_,_,full,add⟩ := rank_extend V T Set.univ
  rw [Set.union_univ,rank_univ] at full
  have dim := Padded.dimension V I
  have := Capacity.card V I
  have total := Padded.dimension V (T ∪ I)
  refine ⟨I,?_,Submodule.finrank_eq_zero.mp ?_⟩
  · rw [← rank_univ V] at dim full
    rw [← rank_univ (center V I)] at dim
    omega
  rw [← center_union,Set.union_comm]
  omega

theorem lift {D : Set E} (p : Bundle (free U D) P) (many : 3 ≤ P.ncard) : Bundle U P := by
  have dis := avoid p many
  refine ⟨p.toPieces, fun S sub dep ↦ p.whole S sub ((Dep.free_iff (dis.mono_left sub)).mpr dep),
    fun C c B b ne ↦ ?_⟩
  have sub := Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem b)
  exact (Dep.free_iff (dis.mono_left sub)).mp (p.pair C c B b ne)

end Series

theorem longBundle :
    open Finset Matrix Function in
    ∀ n l : ℕ, 4 ≤ n → 1 ≤ l → ∃ d : ℕ, 1 ≤ d ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (h : ℕ), 1 ≤ h →
        OmitBoth n U → ¬ Thin U d h →
        ∃ P : Set (Set E), P.ncard = l ∧ Bundle U P ∧ ∀ C ∈ P, h ≤ C.ncard := by
  intro n l hn hl
  obtain ⟨d,hd,extract⟩ := bundleExtraction n (l+2) hn (by omega)
  refine ⟨d,hd,?_⟩
  intro E _ U h _ exc fail
  obtain ⟨D,big⟩ := not_forall.mp fail
  let V := center (dual U) D
  obtain ⟨I,keep,detect⟩ := Series.pin V (thick V h)
  let W := free U (D ∪ I)
  have eq : dual W = center V I := by
    unfold W V
    rw [free,dual_dual,center_union]
  have high : d ≤ nullity W Set.univ := by
    rw [nullity_univ,eq]
    exact (lt_of_not_ge big).le.trans keep
  obtain ⟨P,size,p⟩ := extract W (paddedExclusion n U (D ∪ I) exc).2 high
  have many : 3 ≤ P.ncard := by omega
  have sub : dual W ≤ V := eq.trans_le inf_le_left
  rw [← eq] at detect
  obtain ⟨Q,inc,num,long⟩ := Series.select sub p many size detect
  have lifted := Series.lift p many
  exact ⟨Q,num,lifted.subset inc,long⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Buying a small cut by a bounded number of deletions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B D Y S : Set E}

theorem basis_off (U : Space E) (D Y : Set E) :
    ∃ S ⊆ Yᶜ, Disjoint D S ∧ rk (center U D) S = S.ncard ∧
      rk (center U D) S = rk (center U D) Yᶜ := by
  obtain ⟨S,sub,off,span,add⟩ := rank_extend U D Yᶜ
  have x := Outside.pin_rank U D S
  have y := Outside.pin_rank U D Yᶜ
  rw [Set.union_comm] at x y
  exact ⟨S,sub,off,by omega,by omega⟩

theorem price_of_ind (U : Space E) (Y : Set E) (ind : rk U S = S.ncard) :
    nullity (center U Y) S = overlap U S Y := by
  have := Outside.pin_rank U Y S
  have := Capacity.subadd U S Y
  unfold nullity overlap
  omega

theorem basis_price (sub : S ⊆ Yᶜ) (rank : rk U S = rk U Yᶜ) :
    overlap U S Y = cutOrder U Y := by
  have up := rank_gain U Y sub
  have le := Linking.mono U (show S ∪ Y ⊆ Yᶜ ∪ Y from Set.union_subset_union sub Set.Subset.rfl)
  rw [← rank_cut,overlap_comm U Y Yᶜ]
  have eq : rk U (S ∪ Y) = rk U (Yᶜ ∪ Y) := by omega
  rw [overlap,overlap,eq,rank]

theorem seal_identity (U : Space E) (sub : B ⊆ Yᶜ) (ind : rk U B = B.ncard) :
    cutOrder (center U B) Y + nullity (center U Y) B = cutOrder U Y := by
  rw [price_of_ind U Y ind,← rank_cut,← rank_cut U,overlap_comm _ Y,overlap_comm U Y,
    overlap_pin,Set.union_eq_self_of_subset_left sub]

theorem sealCut :
    ∀ {E : Type} [Fintype E] (U : Space E) (D Y : Set E) (d h : ℕ),
      Trim (dual U) d h → Disjoint D Y →
      ∃ B : Set E, Disjoint (D ∪ Y) B ∧ B.ncard ≤ h * 2 ^ Y.ncard ∧
        cutOrder (free U (D ∪ B)) Y ≤ d := by
  intro E _ U D Y d h trim _
  let V := center (dual U) D
  obtain ⟨S,sub,off,ind,span⟩ := basis_off (dual U) D Y
  have sep : Disjoint (D ∪ Y) S :=
    Set.disjoint_union_left.mpr ⟨off,Set.disjoint_left.mpr fun _ y s ↦ sub s y⟩
  obtain ⟨B,bs,small,keep⟩ := trim (D ∪ Y) S sep
  rw [center_union,price_of_ind _ Y ind,basis_price sub span] at small keep
  have bound : cutOrder V Y ≤ Y.ncard :=
    (cutOrder_le_finrank_project V Y).trans (Capacity.card V Y)
  refine ⟨B,sep.mono_right bs,small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 1 ≤ 2) bound)),?_⟩
  rw [free,cutOrder_dual,center_union]
  have eq := seal_identity V (bs.trans sub) (Capacity.sub_ind ind bs)
  change cutOrder (center V B) Y ≤ d
  change cutOrder V Y ≤ nullity (center V Y) B + d at keep
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Extending a family of reserved circuits -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P : Set (Set E)}
    {D B C : Set E} {d m : ℕ}

theorem Reserved.empty (U : Space E) (m d : ℕ) : Reserved U ∅ ∅ m d := by
  constructor
  · constructor <;> simp
  all_goals simp

/-- Further deletion cannot increase the order of an old cut. -/
theorem cut_free_union (U : Space E) (D B X : Set E) :
    cutOrder (free U (D ∪ B)) X ≤ cutOrder (free U D) X := by
  rw [free,free,cutOrder_dual,cutOrder_dual,center_union]
  exact Capacity.cut_pin _ _ _

theorem Reserved.extend (res : Reserved U P D m d) (c : Circuit U C)
    (away : Disjoint (D ∪ ⋃₀ P) C) (big : m < C.ncard)
    (off : Disjoint (D ∪ (C ∪ ⋃₀ P)) B)
    (joint : cutOrder (free U (D ∪ B)) (C ∪ ⋃₀ P) ≤ d) :
    Reserved U (insert C P) (D ∪ B) m d := by
  have old : Disjoint C (⋃₀ P) := away.symm.mono_right Set.subset_union_right
  have pair (A : Set E) (a : A ∈ P) := old.mono_right (Set.subset_sUnion_of_mem a)
  have sep : Disjoint D (C ∪ ⋃₀ P) := Set.disjoint_union_right.mpr
    ⟨away.mono_left Set.subset_union_left,res.off⟩
  constructor
  · constructor
    · rintro A (rfl|a)
      · exact c.nonempty
      exact res.nonempty A a
    rintro A (rfl|a) F (rfl|f) ne
    · exact (ne rfl).elim
    · exact pair F f
    · exact (pair A a).symm
    exact res.apart A a F f ne
  · rw [Set.sUnion_insert]
    exact Set.disjoint_union_left.mpr ⟨sep,off.symm.mono_right Set.subset_union_right⟩
  · rintro A (rfl|a)
    · exact c
    exact res.circuit A a
  · rintro A (rfl|a)
    · exact big
    exact res.big A a
  · rwa [Set.sUnion_insert]
  rintro A (eq|a)
  · subst A
    have diff : (C ∪ ⋃₀ P) \ (⋃₀ P) = C := by
      ext i
      have : i ∈ C → i ∉ ⋃₀ P := fun h ↦ Set.disjoint_left.mp old h
      simp only [Set.mem_sdiff,Set.mem_union]
      tauto
    have bound := cutOrder_diff_le (free U (D ∪ B)) (C ∪ ⋃₀ P) (⋃₀ P)
    rw [diff] at bound
    have prior := (cut_free_union U D B (⋃₀ P)).trans res.joint
    omega
  exact (cut_free_union U D B A).trans (res.localCut A a)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Reserving many long circuits forces a bundle in one polarity -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

theorem reserveMany :
    open Finset Matrix Module Function in
    ∀ d h m l : ℕ, ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Space E) (T : Set E),
      Trim U d h → Trim (dual U) d h → FullyLinked U T → b ≤ T.ncard →
      ∃ P : Set (Set E), ∃ D : Set E, P.ncard = l ∧ Reserved U P D m d ∧
        (D ∪ ⋃₀ P).ncard ≤ b := by
  intro d h m l
  induction l with
  | zero =>
    refine ⟨0,?_⟩
    intro E _ U T _ _ _ _
    exact ⟨∅,∅,Set.ncard_empty _,Reserved.empty U m d,by simp⟩
  | succ l ih =>
    obtain ⟨a,reserve⟩ := ih
    obtain ⟨b,fresh⟩ := freshCircuit d h a m
    refine ⟨a + b + h * 2^(a+b),?_⟩
    intro E _ U T trim opposite linked many
    obtain ⟨P,D,size,res,cost⟩ := reserve U T trim opposite linked (by omega)
    obtain ⟨C,c,away,long,small⟩ := fresh U T (D ∪ ⋃₀ P) trim linked (by omega) cost
    have new : C ∉ P := by
      intro mem
      obtain ⟨i,hi⟩ := c.nonempty
      exact Set.disjoint_left.mp away (.inr ⟨C,mem,hi⟩) hi
    have sep : Disjoint D (C ∪ ⋃₀ P) := Set.disjoint_union_right.mpr
      ⟨away.mono_left Set.subset_union_left,res.off⟩
    obtain ⟨B,off,price,joint⟩ := sealCut U D (C ∪ ⋃₀ P) d h opposite sep
    refine ⟨insert C P,D ∪ B,by rw [Set.ncard_insert_of_notMem new,size],
      res.extend c away long off joint,?_⟩
    have initial : (D ∪ (C ∪ ⋃₀ P)).ncard ≤ a + b := by
      rw [Set.union_comm C,← Set.union_assoc]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add cost small)
    have used := (Set.ncard_le_ncard
      (show C ∪ ⋃₀ P ⊆ D ∪ (C ∪ ⋃₀ P) from Set.subset_union_right)).trans initial
    have limit := price.trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide) used))
    rw [Set.sUnion_insert,Set.union_right_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add initial limit)

theorem forceBundle :
    open Finset Matrix Module Function in
    ∀ n l h : ℕ, 4 ≤ n → 1 ≤ l → 1 ≤ h → ∃ b : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (T : Set E),
        OmitBoth n U → FullyLinked U T → b ≤ T.ncard →
        ∃ V : Space E, (V = U ∨ V = dual U) ∧
        ∃ P : Set (Set E), P.ncard = l ∧ Bundle V P ∧ ∀ C ∈ P, h ≤ C.ncard := by
  intro n l h hn hl hh
  obtain ⟨d,_,extract⟩ := longBundle n l hn hl
  obtain ⟨b,reserve⟩ := reserveMany d h (h * 2^(2*d+1)) (d+1)
  refine ⟨b,?_⟩
  intro E _ U T excluded linked many
  by_cases thin : Thin U d h
  · by_cases other : Thin (dual U) d h
    · obtain ⟨P,D,num,r,_⟩ := reserve U T (trimming U d h thin)
        (trimming (dual U) d h other) linked many
      have := countReserved U P D d h thin r
      omega
    exact ⟨dual U,Or.inr rfl,extract _ h hh excluded.dual other⟩
  exact ⟨U,Or.inl rfl,extract _ h hh excluded thin⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # From contraction and the circuit obstruction to bounded terminal sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem circuitReduction_of_pass (pass : (
    WholeStrands → FirstPass ∧ SecondPass)) :
    WholeStrands → NoCircuitFamily → LinkedBound := by
  intro whole obstruction n g hn mono _
  obtain ⟨first,second⟩ := pass whole
  obtain ⟨m,h,hm,hh,forbid⟩ := obstruction n hn
  obtain ⟨a,l,large,many,back⟩ := second n (2*h) m hn (by omega)
  obtain ⟨t,r,need,hr,forward⟩ := first n a l hn (by omega)
  obtain ⟨k,w,hk,hw,start⟩ := beginSelection g t r mono (by omega) (by omega)
  obtain ⟨b,force⟩ := forceBundle n k w hn hk hw
  refine ⟨b,?_⟩
  intro E _ U T exc control linked
  rw [Nat.card_coe_set_eq]
  by_contra! big
  obtain ⟨V,choice,P,size,bundle,long⟩ := force U T exc linked big.le
  have omits : OmitBoth n V ∧ Minimum.Controlled V g := by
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

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Only whole-strand contraction and the circuit obstruction remain -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem passReduction :
    WholeStrands → FirstPass ∧ SecondPass := fun whole ↦
  ⟨firstPass_of_step (selectionStep_of_whole whole),
   secondPass_of_step (selectionStep_of_whole whole)⟩

theorem circuitReduction :
    WholeStrands → NoCircuitFamily → LinkedBound := circuitReduction_of_pass passReduction

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Reading off the basis rows in the preceding gaps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y : Set E} {P Q : Set (Set E)} {t l : ℕ}
    {f : E → ℕ} {w : E → Bits E} {z : E → RowType t} {H : E → Set (RowType t)}
    {W : Set E} {Z : Set (RowType t)} {σ : Set E → ℕ} {F : Set (Set (RowType t))}

def Schedule (Q : Set (Set E)) (σ : Set E → ℕ) (q : Fin l → Set E) :=
  (∀ i, q i ∈ Q) ∧ StrictMono (σ ∘ q)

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

def GapRows (Q : Set (Set E)) (W : Set E) (f : E → ℕ) (z : E → RowType t)
    (F : Set (Set (RowType t))) (q : Fin l → Set E) (r : RowType t × Fin l → E) : Prop :=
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
  have get (a : RowType t) (ha : a ∈ ⋃₀ F) (i : Fin l) := h.win.gap _ (s.1 i) a (h.support ne ha)
  choose! r mem code cmp using get
  refine ⟨fun p ↦ r p.1 p.2,s.1,?_⟩
  intro a ha i
  refine ⟨mem a ha i,code a ha i,?_⟩
  intro j x hx
  exact (cmp a ha i _ (s.1 j) x hx).trans s.2.le_iff_le

omit [Fintype E] in
theorem GapRows.injective {q : Fin l → Set E} {r : RowType t × Fin l → E}
    (h : GapRows Q W f z F q r) (p : Pieces Q) : Set.InjOn r (levelSet F l) := by
  rintro ⟨a,i⟩ hi ⟨b,j⟩ hj eq
  obtain ⟨_,ca,cmp⟩ := h.2 _ hi.1 i
  obtain ⟨_,cb,cmp'⟩ := h.2 _ hj.1 j
  have read (k : Fin l) : i ≤ k ↔ j ≤ k := by
    obtain ⟨x,hx⟩ := p.nonempty _ (h.1 k)
    rw [← cmp k x hx,← cmp' k x hx,eq]
  exact Prod.ext (ca.symm.trans ((congrArg z eq).trans cb))
    (le_antisymm ((read j).mpr le_rfl) ((read i).mp le_rfl))

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # The prefix table after retaining one row of each active type per gap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y : Set E} {P Q : Set (Set E)} {t l : ℕ}
    {f : E → ℕ} {w : E → Bits E} {z : E → RowType t} {H : E → Set (RowType t)}
    {W : Set E} {Z : Set (RowType t)} {σ : Set E → ℕ} {F : Set (Set (RowType t))}

theorem Repeated.chosen (h : Repeated U X Y P Q t f w z H W Z σ F)
    {q : Fin l → Set E} (s : Schedule Q σ q) (hl : 1 ≤ l) :
    ∃ c : Set (RowType t) → Fin l → E, ∀ D ∈ F, ∀ i,
      c D i ∈ q i ∧ H (c D i) ∩ Z = D := by
  obtain ⟨e,_⟩ := h.table.bundle.nonempty _ (h.win.sub (s.1 ⟨0,hl⟩))
  let _ : Nonempty E := ⟨e⟩
  have get (D : Set (RowType t)) (hd : D ∈ F) (i : Fin l) :
      ∃ e ∈ q i, H e ∩ Z = D := (h.same _ (s.1 i)).symm.subset hd
  choose! c mem val using get
  exact ⟨c,fun D hd i ↦ ⟨mem D hd i,val D hd i⟩⟩

theorem makeLevels :
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
      (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
      (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ) (F : Set (Set (RowType t))) (l : ℕ),
      Repeated U X Y P Q t f w z H W Z σ F → Q.ncard = l → 1 ≤ l →
      ∃ (A : Set E) (r : RowType t × Fin l → E) (c : Set (RowType t) → Fin l → E),
        Levels (center U A) Y F r c w := by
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
  · intro a ha i D hd j
    obtain ⟨mem,code,cmp⟩ := gap.2 a ha i
    have az := h.support ⟨_,s.1 i⟩ ha
    have hit : a ∈ H (c D j) ↔ a ∈ D := by
      have := (get D hd j).2
      exact (and_iff_left az).symm.trans (Set.ext_iff.mp this a)
    simp only [h.table.bit _ (h.win.rows mem) _ (inside D hd j),code,
      cmp j _ (get D hd j).1,hit]

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Contracting whole strands with a threshold independent of their number -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem edgeSize :
    ∀ n a : ℕ, Sparse n a →
    ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space E)
      (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
      (w : E → Bits E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 1 ≤ l →
      ∀ D ∈ F, D.ncard ≤ 2*a := edgeSize_of_rows rowDensity

theorem degree :
    ∀ n a : ℕ, 1 ≤ a → Sparse n a →
    ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space E)
      (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
      (w : E → Bits E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 2*a+1 ≤ l →
      ∀ v, (adjacentTypes F v).ncard ≤ (2*a)^2 := degree_of_size columnDensity edgeSize

theorem repeat_limit (long : (
    ∀ n k : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
      ∀ {T : Type} [Fintype T] (F : Set (Set T)),
      ConnectedEdges F → (∀ v, (adjacentTypes F v).ncard ≤ k) → m ≤ (⋃₀ F).ncard →
      ∃ p, PathEdges F n p)) (grid : (
    ∀ {E T : Type} [Fintype E] [Fintype T] {l n : ℕ} (U : Space E)
      (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
      (w : E → Bits E) (p : Fin (n+1) → T),
      Levels U Y F r c w → PathEdges F n p → n+1 ≤ l → ¬ OmitBoth n U)) (n : ℕ) (hn : 4 ≤ n) :
    ∃ m : ℕ, ∀ t b d : ℕ, b + m ≤ t → ∃ k : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ),
        OmitBoth n U → BasisOrder U X Y P t f → k ≤ P.ncard → Collectible U X Y P b d := by
  obtain ⟨a,ha,sparse⟩ := density n hn
  obtain ⟨m,_,path⟩ := long n ((2*a)^2) (by omega)
  refine ⟨m+1,?_⟩
  intro t b d margin
  let l := max (max d t) (max (n+1) (2*a+1))
  obtain ⟨k,get⟩ := getRepeat t l (by unfold l; omega)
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

theorem wholeStrands_of_path (long : (
    ∀ n k : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
      ∀ {T : Type} [Fintype T] (F : Set (Set T)),
      ConnectedEdges F → (∀ v, (adjacentTypes F v).ncard ≤ k) → m ≤ (⋃₀ F).ncard →
      ∃ p, PathEdges F n p)) (grid : (
    ∀ {E T : Type} [Fintype E] [Fintype T] {l n : ℕ} (U : Space E)
      (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
      (w : E → Bits E) (p : Fin (n+1) → T),
      Levels U Y F r c w → PathEdges F n p → n+1 ≤ l → ¬ OmitBoth n U)) : WholeStrands := by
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

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Prefix potentials on grid vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid.PathGrid

open GridBasis Function Binary Relations Replication Mark Finset
open scoped Classical

variable {n : ℕ} {E : Type} {V : Space E} {g : Vertex n → E}

def potential (y : Bits (Vertex n)) (v : Vertex n) : ZMod 2 :=
  ∑ k : Fin (n+1), if k ≤ v.2 then y (v.1,k) else 0

theorem start_level (y : Bits (Vertex n)) (i : Fin (n+1)) :
    potential y (i,0) = y (i,0) := by
  unfold potential
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp
  intro j _ ne
  exact ite_eq_right (fun h ↦ ne (le_antisymm h (Fin.zero_le _)))

theorem step (y : Bits (Vertex n)) (i : Fin (n+1)) (j : Fin n) :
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

theorem onto : Surjective (potential (n := n)) := by
  apply Finite.injective_iff_surjective.mp
  intro x y eq
  funext ⟨i,j⟩
  induction j using Fin.induction with
  | zero => rw [← start_level x i,← start_level y i,eq]
  | succ k _ =>
    have same := congrFun eq (i,k.succ)
    rw [step,step,eq] at same
    exact add_left_cancel same

theorem realize (inj : Injective g) (basis : IsBasis V (Set.range g)) (q : Bits (Vertex n)) :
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

/-- Horizontal readings and vertical increments give a labelled grid minor. -/
theorem minor (inj : Injective g) (basis : IsBasis V (Set.range g))
    (horizontal : ∀ (i : Fin n) (j : Fin (n+1)), ∃ a, ∀ x ∈ V,
      x a = potential (x ∘ g) (i.castSucc,j) + potential (x ∘ g) (i.succ,j)) :
    HasMinor V (gradient n) := by
  have edge (e : Edge n) : ∃ a, ∀ x ∈ V, x a = difference n (potential (x ∘ g)) e := by
    simp only [value]
    rcases e with ⟨i,j⟩ | ⟨i,j⟩
    · exact horizontal i j
    refine ⟨g (i,j.succ),fun x _ ↦ ?_⟩
    change (x ∘ g) (i,j.succ) = potential (x ∘ g) (i,j.castSucc) + potential (x ∘ g) (i,j.succ)
    rw [step]
    exact (by decide : ∀ a b : ZMod 2, b = a + (a + b)) _ _
  choose f hf using edge
  have unique : Injective f := by
    intro e d eq
    apply distinguish
    intro q
    obtain ⟨x,hx,rfl⟩ := realize inj basis q
    rw [← hf _ _ hx,← hf _ _ hx,eq]
  have eq : Replication.copies V f = gradient n := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨potential (x ∘ g),funext fun i ↦ (hf i x hx).symm⟩
    rintro ⟨q,rfl⟩
    obtain ⟨x,hx,rfl⟩ := realize inj basis q
    exact ⟨x,hx,funext fun i ↦ hf i x hx⟩
  rw [← eq]
  exact (Minor.refl (U := V)).has.read_inj unique

end GroupOptimization.DeltaModularIP.Shared.Grid.PathGrid

end

/-! # Horizontal grid readings from two adjacent prefixes -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.PathGrid

open Function Binary Relations Mark Finset
open scoped Classical

variable {n : ℕ} {E : Type} [Fintype E] {V : Space E} {g : Vertex n → E}
    {w : E → Bits E}

theorem pair_sum (y : Bits (Vertex n)) (i : Fin n) (j : Fin (n+1)) :
    (∑ a : Vertex n, y a * (if a.2 ≤ j ∧ (a.1 = i.castSucc ∨ a.1 = i.succ) then 1 else 0)) =
      potential y (i.castSucc,j) + potential y (i.succ,j) := by
  rw [Fintype.sum_prod_type]
  have ne : i.castSucc ≠ i.succ := (show i.castSucc < i.succ from Nat.lt_succ_self _).ne
  have inner (a : Fin (n+1)) :
      (∑ b : Fin (n+1), y (a,b) * (if b ≤ j ∧ (a = i.castSucc ∨ a = i.succ) then 1 else 0)) =
      (if a = i.castSucc then potential y (a,j) else 0) +
      (if a = i.succ then potential y (a,j) else 0) := by
    by_cases first : a = i.castSucc
    · simp [potential,first,ne,mul_ite]
    by_cases last : a = i.succ
    · simp [potential,last,ne.symm,mul_ite]
    simp [first,last]
  simp only [inner,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem horizontal (inj : Injective g) (basis : IsBasis V (Set.range g))
    (axes : Axes V (Set.range g) w) (i : Fin n) (j : Fin (n+1)) (e : E)
    (reading : ∀ a : Vertex n, w (g a) e =
      if a.2 ≤ j ∧ (a.1 = i.castSucc ∨ a.1 = i.succ) then 1 else 0)
    (x : Bits E) (hx : x ∈ V) :
    x e = potential (x ∘ g) (i.castSucc,j) + potential (x ∘ g) (i.succ,j) := by
  have all (B : Set E) (eq : B = Set.range g) : B.toFinset = univ.image g := by
    ext a
    simp [eq]
  have val := congrFun (basis.expand axes hx) e
  rw [all _ rfl,sum_image inj.injOn,Finset.sum_apply] at val
  simp only [Pi.smul_apply,smul_eq_mul,reading] at val
  exact val.trans (pair_sum (x ∘ g) i j)

end GroupOptimization.DeltaModularIP.Shared.Grid.PathGrid

/-! # A path of row types yields the grid minor -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Function Binary Relations Mark Block
open scoped Classical

theorem pathGrid :
    open Finset Matrix Module in
    ∀ {E T : Type} [Fintype E] [Fintype T] {l n : ℕ} (U : Space E)
      (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
      (w : E → Bits E) (p : Fin (n+1) → T),
      Levels U Y F r c w → PathEdges F n p → n+1 ≤ l → ¬ OmitBoth n U := by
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
  intro i j
  obtain ⟨A,mem,pairs⟩ := path.pairs i
  refine ⟨c A (level j),PathGrid.horizontal inj basis axes i j _ ?_⟩
  intro a
  unfold g
  rw [tab.bit _ (path.mem a.1) _ _ mem]
  have order : level a.2 ≤ level j ↔ a.2 ≤ j := Iff.rfl
  simp only [order,pairs]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Contracting a prescribed number of whole strands -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem wholeStrands : WholeStrands := wholeStrands_of_path longPath pathGrid

theorem linkedBound_of_obstruction (obstruction : NoCircuitFamily) : LinkedBound :=
  circuitReduction wholeStrands obstruction

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Preserving one terminal pair while retaining nullity -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

namespace Protect

variable {E : Type} [Fintype E]

/-- Pinning labels increases nullity by at most the number of pins. -/
theorem pin_nullity (U : Space E) (A Z : Set E) :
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
theorem extract_inside {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    ∃ a : ℕ, ∀ {E : Type} [Fintype E] (V : Space E) (Z : Set E),
      OmitBoth n V → a ≤ nullity V Z →
      ∃ P : Set (Set E), P.ncard = d ∧ Bundle V P ∧ ⋃₀ P ⊆ Z := by
  obtain ⟨a,_,extract⟩ := bundleExtraction n d hn (by omega)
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

theorem preserveOne_of_shrink (shrinkBase : (
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (C D : Set E) (t : ℕ),
      Disjoint C D → nullity U (C ∪ D) ≤ 2 → Connects U C D (t+2) →
        ∃ X ⊆ C, ∃ Y ⊆ D, ∃ I ⊆ C ∪ D,
          X.ncard = t ∧ Y.ncard = t ∧ Connects (center U I) X Y t ∧
          center (center U I) (X ∪ Y) = center U (C ∪ D))) :
    open Finset Matrix Module Function in
    ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
      ∀ u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (C D Z : Set E),
        OmitBoth n U → Disjoint C D → Disjoint (C ∪ D) Z →
        nullity U (C ∪ D) ≤ 2 → Connects U C D t →
        h ≤ nullity (center U (C ∪ D)) Z →
        ∃ S ⊆ Z, u ≤ nullity (center U (C ∪ D)) S ∧ Connects (center U S) C D b := by
  intro n b hn hb
  obtain ⟨t,high,strands⟩ := wholeStrands n b hn hb
  refine ⟨t+2,by omega,?_⟩
  intro u hu
  obtain ⟨r,large,take⟩ := strands (u+1) (by omega)
  obtain ⟨a,extract⟩ := Protect.extract_inside hn (show 3 ≤ r by omega)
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Keeping a family of terminal pairs connected while thinning a set -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

theorem preserveOne :
    open Finset Matrix Module Function in
    ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
      ∀ u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (C D Z : Set E),
        OmitBoth n U → Disjoint C D → Disjoint (C ∪ D) Z →
        nullity U (C ∪ D) ≤ 2 → Connects U C D t →
        h ≤ nullity (center U (C ∪ D)) Z →
        ∃ S ⊆ Z, u ≤ nullity (center U (C ∪ D)) S ∧ Connects (center U S) C D b := preserveOne_of_shrink testShrink

variable {E : Type} [Fintype E] {U : Space E} {S Z Y C D : Set E} {b : ℕ}

theorem PairTest.fewer (link : PairTest (center U Z) Y C D b) (sub : S ⊆ Z) :
    PairTest (center U S) Y C D b := by
  unfold PairTest at *
  rw [← center_union] at link ⊢
  exact link.fewer (Set.union_subset_union_left _ sub)

theorem preserveMany_of_test (test : (
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (C D : Set E),
      Direct U P → (C,D) ∈ tests P →
      let A := (⋃₀ P) \ (C ∪ D)
      (A = ⋃₀ (P \ {C,D})) ∧ nullity (center U A) (C ∪ D) = 2 ∧
        overlap (center U A) C D = 0)) :
    open Finset Matrix Module Function in
    ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
      ∀ p u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (K : Set (Set E × Set E))
        (Z : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
        Disjoint (⋃₀ P) Z → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 t) →
        h ≤ nullity (center U (⋃₀ P)) Z →
        ∃ S ⊆ Z, u ≤ nullity (center U (⋃₀ P)) S ∧
          ∀ q ∈ K, PairTest (center U S) (⋃₀ P) q.1 q.2 b := by
  intro n b hn hb
  obtain ⟨t,high,step⟩ := preserveOne n b hn hb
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Agreement on a grade of a sufficiently long flag -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open GroupOptimization.DeltaModularIP.Shared.Flag Binary Module Finset Replication
open scoped Classical

variable {K E : Type} [Field K] {U V : Submodule K (E → K)}

theorem good_grade [Fintype E] {F : ℕ → Set E} {r : ℕ} (mono : Monotone F)
    (start : F 0 = ∅) (stop : F r = Set.univ) (small : 2 * distance U V < r) :
    ∃ i < r, grade U (F i) (F (i+1)) = grade V (F i) (F (i+1)) := by
  by_contra! bad
  have loss (i) (hi : i ∈ range r) :
      1 + 2 * finrank K (grade (U ⊓ V) (F i) (F (i+1))) ≤
        finrank K (grade U (F i) (F (i+1))) + finrank K (grade V (F i) (F (i+1))) := by
    have subU : grade (U ⊓ V) (F i) (F (i+1)) ≤ grade U (F i) (F (i+1)) :=
      project_mono (inf_le_inf inf_le_left le_rfl) _
    have subV : grade (U ⊓ V) (F i) (F (i+1)) ≤ grade V (F i) (F (i+1)) :=
      project_mono (inf_le_inf inf_le_right le_rfl) _
    have a := Submodule.finrank_mono subU
    have b := Submodule.finrank_mono subV
    by_contra! low
    exact bad i (mem_range.mp hi) ((Submodule.eq_of_le_of_finrank_le subU (by omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_le subV (by omega)))
  have total := Finset.sum_le_sum loss
  simp only [sum_add_distrib,← mul_sum,sum_finrank_grade _ mono start stop,
    sum_const,card_range,smul_eq_mul,mul_one] at total
  unfold distance at small
  omega

theorem minor_of_grade {A B : Set E} (sub : A ⊆ B) {L : Type}
    (e : L ≃ ↥(B \ A)) : HasMinor U (Replication.copies (grade U A B) e) := by
  let R := {i : B | i.val ∉ A}
  let f : ↥(B \ A) ≃ R :=
    { toFun := fun i ↦ ⟨⟨i.val,i.property.1⟩,i.property.2⟩
      invFun := fun i ↦ ⟨i.val.val,i.val.property,i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨_,_,(Minor.refl.project B).sectionSpace R,e.trans f,?_⟩
  rw [grade_eq_section_project U sub, copies_comp]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A repeated minor survives a bounded change on at least one block -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Replication GroupOptimization.DeltaModularIP.Shared.Flag

theorem goodBlock :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (r : ℕ)
      (V : Submodule K (Fin r × E → K)), 2 * distance (repeated U r) V < r → HasMinor V U := by
  intro K E _ _ U r V small
  let F := fun n : ℕ ↦ {x : Fin r × E | x.1.val < n}
  have mono : Monotone F := fun _ _ le _ hx ↦ Nat.lt_of_lt_of_le hx le
  have start : F 0 = ∅ := by ext; simp [F]
  have stop : F r = Set.univ := Set.eq_univ_of_forall fun x ↦ x.1.isLt
  obtain ⟨i,hi,same⟩ := good_grade mono start stop small
  let j : Fin r := ⟨i,hi⟩
  let e : E ≃ ↥(F (i+1) \ F i) :=
    { toFun := fun x ↦ ⟨(j,x),Nat.lt_succ_self i,lt_irrefl i⟩
      invFun := fun y ↦ y.val.2
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨k,y⟩,h1,h2⟩
        change k.val < i+1 at h1
        change ¬ k.val < i at h2
        have eq : k = j := Fin.ext (show k.val = i by omega)
        subst k
        rfl }
  have minor := minor_of_grade (U := V) (mono (Nat.le_succ i)) e
  rw [← same] at minor
  suffices eq : Replication.copies (grade (repeated U r) (F i) (F (i+1))) e = U by rwa [eq] at minor
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_copies.mp hx
    obtain ⟨z,hz,_,val⟩ := mem_grade.mp hy
    rw [repeated,Submodule.mem_iInf] at hz
    have mem : read K (Prod.mk j) z ∈ U := hz j
    have eq : read K (Prod.mk j) z = read K e y := funext fun a ↦ val (e a)
    rwa [← eq]
  intro hx
  let z : Fin r × E → K := fun a ↦ if a.1 = j then x a.2 else 0
  have mem : z ∈ repeated U r := by
    rw [repeated,Submodule.mem_iInf]
    intro k
    change read K (Prod.mk k) z ∈ U
    by_cases eq : k = j
    · rwa [show read K (Prod.mk k) z = x by ext; simp [z,eq]]
    rw [show read K (Prod.mk k) z = 0 by ext; simp [z,eq]]
    exact U.zero_mem
  have pin (a) (ha : a ∈ F i) : z a = 0 := by
    have ne : a.1 ≠ j := by
      intro h
      change a.1.val < i at ha
      rw [h] at ha
      exact lt_irrefl i ha
    exact ite_eq_right ne
  refine mem_copies.mpr ⟨restrictCoords K _ z, mem_grade.mpr
    ⟨z,mem,pin,fun _ ↦ rfl⟩,funext fun a ↦ ?_⟩
  exact ite_eq_left rfl

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A larger grid on one space forces a smaller grid on nearby spaces -/


/-! # Extracting columns by contracting a relative basis

Complete the span of the terminals with a subset of the linking labels.
All remaining labels are then in that span. Independence at either
endpoint survives contracting the chosen subset.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

namespace ColumnChoice

variable {E : Type} [Fintype E] {U : Space E} {B L J : Set E}

theorem independent (ind : rk U J = J.ncard) (sub : B ⊆ J) (inc : L ⊆ J \ B) :
    rk (center U B) L = L.ncard := by
  have dis : Disjoint L B := Set.disjoint_left.mpr fun _ h ↦ (inc h).2
  have joint := Capacity.sub_ind ind (Set.union_subset (inc.trans Set.sdiff_subset) sub)
  rw [Set.ncard_union_eq dis,← Outside.pin_rank,Capacity.sub_ind ind sub] at joint
  exact Nat.add_right_cancel joint

end ColumnChoice

theorem chooseColumns :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (Y C D J : Set E) (c : ℕ),
      Disjoint Y J → c ≤ nullity (center U Y) J →
      rk (center U (Y \ C)) J = J.ncard → rk (center U (Y \ D)) J = J.ncard →
      ∃ B ⊆ J, ∃ L ⊆ J, overlap U B Y = 0 ∧ L.ncard = c ∧
        PairColumns (center U B) Y C D L := by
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Preserving columns under further contractions

Vanishing overlap with the terminal set also gives vanishing overlap
with its hull, so every rank needed to read earlier columns is unchanged.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

namespace ColumnChoice

variable {E : Type} [Fintype E] {U : Space E} {Y B S L : Set E}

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

theorem keepColumns :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (B : Set E),
      Direct U P → overlap U B (⋃₀ P) = 0 →
      Direct (center U B) P ∧ ∀ C D L : Set E,
        PairColumns U (⋃₀ P) C D L → PairColumns (center U B) (⋃₀ P) C D L := by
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Reserving disjoint lists of columns while maintaining all remaining tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem assignPairs_of_links (many : (
    ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
      ∀ p u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (K : Set (Set E × Set E))
        (Z : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
        Disjoint (⋃₀ P) Z → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 t) →
        h ≤ nullity (center U (⋃₀ P)) Z →
        ∃ S ⊆ Z, u ≤ nullity (center U (⋃₀ P)) S ∧
          ∀ q ∈ K, PairTest (center U S) (⋃₀ P) q.1 q.2 b)) (make : (
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (C D : Set E) (k : ℕ),
      Direct U P → (C,D) ∈ tests P → PairTest U (⋃₀ P) C D k →
      ∃ J : Set E, Disjoint (⋃₀ P) J ∧ k ≤ nullity (center U (⋃₀ P)) J ∧
        rk (center U ((⋃₀ P) \ C)) J = J.ncard ∧ rk (center U ((⋃₀ P) \ D)) J = J.ncard))
    (chooseCols : (
    ∀ {E : Type} [Fintype E] (U : Space E) (Y C D J : Set E) (c : ℕ),
      Disjoint Y J → c ≤ nullity (center U Y) J →
      rk (center U (Y \ C)) J = J.ncard → rk (center U (Y \ D)) J = J.ncard →
      ∃ B ⊆ J, ∃ L ⊆ J, overlap U B Y = 0 ∧ L.ncard = c ∧
        PairColumns (center U B) Y C D L)) (keep : (
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (B : Set E),
      Direct U P → overlap U B (⋃₀ P) = 0 →
      Direct (center U B) P ∧ ∀ C D L : Set E,
        PairColumns U (⋃₀ P) C D L → PairColumns (center U B) (⋃₀ P) C D L)) :
    ∀ n c p s : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (K : Set (Set E × Set E))
        (D : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
        D.ncard ≤ s → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 h) →
        ∃ B L, overlap U B (⋃₀ P) = 0 ∧ Assigned (center U B) (⋃₀ P) K L c ∧
          ∀ q ∈ K, Disjoint (L q) D := by
  intro n c p s hn hc
  induction p generalizing s with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro E _ U P K D _ _ _ size _ _
    have empty : K = ∅ := Set.eq_empty_of_forall_notMem fun q m ↦
      ((Set.ncard_pos K.toFinite).mpr ⟨q,m⟩).ne' size
    subst K
    refine ⟨∅,fun _ ↦ ∅,?_,⟨by simp,by simp,by simp⟩,by simp⟩
    simp [overlap,rank_empty]
  | succ p ih =>
    obtain ⟨b,hb,next⟩ := ih (s+c)
    obtain ⟨t,bt,threshold⟩ := many n b hn hb
    obtain ⟨k,ck,protect⟩ := threshold p c hc
    refine ⟨t+k+s,by omega,?_⟩
    intro E _ U P K D exc dir pairs count budget test
    let Y := ⋃₀ P
    obtain ⟨q,qk⟩ := (Set.ncard_pos K.toFinite).mp (by omega)
    let R := K \ {q}
    have sub : R ⊆ K := Set.sdiff_subset
    have size : R.ncard = p := by
      rw [show R = K \ {q} from rfl,Set.ncard_sdiff_singleton_of_mem qk,count]
      omega
    obtain ⟨J,off,num,left,right⟩ := make _ _ q.1 q.2 _ dir (pairs qk) (test q qk)
    have enough : k ≤ nullity (center U Y) (J \ D) := by
      have drop := avoid_nullity (center U Y) J D
      change t + k + s ≤ nullity (center U Y) J at num
      omega
    obtain ⟨S,inside,large,ok⟩ := protect U P R (J \ D) exc dir (sub.trans pairs) size
      (off.mono_right Set.sdiff_subset) (fun r m ↦ (test r (sub m)).lower (by omega)) enough
    have sj := inside.trans Set.sdiff_subset
    obtain ⟨B,bs,L,ls,price,cl,col⟩ := chooseCols U Y q.1 q.2 S c
      (off.mono_right sj) large (Capacity.sub_ind left sj) (Capacity.sub_ind right sj)
    have cut := (paddedExclusion n U B exc).1
    have after := (keep U P B dir price).1
    have cost := (Set.ncard_union_le D L).trans (Nat.add_le_add budget cl.le)
    obtain ⟨B',M,price',rest,dis⟩ := next (center U B) P R (D ∪ L) cut after
      (sub.trans pairs) size cost (fun r m ↦ (ok r m).fewer bs)
    have new := (keep _ _ _ after price').2 q.1 q.2 L col
    have sep : Disjoint L D := Set.disjoint_left.mpr fun _ i ↦ (inside (ls i)).2
    obtain ⟨N,assigned,avoid⟩ := Assigned.insert (K := K) (p := q) rest new cl sep dis
    refine ⟨B ∪ B',N,?_,by rwa [center_union],avoid⟩
    rw [← overlap_pin,price,price',zero_add]

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Simultaneous columns in one contraction for all ordered pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem preserveMany :
    ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
      ∀ p u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (K : Set (Set E × Set E))
        (Z : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
        Disjoint (⋃₀ P) Z → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 t) →
        h ≤ nullity (center U (⋃₀ P)) Z →
        ∃ S ⊆ Z, u ≤ nullity (center U (⋃₀ P)) S ∧
          ∀ q ∈ K, PairTest (center U S) (⋃₀ P) q.1 q.2 b := preserveMany_of_test testPair

theorem assignPairs :
    ∀ n c p s : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (K : Set (Set E × Set E))
        (D : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
        D.ncard ≤ s → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 h) →
        ∃ B L, overlap U B (⋃₀ P) = 0 ∧ Assigned (center U B) (⋃₀ P) K L c ∧
          ∀ q ∈ K, Disjoint (L q) D := assignPairs_of_links preserveMany makeLink chooseColumns keepColumns

theorem allPairs :
    ∀ n c m : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
        OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
        ∃ (V : Space E) (L : Set E × Set E → Set E), OmitBoth n V ∧ Direct V P ∧ Assigned V (⋃₀ P) (tests P) L c := by
  intro n c m hn hc
  choose h _pos useAt using fun k ↦ assignPairs n c k 0 hn hc
  let bound := (Finset.range (m*m+1)).sup h
  refine ⟨bound+1,Nat.succ_pos _,?_⟩
  intro E _ U P exc dir size high
  let K := tests P
  have le : K.ncard ≤ m*m := by
    have sub : K ⊆ P ×ˢ P := fun _ q ↦ ⟨q.1,q.2.1⟩
    exact (Set.ncard_le_ncard sub).trans_eq (by rw [Set.ncard_prod,size])
  have low : h K.ncard ≤ bound :=
    Finset.le_sup (f := h) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  have linked (q : Set E × Set E) (mem : q ∈ K) :
      PairTest U (⋃₀ P) q.1 q.2 (h K.ncard) := by
    refine PairTest.lower ?_ (low.trans (Nat.le_succ _))
    unfold PairTest
    rw [dir.toPieces.omit_pair mem.1 mem.2.1]
    exact high _ mem.1 _ mem.2.1 mem.2.2
  obtain ⟨B,L,zero,assign,_⟩ :=
    useAt K.ncard U P K ∅ exc dir Set.Subset.rfl rfl (by simp) linked
  exact ⟨center U B,L,(paddedExclusion n U B exc).1,(keepColumns _ _ _ dir zero).1,assign⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # A cut order formula for a space glued along a common trace

On each shore the possible traces are exactly the intersection of
the localized images. The kernel is the direct sum of the two
supported private spaces.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Module Replication

variable {K X Y Z : Type} [Field K]

private def pinned (U : Submodule K (X → K)) (P : Set X) :=
  U ⊓ LinearMap.ker (restrictCoords K Pᶜ)

private theorem mem_pinned_glue {A : Trace.Side K X Z} {B : Trace.Side K Y Z}
    {S : Set (X ⊕ Y)} {u : X ⊕ Y → K} :
    u ∈ pinned (Trace.glue A B) S ↔
      u ∘ Sum.inl ∈ pinned A.space (Sum.inl ⁻¹' S) ∧
      u ∘ Sum.inr ∈ pinned B.space (Sum.inr ⁻¹' S) ∧
      A.trace (u ∘ Sum.inl) = B.trace (u ∘ Sum.inr) := by
  constructor
  · rintro ⟨mem,zero⟩
    obtain ⟨a,b,eq⟩ := Trace.mem_glue.mp mem
    have vanish := LinearMap.mem_ker.mp zero
    exact ⟨⟨a,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun vanish ⟨.inl i.val,i.property⟩)⟩,
      ⟨b,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun vanish ⟨.inr i.val,i.property⟩)⟩,eq⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,eq⟩
  refine ⟨Trace.mem_glue.mpr ⟨a,b,eq⟩, LinearMap.mem_ker.mpr ?_⟩
  funext i
  rcases i with ⟨x|y,hi⟩
  · exact congrFun (LinearMap.mem_ker.mp ha) ⟨x,hi⟩
  exact congrFun (LinearMap.mem_ker.mp hb) ⟨y,hi⟩

private theorem private_iff {A : Trace.Side K X Z} {P : Set X} {x : X → K} :
    x ∈ pinned A.privateSpace P ↔ x ∈ pinned A.space P ∧ A.trace x = 0 := by
  rw [pinned,pinned,Submodule.mem_inf,Trace.mem_privateSpace,Submodule.mem_inf]
  tauto

variable [Fintype X] [Fintype Y]

theorem section_glue_rank (A : Trace.Side K X Z) (B : Trace.Side K Y Z)
    (S : Set (X ⊕ Y)) :
    finrank K (sectionSpace (Trace.glue A B) S) =
      interaction A B (Sum.inl ⁻¹' S) (Sum.inr ⁻¹' S) +
      (finrank K (sectionSpace A.privateSpace (Sum.inl ⁻¹' S)) +
       finrank K (sectionSpace B.privateSpace (Sum.inr ⁻¹' S))) := by
  let P := Sum.inl ⁻¹' S
  let Q := Sum.inr ⁻¹' S
  let f := A.trace.comp (read K (Sum.inl : X → X ⊕ Y))
  let L := pinned (Trace.glue A B) S
  have image : L.map f = localized A P ⊓ localized B Q := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨a,b,eq⟩ := mem_pinned_glue.mp hu
      exact ⟨⟨_,a,rfl⟩,⟨_,b,eq.symm⟩⟩
    rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩
    exact ⟨Sum.elim x y,mem_pinned_glue.mpr ⟨hx,hy,eq.symm⟩,rfl⟩
  have ker : L ⊓ LinearMap.ker f =
      directSum (pinned A.privateSpace P) (pinned B.privateSpace Q) := by
    ext u
    rw [Submodule.mem_inf, mem_pinned_glue, LinearMap.mem_ker, mem_directSum,
      private_iff, private_iff]
    constructor
    · rintro ⟨⟨a,b,eq⟩,zero⟩
      exact ⟨⟨a,zero⟩,b,eq.symm.trans zero⟩
    rintro ⟨⟨a,za⟩,b,zb⟩
    exact ⟨⟨a,b,za.trans zb.symm⟩,za⟩
  have rank := finrank_map_add_finrank_inf_ker L f
  rw [image,ker,Binary.finrank_directSum] at rank
  simp only [finrank_sectionSpace_eq_finrank_inf_ker]
  exact rank.symm

omit [Fintype Y] in
private theorem order (U : Submodule K (X → K)) (P : Set X) :
    cutOrder U P + finrank K (sectionSpace U P) + finrank K (sectionSpace U Pᶜ) =
      finrank K U := by
  rw [cutOrder_add_finrank_sectionSpace,add_comm]
  have h := finrank_sectionSpace_add_finrank_project U Pᶜ
  rw [compl_compl] at h
  exact h

theorem boundaryOrder :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
      (A : Trace.Side K X Z) (B : Trace.Side K Y Z) (S : Set (X ⊕ Y)),
      let P := Sum.inl ⁻¹' S
      let Q := Sum.inr ⁻¹' S
      cutOrder (Trace.glue A B) S + interaction A B P Q + interaction A B Pᶜ Qᶜ =
        cutOrder A.privateSpace P + cutOrder B.privateSpace Q + Nat.card Z := by
  intro K X Y Z _ _ _ _ A B S P Q
  have joined := order (Trace.glue A B) S
  rw [section_glue_rank,section_glue_rank,Trace.finrank_glue,
    Set.preimage_compl, Set.preimage_compl] at joined
  have left := order A.privateSpace P
  have right := order B.privateSpace Q
  unfold P Q at *
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Lifting cuts and retaining fully linked labels on the unchanged side -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Module Binary

variable {K X X' Y Z : Type} [Field K]

private theorem localized_univ (A : Trace.Side K X Z) : localized A Set.univ = ⊤ := by
  have le : A.space ≤ LinearMap.ker (restrictCoords K (Set.univ : Set X)ᶜ) := by
    intro x _
    exact LinearMap.mem_ker.mpr (funext fun i ↦ (i.property (Set.mem_univ _)).elim)
  rw [localized,inf_eq_left.mpr le,A.onto]

/-- When the private order exceeds the trace dimension, putting the entire
replaced side on the complement costs no more than the original cut. -/
private theorem choose_shore [Fintype X] [Fintype X'] [Fintype Z]
    (A : Trace.Side K X Z) (A' : Trace.Side K X' Z) (B : Trace.Side K Y Z)
    (data : cutData A' ⊆ cutData A) (P' : Set X') (Q : Set Y) :
    ∃ P : Set X, cutOrder A.privateSpace P + interaction A' B P' Q +
        interaction A' B P'ᶜ Qᶜ ≤
      cutOrder A'.privateSpace P' + interaction A B P Q + interaction A B Pᶜ Qᶜ := by
  by_cases low : cutOrder A'.privateSpace P' ≤ Nat.card Z
  · let i : Fin (Nat.card Z + 1) := ⟨_,Nat.lt_succ_of_le low⟩
    have mem : (↑(localized A' P'),↑(localized A' P'ᶜ),i) ∈ cutData A' :=
      ⟨P',rfl,rfl,rfl⟩
    obtain ⟨P,left,right,rank⟩ := data mem
    have a : localized A P = localized A' P' := SetLike.coe_injective left
    have b : localized A Pᶜ = localized A' P'ᶜ := SetLike.coe_injective right
    change cutOrder A.privateSpace P = cutOrder A'.privateSpace P' at rank
    refine ⟨P,?_⟩
    unfold interaction
    rw [rank, a, b]
  have cap : interaction A' B P' Q ≤ Nat.card Z := by
    rw [Nat.card_eq_fintype_card,← finrank_pi (R := K)]
    exact Submodule.finrank_le _
  have gain : interaction A' B P'ᶜ Qᶜ ≤ interaction A B (∅ : Set X)ᶜ Qᶜ := by
    unfold interaction
    rw [Set.compl_empty,localized_univ,top_inf_eq]
    exact Submodule.finrank_mono inf_le_right
  refine ⟨∅,?_⟩
  rw [cutOrder_empty]
  omega

theorem liftCut :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {K X X' Y Z : Type} [Field K] [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
      (A : Trace.Side K X Z) (A' : Trace.Side K X' Z) (B : Trace.Side K Y Z),
      cutData A' ⊆ cutData A → ∀ S' : Set (X' ⊕ Y), ∃ S : Set (X ⊕ Y),
        Sum.inr ⁻¹' S = Sum.inr ⁻¹' S' ∧ cutOrder (Trace.glue A B) S ≤ cutOrder (Trace.glue A' B) S' := by
  intro K X X' Y Z _ _ _ _ _ A A' B data S'
  let P' := Sum.inl ⁻¹' S'
  let Q := Sum.inr ⁻¹' S'
  obtain ⟨P,bound⟩ := choose_shore A A' B data P' Q
  let S : Set (X ⊕ Y) := {x | Sum.elim (· ∈ P) (· ∈ Q) x}
  have left : Sum.inl ⁻¹' S = P := rfl
  have right : Sum.inr ⁻¹' S = Q := rfl
  refine ⟨S,right,?_⟩
  have old := boundaryOrder A B S
  have new := boundaryOrder A' B S'
  dsimp only at old new
  rw [left,right] at old
  unfold P' Q at *
  omega

private theorem terminal_count (T : Set Y) (S : Set (X ⊕ Y)) :
    Nat.card ↥(Sum.inr '' T ∩ S) = Nat.card ↥(T ∩ (Sum.inr ⁻¹' S)) ∧
    Nat.card ↥(Sum.inr '' T \ S) = Nat.card ↥(T \ (Sum.inr ⁻¹' S)) := by
  have a : Sum.inr '' T ∩ S = Sum.inr '' (T ∩ (Sum.inr ⁻¹' S)) := by
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hit⟩
      exact ⟨y,⟨hy,hit⟩,rfl⟩
    rintro ⟨y,⟨hy,hit⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,hit⟩
  have b : Sum.inr '' T \ S = Sum.inr '' (T \ (Sum.inr ⁻¹' S)) := by
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hit⟩
      exact ⟨y,⟨hy,hit⟩,rfl⟩
    rintro ⟨y,⟨hy,hit⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,hit⟩
  simp only [Nat.card_coe_set_eq,a,b,Set.ncard_image_of_injective _ Sum.inr_injective,
    and_self]

theorem liftLinks :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {K X X' Y Z : Type} [Field K] [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
      (A : Trace.Side K X Z) (A' : Trace.Side K X' Z) (B : Trace.Side K Y Z) (T : Set Y),
      cutData A' ⊆ cutData A →
        FullyLinked (Trace.glue A B) (Sum.inr '' T) → FullyLinked (Trace.glue A' B) (Sum.inr '' T) := by
  intro K X X' Y Z _ _ _ _ _ A A' B T data linked S'
  obtain ⟨S,same,bound⟩ := liftCut A A' B data S'
  have h := (linked S).trans bound
  rw [(terminal_count T S).1,(terminal_count T S).2,same] at h
  rwa [(terminal_count T S').1,(terminal_count T S').2]

end GroupOptimization.DeltaModularIP.Shared.Grid
