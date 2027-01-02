import GroupOptimization.DeltaModularIP.Shared.Grid.Extract
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairIdentify
import GroupOptimization.DeltaModularIP.Shared.Relations.SignalParity
import GroupOptimization.DeltaModularIP.Shared.WallGraph.Block

/-! # A disk interface from connected sets with no alternating ends -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

open WallGraph

def after (n : ℕ) : Fin (n+1) → Fin (n+1) := Fin.lastCases 0 (fun i ↦ i.succ)

def cyclic (n : ℕ) := Clique.cuts id (after n)

structure DiskOrder (a b : E → I) (S : Set E) {n : ℕ} (p : Fin (n+1) → I) : Prop where
  rim : ∀ i, Adj a b S (p i) (p (after n i))
  avoid : ∀ A B, Tied a b S A → Tied a b S B → Disjoint A B →
    ∀ i j k l, i < j → j < k → k < l → p i ∈ A → p j ∈ B → p k ∈ A → p l ∉ B

def edgeGaps (a b : E → I) (S : Set E) {n : ℕ} (p : Fin (n+1) → I) :=
  gaps (edgeSide a b p S) (cyclic n)

def gapRead (a b : E → I) (S : Set E) {n : ℕ} (p : Fin (n+1) → I) :=
  (boundaryMap E (cyclic n)).comp (edgeRead a b p S)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # The second compression reduced to interface rank -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

open WallGraph Compass Device GroupOptimization.DeltaModularIP.Shared.Flag

def testRank [Fintype E] {n : ℕ} (a b : E → I) (p : Fin (n+1) → I) (S : Set E)
    (R : Relations.Rel E (Fin (n+1))) (t : ℕ) :=
  Limit (coeff R Sᶜ) (output E (Fin (n+1))) t ∨
  (DiskOrder a b S p ∧ Limit (gaps R (cyclic n)) (output E (Fin (n+1))) t)

def Interface [Fintype E] (U : Space E) (S : Set E) (t : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (n : ℕ) (a b : E → I) (p : Fin (n+1) → I)
    (R : Relations.Rel E (Fin (n+1))), Pair.Supported (domain R) Sᶜ ∧ translation R ∧
      U = matching (edgeSide a b p S) R ∧ testRank a b p S R t

def Locate : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, ∀ w : ℕ, 1 ≤ w → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E),
    nonregularity W ≤ k → Displayed (@Spokes) W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I) (S : Set I), Compression W Z ∧
      w < branchWidth (project Z S) ∧ w < branchWidth (project Z Sᶜ) ∧ Interface Z S t

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Differences and alternating colours along the disk boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Function Relations Clique.Translates

theorem cycleLaws :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block in
    open WallGraph in
    ∀ n, constantsOnly (cyclic n) ∧
      (∀ x, (∑ i, cyclic n x i) = 0) ∧
      ∀ y : Bits (Fin (n+1)), (∑ i, y i) = 0 → ∃ x, cyclic n x = y := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro x zero
    refine ⟨x 0, ?_⟩
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h : x i.castSucc + x (after n i.castSucc) = 0 := congrFun zero i.castSucc
      rw [after, Fin.lastCases_castSucc] at h
      exact ((by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ h).trans ih
  · intro x
    change ∑ i, (x i + x (after n i)) = 0
    rw [Fin.sum_univ_castSucc]
    simp only [after, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [← telescope x, add_comm (x (Fin.last n)), CharTwo.add_self_eq_zero]
  · intro y total
    obtain ⟨x, read⟩ := prefixes (fun i : Fin n ↦ y i.castSucc)
    refine ⟨x, funext fun i ↦ ?_⟩
    change x i + x (after n i) = y i
    cases i using Fin.lastCases with
    | cast i => simpa only [after, Fin.lastCases_castSucc] using read i
    | last =>
      rw [Fin.sum_univ_castSucc] at total
      simp_rw [← read] at total
      rw [← telescope x] at total
      simp only [after, Fin.lastCases_last]
      exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → b + a = c) _ _ _ total

theorem alternating :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block in
    open WallGraph in
    ∀ n (x : Bits (Fin (n+1))), 2 < wt (cyclic n x) →
      ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ x i = x k ∧ x j = x l ∧ x i ≠ x j := by
  intro n x many
  let A := {i | x i ≠ x 0}
  have ne : A.Nonempty := by
    by_contra h
    have constant (i) : x i = x 0 := by
      by_contra hi
      exact h ⟨i, hi⟩
    have zero : cyclic n x = 0 := by
      funext i
      change x i + x (after n i) = 0
      rw [constant i, constant (after n i), CharTwo.add_self_eq_zero]
    simp [zero, wt] at many
  obtain ⟨j, hj, first⟩ := Set.exists_min_image A Fin.val A.toFinite ne
  obtain ⟨l, hl, last⟩ := Set.exists_max_image A Fin.val A.toFinite ne
  change x j ≠ x 0 at hj
  change x l ≠ x 0 at hl
  have pos : 0 < j := lt_of_le_of_ne (Fin.zero_le _) (fun h ↦ hj (congrArg x h.symm))
  have same (i) (hi : i ∈ A) : x i = x j :=
    (by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b) _ _ _ hi hj
  by_cases gap : ∃ k, j < k ∧ k < l ∧ x k = x 0
  · obtain ⟨k, jk, kl, hk⟩ := gap
    exact ⟨0, j, k, l, pos, jk, kl, hk.symm, (same l hl).symm, hj.symm⟩
  have inside (i) : i ∈ A ↔ j.val ≤ i.val ∧ i.val ≤ l.val := by
    refine ⟨fun hi ↦ ⟨first i hi, last i hi⟩, ?_⟩
    intro h
    by_cases ij : i = j
    · exact ij.symm ▸ hj
    by_cases il : i = l
    · exact il.symm ▸ hl
    exact fun eq ↦ gap ⟨i, by omega, by omega, eq⟩
  let before : Fin (n+1) := ⟨j.val - 1, by omega⟩
  have cover : support (cyclic n x) ⊆ {before, l} := by
    intro i hi
    change x i + x (after n i) ≠ 0 at hi
    by_contra out
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at out
    have left : i.val ≠ j.val - 1 := fun eq ↦ out.1 (Fin.ext eq)
    have right : i.val ≠ l.val := fun eq ↦ out.2 (Fin.ext eq)
    have iff : i ∈ A ↔ after n i ∈ A := by
      rw [inside, inside]
      cases i using Fin.lastCases with
      | last =>
        simp only [after, Fin.lastCases_last, Fin.val_last, Fin.val_zero] at right ⊢
        omega
      | cast i =>
        simp only [after, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_succ] at left right ⊢
        omega
    apply hi
    by_cases h : i ∈ A
    · rw [same i h, same _ (iff.mp h), CharTwo.add_self_eq_zero]
    have h' := mt iff.mpr h
    simp only [A, Set.mem_ofPred_eq, ne_eq, not_not] at h h'
    rw [h, h', CharTwo.add_self_eq_zero]
  exact False.elim <| (not_le.mpr many) ((Set.ncard_le_ncard cover).trans
    ((Set.ncard_insert_le ..).trans (by simp)))

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Boundary vertices of a common colour in an elementary disk cut -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations WallGraph Function
open scoped Classical

variable {E I : Type} {a b : E → I} {S : Set E} {n : ℕ} {p : Fin (n+1) → I}

/-- A recolouring constant on every monochromatic edge cannot add a new gap. -/
private theorem smaller_cut (disk : DiskOrder a b S p) (u v : Bits I)
    (keep : ∀ x y, Adj a b S x y → u x = u y → v x = v y) :
    support (gapRead a b S p v) ⊆ support (gapRead a b S p u) := by
  have transfer (x y) (edge : Adj a b S x y) (zero : u x + u y = 0) :
      v x + v y = 0 := by
    have eq := (by decide : ∀ c d : ZMod 2, c + d = 0 → c = d) _ _ zero
    rw [keep x y edge eq,CharTwo.add_self_eq_zero]
  rintro (e|k) hit zero
  · change edgeRead a b p S v (.inl e) ≠ 0 at hit
    change edgeRead a b p S u (.inl e) = 0 at zero
    by_cases he : e ∈ S
    · simp only [edgeRead,LinearMap.pi_apply,Sum.elim_inl,ite_eq_left he,
        LinearMap.add_apply,LinearMap.proj_apply] at hit zero
      exact hit (transfer _ _ ⟨e,he,.inl ⟨rfl,rfl⟩⟩ zero)
    simp [edgeRead,he] at hit
  exact hit (transfer _ _ (disk.rim k) zero)

theorem boundaryComponent_of_cycle (laws : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ n, constantsOnly (cyclic n) ∧
      (∀ x, (∑ i, cyclic n x i) = 0) ∧
      ∀ y : Bits (Fin (n+1)), (∑ i, y i) = 0 → ∃ x, cyclic n x = y)) :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
      (n : ℕ) (p : Fin (n+1) → I), DiskOrder a b S p →
      ∀ u, Pair.Elementary (edgeGaps a b S p) (gapRead a b S p u) →
      ∀ i j, u (p i) ≠ u (p j) → ∃ A ⊆ {v | u v = u (p i)}, Tied a b S A ∧
        ∀ k, u (p k) = u (p i) → p k ∈ A := by
  intro E I _ _ a b S n p disk u elem i j diff
  let C := {v | u v = u (p i)}
  let A := sector a b S C {p i}
  have single : Tied a b S {p i} := by
    rintro _ _ _ rfl _ rfl
    rfl
  have comp : Component a b S C {p i} A :=
    makeComponent a b S C _ (Set.singleton_subset_iff.mpr rfl) single
  have start : p i ∈ A := comp.contains rfl
  have out : p j ∉ A := fun h ↦ diff.symm (comp.within h)
  let v := flag A
  have one : v (p i) = 1 := by simp [v,flag,start]
  have off : v (p j) = 0 := by simp [v,flag,out]
  have sub : support (gapRead a b S p v) ⊆ support (gapRead a b S p u) := by
    apply smaller_cut disk
    intro x y edge same
    have iff : x ∈ A ↔ y ∈ A :=
      ⟨fun hx ↦ comp.extend x hx y (same.symm.trans (comp.within hx)) edge,
       fun hy ↦ comp.extend y hy x (same.trans (comp.within hy)) edge.flip⟩
    simp only [v,flag,Set.indicator,iff]
  have live : gapRead a b S p v ≠ 0 := by
    intro zero
    have gap : cyclic n (v ∘ p) = 0 := funext fun k ↦ congrFun zero (.inr k)
    obtain ⟨c,constant⟩ := (laws n).1 _ gap
    exact one_ne_zero (one.symm.trans ((constant i).trans ((constant j).symm.trans off)))
  have mem : gapRead a b S p v ∈ edgeGaps a b S p :=
    ⟨edgeRead a b p S v,⟨v,rfl⟩,rfl⟩
  have eq := bits_equal (Set.Subset.antisymm sub (elem.2.2 _ mem live sub))
  have gap : cyclic n (v ∘ p - u ∘ p) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact funext fun k ↦ congrFun eq (.inr k)
  obtain ⟨c,constant⟩ := (laws n).1 _ gap
  refine ⟨A,comp.within,comp.tied,?_⟩
  intro k same
  have val : v (p k) - u (p k) = v (p i) - u (p i) := (constant k).trans (constant i).symm
  rw [same,sub_left_inj,one] at val
  by_contra miss
  simp [v,flag,miss] at val

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Detecting coordinates and freely prescribed entries -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Module Binary Relations Block
open scoped Classical

theorem rankRules :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I),
      let r := finrank (ZMod 2) (project U A)
      (sees U A ↔ r = finrank (ZMod 2) U) ∧ (onto U A ↔ r = A.ncard) ∧
        r + finrank (ZMod 2) (center U A) = finrank (ZMod 2) U := by
  intro I _ U A
  have dim : finrank (ZMod 2) (project U A) + finrank (ZMod 2) (center U A) =
      finrank (ZMod 2) U := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) A)
  refine ⟨?_, ?_, dim⟩
  · have iff : sees U A ↔ center U A = ⊥ := by
      constructor
      · intro h
        apply eq_bot_iff.mpr
        intro x hx
        obtain ⟨hu, hz⟩ := Wing.mem_center_iff.mp hx
        rw [Submodule.mem_bot]
        exact h x hu hz
      intro eq x hx hz
      have mem := Wing.mem_center_iff.mpr (show x ∈ U ∧ zeroOn A x from ⟨hx, hz⟩)
      rwa [eq, Submodule.mem_bot] at mem
    rw [iff, ← Submodule.finrank_eq_zero]
    omega
  have full : onto U A ↔ project U A = ⊤ := by
    constructor
    · intro surj
      apply eq_top_iff.mpr
      intro y _
      obtain ⟨x, hx, eq⟩ := surj (fun i ↦ if hi : i ∈ A then y ⟨i, hi⟩ else 0)
      refine mem_project.mpr ⟨x, hx, funext fun i ↦ ?_⟩
      change x i.val = y i
      simpa only [dite_eq_left i.property] using eq i.val i.property
    intro eq y
    have mem : restrictCoords (ZMod 2) A y ∈ project U A := by rw [eq]; trivial
    obtain ⟨x, hx, same⟩ := mem_project.mp mem
    exact ⟨x, hx, fun i hi ↦ congrFun same ⟨i, hi⟩⟩
  rw [full, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← finrank_pi (R := ZMod 2)]
  exact ⟨fun eq ↦ by rw [eq, finrank_top], Submodule.eq_top_of_finrank_eq⟩

/-- Extend the free list using only coordinates from the detecting list. -/
theorem thinList :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (A B : Set I),
      onto U A → sees U (A ∪ B) → ∃ C ⊆ B, Disjoint A C ∧ chart U (A ∪ C) := by
  intro I _ U A B free detect
  obtain ⟨C, sub, dis, full, add⟩ := Grid.rank_extend U A B
  have rankA := (rankRules U A).2.1.mp free
  have rankAB := (rankRules U (A ∪ B)).1.mp detect
  refine ⟨C, sub, dis, (rankRules U _).1.mpr (full.trans rankAB), (rankRules U _).2.1.mpr ?_⟩
  rw [Set.ncard_union_eq dis, ← rankA]
  exact add

theorem chartOn :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I), sees U A →
      ∃ C ⊆ A, chart U C ∧ C.ncard = finrank (ZMod 2) U := by
  intro I _ U A detect
  have free : onto U ∅ := fun _ ↦ ⟨0, U.zero_mem, by simp⟩
  obtain ⟨C, sub, _, both⟩ := thinList U ∅ A free (by simpa)
  rw [Set.empty_union] at both
  exact ⟨C, sub, both, ((rankRules U C).2.1.mp both.2).symm.trans ((rankRules U C).1.mp both.1)⟩

theorem sectionRank :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I),
      finrank (ZMod 2) U ≤ finrank (ZMod 2) (center U A) + A.ncard := by
  intro I _ U A
  rw [← (rankRules U A).2.2, add_comm]
  exact Nat.add_le_add_left (Grid.Capacity.card U A) _

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Extending disjoint column bases at two distinct prediction errors -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Module Function Relations
open scoped Classical

theorem twinExtend :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (A : Set I),
      Square f R A → ∀ j ∉ R, ∀ y ∈ rows f R, (∀ a ∈ A, f j a = y a) →
      ∀ i, f j i ≠ y i → Square f (insert j R) (insert i A) := by
  intro I J _ _ f R A sq j out y hy matchA i miss
  let V := rows f (insert j R)
  have sub : rows f R ≤ V := Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  have mem : f j ∈ V := Submodule.subset_span ⟨j,Set.mem_insert _ _,rfl⟩
  have pivot : f j i - y i = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (sub_ne_zero.mpr miss)
  -- The residual row vanishes at all old columns and is one at the new column.
  have free : onto V (insert i A) := by
    intro x
    obtain ⟨z,hz,read⟩ := sq.1.2 x
    refine ⟨z + (x i - z i) • (f j - y),V.add_mem (sub hz)
      (V.smul_mem _ (V.sub_mem mem (sub hy))),?_⟩
    rintro k (rfl|hk)
    · simp [pivot]
    simp [matchA k hk,read k hk]
  have card : (insert i A).ncard = (insert j R).ncard := by
    have nmem : i ∉ A := fun hi ↦ miss (matchA i hi)
    rw [Set.ncard_insert_of_notMem nmem,Set.ncard_insert_of_notMem out,
      ← (rankRules _ _).2.1.mp sq.1.2,(rankRules _ _).1.mp sq.1.1,sq.2]
  have full := ((rankRules V _).2.1.mp free).trans card
  have high : finrank (ZMod 2) V ≤ (insert j R).ncard :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans Set.ncard_image_le
  have eq := le_antisymm (show (insert j R).ncard ≤ finrank (ZMod 2) V from
    full.symm.le.trans (Submodule.finrank_map_le _ _)) high
  exact ⟨⟨(rankRules _ _).1.mpr (full.trans eq),free⟩,eq.symm⟩

theorem twoPredictions :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J) (C : Set I),
      ∃ R A B, Twin f T C R A B ∧ ∀ j ∈ T \ R,
        ∃ y ∈ rows f R, predicts (C \ (A ∪ B)) A (f j) y ∨ predicts (C \ (A ∪ B)) B (f j) y := by
  intro I J _ _ f T C
  let F := {R | ∃ A B, Twin f T C R A B}
  have empty : Square f ∅ ∅ := by
    unfold Square rows
    rw [Set.image_empty,Submodule.span_empty,finrank_bot,Set.ncard_empty]
    exact ⟨⟨fun _ h _ ↦ h,fun _ ↦ ⟨0,Submodule.zero_mem _,by simp⟩⟩,rfl⟩
  have start : ∅ ∈ F := ⟨∅,∅,Set.empty_subset _,Set.empty_subset _,Set.empty_subset _,
    Set.disjoint_empty _,empty,empty⟩
  obtain ⟨R,⟨A,B,twin⟩,best⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,start⟩
  refine ⟨R,A,B,twin,?_⟩
  intro j hj
  obtain ⟨y,hy,readA⟩ := twin.first.1.2 (f j)
  obtain ⟨z,hz,readB⟩ := twin.second.1.2 (f j)
  have a := fun i hi ↦ (readA i hi).symm
  have b := fun i hi ↦ (readB i hi).symm
  let D := C \ (A ∪ B)
  by_cases small : size D (f j - y) ≤ 1
  · exact ⟨y,hy,.inl ⟨a,small⟩⟩
  obtain ⟨i,hit,hi⟩ : (support (f j - y) ∩ D).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp
      (show 0 < size D (f j - y) from Nat.zero_lt_of_lt (lt_of_not_ge small))
  refine ⟨z,hz,.inr ⟨b,?_⟩⟩
  -- A second error away from i would extend both squares simultaneously.
  have sub : support (f j - z) ∩ D ⊆ {i} := by
    rintro k ⟨miss,hk⟩
    by_contra ne
    have apart : Disjoint (insert i A) (insert k B) := by
      apply Set.disjoint_left.mpr
      rintro t (ti|ti) (tk|tk)
      · exact ne (tk.symm.trans ti)
      · exact hi.2 (.inr (ti ▸ tk))
      · exact hk.2 (.inl (tk ▸ ti))
      exact Set.disjoint_left.mp twin.apart ti tk
    have larger : insert j R ∈ F := by
      refine ⟨insert i A,insert k B,Set.insert_subset hj.1 twin.sub,
        Set.insert_subset hi.1 twin.left,Set.insert_subset hk.1 twin.right,apart,?_,?_⟩
      · exact twinExtend f R A twin.first j hj.2 y hy a i (sub_ne_zero.mp hit)
      exact twinExtend f R B twin.second j hj.2 z hz b k (sub_ne_zero.mp miss)
    have le := best _ larger
    rw [Set.ncard_insert_of_notMem hj.2] at le
    exact (Nat.lt_irrefl _) le
  exact (Set.ncard_le_ncard sub).trans_eq (Set.ncard_singleton _)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Finding a large family with a common prediction -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Finset
open scoped Classical

theorem equalClass :
    open Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J) (A : Set I) (b : ℕ),
      2^A.ncard * b < T.ncard → ∃ S ⊆ T, b < S.ncard ∧ manyEqual f S A := by
  intro I J _ _ f T A b many
  let read (j : J) : A → ZMod 2 := fun a ↦ f j a
  have bound : (univ : Finset (A → ZMod 2)).card * b < T.toFinset.card := by
    rw [card_univ, Fintype.card_fun, ZMod.card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, ← Set.ncard_coe_finset, Set.coe_toFinset]
    exact many
  obtain ⟨v, _, large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := read) (fun _ _ ↦ mem_univ _) bound
  let S := T.toFinset.filter (fun j ↦ read j = v)
  have info (j : J) (hj : j ∈ S) : j ∈ T ∧ read j = v := by
    obtain ⟨mem, eq⟩ := mem_filter.mp hj
    exact ⟨Set.mem_toFinset.mp mem, eq⟩
  refine ⟨↑S, fun j hj ↦ (info j hj).1, by rw [Set.ncard_coe_finset]; exact large, ?_⟩
  intro i hi j hj e he
  exact congrFun ((info i hi).2.trans (info j hj).2.symm) ⟨e, he⟩

private theorem squareCard {I J : Type} [Fintype I] {f : J → Bits I} {R : Set J}
    {A : Set I} (sq : Square f R A) : A.ncard = R.ncard :=
  ((rankRules _ _).2.1.mp sq.1.2).symm.trans (((rankRules _ _).1.mp sq.1.1).trans sq.2)

theorem commonPrediction_of_two (p : (
    open Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J) (C : Set I),
      ∃ R A B, Twin f T C R A B ∧ ∀ j ∈ T \ R,
        ∃ y ∈ rows f R, predicts (C \ (A ∪ B)) A (f j) y ∨ predicts (C \ (A ∪ B)) B (f j) y)) :
    open Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J) (C : Set I) (n b : ℕ),
      (∀ R A B, Twin f T C R A B → R.ncard ≤ n) →
      n + 2^(2*n+1)*b < T.ncard →
      ∃ R A B, Twin f T C R A B ∧ ∃ S ⊆ T \ R, b < S.ncard ∧ ∃ y ∈ rows f R,
        (∀ i ∈ S, size (C \ (A ∪ B)) (f i - y) ≤ 1) ∧
        (∀ i ∈ S, ∀ j ∈ S, ∀ e ∈ A ∪ B, f i e = f j e) ∧
        (∀ i ∈ S, (∀ e ∈ A ∪ B, f i e = 0) → y = 0) := by
  intro I J _ _ f T C n b limit many
  obtain ⟨R, A, B, twin, predict⟩ := p f T C
  have small := limit R A B twin
  have bound : (A ∪ B).ncard ≤ 2*n := by
    rw [Set.ncard_union_eq twin.apart, squareCard twin.first, squareCard twin.second]
    omega
  have enough : 2^(A ∪ B).ncard * (2*b) < (T \ R).ncard := by
    have count := Set.ncard_sdiff_add_ncard_of_subset twin.sub
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) bound))
    rw [pow_succ, Nat.mul_assoc] at many
    omega
  obtain ⟨S, sub, big, same⟩ := equalClass f _ _ _ enough
  let L (D : Set I) := {i ∈ S | ∃ y ∈ rows f R, predicts (C \ (A ∪ B)) D (f i) y}
  have cover : S ⊆ L A ∪ L B := by
    intro i hi
    obtain ⟨y, hy, a | b⟩ := predict i (sub hi)
    · exact .inl ⟨hi, y, hy, a⟩
    exact .inr ⟨hi, y, hy, b⟩
  have pick : ∃ D ⊆ A ∪ B, sees (rows f R) D ∧ b < (L D).ncard := by
    by_cases h : b < (L A).ncard
    · exact ⟨A, Set.subset_union_left, twin.first.1.1, h⟩
    have card := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    exact ⟨B, Set.subset_union_right, twin.second.1.1, by omega⟩
  obtain ⟨D, inc, detect, large⟩ := pick
  obtain ⟨i, hi⟩ := (Set.ncard_pos (L D).toFinite).mp ((Nat.zero_le _).trans_lt large)
  obtain ⟨y, hy, agree, _⟩ := hi.2
  have matchY (j) (hj : j ∈ L D) (e) (he : e ∈ D) : f j e = y e :=
    (same j hj.1 i hi.1 e (inc he)).trans (agree e he)
  refine ⟨R, A, B, twin, L D, fun _ h ↦ sub h.1, large, y, hy, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨z, hz, matchZ, cost⟩ := hj.2
    have eq := detect.agree hz hy fun e he ↦ (matchZ e he).symm.trans (matchY j hj e he)
    exact eq ▸ cost
  · exact fun j hj k hk ↦ same j hj.1 k hk.1
  intro j hj zero
  exact detect y hy fun e he ↦ (matchY j hj e he).symm.trans (zero e (inc he))

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Minimizing and exchanging pins outside a prescribed shore -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block
open scoped Classical

/-- Split the original pins by shore and minimize the number outside. -/
theorem reducePins :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ), rankAt U O 0 u →
      ∃ H D, FewPins U O K u H D := by
  rintro I _ U O K u ⟨_, ⟨A, rfl⟩, three, _, rank⟩
  let F := {D : Set I | ∃ H, fixed U O K u H D}
  have ex : F.Nonempty := by
    refine ⟨A \ K, A ∩ K, Set.inter_subset_right, Set.disjoint_left.mpr
      (fun _ mem hit ↦ mem.2 hit), ?_⟩
    rw [← cut_union, Set.inter_union_sdiff]
    exact ⟨three, rank⟩
  obtain ⟨D, ⟨H, valid⟩, least⟩ := Set.exists_min_image F Set.ncard F.toFinite ex
  exact ⟨H, D, valid, fun H' D' ok ↦ least D' ⟨H', ok⟩⟩

private theorem fewer {I : Type} [Fintype I] {D : Set I} {d : I} (hd : d ∈ D) :
    (D \ {d}).ncard < D.ncard :=
  Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun sub ↦ (sub hd).2 rfl⟩

/-- Each outside pin can be released separately. Otherwise deleting it
would preserve the section and contradict minimality. -/
theorem freePins :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → onto (center U H) D := by
  intro I _ U O K u H D minPins
  obtain ⟨inside, dis, three, rank⟩ := minPins.valid
  apply (onUnits _ _).mpr
  intro d hd
  by_contra missing
  have equal : center (center U H) (D \ {d}) = center (center U H) D := by
    refine le_antisymm ?_ (cut_sub le_rfl Set.sdiff_subset)
    intro x hx
    obtain ⟨base, zero⟩ := mem_cut.mp hx
    refine mem_cut.mpr ⟨base, ?_⟩
    intro i hi
    by_cases eq : i = d
    · subst i
      by_contra nz
      have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ nz
      apply missing
      refine ⟨x, base, fun j hj ↦ ?_⟩
      split
      · rename_i h
        rwa [h]
      rename_i ne
      exact zero j ⟨hj, ne⟩
    exact zero i ⟨hi, eq⟩
  apply (fewer hd).not_ge
  exact minPins.best H _ ⟨inside, dis.mono_left Set.sdiff_subset, by rw [equal]; exact ⟨three, rank⟩⟩

/-- Replacing an outside pin by an inside pin at the same rank must
destroy the three detecting lists. -/
theorem exchangeSection :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → ∀ d ∈ D, ∀ e ∈ K,
      let Z := center (center (center U H) (D \ {d})) {e}
      finrank (ZMod 2) Z = u → ¬Three Z O := by
  intro I _ U O K u H D minPins d hd e he Z rank three
  apply (fewer hd).not_ge
  refine minPins.best (H ∪ {e}) _
    ⟨Set.union_subset minPins.valid.1 (Set.singleton_subset_iff.mpr he),
      minPins.valid.2.1.mono_left Set.sdiff_subset, ?_⟩
  rw [cut_union, ← cut_union (center U H), Set.union_comm, cut_union]
  exact ⟨three, rank⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Two agreeing lists after a pin is released -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Module Relations Block
open scoped Classical

variable {I : Type} {W : Space I} {D B : Set I} {d e : I} {x : Bits I}

/-- A nonzero word invisible on the list after exchanging the pins
would produce a word of the old section agreeing with the release. -/
private theorem detect_exchange (rel : release W D d x)
    (detect : sees (center W D) B) (bad : ¬ agrees (center W D) (insert e B) x) :
    sees (center (center W (D \ {d})) {e}) B := by
  intro z hz zero
  obtain ⟨mem,pinned⟩ := mem_cut.mp hz
  obtain ⟨inside,off⟩ := mem_cut.mp mem
  by_cases zd : z d = 0
  · refine detect z (mem_cut.mpr ⟨inside,?_⟩) zero
    intro i hi
    by_cases eq : i = d
    · rwa [eq]
    exact off i ⟨hi,eq⟩
  exfalso
  apply bad
  refine ⟨x-z,mem_cut.mpr ⟨W.sub_mem rel.1 inside,?_⟩,?_⟩
  · intro i hi
    rw [Pi.sub_apply,rel.2 i hi]
    by_cases eq : i = d
    · rw [eq,ite_eq_left rfl,(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ zd,sub_self]
    rw [ite_eq_right eq,off i ⟨hi,eq⟩,sub_zero]
  rintro i (rfl|hi)
  · rw [Pi.sub_apply,pinned i rfl,sub_zero]
  rw [Pi.sub_apply,zero i hi,sub_zero]

private theorem exchange_rank [Fintype I] (hd : d ∈ D) (rel : release W D d x)
    (basis : chart (center W D) B) (detect : sees (center (center W (D \ {d})) {e}) B) :
    finrank (ZMod 2) (center (center W (D \ {d})) {e}) = finrank (ZMod 2) (center W D) := by
  let L := center W (D \ {d})
  have mem : x ∈ L := by
    apply mem_cut.mpr
    exact ⟨rel.1,fun i hi ↦ (rel.2 i hi.1).trans (ite_eq_right hi.2)⟩
  have strict : finrank (ZMod 2) (center W D) < finrank (ZMod 2) L := by
    by_contra! bound
    have eq : center W D = L :=
      Submodule.eq_of_le_of_finrank_le (cut_sub le_rfl Set.sdiff_subset) bound
    have zero := (mem_cut.mp (eq.symm ▸ mem)).2 d hd
    simp [rel.2 d hd] at zero
  have lower := sectionRank L {e}
  rw [Set.ncard_singleton] at lower
  have upper := sectionRank (center L {e}) B
  have vanish : center (center L {e}) B = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    exact detect z hz.1 (mem_cut.mp hz).2
  rw [vanish,finrank_bot,zero_add,← (rankRules _ B).2.1.mp basis.2,
    (rankRules _ B).1.mp basis.1] at upper
  exact le_antisymm upper (Nat.le_of_lt_succ (strict.trans_le lower))

theorem votes_of_pins (ex : (
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → ∀ d ∈ D, ∀ e ∈ K,
      let Z := center (center (center U H) (D \ {d})) {e}
      finrank (ZMod 2) Z = u → ¬Three Z O)) :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
      ∀ e ∈ K, ∃ i j, i ≠ j ∧ agrees Y (insert e (B i)) x ∧ agrees Y (insert e (B j)) x := by
  intro I _ U O K u H D pins W Y B info basis d hd x rel exceptional e he
  by_contra fail
  have only : ∃ p : Fin 3, ∀ i, i ≠ p → ¬ agrees Y (insert e (B i)) x := by
    by_cases h : ∃ p, agrees Y (insert e (B p)) x
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun i ne hi ↦ fail ⟨i,p,ne,hi,hp⟩⟩
    exact ⟨0,fun i _ hi ↦ h ⟨i,hi⟩⟩
  obtain ⟨p,miss⟩ := only
  let Z := center (center W (D \ {d})) {e}
  have detect (i) (ne : i ≠ p) : sees Z (B i) :=
    detect_exchange rel (basis i).1 (miss i ne)
  obtain ⟨i,ne⟩ := exists_ne p
  apply ex U O K u H D pins d hd e he
    ((exchange_rank hd rel (basis i) (detect i ne)).trans pins.valid.2.2.2)
  -- Add all unused coordinates to the sole possible agreeing list.
  let E := O \ ⋃ j, B j
  let C := fun j ↦ if j = p then B j ∪ E else B j
  have dis (j) : Disjoint (B j) E :=
    Set.disjoint_left.mpr fun _ hit out ↦ out.2 (Set.mem_iUnion.mpr ⟨j,hit⟩)
  refine ⟨C,?_,?_⟩
  · intro j k diff
    by_cases hj : j = p
    · have hk : k ≠ p := fun h ↦ diff (hj.trans h.symm)
      simp only [C,ite_eq_left hj,ite_eq_right hk,Set.disjoint_union_left]
      exact ⟨info.1 diff,(dis k).symm⟩
    by_cases hk : k = p
    · simp only [C,ite_eq_right hj,ite_eq_left hk,Set.disjoint_union_right]
      exact ⟨info.1 diff,dis j⟩
    simp only [C,ite_eq_right hj,ite_eq_right hk]
    exact info.1 diff
  intro j
  by_cases hj : j = p
  · rw [show C j = B j ∪ E from ite_eq_left hj]
    refine ⟨Set.union_subset (info.2 j).1 Set.sdiff_subset,
      detect_exchange rel ((basis j).1.more Set.subset_union_left) ?_⟩
    rintro ⟨y,hy,eq⟩
    exact exceptional ⟨y,hy,fun k hk ↦ eq k (.inr (.inr hk))⟩
  rw [show C j = B j from ite_eq_right hj]
  exact ⟨(info.2 j).1,detect j hj⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Lifting a frame of the projected space by short words -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Module Relations Binary Block
open scoped Classical

theorem frameExists :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (K : Set I), ∃ B, Frame U K B := by
  intro I _ U K
  obtain ⟨B,sub,_,span,ind⟩ := Grid.rank_extend U ∅ K
  have zero := (rankRules U ∅).2.1.mp (fun _ ↦ ⟨0,U.zero_mem,by simp⟩)
  simp only [Set.empty_union] at span ind
  unfold Mark.rk at span ind
  rw [zero,Set.ncard_empty,zero_add] at ind
  refine ⟨B,sub,(rankRules U B).2.1.mpr ind,?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le (cut_sub le_rfl sub)
  have left := (rankRules U B).2.2
  have right := (rankRules U K).2.2
  rw [span] at left
  exact (Nat.add_left_cancel (left.trans right.symm)).le

private theorem frame_eq {I : Type} {U : Space I} {K B : Set I} {x y : Bits I}
    (h : Frame U K B) (hx : x ∈ U) (hy : y ∈ U) (eq : ∀ i ∈ B, x i = y i) :
    ∀ i ∈ K, x i = y i := by
  have mem : x - y ∈ center U B :=
    mem_cut.mpr ⟨U.sub_mem hx hy,fun i hi ↦ sub_eq_zero.mpr (eq i hi)⟩
  rw [h.2.2] at mem
  exact fun i hi ↦ sub_eq_zero.mp ((mem_cut.mp mem).2 i hi)

theorem frameAtom :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (K B : Set I), Frame U K B →
      ∀ i ∈ B, ∀ x, release U B i x → Atom U K x := by
  intro I _ U K B h i hi x rel
  have one : x i = 1 := by simp [rel.2 i hi]
  refine ⟨rel.1,fun z ↦ one_ne_zero (one.symm.trans (z i (h.1 hi))),?_⟩
  intro y hy nz sub
  have off (j) (hj : j ∈ B) (ne : j ≠ i) : y j = 0 :=
    by_contra fun n ↦ (sub ⟨n,h.1 hj⟩).1 ((rel.2 j hj).trans (ite_eq_right ne))
  have hit : y i ≠ 0 := by
    intro zero
    apply nz
    suffices y ∈ center U B by
      rw [h.2.2] at this
      exact (mem_cut.mp this).2
    apply mem_cut.mpr
    refine ⟨hy,fun j hj ↦ ?_⟩
    by_cases eq : j = i
    · rwa [eq]
    exact off j hj eq
  apply frame_eq h hy rel.1
  intro j hj
  by_cases eq : j = i
  · rw [eq,one]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit
  rw [rel.2 j hj,ite_eq_right eq,off j hj eq]

theorem startLift :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (m : ℕ),
      ShortReps U O K m → ∃ V, Lift U K V ∧ ∃ B, ShortFrame V O K m B := by
  intro I _ U O K m reps
  obtain ⟨B,h⟩ := frameExists U K
  have units (i : B) : ∃ x, release U B i.val x ∧ size O x ≤ m := by
    obtain ⟨z,hz,val⟩ := (onUnits U B).mp h.2.1 i i.property
    obtain ⟨x,hx,read,small⟩ := reps z (frameAtom U K B h _ i.property z ⟨hz,val⟩)
    exact ⟨x,⟨hx,fun j hj ↦ (read j (h.1 hj)).symm.trans (val j hj)⟩,small⟩
  choose x rel small using units
  let V : Space I := Submodule.span (ZMod 2) (Set.range x)
  have sub : V ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (rel i).1
  have mem (i : B) : x i ∈ V := Submodule.subset_span (Set.mem_range_self i)
  have free : onto V B := (onUnits V B).mpr fun i hi ↦
    ⟨_,mem ⟨i,hi⟩,(rel ⟨i,hi⟩).2⟩
  have detect : sees V B := by
    apply (rankRules V B).1.mpr
    refine le_antisymm (Submodule.finrank_map_le _ _) ?_
    rw [(rankRules V B).2.1.mp free]
    apply (finrank_span_le_ncard _ (Set.toFinite _)).trans
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective
  refine ⟨V,⟨sub,detect.more h.1,?_⟩,B,h.1,⟨detect,free⟩,?_⟩
  · intro z hz
    obtain ⟨y,hy,eq⟩ := free z
    exact ⟨y,hy,frame_eq h hz (sub hy) (fun i hi ↦ (eq i hi).symm)⟩
  intro i hi y hy
  have same : y = x ⟨i,hi⟩ := detect.agree hy.1 (mem ⟨i,hi⟩) fun j hj ↦
    (hy.2 j hj).trans ((rel ⟨i,hi⟩).2 j hj).symm
  rw [same]
  exact small _

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Bounding the mark rank by the number of exceptional releases -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Binary Module
open scoped Classical

theorem fewExceptional_of_compare (cnt : (
    open Finset Matrix Function Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (L : Set J) (x : J → Bits I),
      (∀ i ∈ L, ∀ j ∈ L, (∀ a ∈ A, x i a = x j a) → i = j) → L.ncard ≤ 2^A.ncard)) (cmp : (
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
      ∀ f ∈ D, ∀ z, release W D f z → Exceptional Y O B z →
      (∀ i ∈ ⋃ j, B j, x i = z i) → ∀ e ∈ K, x e = z e)) :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → sees U K → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      (excSet W D O B).ncard ≤ 2^(⋃ i, B i).ncard := by
  intro I _ U O K u H D few detect W Y B valid charts
  have get (d) (hd : d ∈ excSet W D O B) :
      ∃ x, release W D d x ∧ Exceptional Y O B x := hd.2
  choose! x rel exc using get
  apply cnt (⋃ i, B i) (excSet W D O B) x
  intro d hd f hf same
  have onK := cmp U O K u H D few B valid charts d hd.1 (x d) (rel d hd) (exc d hd)
    f hf.1 (x f) (rel f hf) (exc f hf) same
  have eq := (detect.restrict (cut_le U H)).agree (rel d hd).1 (rel f hf).1 onK
  by_contra ne
  have atD := congrFun eq d
  rw [(rel d hd).2 d hd.1, (rel f hf).2 d hd.1, ite_eq_left rfl, ite_eq_right ne] at atD
  exact one_ne_zero atD

theorem markRankBound_of_count (exc : (
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → sees U K → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      (excSet W D O B).ncard ≤ 2^(⋃ i, B i).ncard)) (clr : (
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (W : Space I) (D O : Set I) (B : Fin 3 → Set I),
      onto W D → ∀ x ∈ W, zeroOn (excSet W D O B) x →
      agrees (center W D) (O \ ⋃ i, B i) x)) :
    open Finset Matrix Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → sees U K →
      finrank (ZMod 2) (project (center U H) O) ≤ markRank u := by
  intro I _ U O K u H D few detect
  let W := center U H
  let Y := center W D
  have dim : finrank (ZMod 2) Y = u := few.valid.2.2.2
  obtain ⟨B, valid, charts, small⟩ := threeCharts_of_basis chartOn Y O few.valid.2.2.1
  rw [dim] at small
  let A := ⋃ i, B i
  let P := A ∪ excSet W D O B
  let V := center W P
  have count : P.ncard ≤ 3*u + 2^(3*u) :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add small
      ((exc U O K u H D few detect B valid charts).trans (Nat.pow_le_pow_right (by decide) small)))
  have sub : project V (O \ A) ≤ project Y (O \ A) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_project.mp hz
    obtain ⟨mem, zero⟩ := mem_cut.mp hx
    obtain ⟨y, hy, agree⟩ := clr W D O B (freePins U O K u H D few) x mem
      (fun i hi ↦ zero i (.inr hi))
    exact mem_project.mpr ⟨y, hy, funext fun i ↦ (agree i.val i.property).symm⟩
  have ker : center V (O \ A) ≤ center W O := by
    intro x hx
    obtain ⟨hv, zero⟩ := mem_cut.mp hx
    obtain ⟨mem, pin⟩ := mem_cut.mp hv
    refine mem_cut.mpr ⟨mem, fun i hi ↦ ?_⟩
    by_cases hit : i ∈ A
    · exact pin i (.inl hit)
    exact zero i ⟨hi, hit⟩
  have images := Submodule.finrank_mono sub
  have kernels := Submodule.finrank_mono ker
  have yRank := (rankRules Y (O \ A)).2.2
  have cost : finrank (ZMod 2) W ≤ finrank (ZMod 2) V + P.ncard := sectionRank W P
  rw [← (rankRules W O).2.2, ← (rankRules V (O \ A)).2.2] at cost
  rw [dim] at yRank
  unfold markRank
  change finrank (ZMod 2) (project W O) ≤ _
  omega

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Two physical column bases and a class of rows with sparse physical errors -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Module Function
open scoped Classical

private theorem count_square {I : Type} [Fintype I] {f : I → Bits I} {R A : Set I}
    (sq : Square f R A) : A.ncard = R.ncard :=
  ((rankRules _ _).2.1.mp sq.1.2).symm.trans (((rankRules _ _).1.mp sq.1.1).trans sq.2)

theorem boundPhysTwin_of_rows (sec : (
    open Finset Matrix Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
      IdentityRows U D f → ∀ R ⊆ D, rows f R = center U (D \ R) ∧ Square f R R)) :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O D S : Set I) (f : I → Bits I)
      (p : I) (g : I → I) (n : ℕ),
      IdentityRows U D f → Limit U O n → Doubled f O D S p g →
      ∀ R A B, Twin (col f) Oᶜ S R A B → R.ncard ≤ n+1 := by
  intro I _ U O D S f p g n idRows lim double R A B twin
  have a := twin.left.trans double.sub
  have b := twin.right.trans double.sub
  have inc := Set.union_subset twin.left twin.right
  obtain ⟨eq,sq⟩ := sec U D f idRows _ (inc.trans double.sub)
  let W := center (rows f (A ∪ B)) R
  let L := center W {p}
  have secL : Section U L := section_cut (section_cut ⟨_,eq⟩ R) {p}
  have seeB : sees L B :=
    (rowsApart_of_sections sec U D f idRows A a B b twin.apart R twin.first).restrict (cut_le W _)
  have seeA : sees L A := by
    have h := rowsApart_of_sections sec U D f idRows B b A a twin.apart.symm R twin.second
    rw [Set.union_comm] at h
    exact h.restrict (cut_le W _)
  have inside : L ≤ parityCut f S p :=
    cut_sub ((cut_le _ R).trans (Submodule.span_mono (Set.image_mono inc))) Set.Subset.rfl
  have seeCopy : sees L (g '' A) := by
    intro x hx zero
    exact seeA x hx fun i hi ↦
      (double.copy x (inside hx) i (twin.left hi)).symm.trans (zero _ ⟨i,hi,rfl⟩)
  have outside : g '' A ⊆ O \ D := by
    rintro _ ⟨i,hi,rfl⟩
    exact double.other i (twin.left hi)
  have dis : Disjoint D (g '' A) := Set.disjoint_left.mpr fun _ hd hm ↦ (outside hm).2 hd
  have good : Three L O := by
    refine ⟨![A,B,g '' A],?_,?_⟩
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
        | exact (ne rfl).elim
        | exact twin.apart
        | exact twin.apart.symm
        | exact dis.mono_left a
        | exact dis.mono_left b
        | exact (dis.mono_left a).symm
        | exact (dis.mono_left b).symm
    intro i
    fin_cases i
    · exact ⟨a.trans double.marked,seeA⟩
    · exact ⟨b.trans double.marked,seeB⟩
    exact ⟨outside.trans Set.sdiff_subset,seeCopy⟩
  have cut : finrank (ZMod 2) (rows f (A ∪ B)) ≤ finrank (ZMod 2) W + R.ncard :=
    sectionRank _ R
  rw [sq.2,Set.ncard_union_eq twin.apart,count_square twin.first,count_square twin.second] at cut
  have last : finrank (ZMod 2) W ≤ finrank (ZMod 2) L + 1 := by
    simpa only [Set.ncard_singleton] using sectionRank W {p}
  have left : R.ncard ≤ finrank (ZMod 2) W := Nat.le_of_add_le_add_right cut
  exact left.trans (last.trans (Nat.add_le_add_right (lim L secL good) _))

/-- Every prediction made from the selected columns is constant on an
agreement class of their readings. -/
private theorem same_prediction {I : Type} {f : I → Bits I} {R T : Set I}
    (same : manyEqual f T R) {x : Bits I} (hx : x ∈ rows (col f) R)
    (i) (hi : i ∈ T) (j) (hj : j ∈ T) : x i = x j := by
  let L := (LinearMap.proj i : Bits I →ₗ[ZMod 2] ZMod 2) - LinearMap.proj j
  have sub : rows (col f) R ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (same i hi j hj e he))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (sub hx))

theorem physicalClass :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (O S : Set I) (f : I → Bits I) (n b : ℕ),
      (∀ R A B, Twin (col f) Oᶜ S R A B → R.ncard ≤ n+1) →
      2*(n+1) + 2^(n+1)*b < S.ncard →
      ∃ T ⊆ S, b < T.ncard ∧ sparse f O T := by
  intro I _ O S f n b limit many
  obtain ⟨R,A,B,twin,predict⟩ := twoPredictions (col f) Oᶜ S
  have small := limit R A B twin
  have enough : 2^R.ncard * b < (S \ (A ∪ B)).ncard := by
    have count := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset twin.left twin.right)
    rw [Set.ncard_union_eq twin.apart,count_square twin.first,count_square twin.second] at count
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) small))
    omega
  obtain ⟨T,sub,big,same⟩ := equalClass f _ _ _ enough
  obtain ⟨j,hj⟩ := (Set.ncard_pos T.toFinite).mp ((Nat.zero_le _).trans_lt big)
  refine ⟨T,sub.trans Set.sdiff_subset,big,?_⟩
  intro e he
  have approx : ∃ y ∈ rows (col f) R, size (S \ (A ∪ B)) (col f e - y) ≤ 1 := by
    by_cases hit : e ∈ R
    · refine ⟨_,Submodule.subset_span ⟨e,hit,rfl⟩,?_⟩
      simp [size]
    obtain ⟨y,mem,h⟩ := predict e ⟨he,hit⟩
    exact ⟨y,mem,h.elim (fun a ↦ a.2) (fun b ↦ b.2)⟩
  obtain ⟨y,mem,cost⟩ := approx
  refine ⟨y j,le_trans (Set.ncard_le_ncard ?_) cost⟩
  rintro i ⟨hi,ne⟩
  exact ⟨sub_ne_zero.mpr (fun eq ↦ ne (eq.trans (same_prediction same mem i hi j hj))),sub hi⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Pivoting a chart on a nonzero entry of a unit word -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations
open scoped Classical

/-- The pivot row is unchanged. Every other new unit word is an old unit
word, possibly with the pivot row added. -/
theorem swapFrame :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {I : Type} [Fintype I] (V : Space I) (B : Set I), chart V B →
      ∀ i ∈ B, ∀ x, release V B i x → ∀ j ∉ B, x j ≠ 0 →
      chart V (insert j (B \ {i})) ∧ ∀ k ∈ insert j (B \ {i}), ∀ y,
        release V (insert j (B \ {i})) k y →
        y = x ∨ release V B k y ∨ release V B k (y + x) := by
  intro I _ V B basis i hi x rel j hj nz
  let C := insert j (B \ {i})
  have one : x i = 1 := by simp [rel.2 i hi]
  have pivot : x j = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
  have off (a) (ha : a ∈ B) (ne : a ≠ i) : x a = 0 := (rel.2 a ha).trans (ite_eq_right ne)
  have detect : sees V C := by
    intro y hy zero
    have agree : y = y i • x := by
      apply basis.1.agree hy (V.smul_mem _ rel.1)
      intro a ha
      by_cases eq : a = i
      · simp [eq, one]
      simp [zero a (Or.inr ⟨ha, eq⟩), off a ha eq]
    have atJ := congrFun agree j
    simp only [zero j (Set.mem_insert _ _), Pi.smul_apply, smul_eq_mul, pivot, mul_one] at atJ
    simpa only [← atJ, zero_smul] using agree
  have free : onto V C := by
    have card : C.ncard = B.ncard := by
      have fresh : j ∉ B \ {i} := fun hit ↦ hj hit.1
      rw [show C = insert j (B \ {i}) from rfl, Set.ncard_insert_of_notMem fresh,
        Set.ncard_sdiff_singleton_add_one hi]
    apply (rankRules V C).2.1.mpr
    rw [(rankRules V C).1.mp detect, card, ← (rankRules V B).2.1.mp basis.2,
      (rankRules V B).1.mp basis.1]
  refine ⟨⟨detect, free⟩, ?_⟩
  rintro k (rfl | ⟨hk, ne⟩) y hy
  · left
    apply detect.agree hy.1 rel.1
    rintro a (rfl | ⟨ha, diff⟩)
    · simp [hy.2 _ (Set.mem_insert _ _), pivot]
    have aj : a ≠ k := fun eq ↦ hj (eq ▸ ha)
    exact (hy.2 a (Or.inr ⟨ha, diff⟩)).trans ((ite_eq_right aj).trans (off a ha diff).symm)
  right
  have diff : i ≠ k := Ne.symm (show k ≠ i from ne)
  by_cases zero : y i = 0
  · left
    refine ⟨hy.1, fun a ha ↦ ?_⟩
    by_cases eq : a = i
    · simp [eq, zero, diff]
    exact hy.2 a (Or.inr ⟨ha, eq⟩)
  right
  refine ⟨V.add_mem hy.1 rel.1, fun a ha ↦ ?_⟩
  by_cases eq : a = i
  · rw [eq, Pi.add_apply, one, ite_eq_right diff]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a + 1 = 0) _ zero
  rw [Pi.add_apply, off a ha eq, add_zero]
  exact hy.2 a (Or.inr ⟨ha, eq⟩)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Sections supported on selected identity rows -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Finset
open scoped Classical

/-- The selected rows generate exactly the section obtained by pinning
the other identity coordinates. -/
theorem rowsSection :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
      IdentityRows U D f → ∀ R ⊆ D, rows f R = center U (D \ R) ∧ Square f R R := by
  intro I _ U D f idRows R sub
  have incl : rows f R ≤ center U (D \ R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨mem, unit⟩ := idRows.2 i (sub hi)
    refine mem_cut.mpr ⟨mem, fun j hj ↦ ?_⟩
    have ne : j ≠ i := fun eq ↦ hj.2 (eq.symm ▸ hi)
    exact (unit j hj.1).trans (ite_eq_right ne)
  have detect : sees (center U (D \ R)) R := by
    intro x hx zero
    obtain ⟨mem, pin⟩ := mem_cut.mp hx
    apply idRows.1.1 x mem
    intro i hi
    by_cases active : i ∈ R
    · exact zero i active
    exact pin i ⟨hi, active⟩
  have free : onto (rows f R) R := by
    apply (onUnits _ _).mpr
    intro i hi
    exact ⟨f i, Submodule.subset_span ⟨i, hi, rfl⟩,
      fun j hj ↦ (idRows.2 i (sub hi)).2 j (sub hj)⟩
  refine ⟨le_antisymm incl ?_, ⟨detect.restrict incl, free⟩,
    ((rankRules _ _).1.mp (detect.restrict incl)).symm.trans ((rankRules _ _).2.1.mp free)⟩
  intro x hx
  obtain ⟨y, hy, eq⟩ := free x
  rwa [← detect.agree (incl hy) hx eq]

/-- Two further detecting lists in the output coordinates give a third-list
witness when combined with the identity coordinates. -/
theorem boundMarkTwin :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O D : Set I) (f : I → Bits I) (n : ℕ),
      IdentityRows U D f → D ⊆ O → Limit U O n →
      ∀ R A B, Twin f D (O \ D) R A B → R.ncard ≤ n := by
  intro I _ U O D f n idRows inside lim R A B twin
  obtain ⟨eq, sq⟩ := rowsSection U D f idRows R twin.sub
  have left : Disjoint R A :=
    Set.disjoint_left.mpr fun _ hr ha ↦ (twin.left ha).2 (twin.sub hr)
  have right : Disjoint R B :=
    Set.disjoint_left.mpr fun _ hr hb ↦ (twin.right hb).2 (twin.sub hr)
  rw [← sq.2]
  refine lim _ ⟨D \ R, eq⟩ ⟨![R, A, B], ?_, ?_⟩
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact left
      | exact right
      | exact left.symm
      | exact right.symm
      | exact twin.apart
      | exact twin.apart.symm
  intro i
  fin_cases i
  · exact ⟨twin.sub.trans inside, sq.1.1⟩
  · exact ⟨twin.left.trans Set.sdiff_subset, twin.first.1.1⟩
  exact ⟨twin.right.trans Set.sdiff_subset, twin.second.1.1⟩

theorem rowsLinear :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
      IdentityRows U D f → ∀ S ⊆ D, ∀ x ∈ rows f S, ∀ i, x i = ∑ j : S, x j.val * f j.val i := by
  intro I _ U D f idRows S sub x hx i
  have eq : x = ∑ j : S, x j.val • f j.val := by
    apply (rowsSection U D f idRows S sub).2.1.1.agree hx
    · exact (rows f S).sum_mem (fun j _ ↦ (rows f S).smul_mem _
        (Submodule.subset_span ⟨j.val, j.property, rfl⟩))
    intro k hk
    erw [Finset.sum_apply, sum_eq_single_of_mem (⟨k, hk⟩ : S) (mem_univ _)]
    · simp [(idRows.2 k (sub hk)).2 k (sub hk)]
    intro j _ ne
    have diff : k ≠ j.val := fun eq ↦ ne (Subtype.ext eq.symm)
    simp [(idRows.2 j.val (sub j.property)).2 k (sub hk), diff]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun eq i

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Releasing the unique pins of two unused blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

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

theorem dropTwo :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (U V : Space I) (O : Set I) (P : J → Set I),
      Blocks U O P → OpenBlocks V O P → U ≤ V →
      finrank (ZMod 2) V = finrank (ZMod 2) U + 1 →
      ∀ (u : ℕ) (H D : Set I), FewPins V O (exterior P) u H D →
      let Y := center (center V H) D
      ∀ B, lists Y O B → ∀ a b, a ≠ b →
      usable (P a) D (⋃ i, B i) → usable (P b) D (⋃ i, B i) →
      ∃ Z, Section U Z ∧ Three Z O ∧ u+1 ≤ finrank (ZMod 2) Z := by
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

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Counting the blocks that cannot be released individually -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {V : Space I} {O H D : Set I}
    {P : J → Set I} {u : ℕ} {B : Fin 3 → Set I}

omit [Fintype J] in
private theorem touching (layout : Layout O P) (A : Set I) :
    {j | ¬ Disjoint (P j) A}.ncard ≤ A.ncard := by
  let L := {j | ¬ Disjoint (P j) A}
  have pick (j : L) : ∃ i : A, i.val ∈ P j.val := by
    obtain ⟨i, hi, ha⟩ := Set.not_disjoint_iff.mp j.property
    exact ⟨⟨i, ha⟩, hi⟩
  choose f mem using pick
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (layout.apart ne) (mem i) (eq.symm ▸ mem j)
  simpa only [Nat.card_coe_set_eq, L] using Nat.card_le_card_of_injective f inj

/-- A block away from all chart positions and exceptional pins leaves its
own pair of marks in the readings of the pinned space. -/
private theorem ordinary (blocks : OpenBlocks V O P)
    (few : FewPins V O (exterior P) u H D)
    (charts : ∀ i, chart (center (center V H) D) (B i)) :
    {j | Disjoint (P j) (⋃ i, B i) ∧ Disjoint (P j) (excSet (center V H) D O B)}.ncard
      ≤ 2^u := by
  let W := center V H
  let Y := center W D
  let A := ⋃ i, B i
  let L := {j | Disjoint (P j) A ∧ Disjoint (P j) (excSet W D O B)}
  have pick (j) (hj : j ∈ L) : ∃ y ∈ Y, ∀ i ∈ O \ A, flag (P j) i = y i := by
    have mem : flag (P j) ∈ W := by
      refine mem_cut.mpr ⟨blocks.singles j, fun i hi ↦ ?_⟩
      exact Set.indicator_of_notMem (fun h ↦ few.valid.1 hi (Set.mem_iUnion.mpr ⟨j, h⟩)) _
    apply clearPins W D O B (freePins V O _ u H D few) _ mem
    intro i hi
    exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.mp hj.2 h hi) _
  choose! y mem agree using pick
  have rank : finrank (ZMod 2) Y = u := few.valid.2.2.2
  have card : (B 0).ncard = u :=
    ((rankRules Y _).2.1.mp (charts 0).2).symm.trans
      (((rankRules Y _).1.mp (charts 0).1).trans rank)
  rw [← card]
  apply countPatterns (B 0) L y
  intro j hj k hk same
  have eq := (charts 0).1.agree (mem j hj) (mem k hk) same
  by_contra ne
  obtain ⟨i, hi, ho⟩ := (Set.ncard_pos (P j ∩ O).toFinite).mp (by rw [blocks.pair]; decide)
  have hit : i ∈ O \ A := ⟨ho, Set.disjoint_left.mp hj.1 hi⟩
  have diff := (agree j hj i hit).trans ((congrFun eq i).trans (agree k hk i hit).symm)
  have out := Set.disjoint_left.mp (blocks.apart ne) hi
  simp [flag, hi, out] at diff

/-- Equal release patterns force the difference to be constant on the
first block. A second pin in that block would read zero instead of one. -/
private theorem exceptional (cmp : (
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
      ∀ f ∈ D, ∀ z, release W D f z → Exceptional Y O B z →
      (∀ i ∈ ⋃ j, B j, x i = z i) → ∀ e ∈ K, x e = z e)) (blocks : OpenBlocks V O P)
    (few : FewPins V O (exterior P) u H D)
    (valid : lists (center (center V H) D) O B)
    (charts : ∀ i, chart (center (center V H) D) (B i)) :
    {j | ¬ Disjoint (P j) (excSet (center V H) D O B) ∧ ¬ singlePin (P j) D}.ncard
      ≤ 2^(⋃ i, B i).ncard := by
  let W := center V H
  let L := {j | ¬ Disjoint (P j) (excSet W D O B) ∧ ¬ singlePin (P j) D}
  have pick (j) (hj : j ∈ L) : ∃ x, ∃ d ∈ P j, d ∈ D ∧ release W D d x ∧
      Exceptional (center W D) O B x := by
    obtain ⟨d, hd, hdD, x, rel, exc⟩ := Set.not_disjoint_iff.mp hj.1
    exact ⟨x, d, hd, hdD, rel, exc⟩
  choose! x chosen using pick
  apply countPatterns (⋃ i, B i) L x
  intro j hj k hk same
  obtain ⟨d, dj, hd, rx, ex⟩ := chosen j hj
  obtain ⟨f, fk, hf, rz, ez⟩ := chosen k hk
  have eq := cmp V O (exterior P) u H D few B valid charts d hd _ rx ex f hf _ rz ez same
  have diff : x j - x k ∈ center V (exterior P) :=
    mem_cut.mpr ⟨V.sub_mem (cut_le V H rx.1) (cut_le V H rz.1),
      fun i hi ↦ sub_eq_zero.mpr (eq i hi)⟩
  by_contra ne
  apply hj.2
  refine ⟨d, hd, dj, fun i hi ij ↦ ?_⟩
  by_contra nd
  have df : d ≠ f := fun e ↦ Set.disjoint_left.mp (blocks.apart ne) dj (e.symm ▸ fk)
  have nf : i ≠ f := fun e ↦ Set.disjoint_left.mp (blocks.apart ne) ij (e.symm ▸ fk)
  have bad := blocks.rigid _ diff j d dj i ij
  simp only [Pi.sub_apply, rx.2 d hd, rz.2 d hd, rx.2 i hi, rz.2 i hi,
    ite_eq_right df, ite_eq_right nd, ite_eq_right nf, sub_zero] at bad
  exact one_ne_zero bad

theorem blockCount_of_compare (cmp : (
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
      ∀ f ∈ D, ∀ z, release W D f z → Exceptional Y O B z →
      (∀ i ∈ ⋃ j, B j, x i = z i) → ∀ e ∈ K, x e = z e)) :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (V : Space I) (O : Set I) (P : J → Set I),
      OpenBlocks V O P → ∀ (u : ℕ) (H D : Set I), FewPins V O (exterior P) u H D →
      let Y := center (center V H) D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) → (⋃ i, B i).ncard ≤ 3*u →
      {j | ¬usable (P j) D (⋃ i, B i)}.ncard ≤ budget u := by
  intro I J _ _ V O P blocks u H D few Y B valid charts small
  let A := ⋃ i, B i
  let F := excSet (center V H) D O B
  let L := {j | ¬ Disjoint (P j) A}
  let N := {j | Disjoint (P j) A ∧ Disjoint (P j) F}
  let Q := {j | ¬ Disjoint (P j) F ∧ ¬ singlePin (P j) D}
  have cover : {j | ¬usable (P j) D A} ⊆ (L ∪ N) ∪ Q := by
    intro j hj
    by_cases hit : Disjoint (P j) A
    · by_cases clear : Disjoint (P j) F
      · exact .inl (.inr ⟨hit, clear⟩)
      exact .inr ⟨clear, fun single ↦ hj ⟨hit, single⟩⟩
    exact .inl (.inl hit)
  have left : L.ncard ≤ 3*u := (touching blocks.toLayout A).trans small
  have middle : N.ncard ≤ 2^u := ordinary blocks few charts
  have right : Q.ncard ≤ 2^(3*u) :=
    (exceptional cmp blocks few valid charts).trans (Nat.pow_le_pow_right (by decide) small)
  exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add left middle)) right))

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Exact ranks and the extra dimension from a long projected atom -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Module Function Relations Block
open scoped Classical

theorem exactRank :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (n : ℕ),
      (∃ V, Section U V ∧ Three V O ∧ n ≤ finrank (ZMod 2) V) → rankAt U O 0 n := by
  rintro I _ U O n ⟨V,sec,three,le⟩
  have detect : sees V Set.univ := fun x _ zero ↦ funext fun i ↦ zero i trivial
  obtain ⟨B,_,basis,card⟩ := chartOn V Set.univ detect
  obtain ⟨D,sub,hd⟩ := Set.exists_subset_card_eq
    (show finrank (ZMod 2) V - n ≤ B.ncard by omega)
  have free : onto V D := by
    intro y
    obtain ⟨x,hx,eq⟩ := basis.2 y
    exact ⟨x,hx,fun i hi ↦ eq i (sub hi)⟩
  have good := three.restrict (cut_le V D)
  refine ⟨center V D,section_cut sec D,good,(threeLarge _ _ good).lower (by decide),?_⟩
  have rank := (rankRules V D).2.2
  rw [(rankRules V D).2.1.mp free,hd] at rank
  exact Nat.add_left_cancel (rank.trans (Nat.sub_add_cancel le).symm)

/-- Pinning the zeros of an atom on K leaves exactly one dimension
above the section pinned on K. Its new words all lift that atom. -/
private theorem atom_line {I : Type} [Fintype I] {U : Space I} {K O : Set I}
    {x : Bits I} {m s : ℕ} (atom : Atom U K x)
    (rank : finrank (ZMod 2) (center U K) = s) (large : Large (center U K) O m)
    (bound : 2*s+2 ≤ m) (long : ∀ y ∈ U, (∀ i ∈ K, x i = y i) → m < size O y) :
    rankAt U O m (s+1) := by
  let V := center U (K \ support x)
  have fiber (y) (hy : y ∈ V) (nz : ¬ zeroOn K y) : ∀ i ∈ K, x i = y i := by
    have sub : support y ∩ K ⊆ support x ∩ K := by
      rintro j ⟨hit,hj⟩
      exact ⟨by_contra fun miss ↦ hit ((mem_cut.mp hy).2 j ⟨hj,miss⟩),hj⟩
    exact fun i hi ↦ (atom.2.2 y (cut_le _ _ hy) nz sub i hi).symm
  have heavy : Large V O m := by
    intro y hy live
    by_cases zero : zeroOn K y
    · exact large y (mem_cut.mpr ⟨cut_le _ _ hy,zero⟩) live
    exact long y (cut_le _ _ hy) (fiber y hy zero)
  obtain ⟨i,hi,hit⟩ : ∃ i ∈ K, x i ≠ 0 := by
    by_contra! miss
    exact atom.2.1 miss
  have eq : center V {i} = center U K := by
    apply le_antisymm
    · intro y hy
      obtain ⟨hv,zero⟩ := mem_cut.mp hy
      refine mem_cut.mpr ⟨cut_le _ _ hv,?_⟩
      by_contra nz
      exact hit ((fiber y hv nz i hi).trans (zero i rfl))
    intro y hy
    exact mem_cut.mpr ⟨cut_sub le_rfl Set.sdiff_subset hy,
      fun j hj ↦ (mem_cut.mp hy).2 j (Set.singleton_subset_iff.mpr hi hj)⟩
  have free : onto V {i} := by
    apply (onUnits V {i}).mpr
    rintro _ rfl
    have mem : x ∈ V := mem_cut.mpr ⟨atom.1,fun j hj ↦ by_contra fun h ↦ hj.2 h⟩
    refine ⟨x,mem,?_⟩
    rintro _ rfl
    rw [ite_eq_left rfl]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit
  have dim := (rankRules V {i}).2.2
  rw [(rankRules V {i}).2.1.mp free,Set.ncard_singleton,eq,rank,add_comm] at dim
  refine ⟨V,⟨K \ support x,rfl⟩,?_,heavy,dim.symm⟩
  have three := wideThree_of_basis chartOn V O ∅
    (heavy.lower (by rw [Set.ncard_empty,← dim]; omega))
  simpa using three

theorem elementaryLine :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (m : ℕ), 2 ≤ m →
      ∀ x, Pair.Elementary U x → m < size O x → rankAt U O m 1 := by
  intro I _ U O m bound x elem long
  have atom : Atom U Set.univ x := by
    refine ⟨elem.1,fun zero ↦ elem.2.1 (funext fun i ↦ zero i trivial),?_⟩
    intro y hy nz sub
    have live : y ≠ 0 := fun h ↦ nz (fun i _ ↦ congrFun h i)
    simp only [Set.inter_univ] at sub
    have eq := bits_equal (Set.Subset.antisymm sub (elem.2.2 y hy live sub))
    exact fun i _ ↦ congrFun eq i
  refine atom_line (s := 0) atom ?_ ?_ bound ?_
  · rw [cut_all,finrank_bot]
  · rw [cut_all]
    exact fun y hy ny ↦ (ny hy).elim
  intro y _ eq
  rwa [← show x = y from funext fun i ↦ eq i trivial]

theorem shortOnFlat :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (m s : ℕ),
      2*s+2 ≤ m → RankLimit U O m s →
      finrank (ZMod 2) (center U K) = s → Large (center U K) O m → ShortReps U O K m := by
  intro I _ U O K m s bound limit rank large x atom
  by_contra! long
  exact (Nat.lt_irrefl s) (limit.2 _ (atom_line atom rank large bound long))

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Recovering a witness from a lift and its projection kernel -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Module
open scoped Classical

/-- The lift gives a complementary summand even after pins on the observed shore. -/
theorem liftSplit :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U V : Space I) (K H : Set I),
      Lift U K V → H ⊆ K →
      center U H = center U K ⊔ center V H ∧
      finrank (ZMod 2) (center U H) =
        finrank (ZMod 2) (center U K) + finrank (ZMod 2) (center V H) := by
  rintro I _ U V K H ⟨sub, detect, matchK⟩ inside
  have sum : center U H = center U K ⊔ center V H := by
    refine le_antisymm ?_ (sup_le (cut_sub le_rfl inside) (cut_sub sub Set.Subset.rfl))
    intro x hx
    obtain ⟨mem, zero⟩ := mem_cut.mp hx
    obtain ⟨y, hy, agree⟩ := matchK x mem
    exact Submodule.mem_sup.mpr ⟨x-y, mem_cut.mpr ⟨U.sub_mem mem (sub hy),
      fun i hi ↦ sub_eq_zero.mpr (agree i hi)⟩, y,
      mem_cut.mpr ⟨hy, fun i hi ↦ (agree i (inside hi)).symm.trans (zero i hi)⟩,
      sub_add_cancel _ _⟩
  have common : center U K ⊓ center V H = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx, hy⟩
    exact detect x (cut_le _ _ hy) (mem_cut.mp hx).2
  have rank := Submodule.finrank_sup_add_finrank_inf_eq (center U K) (center V H)
  rw [common, finrank_bot, add_zero, ← sum] at rank
  exact ⟨sum, rank⟩

/-- The first list determines the kernel summand without seeing any live
lift coordinates. The second then determines the pinned lift. -/
theorem combineLists :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (L W : Space I) (O D : Set I),
      Three L (O \ live W) → Three (center W D) O →
      Three (center (L ⊔ W) D) O := by
  rintro I _ L W O D ⟨A, sepA, infoA⟩ ⟨B, sepB, infoB⟩
  refine ⟨fun i ↦ A i ∪ (B i ∩ live W), ?_, ?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro x (hi|hi) (hj|hj)
    · exact Set.disjoint_left.mp (sepA ne) hi hj
    · exact ((infoA i).1 hi).2 hj.2
    · exact ((infoA j).1 hj).2 hi.2
    exact Set.disjoint_left.mp (sepB ne) hi.1 hj.1
  intro i
  refine ⟨Set.union_subset ((infoA i).1.trans Set.sdiff_subset)
    (Set.inter_subset_left.trans (infoB i).1), ?_⟩
  intro z hz zero
  obtain ⟨sum, pins⟩ := mem_cut.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp sum
  have vanish : x = 0 := by
    apply (infoA i).2 x hx
    intro j hj
    have off : y j = 0 := by_contra fun nz ↦ ((infoA i).1 hj).2 ⟨y, hy, nz⟩
    simpa only [Pi.add_apply, off, add_zero] using zero j (.inl hj)
  rw [vanish, zero_add] at pins zero ⊢
  apply (infoB i).2 y (mem_cut.mpr ⟨hy, pins⟩)
  intro j hj
  by_contra nz
  exact nz (zero j (.inr ⟨hj, y, hy, nz⟩))

theorem recoverWitness :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U V : Space I) (O K H D : Set I) (u : ℕ),
      Lift U K V → FewPins V O K u H D →
      Large (center U K) O ((live (center V H) ∩ O).ncard +
        2 * finrank (ZMod 2) (center U K)) →
      rankAt U O 0 (u + finrank (ZMod 2) (center U K)) := by
  intro I _ U V O K H D u lift few wide
  obtain ⟨sum, rank⟩ := liftSplit U V K H lift few.valid.1
  have three : Three (center U K) (O \ live (center V H)) := by
    apply (wideThree_of_basis chartOn _ _ _ wide).more
    exact fun _ hi ↦ ⟨hi.1, fun mem ↦ hi.2 ⟨mem, hi.1⟩⟩
  have both := combineLists _ _ _ _ three few.valid.2.2.1
  rw [← sum] at both
  refine ⟨_, ⟨H ∪ D, (cut_union ..).symm⟩, both, (threeLarge _ _ both).lower (by decide), ?_⟩
  have free := freePins V O K u H D few
  have larger : onto (center U H) D := by
    intro y
    obtain ⟨x, hx, agree⟩ := free y
    exact ⟨x, cut_sub lift.1 Set.Subset.rfl hx, agree⟩
  have smallRank := (rankRules (center V H) D).2.2
  have fullRank := (rankRules (center U H) D).2.2
  rw [(rankRules _ _).2.1.mp free, few.valid.2.2.2] at smallRank
  rw [(rankRules _ _).2.1.mp larger, rank, ← smallRank] at fullRank
  exact Nat.add_left_cancel (fullRank.trans (by ac_rfl))

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Opening all pair blocks by adjoining one flag -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Module
open scoped Classical

/-- Every double flag is already available, so one new flag supplies all
single flags. Each is constant on each block and vanishes off the blocks. -/
theorem addFlag :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (U : Space I) (O : Set I) (P : J → Set I),
      Blocks U O P → ∀ i, let V := U ⊔ Submodule.span (ZMod 2) {flag (P i)}
      OpenBlocks V O P ∧ finrank (ZMod 2) V = finrank (ZMod 2) U + 1 := by
  intro I J _ _ U O P blocks i V
  refine ⟨⟨blocks.toLayout, ?_, ?_⟩, Submodule.finrank_sup_span_singleton (blocks.missing i)⟩
  · intro j
    have base : U ≤ V := le_sup_left
    have unit : flag (P i) ∈ V :=
      (show Submodule.span (ZMod 2) {flag (P i)} ≤ V from le_sup_right)
        (Submodule.mem_span_singleton_self _)
    exact (add_sub_cancel_right (flag (P j)) (flag (P i))) ▸ V.sub_mem (base (blocks.doubles j i)) unit
  intro x hx
  obtain ⟨mem, pins⟩ := mem_cut.mp hx
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have clear : zeroOn (exterior P) u := by
    intro k hk
    have out : k ∉ P i := fun h ↦ hk (Set.mem_iUnion.mpr ⟨i, h⟩)
    simpa [flag, out] using pins k hk
  intro j a ha b hb
  have same : flag (P i) a = flag (P i) b := by
    by_cases eq : i = j
    · subst j
      simp [flag, ha, hb]
    have off (v) (hv : v ∈ P j) : v ∉ P i :=
      fun hit ↦ Set.disjoint_left.mp (blocks.apart eq) hit hv
    simp [flag, off a ha, off b hb]
  simp only [Pi.add_apply, Pi.smul_apply, same,
    blocks.rigid u (mem_cut.mpr ⟨hu, clear⟩) j a ha b hb]

theorem blockStep_of_drops (cnt : (
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (V : Space I) (O : Set I) (P : J → Set I),
      OpenBlocks V O P → ∀ (u : ℕ) (H D : Set I), FewPins V O (exterior P) u H D →
      let Y := center (center V H) D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) → (⋃ i, B i).ncard ≤ 3*u →
      {j | ¬usable (P j) D (⋃ i, B i)}.ncard ≤ budget u)) (drop : (
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (U V : Space I) (O : Set I) (P : J → Set I),
      Blocks U O P → OpenBlocks V O P → U ≤ V →
      finrank (ZMod 2) V = finrank (ZMod 2) U + 1 →
      ∀ (u : ℕ) (H D : Set I), FewPins V O (exterior P) u H D →
      let Y := center (center V H) D
      ∀ B, lists Y O B → ∀ a b, a ≠ b →
      usable (P a) D (⋃ i, B i) → usable (P b) D (⋃ i, B i) →
      ∃ Z, Section U Z ∧ Three Z O ∧ u+1 ≤ finrank (ZMod 2) Z)) :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (U : Space I) (O : Set I) (P : J → Set I) (n : ℕ),
      Limit U O n → Blocks U O P → blockNeed n ≤ Fintype.card J →
      0 < n ∧ ∃ i, Limit (U ⊔ Submodule.span (ZMod 2) {flag (P i)}) O (n-1) := by
  intro I J _ _ U O P n lim blocks many
  unfold blockNeed at many
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let V := U ⊔ Submodule.span (ZMod 2) {flag (P i)}
  have sub : U ≤ V := le_sup_left
  obtain ⟨opened, rank⟩ := addFlag U O P blocks i
  obtain ⟨u, atU, best⟩ := maximumExists V O 0
  have le : u ≤ n+1 := by
    obtain ⟨L, sectionL, three, _, rfl⟩ := atU
    exact increase U V O n 1 sub rank.le lim L sectionL three
  obtain ⟨H, D, few⟩ := reducePins V O (exterior P) u atU
  let Y := center (center V H) D
  obtain ⟨B, listsB, charts, cost⟩ := threeCharts_of_basis chartOn Y O few.valid.2.2.1
  have dim : finrank (ZMod 2) Y = u := few.valid.2.2.2
  rw [dim] at cost
  let good := {j | usable (P j) D (⋃ i, B i)}
  have bad : goodᶜ.ncard ≤ budget u := cnt V O P opened u H D few B listsB charts cost
  have mono : budget u ≤ budget (n+1) := by
    unfold budget
    have triple := Nat.mul_le_mul_left 3 le
    exact Nat.add_le_add (Nat.add_le_add triple (Nat.pow_le_pow_right (by decide) le))
      (Nat.pow_le_pow_right (by decide) triple)
  have total := Set.ncard_add_ncard_compl good
  rw [Nat.card_eq_fintype_card] at total
  have pair : ¬good.Subsingleton :=
    fun one ↦ by have := Set.ncard_le_one_iff_subsingleton.mpr one; omega
  obtain ⟨a, ha, b, hb, ne⟩ := Set.not_subsingleton_iff.mp pair
  obtain ⟨Z, sec, three, high⟩ := drop U V O P blocks opened sub rank u H D few B listsB a b ne ha hb
  have gain := high.trans (lim Z sec three)
  refine ⟨by omega, i, ?_⟩
  intro L secL info
  exact (best _ ⟨L, secL, info, (threeLarge _ _ info).lower (by decide), rfl⟩).trans (by omega)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # A single linear lift for all short representatives -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem shortLift_of_swap (sw : (
    ∀ {I : Type} [Fintype I] (V : Space I) (B : Set I), chart V B →
      ∀ i ∈ B, ∀ x, release V B i x → ∀ j ∉ B, x j ≠ 0 →
      chart V (insert j (B \ {i})) ∧ ∀ k ∈ insert j (B \ {i}), ∀ y,
        release V (insert j (B \ {i})) k y →
        y = x ∨ release V B k y ∨ release V B k (y + x))) (fr : (
    ∀ {I : Type} [Fintype I] (U : Space I) (K B : Set I), Frame U K B →
      ∀ i ∈ B, ∀ x, release U B i x → Atom U K x)) (start : (
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (m : ℕ),
      ShortReps U O K m → ∃ V, Lift U K V ∧ ∃ B, ShortFrame V O K m B)) :
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (m : ℕ),
      ShortReps U O K m → Large (center U K) O (3*m) →
      ∃ V, Lift U K V ∧ ∀ x, Atom V K x → size O x ≤ m := by
  intro I _ U O K m s large
  obtain ⟨V,l,B,hB⟩ := start U O K m s
  refine ⟨V,l,?_⟩
  intro x atom
  let L := {A : Set I | ShortFrame V O K m A}
  obtain ⟨A,bas,minimal⟩ := Set.exists_min_image L (fun A ↦ size A x) L.toFinite
    (show L.Nonempty from ⟨B,hB⟩)
  change ShortFrame V O K m A at bas
  obtain ⟨i,hi,hit⟩ : ∃ i ∈ A, x i ≠ 0 := by
    by_contra! miss
    exact atom.2.1 (by rw [bas.2.1.1 x atom.1 miss]; exact fun _ _ ↦ rfl)
  obtain ⟨y,hy,unit⟩ := (onUnits V A).mp bas.2.1.2 i hi
  have live : y i = 1 := by simp [unit i hi]
  have nz : ¬ zeroOn K y := fun h ↦ one_ne_zero (live.symm.trans (h i (bas.1 hi)))
  have sub : support y ∩ K ⊆ support x ∩ K := by
    rintro j ⟨hj,hk⟩
    refine ⟨?_,hk⟩
    intro eq
    have ne : j ≠ i := fun e ↦ hit (e ▸ eq)
    have out : j ∉ A := fun ha ↦ hj ((unit j ha).trans (ite_eq_right ne))
    have ok := shortFrame_swap sw fr s large l bas hi (show release V A i y from ⟨hy,unit⟩)
      hk out hj
    apply (minimal _ ok).not_gt
    refine Set.ncard_lt_ncard ⟨?_,fun rev ↦ ?_⟩
    · rintro a ⟨ha,h⟩
      rcases h with rfl | h
      · exact (ha eq).elim
      exact ⟨ha,h.1⟩
    have b := (rev (show i ∈ support x ∩ A from ⟨hit,hi⟩)).2
    exact b.elim (Ne.symm ne) (fun z ↦ z.2 rfl)
  have eq := l.2.1.agree hy atom.1 (atom.2.2 y hy nz sub)
  rw [← eq]
  exact bas.2.2 i hi y ⟨hy,unit⟩

theorem shortLift :
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (m : ℕ),
      ShortReps U O K m → Large (center U K) O (3*m) →
      ∃ V, Lift U K V ∧ ∀ x, Atom V K x → size O x ≤ m := shortLift_of_swap swapFrame frameAtom startLift

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Pin exchange and a uniform bound for the projected rank -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem threeCharts :
    open Relations Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I), Three U O →
      ∃ B : Fin 3 → Set I, lists U O B ∧ (∀ i, chart U (B i)) ∧
        (⋃ i, B i).ncard ≤ 3 * finrank (ZMod 2) U := threeCharts_of_basis chartOn

theorem wideThree :
    open Relations Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O A : Set I),
      Large U O (A.ncard + 2 * finrank (ZMod 2) U) → Three U (O \ A) := wideThree_of_basis chartOn

theorem votes :
    open Relations Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
      ∀ e ∈ K, ∃ i j, i ≠ j ∧ agrees Y (insert e (B i)) x ∧ agrees Y (insert e (B j)) x := votes_of_pins exchangeSection

theorem compareReleases :
    open Relations Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
      ∀ f ∈ D, ∀ z, release W D f z → Exceptional Y O B z →
      (∀ i ∈ ⋃ j, B j, x i = z i) → ∀ e ∈ K, x e = z e := compareReleases_of_votes votes

theorem fewExceptional :
    open Relations Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → sees U K → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      (excSet W D O B).ncard ≤ 2^(⋃ i, B i).ncard := fewExceptional_of_compare countPatterns compareReleases

theorem markRankBound :
    open Relations Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → sees U K →
      finrank (ZMod 2) (project (center U H) O) ≤ markRank u := markRankBound_of_count fewExceptional clearPins

theorem markRank_mono : Monotone markRank := by
  intro a b h
  unfold markRank
  gcongr

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Extracting disjoint blocks from a large clean section -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem commonPrediction :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J) (C : Set I) (n b : ℕ),
      (∀ R A B, Twin f T C R A B → R.ncard ≤ n) →
      n + 2^(2*n+1)*b < T.ncard →
      ∃ R A B, Twin f T C R A B ∧ ∃ S ⊆ T \ R, b < S.ncard ∧ ∃ y ∈ rows f R,
        (∀ i ∈ S, size (C \ (A ∪ B)) (f i - y) ≤ 1) ∧
        (∀ i ∈ S, ∀ j ∈ S, ∀ e ∈ A ∪ B, f i e = f j e) ∧
        (∀ i ∈ S, (∀ e ∈ A ∪ B, f i e = 0) → y = 0) := commonPrediction_of_two twoPredictions

theorem markCopies :
    ∀ {I : Type} [Fintype I] (U : Space I) (O D : Set I) (f : I → Bits I) (n b : ℕ),
      IdentityRows U D f → D ⊆ O → Limit U O n → Large U O 3 → 1 ≤ b →
      n + 2^(2*n+1)*b < D.ncard →
      ∃ S p g, Doubled f O D S p g ∧ b < S.ncard := by
  intro I _ U O D f n b idn sub lim large pos many
  obtain ⟨R,A,B,twin,S,ss,big,y,_,small,same,zero⟩ :=
    commonPrediction f D (O \ D) n b (boundMarkTwin U O D f n idn sub lim) many
  have sd := ss.trans Set.sdiff_subset
  have two := pos.trans_lt big
  obtain ⟨p,hp,one⟩ := common_hit idn large sd same two small zero
  obtain ⟨g,inj,err⟩ := error_distinct idn large sd same two small
  exact ⟨S,p,g,copies_of_errors idn sd sub (Set.union_subset twin.left twin.right) hp one
    same inj err,big⟩

theorem boundPhysTwin :
    ∀ {I : Type} [Fintype I] (U : Space I) (O D S : Set I) (f : I → Bits I)
      (p : I) (g : I → I) (n : ℕ),
      IdentityRows U D f → Limit U O n → Doubled f O D S p g →
      ∀ R A B, Twin (col f) Oᶜ S R A B → R.ncard ≤ n+1 := boundPhysTwin_of_rows rowsSection

theorem identifyBlocks :
    ∀ {I : Type} [Fintype I] (U V : Space I) (O D S T : Set I) (f : I → Bits I)
      (p : I) (g : I → I), Section U V → IdentityRows V D f → Doubled f O D S p g →
      T ⊆ S → 3 ≤ T.ncard → sparse f O T → Large V O 3 →
      ∃ P : T → Set I, Blocks U O P := identifyBlocks_of_rows rowsSection parityRead

theorem Limit.section (h : Limit U O n) (sec : Section U V) : Limit V O n := by
  rintro L ⟨A,rfl⟩
  exact h _ (section_cut sec A)

theorem findBlocks :
    ∀ {I : Type} [Fintype I] (U V : Space I) (O : Set I) (n : ℕ),
      Limit U O n → Section U V → Large V O 3 → cleanBound n < finrank (ZMod 2) V →
      ∃ (J : Type) (_ : Fintype J) (P : J → Set I), Blocks U O P ∧ blockNeed n ≤ Fintype.card J := by
  intro I _ U V O n lim sec large high
  have sep : sees V O := by
    intro x hx hz
    by_contra nz
    have h := large _ hx nz
    have empty : support x ∩ O = ∅ := Set.eq_empty_of_forall_notMem
      (fun i hi ↦ hi.1 (hz i hi.2))
    simp [size,empty] at h
  obtain ⟨D,sub,ch,card⟩ := chartOn V O sep
  choose! f mem unit using (onUnits V D).mp ch.2
  have idn : IdentityRows V D f := ⟨ch,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  let b := 2*(n+1) + 2^(n+1)*blockNeed n
  rw [← card] at high
  have pos : 1 ≤ b := by unfold b; omega
  obtain ⟨S,p,g,double,big⟩ :=
    markCopies V O D f n b idn sub (lim.section sec) large pos high
  obtain ⟨T,ts,many,phys⟩ :=
    physicalClass O S f n (blockNeed n) (boundPhysTwin _ _ _ _ _ _ _ _ idn
      (lim.section sec) double) big
  have three : 3 ≤ T.ncard := by unfold blockNeed at many; omega
  obtain ⟨P,blocks⟩ := identifyBlocks U V O D S T f p g sec idn double ts three phys large
  refine ⟨T,inferInstance,P,blocks,?_⟩
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact many.le

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Removing a long elementary word costs at most the rank drop -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem longStep :
    ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (n : ℕ), Limit U O n →
      ∀ x, Pair.Elementary U x → longBound n < size O x →
      ∃ V ≤ U, ∃ s, 0 < s ∧ s ≤ n ∧ finrank (ZMod 2) U = finrank (ZMod 2) V + s ∧
        Limit V O (n-s) := by
  intro I _ U O n lim x elem lng
  have low : 2 ≤ longBound n := le_trans (by omega) (cut_min n n)
  obtain ⟨m,t,s,lo,triple,high,pos,bnd,base,top⟩ :=
    flatInterval U O n lim (elementaryLine U O _ low x elem lng)
  obtain ⟨_,⟨K,rfl⟩,_,wide,dim⟩ := top.1
  have short := shortOnFlat U O K m s (by omega) base dim (wide.lower (by omega))
  obtain ⟨V,lift,small⟩ := shortLift U O K m short (wide.lower triple)
  refine ⟨V,lift.1,s,pos,bnd,?_,?_⟩
  · have eq := (liftSplit U V K ∅ lift (Set.empty_subset K)).2
    rw [cut_empty,cut_empty,dim,add_comm] at eq
    exact eq
  intro Z sect three
  by_contra! large
  let u := n-s+1
  have le : u ≤ n := by unfold u; omega
  have witness := exactRank V O u ⟨Z,sect,three,large⟩
  obtain ⟨H,D,pins⟩ := reducePins V O K u witness
  have bound := (markRankBound _ _ _ _ _ _ pins lift.2.1).trans (markRank_mono le)
  have support_le := smallActive _ O _ _ bound (smallOnPins V O K H m lift.2.1 pins.valid.1 small)
  have tooBig := (recoverWitness U V O K H D u lift pins (wide.lower
    ((Nat.add_le_add support_le (Nat.mul_le_mul_left 2 (dim.le.trans bnd))).trans high))).bound lim
  rw [dim] at tooBig
  unfold u at tooBig
  omega

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Decreasing witness rank by opening the blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem blockCount :
    open Relations Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (V : Space I) (O : Set I) (P : J → Set I),
      OpenBlocks V O P → ∀ (u : ℕ) (H D : Set I), FewPins V O (exterior P) u H D →
      let Y := center (center V H) D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) → (⋃ i, B i).ncard ≤ 3*u →
      {j | ¬usable (P j) D (⋃ i, B i)}.ncard ≤ budget u := blockCount_of_compare compareReleases

theorem blockStep :
    open Relations Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (U : Space I) (O : Set I) (P : J → Set I) (n : ℕ),
      Limit U O n → Blocks U O P → blockNeed n ≤ Fintype.card J →
      0 < n ∧ ∃ i, Limit (U ⊔ Submodule.span (ZMod 2) {flag (P i)}) O (n-1) := blockStep_of_drops blockCount dropTwo

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Eliminating a pair-generated kernel without increasing weight -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Function
open scoped Classical

variable {M : Type} [Fintype M] {W : Space M} {B : Set M}

/-- A unit reading of a chart is light. Pinning the other chart positions
leaves just one nonzero word, and preserves generation by light words. -/
private theorem light_unit (gen : Generated W) (basis : chart W B)
    {i : M} (hi : i ∈ B) {x : Bits M} (mem : x ∈ W)
    (read : ∀ j ∈ B, x j = (Pi.single i 1 : Bits M) j) : wt x ≤ 2 := by
  let V := center W (B \ {i})
  have one : x i = 1 := by simp [read i hi]
  have inV : x ∈ V := mem_cut.mpr ⟨mem,
    fun j hj ↦ (read j hj.1).trans (Pi.single_eq_of_ne hj.2 _)⟩
  by_contra large
  have trivial : Submodule.span (ZMod 2) (light V) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro y ⟨hy,small⟩
    change y = 0
    obtain ⟨inside,off⟩ := mem_cut.mp hy
    by_cases zero : y i = 0
    · apply basis.1 _ inside
      intro j hj
      by_cases eq : j = i
      · rwa [eq]
      exact off j ⟨hj,eq⟩
    have same : y = x := by
      apply basis.1.agree inside mem
      intro j hj
      by_cases eq : j = i
      · rw [eq,one]
        exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ zero
      rw [off j ⟨hj,eq⟩,read j hj,Pi.single_eq_of_ne eq]
    exact (large (same ▸ small)).elim
  have vanish : x = 0 := trivial (pinOutputs W _ gen inV)
  exact one_ne_zero (one.symm.trans (congrFun vanish i))

private theorem weight_bound (h : Bits M →ₗ[ZMod 2] Bits M)
    (unit : ∀ i, wt (h (Pi.single i 1)) ≤ 1) (x : Bits M) : wt (h x) ≤ wt x := by
  induction x using WellFounded.induction (measure (@wt M)).wf with
  | h x ih =>
    by_cases zero : x = 0
    · rw [zero,map_zero]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
    have one := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) (x i) hi
    let y : Bits M := x - Pi.single i 1
    have less : support y ⊂ support x := by
      have off : y i = 0 := by simp [y,one]
      refine ⟨?_,fun sub ↦ sub hi off⟩
      intro j hj
      have ne : j ≠ i := fun eq ↦ hj (eq.symm ▸ off)
      change y j ≠ 0 at hj
      simpa [y,ne,Pi.single_eq_of_ne ne] using hj
    have lt : wt y < wt x := Set.ncard_lt_ncard less
    have restore : h x = h y + h (Pi.single i 1) := by rw [← map_add,sub_add_cancel]
    rw [restore]
    exact (Set.ncard_le_ncard (support_add _ _)).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add (ih y lt) (unit i)).trans lt))

/-- Subtract the unique word in W that matches the chart coordinates. -/
private theorem collapse_chart (gen : Generated W) :
    ∃ h, Collapse W h ∧ ∀ x, x - h x ∈ W := by
  obtain ⟨B,_,basis,_⟩ := chartOn W Set.univ (fun _ _ zero ↦ funext fun i ↦ zero i trivial)
  choose p mem read using basis.2
  let P : Bits M →ₗ[ZMod 2] Bits M :=
    { toFun := p
      map_add' := fun x y ↦ basis.1.agree (mem _) (W.add_mem (mem x) (mem y))
        (fun j hj ↦ by simp [read _ j hj])
      map_smul' := fun a x ↦ basis.1.agree (mem _) (W.smul_mem a (mem x))
        (fun j hj ↦ by simp [read _ j hj]) }
  let h := LinearMap.id - P
  have eval (x) : h x = x - p x := rfl
  refine ⟨h,⟨?_,weight_bound h ?_⟩,?_⟩
  · ext x
    rw [LinearMap.mem_ker,eval,sub_eq_zero]
    exact ⟨fun eq ↦ eq.symm ▸ mem x,fun hx ↦ basis.1.agree hx (mem x)
      (fun j hj ↦ (read x j hj).symm)⟩
  · intro i
    let x : Bits M := Pi.single i 1
    change wt (h x) ≤ 1
    rw [eval]
    by_cases hi : i ∈ B
    · have light := light_unit gen basis hi (mem x) (read x)
      have one : p x i = 1 := by simp [read x i hi,x]
      have sub : support (x - p x) ⊆ support (p x) \ {i} := by
        intro j hj
        change x j - p x j ≠ 0 at hj
        have ne : j ≠ i := by
          rintro rfl
          exact hj (sub_eq_zero.mpr (by simp [x,one]))
        exact ⟨fun hz ↦ hj (sub_eq_zero.mpr ((Pi.single_eq_of_ne ne _).trans hz.symm)),ne⟩
      apply (Set.ncard_le_ncard sub).trans
      have hit : i ∈ support (p x) := fun zero ↦ one_ne_zero (one.symm.trans zero)
      rw [Set.ncard_sdiff_singleton_of_mem hit]
      unfold wt at light
      omega
    have zero : p x = 0 := basis.1 _ (mem x) fun j hj ↦
      (read x j hj).trans (Pi.single_eq_of_ne (fun eq : j = i ↦ hi (eq ▸ hj)) _)
    rw [zero,sub_zero]
    have sub : support x ⊆ {i} := fun j hj ↦
      by_contra fun ne ↦ hj (Pi.single_eq_of_ne ne _)
    exact (Set.ncard_le_ncard sub).trans_eq (Set.ncard_singleton _)
  intro x
  rw [eval,sub_sub_cancel]
  exact mem x

theorem collapseEven :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {M : Type} [Fintype M] (W : Space M), Generated W → (∀ x ∈ W, ∑ i, x i = 0) →
      ∃ h, Collapse W h ∧ ∀ x, ∑ i, h x i = ∑ i, x i := by
  intro M _ W gen even
  obtain ⟨h,ok,rem⟩ := collapse_chart gen
  refine ⟨h,ok,fun x ↦ ?_⟩
  have zero := even _ (rem x)
  simp only [Pi.sub_apply,Finset.sum_sub_distrib] at zero
  exact (sub_eq_zero.mp zero).symm

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Restricting corrected tables after physical pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

theorem faithful_iff : Faithful T ↔ sees T (physical E M) := by
  constructor
  · intro h x hx hz
    refine h hx T.zero_mem ?_
    ext e
    exact hz _ ⟨e,rfl⟩
  intro h x hx y hy eq
  refine h.agree hx hy ?_
  rintro _ ⟨e,rfl⟩
  exact congrFun eq e

theorem tableSection :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (D : Set E),
      Faithful T → let W := center T (Sum.inl '' D)
      ∃ A B, A ⊆ B ∧ B ⊆ physical E M ∧ chart W A ∧ chart T B ∧
        ∀ i ∈ A, ∀ x, release W A i x → release T B i x := by
  intro E M _ _ T D faithful W
  let P := (Sum.inl : E → E ⊕ M) '' D
  have detect := faithful_iff.mp faithful
  obtain ⟨A,sub,base,_⟩ := chartOn W _ (detect.restrict (cut_le T P))
  have both : sees T (A ∪ P) := by
    intro x hx vanish
    exact base.1 x (mem_cut.mpr ⟨hx,fun i hi ↦ vanish i (.inr hi)⟩)
      (fun i hi ↦ vanish i (.inl hi))
  have free : onto T A := by
    intro y
    obtain ⟨x,hx,eq⟩ := base.2 y
    exact ⟨x,cut_le _ _ hx,eq⟩
  obtain ⟨C,part,apart,full⟩ := thinList T A P free both
  refine ⟨A,A ∪ C,Set.subset_union_left,Set.union_subset sub
    (part.trans (Set.image_subset_range _ _)),base,full,?_⟩
  intro i hi x rel
  refine ⟨cut_le _ _ rel.1,?_⟩
  rintro j (hj | hj)
  · exact rel.2 j hj
  have ne : j ≠ i := fun eq ↦ Set.disjoint_left.mp apart (eq.symm ▸ hi) hj
  exact ((mem_cut.mp rel.1).2 j (part hj)).trans (ite_eq_right ne).symm

theorem sup_cost [Fintype I] (h : W ≤ U ⊔ V) :
    finrank (ZMod 2) W ≤ finrank (ZMod 2) ↥(U ⊓ W) + finrank (ZMod 2) V := by
  have le := Submodule.finrank_mono (sup_le le_sup_left h : U ⊔ W ≤ U ⊔ V)
  have a := Submodule.finrank_sup_add_finrank_inf_eq U W
  have b := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

theorem spanDistance :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (A : Set J) (F : Space I),
      (∀ i ∈ A, f i - g i ∈ F) → distance (rows f A) (rows g A) ≤ finrank (ZMod 2) F := by
  intro I J _ _ f g A F diff
  have left : rows f A ≤ rows g A ⊔ F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨i,hi,rfl⟩,_,diff i hi,by abel⟩
  have right : rows g A ≤ rows f A ⊔ F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨i,hi,rfl⟩,_,F.neg_mem (diff i hi),by abel⟩
  rw [distance_le_iff,inf_comm]
  exact ⟨sup_cost left,by rw [inf_comm]; exact sup_cost right⟩

theorem map_rows (f : J → Bits I) (B : Set J) (h : Bits I →ₗ[ZMod 2] Bits M) :
    (rows f B).map h = rows (h ∘ f) B := by
  rw [rows,Submodule.map_span,Set.image_image]
  rfl

theorem chartCompare :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (B : Set (E ⊕ M))
      (F : Space M), chart T B →
      (∀ i ∈ B, ∀ x, release T B i x → ∃ e ∈ F, wt (marks E M x - e) ≤ 2) →
      closePairs (T.map (marks E M)) (finrank (ZMod 2) F) := by
  intro E M _ _ T B F base edit
  choose! f mem unit using (onUnits T B).mp base.2
  have idn : IdentityRows T B f := ⟨base,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  have eq := (rowsSection T B f idn B Set.Subset.rfl).1
  rw [Set.sdiff_self,cut_empty] at eq
  choose! e use small using fun i hi ↦ edit i hi _ (idn.2 i hi)
  let g (i) := marks E M (f i) - e i
  refine ⟨rows g B,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨Submodule.subset_span ⟨i,hi,rfl⟩,small i hi⟩
  rw [← eq,map_rows]
  apply spanDistance
  intro i hi
  simpa [g] using use i hi

theorem tablePinned :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      Faithful T → tableCost T k → pinned T k := by
  intro E M _ _ T k faithful cost D
  obtain ⟨A,B,sub,phys,sm,lg,ext⟩ := tableSection T D faithful
  obtain ⟨F,r,err⟩ := cost B phys lg
  obtain ⟨V,gen,dist⟩ := chartCompare _ _ F sm (fun i hi x h ↦
    err i (sub hi) x (ext i hi x h))
  exact ⟨V,gen,dist.trans r⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Predicting all rows from a maximal triple of disjoint bases -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Function Module
open scoped Classical

private theorem pickThree {I : Type} [Fintype I] (S : Fin 3 → Set I)
    (large : ∀ i, 2 < (S i).ncard) :
    ∃ e : Fin 3 → I, Injective e ∧ ∀ i, e i ∈ S i := by
  have pick (i) (T : Set I) (small : T.ncard ≤ 2) : ∃ a ∈ S i, a ∉ T := by
    by_contra! sub
    exact (large i).not_ge ((Set.ncard_le_ncard (show S i ⊆ T from fun _ h ↦ sub _ h)).trans small)
  obtain ⟨a, ha, _⟩ := pick 0 ∅ (by simp)
  obtain ⟨b, hb, ba⟩ := pick 1 {a} (by simp)
  obtain ⟨c, hc, out⟩ := pick 2 {a,b} ((Set.ncard_insert_le _ _).trans (by simp))
  have ca : c ≠ a := fun eq ↦ out (Or.inl eq)
  have cb : c ≠ b := fun eq ↦ out (Or.inr eq)
  change b ≠ a at ba
  refine ⟨![a,b,c], ?_, ?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (ba eq).elim
      | exact (ba eq.symm).elim
      | exact (ca eq).elim
      | exact (ca eq.symm).elim
      | exact (cb eq).elim
      | exact (cb eq.symm).elim
  intro i
  fin_cases i
  · exact ha
  · exact hb
  exact hc

/-- If all three predictions miss more than two coordinates outside the
bases, three different misses extend all bases at once. -/
theorem threePredictions :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (O : Set I),
      ∃ R ⊆ D, Triple f R O ∧ ∃ A ⊆ O, A.ncard ≤ 3*R.ncard ∧
        ∀ j ∈ D, ∃ y ∈ rows f R, size (O \ A) (f j - y) ≤ 2 := by
  intro I J _ _ f D O
  let F := {R | R ⊆ D ∧ Triple f R O}
  have empty : ∅ ∈ F := by
    refine ⟨Set.empty_subset _, ?_⟩
    rw [Triple, rows, Set.image_empty, Submodule.span_empty, finrank_bot, Set.ncard_empty]
    exact ⟨three_bot O, rfl⟩
  obtain ⟨R, ⟨sub, triple⟩, best⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_, empty⟩
  obtain ⟨B, ⟨dis, info⟩, basis, cost⟩ := threeCharts_of_basis chartOn _ _ triple.1
  rw [triple.2] at cost
  let A := ⋃ i, B i
  refine ⟨R, sub, triple, A, Set.iUnion_subset fun i ↦ (info i).1, cost, ?_⟩
  intro j hj
  by_cases done : j ∈ R
  · exact ⟨f j, Submodule.subset_span ⟨j, done, rfl⟩, by simp [size]⟩
  choose y mem matchB using fun i ↦ (basis i).2 (f j)
  by_contra! bad
  obtain ⟨e, inj, hits⟩ := pickThree (fun i ↦ support (f j - y i) ∩ (O \ A))
    (fun i ↦ bad (y i) (mem i))
  have ext (i) : Square f (insert j R) (insert (e i) (B i)) :=
    twinExtend f R (B i) ⟨basis i, triple.2⟩ j done (y i) (mem i)
      (fun a ha ↦ (matchB i a ha).symm) (e i) (sub_ne_zero.mp (hits i).1)
  have more : insert j R ∈ F := by
    refine ⟨Set.insert_subset hj sub, ⟨fun i ↦ insert (e i) (B i), ?_,
      fun i ↦ ⟨Set.insert_subset (hits i).2.1 (info i).1, (ext i).1.1⟩⟩, (ext 0).2⟩
    intro i k ne
    apply Set.disjoint_left.mpr
    rintro t (ti|ti) (tk|tk)
    · exact ne (inj (ti.symm.trans tk))
    · exact (hits i).2.2 (Set.mem_iUnion.mpr ⟨k, ti ▸ tk⟩)
    · exact (hits k).2.2 (Set.mem_iUnion.mpr ⟨i, tk ▸ ti⟩)
    exact Set.disjoint_left.mp (dis ne) ti tk
  have le := best _ more
  rw [Set.ncard_insert_of_notMem done] at le
  exact (Nat.lt_irrefl _) le

/-- Pay once for the predictor space, and once for all positions of the
three bases, where predictions need not be accurate. -/
theorem fourCost :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      (∀ R ⊆ D, Triple f R Set.univ → R.ncard ≤ k) → editRows f D (4*k) := by
  intro I J _ _ f D k limit
  obtain ⟨R, sub, triple, A, _, cost, predict⟩ := threePredictions f D Set.univ
  let W := center (⊤ : Space I) Aᶜ
  have detect : sees W A := by
    intro x hx zero
    funext i
    by_cases hi : i ∈ A
    · exact zero i hi
    exact (mem_cut.mp hx).2 i hi
  have dim : finrank (ZMod 2) W ≤ A.ncard :=
    ((rankRules W A).1.mp detect).symm.le.trans (Grid.Capacity.card W A)
  refine ⟨rows f R ⊔ W, ?_, ?_⟩
  · have rank := Submodule.finrank_sup_add_finrank_inf_eq (rows f R) W
    rw [triple.2] at rank
    refine ((Nat.le_add_right _ _).trans_eq rank).trans ((Nat.add_le_add le_rfl dim).trans ?_)
    have := limit R sub triple
    omega
  intro j hj
  obtain ⟨y, hy, bound⟩ := predict j hj
  let z := A.indicator (f j - y)
  have mem : z ∈ W := mem_cut.mpr ⟨Submodule.mem_top, fun i hi ↦ Set.indicator_of_notMem hi _⟩
  refine ⟨y+z, Submodule.mem_sup.mpr ⟨y, hy, z, mem, rfl⟩, ?_⟩
  apply le_trans _ bound
  refine Set.ncard_le_ncard ?_
  intro i hit
  have off : i ∉ A := by
    intro hi
    apply hit
    simp [z, hi, add_sub_cancel]
  refine ⟨?_, Set.mem_univ _, off⟩
  simpa [mem_support, z, off] using hit

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Removing the vertical kernel of a relation by pinning output coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Module Relations Block Binary
open scoped Classical

theorem pinMarks :
    open Finset Matrix Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (A : Set M),
      PairGen T → PairGen (center T (Sum.inr '' A)) := by
  intro E M _ _ T A gen D
  have eq : attainable (center T (Sum.inr '' A)) D = center (attainable T D) A := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨pin,off⟩ := mem_cut.mp hx
      obtain ⟨mem,zero⟩ := mem_cut.mp pin
      exact mem_cut.mpr ⟨⟨x,mem_cut.mpr ⟨mem,off⟩,rfl⟩,fun i hi ↦ zero _ ⟨i,hi,rfl⟩⟩
    intro hy
    obtain ⟨⟨x,hx,rfl⟩,zero⟩ := mem_cut.mp hy
    obtain ⟨mem,off⟩ := mem_cut.mp hx
    refine ⟨x,mem_cut.mpr ⟨mem_cut.mpr ⟨mem,?_⟩,off⟩,rfl⟩
    rintro _ ⟨i,hi,rfl⟩
    exact zero i hi
  rw [eq]
  exact pinOutputs _ A (gen D)

theorem clearVertical :
    open Finset Matrix Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (k : ℕ),
      Faithful T → distance T R ≤ k → PairGen R →
      ∃ Q ≤ R, Faithful Q ∧ PairGen Q ∧ domain Q = domain R ∧
        vanishing Q = vanishing R ∧ distance R Q ≤ k := by
  intro E M _ _ T R k inj dist gen
  let W := R ⊓ LinearMap.ker (phys E M)
  -- The vertical kernel is disjoint from the common part of the two relations.
  have small : finrank (ZMod 2) W ≤ k := by
    have dis : (T ⊓ R) ⊓ W = ⊥ := by
      apply eq_bot_iff.mpr
      rintro x ⟨⟨ht,_⟩,_,hx⟩
      exact inj ht T.zero_mem ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
    have sub : (T ⊓ R) ⊔ W ≤ R := sup_le inf_le_right inf_le_left
    have low := (Submodule.finrank_mono sub).trans ((distance_le_iff T R).mp dist).2
    have rank := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ R) W
    rw [dis,finrank_bot,add_zero] at rank
    exact Nat.le_of_add_le_add_left (rank.symm.le.trans low)
  have detect : sees W (output E M) := by
    intro x hx zero
    funext i
    cases i with
    | inl e => exact congrFun (LinearMap.mem_ker.mp hx.2) e
    | inr m => exact zero _ ⟨m,rfl⟩
  obtain ⟨B,inside,basis,card⟩ := chartOn W _ detect
  let Q := center R B
  have sub : Q ≤ R := cut_le _ _
  refine ⟨Q,sub,?_,?_,?_,?_,?_⟩
  · intro x hx y hy eq
    have diff : x - y ∈ W := ⟨R.sub_mem (sub hx) (sub hy),
      LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
    exact sub_eq_zero.mp (basis.1 _ diff (mem_cut.mp (Q.sub_mem hx hy)).2)
  · have image : Sum.inr '' (Sum.inr ⁻¹' B) = B := Set.image_preimage_eq_of_subset inside
    have pair := pinMarks R (Sum.inr ⁻¹' B) gen
    rwa [image] at pair
  · refine le_antisymm (Submodule.map_mono sub) ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,matchB⟩ := basis.2 x
    refine ⟨x-y,mem_cut.mpr ⟨R.sub_mem hx hy.1,
      fun i hi ↦ sub_eq_zero.mpr (matchB i hi).symm⟩,?_⟩
    rw [map_sub,LinearMap.mem_ker.mp hy.2,sub_zero]
  · refine le_antisymm (Submodule.map_mono (inf_le_inf sub le_rfl)) ?_
    rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
    refine ⟨x,⟨mem_cut.mpr ⟨hx,?_⟩,hz⟩,rfl⟩
    intro i hi
    obtain ⟨j,rfl⟩ := inside hi
    exact congrFun (LinearMap.mem_ker.mp hz) j
  rw [distance_comm,distance_of_le sub,Nat.sub_le_iff_le_add,add_comm k]
  exact (sectionRank R B).trans (Nat.add_le_add_left (card.le.trans small) _)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Reading weight and parity on the output positions -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Function
open scoped Classical

private theorem output_card {E M : Type} (A : Set (E ⊕ M)) :
    (A ∩ output E M).ncard = (Sum.inr ⁻¹' A).ncard := by
  have eq : A ∩ output E M = Sum.inr '' (Sum.inr ⁻¹' A) := by
    ext i
    constructor
    · rintro ⟨hi, m, rfl⟩
      exact ⟨m, hi, rfl⟩
    rintro ⟨m, hm, rfl⟩
    exact ⟨hm, m, rfl⟩
  rw [eq, Set.ncard_image_of_injective _ Sum.inr_injective]

theorem size_output {E M : Type} [Fintype E] [Fintype M] (x : Bits (E ⊕ M)) :
    size (output E M) x = wt (marks E M x) :=
  output_card (support x)

theorem markIdentities :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      Clean T ↔ Large T (output E M) 3 := by
  intro E M _ _ T
  simp only [Clean, Large, size_output]
  rfl

theorem activeIdentity :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      (active T).ncard = (live T ∩ output E M).ncard := by
  intro E M _ _ T
  exact (output_card (live T)).symm

theorem evenFlag :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (A : Set (E ⊕ M)),
      EvenMarks T → (A ∩ output E M).ncard = 2 →
      EvenMarks (T ⊔ Submodule.span (ZMod 2) {flag A}) := by
  intro E M _ _ T A even two
  have supp : support (flag A) = A := by
    ext i
    by_cases hi : i ∈ A <;> simp [mem_support, flag, hi]
  have sum : ∑ i, flag A (.inr i) = 0 := by
    change ∑ i, marks E M (flag A) i = 0
    rw [Pair.sum_eq_support_card, Nat.card_coe_set_eq, ← wt, ← size_output, size, supp, two]
    decide
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    even _ hx, sum, smul_zero, add_zero]

theorem maxClean :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M), ∃ s r, Maximum T s r := by
  intro E M _ _ T
  exact Relations.maximum T

end GroupOptimization.DeltaModularIP.Shared.PairRepair
