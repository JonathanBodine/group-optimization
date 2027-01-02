import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairIdentify

/-! # Covering a finite family by prices on points -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Piercing

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {I J P Q : Type} {a b k m n r : ℕ}

def load (A : I → Set P) (D : Finset I) (w : I → ℚ) (p : P) :=
  ∑ i ∈ D, if p ∈ A i then w i else 0

def mass [Fintype P] (c : P → ℚ) (S : Set P) := ∑ p, if p ∈ S then c p else 0

def Fractional [Fintype I] (A : I → Set P) (b : ℕ) :=
  ∀ w : I → ℚ, (∀ i, 0 ≤ w i) → ∀ t : ℚ, 0 ≤ t →
    (∀ p, load A univ w p ≤ t) → ∑ i, w i ≤ (b : ℚ) * t

def MeetsAt (A : I → Set P) (L : I → Finset P) :=
  ∀ i j, (A i ∩ A j).Nonempty → (∃ p ∈ L i, p ∈ A j) ∨ ∃ p ∈ L j, p ∈ A i

def budget (A : I → Set P) (D : Finset I) (b : ℕ) :=
  ∀ E ⊆ D, (E : Set I).Pairwise (fun i j ↦ Disjoint (A i) (A j)) → E.card ≤ b

def neighborhood (A : I → Set P) (D : Finset I) (i : I) :=
  D.filter (fun j ↦ (A i ∩ A j).Nonempty)

end GroupOptimization.DeltaModularIP.Shared.Piercing

end

/-! # Rational prices from a homogeneous fractional bound -/

namespace GroupOptimization.DeltaModularIP.Shared.Piercing

open Matrix Finset
open scoped Classical

/-- The budget multiplier in a Farkas certificate bounds every point load.
The homogeneous bound applies even when that multiplier vanishes. -/
theorem prices :
    open Module Binary Function Cap Saturation in
    ∀ {I P : Type} [Fintype I] [Fintype P] (A : I → Set P) (b : ℕ),
      Fractional A b → ∃ c : P → ℚ, (∀ p, 0 ≤ c p) ∧ (∑ p, c p) ≤ (b : ℚ) ∧
        ∀ i, 1 ≤ mass c (A i) := by
  intro I P _ _ A b bound
  let M : Matrix (Unit ⊕ P ⊕ I) P ℚ :=
    Matrix.of (Sum.elim (fun _ _ ↦ 1) (Sum.elim
      (fun p q ↦ if p = q then -1 else 0) (fun i p ↦ -(if p ∈ A i then 1 else 0))))
  let d : Unit ⊕ P ⊕ I → ℚ :=
    Sum.elim (fun _ ↦ b) (Sum.elim (fun _ ↦ 0) (fun _ ↦ -1))
  suffices ∃ c, M *ᵥ c ≤ d by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun p ↦ ?_, ?_, fun i ↦ ?_⟩
    · simpa [M, d, mulVec, dotProduct, ite_mul] using hc (.inr (.inl p))
    · simpa [M, d, mulVec, dotProduct] using hc (.inl ())
    · simpa [M, d, mulVec, dotProduct, ite_mul, mass] using hc (.inr (.inr i))
  by_contra hn
  obtain ⟨y, hy, eq, strict⟩ := (Matrix.not_exists_mulVec_le_iff M d).mp hn
  let t := y (.inl ())
  let w := fun i ↦ y (.inr (.inr i))
  have cap (p : P) : load A univ w p ≤ t := by
    have hp := congrFun eq p
    simp [vecMul, dotProduct, M, Fintype.sum_sum_type, mul_ite] at hp
    have nn : 0 ≤ y (.inr (.inl p)) := hy _
    unfold load w t
    linarith
  have scaled := bound w (fun i ↦ hy _) t (hy _) cap
  simp [d, dotProduct, Fintype.sum_sum_type] at strict
  unfold w t at scaled
  linarith

end GroupOptimization.DeltaModularIP.Shared.Piercing

/-! # Hitting intervals on two finite orders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Piercing

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {I J P Q : Type} {a b k m n r : ℕ}

def pair [LinearOrder P] [LinearOrder Q] (a b : I → P) (c d : I → Q) (i : I) : Set (P ⊕ Q) :=
  Sum.inl '' Set.Icc (a i) (b i) ∪ Sum.inr '' Set.Icc (c i) (d i)

end GroupOptimization.DeltaModularIP.Shared.Piercing

end

/-! # Packing budgets and weighted neighborhoods -/

namespace GroupOptimization.DeltaModularIP.Shared.Piercing

open Finset
open scoped Classical

variable {I P : Type} {A : I → Set P} {D : Finset I} {i : I} {b : ℕ}

/-- Any packing outside the neighborhood extends by the selected member. -/
private theorem remaining (cap : budget A D (b+1)) (hi : i ∈ D) (live : (A i).Nonempty) :
    budget A (D \ neighborhood A D i) b := by
  intro E sub pack
  have apart (j : I) (hj : j ∈ E) : Disjoint (A i) (A j) := by
    obtain ⟨inside,out⟩ := mem_sdiff.mp (sub hj)
    exact Set.disjoint_left.mpr fun x hx hy ↦ out (mem_filter.mpr ⟨inside,x,hx,hy⟩)
  have fresh : i ∉ E := by
    obtain ⟨x,hx⟩ := live
    exact fun h ↦ Set.disjoint_left.mp (apart i h) hx hx
  have bound : (insert i E).card ≤ b+1 := by
    apply cap _ (insert_subset hi (sub.trans sdiff_subset))
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | ex
    · exact apart y ((mem_insert.mp hy).resolve_left ne.symm)
    rcases mem_insert.mp hy with rfl | ey
    · exact (apart x ex).symm
    exact pack ex ey ne
  rwa [card_insert_of_notMem fresh,Nat.add_le_add_iff_right] at bound

theorem weighted_of_light (light : (
    open Matrix Module Binary Function Cap Saturation in
    ∀ {I P : Type} (A : I → Set P) (L : I → Finset P) (k : ℕ),
      MeetsAt A L → (∀ i, (L i).card ≤ k) → ∀ (D : Finset I) (w : I → ℚ) (t : ℚ),
      D.Nonempty → (∀ i, 0 ≤ w i) → 0 ≤ t → (∀ p, load A D w p ≤ t) →
      ∃ i ∈ D, ∑ j ∈ neighborhood A D i, w j ≤ 2 * (k : ℚ) * t)) :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {I P : Type} [Fintype I] (A : I → Set P) (L : I → Finset P) (k b : ℕ),
      (∀ i, (A i).Nonempty) → MeetsAt A L → (∀ i, (L i).card ≤ k) →
      budget A univ b → Fractional A (2*k*b) := by
  intro I P _ A L k b live meet small cap w nonneg t pos loads
  suffices bound : ∀ (r : ℕ) (D : Finset I), budget A D r →
      ∑ i ∈ D, w i ≤ 2 * (k : ℚ) * r * t by
    simpa using bound b univ cap
  intro r
  induction r with
  | zero =>
    intro D budgetD
    have empty : D = ∅ := by
      by_contra hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      have bad := budgetD {i} (singleton_subset_iff.mpr hi) (by simp)
      simp at bad
    simp [empty]
  | succ r ih =>
    intro D budgetD
    rcases D.eq_empty_or_nonempty with rfl | existsD
    · rw [sum_empty]
      positivity
    have localLoad (p : P) : load A D w p ≤ t := by
      apply le_trans _ (loads p)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ D)
        (fun j _ _ ↦ ite_nonneg (nonneg j) le_rfl)
    obtain ⟨i,hi,low⟩ := light A L k meet small D w t existsD nonneg pos localLoad
    have rest := ih _ (remaining budgetD hi (live i))
    have sub : neighborhood A D i ⊆ D := filter_subset _ _
    rw [← sum_sdiff (f := w) sub, Nat.cast_succ, mul_add, mul_one, add_mul]
    exact add_le_add rest low

end GroupOptimization.DeltaModularIP.Shared.Piercing

/-! # A neighborhood of bounded weight by charging intersecting pairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Piercing

open Finset
open scoped Classical

theorem light :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {I P : Type} (A : I → Set P) (L : I → Finset P) (k : ℕ),
      MeetsAt A L → (∀ i, (L i).card ≤ k) → ∀ (D : Finset I) (w : I → ℚ) (t : ℚ),
      D.Nonempty → (∀ i, 0 ≤ w i) → 0 ≤ t → (∀ p, load A D w p ≤ t) →
      ∃ i ∈ D, ∑ j ∈ neighborhood A D i, w j ≤ 2 * (k : ℚ) * t := by
  intro I P A L k meets few D w t nonempty nn pos bound
  let charge (i j) := w i * ∑ p ∈ L i, if p ∈ A j then w j else 0
  have nonneg (j : I) (p : P) : 0 ≤ if p ∈ A j then w j else 0 := by
    split
    · exact nn j
    exact le_rfl
  have positive (i j) : 0 ≤ charge i j :=
    mul_nonneg (nn i) (sum_nonneg fun p _ ↦ nonneg j p)
  have pay (i j) (hit : ∃ p ∈ L i, p ∈ A j) : w i * w j ≤ charge i j := by
    obtain ⟨p, hp, hj⟩ := hit
    apply mul_le_mul_of_nonneg_left _ (nn i)
    exact (ite_eq_left hj).symm.le.trans (single_le_sum (fun q _ ↦ nonneg j q) hp)
  have pair (i j) (hit : (A i ∩ A j).Nonempty) :
      w i * w j ≤ charge i j + charge j i := by
    rcases meets i j hit with left | right
    · exact (pay i j left).trans (le_add_of_nonneg_right (positive j i))
    rw [mul_comm]
    exact (pay j i right).trans (le_add_of_nonneg_left (positive i j))
  have localBound (i) : w i * (∑ j ∈ neighborhood A D i, w j) ≤
      ∑ j ∈ D, (charge i j + charge j i) := by
    rw [mul_sum]
    refine (sum_le_sum fun j hj ↦ pair i j (mem_filter.mp hj).2).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j _ _ ↦ add_nonneg (positive i j) (positive j i))
  have row (i) : (∑ j ∈ D, charge i j) ≤ w i * (k * t) := by
    unfold charge
    rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (nn i)
    calc
      _ ≤ ∑ _ ∈ L i, t := sum_le_sum fun p _ ↦ bound p
      _ = ((L i).card : ℚ) * t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k * t := mul_le_mul_of_nonneg_right (by exact_mod_cast few i) pos
  have total : (∑ i ∈ D, w i * ∑ j ∈ neighborhood A D i, w j) ≤
      ∑ i ∈ D, w i * (2 * (k : ℚ) * t) := by
    refine (sum_le_sum fun i _ ↦ localBound i).trans ?_
    simp only [sum_add_distrib]
    rw [sum_comm (s := D) (t := D) (f := fun i j ↦ charge j i), ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact (add_le_add (row i) (row i)).trans_eq (by ring)
  by_contra! heavy
  have live : ∃ i ∈ D, 0 < w i := by
    by_contra! none
    obtain ⟨i, hi⟩ := nonempty
    have zero : (∑ j ∈ neighborhood A D i, w j) ≤ 0 :=
      sum_nonpos fun j hj ↦ none j (mem_filter.mp hj).1
    exact (heavy i hi).not_ge (zero.trans (by positivity))
  obtain ⟨i, hi, positiveI⟩ := live
  exact total.not_gt (sum_lt_sum
    (fun j hj ↦ mul_le_mul_of_nonneg_left (heavy j hj).le (nn j))
    ⟨i, hi, mul_lt_mul_of_pos_left (heavy i hi) positiveI⟩)

end GroupOptimization.DeltaModularIP.Shared.Piercing

/-! # Piercing heavy intervals by earliest right endpoints -/

namespace GroupOptimization.DeltaModularIP.Shared.Piercing

open Finset
open scoped Classical

theorem earliest :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {I P : Type} [LinearOrder P] (a b : I → P) (D : Finset I), (∀ i ∈ D, a i ≤ b i) →
      ∃ R ⊆ D, (R : Set I).Pairwise (fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) ∧
        ∀ i ∈ D, ∃ j ∈ R, b j ∈ Set.Icc (a i) (b i) := by
  intro I P _ a b D valid
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨∅, by simp⟩
    obtain ⟨i, hi, least⟩ := D.exists_min_image b nonempty
    let E := D.filter fun j ↦ b i < a j
    have strict : E ⊂ D := by
      refine ⟨filter_subset _ _, fun sub ↦ ?_⟩
      exact (valid i hi).not_gt (mem_filter.mp (sub hi)).2
    obtain ⟨R, sub, apart, hit⟩ := ih E strict (fun j hj ↦ valid j (strict.1 hj))
    have sep (j) (hj : j ∈ R) : Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)) := by
      have gap := (mem_filter.mp (sub hj)).2
      exact Set.disjoint_left.mpr fun x hx hy ↦ gap.not_ge (hy.1.trans hx.2)
    refine ⟨insert i R, insert_subset hi (sub.trans strict.1), ?_, ?_⟩
    · intro j hj k hk ne
      rcases mem_insert.mp hj with rfl | jR <;> rcases mem_insert.mp hk with rfl | kR
      · exact (ne rfl).elim
      · exact sep _ kR
      · exact (sep _ jR).symm
      exact apart jR kR ne
    intro j hj
    by_cases late : b i < a j
    · obtain ⟨k, hk, good⟩ := hit j (mem_filter.mpr ⟨hj, late⟩)
      exact ⟨k, mem_insert_of_mem hk, good⟩
    exact ⟨i, mem_insert_self _ _, le_of_not_gt late, least j hj⟩

theorem heavy :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {I P : Type} [LinearOrder P] [Fintype I] [Fintype P]
      (a b : I → P) (c : P → ℚ), (∀ i, a i ≤ b i) → (∀ p, 0 ≤ c p) →
      ∃ R : Set P, (R.ncard : ℚ) ≤ 2 * ∑ p, c p ∧
        ∀ i, 1 ≤ 2 * mass c (Set.Icc (a i) (b i)) → (R ∩ Set.Icc (a i) (b i)).Nonempty := by
  intro I P _ _ _ a b c valid nn
  let D := univ.filter fun i ↦ 1 ≤ 2 * mass c (Set.Icc (a i) (b i))
  obtain ⟨R, sub, apart, cover⟩ := earliest a b D (fun i _ ↦ valid i)
  refine ⟨b '' (R : Set I), ?_, ?_⟩
  · have bound (p : P) :
        (∑ i ∈ R, if p ∈ Set.Icc (a i) (b i) then c p else 0) ≤ c p := by
      by_cases hit : ∃ i ∈ R, p ∈ Set.Icc (a i) (b i)
      · obtain ⟨i, hi, hp⟩ := hit
        rw [sum_eq_single_of_mem i hi, ite_eq_left hp]
        intro j hj ne
        exact ite_eq_right (Set.disjoint_right.mp (apart hj hi ne) hp)
      push Not at hit
      rw [sum_eq_zero (fun j hj ↦ ite_eq_right (hit j hj))]
      exact nn p
    have upper : (∑ i ∈ R, mass c (Set.Icc (a i) (b i))) ≤ ∑ p, c p := by
      unfold mass
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      convert bound p using 1
      exact sum_congr rfl fun _ _ ↦ by congr 1
    calc
      _ ≤ ((R : Set I).ncard : ℚ) := Nat.cast_le.mpr Set.ncard_image_le
      _ = ∑ _ ∈ R, (1 : ℚ) := by simp
      _ ≤ ∑ i ∈ R, 2 * mass c (Set.Icc (a i) (b i)) :=
        sum_le_sum fun i hi ↦ (mem_filter.mp (sub hi)).2
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left upper (by decide)
  intro i hi
  obtain ⟨j, hj, hit⟩ := cover i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  exact ⟨b j, ⟨j, hj, rfl⟩, hit⟩

end GroupOptimization.DeltaModularIP.Shared.Piercing

/-! # Fractional weights and the two sets of left endpoints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Piercing

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {I J P Q : Type} {a b k m n r : ℕ}

theorem weighted :
    ∀ {I P : Type} [Fintype I] (A : I → Set P) (L : I → Finset P) (k b : ℕ),
      (∀ i, (A i).Nonempty) → MeetsAt A L → (∀ i, (L i).card ≤ k) →
      budget A univ b → Fractional A (2*k*b) := weighted_of_light light

private theorem later [LinearOrder P] {u v w x y : P} (hx : x ∈ Set.Icc u v)
    (hy : x ∈ Set.Icc w y) : u ∈ Set.Icc w y ∨ w ∈ Set.Icc u v := by
  rcases le_total u w with h|h
  · exact .inr ⟨h,hy.1.trans hx.2⟩
  exact .inl ⟨h,hx.1.trans hy.2⟩

theorem firstPoints :
    ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] (a b : I → P) (c d : I → Q),
      MeetsAt (pair a b c d) (fun i ↦ {Sum.inl (a i),Sum.inr (c i)}) := by
  rintro I P Q _ _ a b c d i j ⟨z,xi,xj⟩
  cases z with
  | inl x =>
    simp [pair] at xi xj
    rcases later (show x ∈ Set.Icc (a i) (b i) from xi)
        (show x ∈ Set.Icc (a j) (b j) from xj) with h|h
    · exact .inl ⟨_,mem_insert_self _ _,.inl ⟨_,h,rfl⟩⟩
    exact .inr ⟨_,mem_insert_self _ _,.inl ⟨_,h,rfl⟩⟩
  | inr x =>
    simp [pair] at xi xj
    rcases later (show x ∈ Set.Icc (c i) (d i) from xi)
        (show x ∈ Set.Icc (c j) (d j) from xj) with h|h
    · exact .inl ⟨_,mem_insert_of_mem (mem_singleton_self _),.inr ⟨_,h,rfl⟩⟩
    exact .inr ⟨_,mem_insert_of_mem (mem_singleton_self _),.inr ⟨_,h,rfl⟩⟩

theorem twoOrders_of_heavy (heavy : (
    ∀ {I P : Type} [LinearOrder P] [Fintype I] [Fintype P]
      (a b : I → P) (c : P → ℚ), (∀ i, a i ≤ b i) → (∀ p, 0 ≤ c p) →
      ∃ R : Set P, (R.ncard : ℚ) ≤ 2 * ∑ p, c p ∧
        ∀ i, 1 ≤ 2 * mass c (Set.Icc (a i) (b i)) → (R ∩ Set.Icc (a i) (b i)).Nonempty)) :
    ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] [Fintype I] [Fintype P] [Fintype Q]
      (a b : I → P) (c d : I → Q) (k : ℕ),
      (∀ i, a i ≤ b i) → (∀ i, c i ≤ d i) → budget (pair a b c d) univ k →
      ∃ (A : Set P) (B : Set Q), A.ncard + B.ncard ≤ 8*k ∧
        ∀ i, (A ∩ Set.Icc (a i) (b i)).Nonempty ∨ (B ∩ Set.Icc (c i) (d i)).Nonempty := by
  intro I P Q _ _ _ _ _ a b c d k left right pack
  let F := pair a b c d
  have present (i) : (F i).Nonempty :=
    ⟨.inl (a i),.inl ⟨_,⟨le_rfl,left i⟩,rfl⟩⟩
  have bound := weighted F _ 2 k present (firstPoints a b c d) (by simp) pack
  obtain ⟨u,pos,total,pay⟩ := prices _ _ bound
  let x := u ∘ Sum.inl
  let y := u ∘ Sum.inr
  obtain ⟨A,la,hit⟩ := heavy a b x left (fun _ ↦ pos _)
  obtain ⟨B,lb,touch⟩ := heavy c d y right (fun _ ↦ pos _)
  refine ⟨A,B,?_,?_⟩
  · rw [Fintype.sum_sum_type] at total
    have val : (∑ p, x p) + ∑ q, y q ≤ (↑(2*2*k) : ℚ) := total
    push_cast at val
    have le : (A.ncard : ℚ) + B.ncard ≤ 8*k := by linarith
    exact_mod_cast le
  intro i
  have meet : 1 ≤ mass x (Set.Icc (a i) (b i)) + mass y (Set.Icc (c i) (d i)) := by
    simpa [F,x,y,mass,pair,Fintype.sum_sum_type] using pay i
  by_cases enough : 1 ≤ 2 * mass x (Set.Icc (a i) (b i))
  · exact .inl (hit i enough)
  exact .inr (touch i (by linarith))

end GroupOptimization.DeltaModularIP.Shared.Piercing

end

/-! # A common budget for both orders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Piercing

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem twoOrders :
    ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] [Fintype I] [Fintype P] [Fintype Q]
      (a b : I → P) (c d : I → Q) (k : ℕ),
      (∀ i, a i ≤ b i) → (∀ i, c i ≤ d i) → budget (pair a b c d) univ k →
      ∃ (A : Set P) (B : Set Q), A.ncard + B.ncard ≤ 8*k ∧
        ∀ i, (A ∩ Set.Icc (a i) (b i)).Nonempty ∨ (B ∩ Set.Icc (c i) (d i)).Nonempty := twoOrders_of_heavy heavy

end GroupOptimization.DeltaModularIP.Shared.Piercing

end
