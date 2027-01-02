import GroupOptimization.Local.LabelTest
import GroupOptimization.Local.Scale
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! # Squarefree coefficients with additive values -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V K : Type} [DecidableEq V] [AddCommGroup K]

/-- On membership bits, a squarefree term contributes exactly when its index is a subset. -/
def evaluate (w : Finset V → K) (S : Finset V) : K := ∑ T ∈ S.powerset, w T

def OrderBound (d : ℕ) (w : Finset V → K) : Prop :=
  ∀ T, d < T.card → w T = 0

def Degree (d : ℕ) (f : Finset V → K) : Prop :=
  ∃ w, OrderBound d w ∧ ∀ S, f S = evaluate w S

/-- Only the indicated bits can affect the output. -/
def Uses (R : Finset V) (f : Finset V → K) : Prop :=
  ∀ X Y, (∀ v ∈ R, v ∈ X ↔ v ∈ Y) → f X = f Y

/-- A substitution may set coordinates to constants, repeat a bit, or flip a bit. -/
def UnaryMap {W : Type} (u : Finset W → Finset V) : Prop :=
  ∀ v : V, ∃ R : Finset W, R.card ≤ 1 ∧
    ∀ X Y, (∀ i ∈ R, i ∈ X ↔ i ∈ Y) → (v ∈ u X ↔ v ∈ u Y)

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Expansion on the Boolean cube by triangular substitution -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V W K G : Type} [DecidableEq V] [DecidableEq W] [AddCommGroup K] [AddCommGroup G]
variable {d e : ℕ}

private def expand (f : Finset V → K) (S : Finset V) : K :=
  f S - ∑ T ∈ (S.powerset.erase S).attach, expand f T.1
termination_by S.card
decreasing_by
  obtain ⟨hne, hs⟩ := mem_erase.mp T.property
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hne⟩)

private theorem triangular (f : Finset V → K) (S : Finset V) :
    evaluate (expand f) S = f S := by
  unfold evaluate
  rw [← add_sum_erase _ _ (mem_powerset_self S), expand, sum_attach, sub_add_cancel]

theorem localDegree :
    ∀ {V K : Type} [DecidableEq V] [AddCommGroup K] {d : ℕ}
      (R : Finset V) (f : Finset V → K), R.card ≤ d → Uses R f → Degree d f := by
  intro V K _ _ d R f hd hf
  refine ⟨fun T => if T ⊆ R then expand f T else 0, ?_, ?_⟩
  · intro T ht
    exact ite_eq_right fun h => (not_le.mpr ht) ((card_le_card h).trans hd)
  intro S
  have h : S.powerset.filter (· ⊆ R) = (S ∩ R).powerset := by
    ext T
    simp [subset_inter_iff]
  unfold evaluate
  rw [← sum_filter, h]
  exact (hf S (S ∩ R) fun v hv => by simp [hv]).trans (triangular f _).symm

omit [DecidableEq V] in
theorem Degree.congr {f g : Finset V → K} (hf : Degree d f)
    (h : ∀ S, f S = g S) : Degree d g := (funext h : f = g) ▸ hf

omit [DecidableEq V] in
theorem Degree.weaken {f : Finset V → K} (hf : Degree d f) (h : d ≤ e) : Degree e f := by
  obtain ⟨w, hw, r⟩ := hf
  exact ⟨w, fun T ht => hw T (h.trans_lt ht), r⟩

omit [DecidableEq V] in
theorem Degree.sum {ι : Type} {s : Finset ι} {f : ι → Finset V → K}
    (h : ∀ i ∈ s, Degree d (f i)) :
    Degree d (fun S => ∑ i ∈ s, f i S) := by
  unfold Degree at h
  choose! w hw he using h
  refine ⟨fun T => ∑ i ∈ s, w i T, fun T ht => sum_eq_zero fun i hi => hw i hi T ht, ?_⟩
  intro S
  unfold evaluate
  rw [sum_comm]
  exact sum_congr rfl fun i hi => he i hi S

theorem Degree.const (k : K) : Degree d (fun _ : Finset V => k) :=
  localDegree ∅ _ (by simp) fun _ _ _ => rfl

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Substituting constants and signed, repeated membership bits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V W K G : Type} [DecidableEq V] [DecidableEq W] [AddCommGroup K] [AddCommGroup G]
variable {d e : ℕ}

theorem evaluate_eq [Fintype V] (w : Finset V → K) (X : Finset V) :
    evaluate w X = ∑ T : Finset V, if T ⊆ X then w T else 0 := by
  have h : univ.filter (· ⊆ X) = X.powerset := by ext; simp
  rw [← sum_filter, h, evaluate]

theorem evaluate_short [Fintype V] {w : Finset V → K} (hw : OrderBound d w) (X : Finset V) :
    evaluate w X = ∑ T : Finset V with T.card ≤ d, if T ⊆ X then w T else 0 := by
  rw [evaluate_eq, sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases h : T.card ≤ d
  · simp [h]
  simp [h, hw T (lt_of_not_ge h)]

theorem substitution :
    ∀ {V W K : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [AddCommGroup K]
      {d : ℕ} {f : Finset V → K} {u : Finset W → Finset V},
      Degree d f → UnaryMap u → Degree d (fun X => f (u X)) := by
  intro V W K _ _ _ _ d f u hf hu
  obtain ⟨w, hw, he⟩ := hf
  choose R hr hr' using hu
  let a (T : Finset V) (X : Finset W) : K := if T ⊆ u X then w T else 0
  refine (Degree.sum (f := a) (s := univ.filter (fun T => T.card ≤ d)) ?_).congr ?_
  · intro T hT
    apply localDegree (T.biUnion R)
    · exact card_biUnion_le.trans ((sum_le_sum fun i hi => hr i).trans
        (by simpa using (mem_filter.mp hT).2))
    intro X Y h
    have ee : T ⊆ u X ↔ T ⊆ u Y := by
      have h' (v) (hv : v ∈ T) := hr' v X Y fun i hi => h i (mem_biUnion.mpr ⟨v, hv, hi⟩)
      exact ⟨fun hh v hv => (h' v hv).mp (hh hv), fun hh v hv => (h' v hv).mpr (hh hv)⟩
    simp only [a, ee]
  · intro X
    rw [he, evaluate_short hw]

omit [DecidableEq V] in
theorem Degree.add {f g : Finset V → K} (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun S => f S + g S) := by
  obtain ⟨a, ha, r⟩ := hf
  obtain ⟨b, hb, s⟩ := hg
  refine ⟨fun T => a T + b T, fun T h => by simp [ha T h, hb T h], ?_⟩
  intro S
  simp [r, s, evaluate, sum_add_distrib]

omit [DecidableEq V] in
theorem Degree.neg {f : Finset V → K} (hf : Degree d f) :
    Degree d (fun S => -f S) := by
  obtain ⟨a, ha, r⟩ := hf
  exact ⟨fun T => -a T, fun T h => by simp [ha T h],
    fun S => by simp [r, evaluate, sum_neg_distrib]⟩

omit [DecidableEq V] in
theorem Degree.pair {f : Finset V → K} {g : Finset V → G}
    (hf : Degree d f) (hg : Degree d g) : Degree d (fun S => (f S, g S)) := by
  obtain ⟨a, ha, r⟩ := hf
  obtain ⟨b, hb, s⟩ := hg
  refine ⟨fun T => (a T, b T), fun T h => by simp [ha T h, hb T h], ?_⟩
  intro S
  simp only [r, s, evaluate]
  induction S.powerset using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih => simp [hi, ← ih, Prod.mk_add_mk]

omit [DecidableEq V] in
theorem Degree.pi {ι : Type} {f : ι → Finset V → K} (hf : ∀ i, Degree d (f i)) :
    Degree d (fun S i => f i S) := by
  unfold Degree at hf
  choose w hw he using hf
  refine ⟨fun T i => w i T, fun T ht => funext fun i => hw i T ht, ?_⟩
  intro S
  ext i
  simp only [he, evaluate]
  induction S.powerset using Finset.induction_on with
  | empty => simp
  | @insert j A hj ih => simp only [Finset.sum_insert hj, Pi.add_apply, ih]

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Detecting a change of value in a finite primary group -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

def PrimeBit : Prop :=
  ∀ (K : Type) [AddCommGroup K] [Fintype K] {p n : ℕ} [Fact p.Prime],
    (∀ x : K, (p^n) • x = 0) → ∀ d : ℕ, ∃ D : ℕ,
    ∀ {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → K}, Degree d f →
      ∃ h : Finset V → ZMod p, Degree D h ∧ h ∅ = 0 ∧ ∀ X, f X ≠ f ∅ → h X = 1

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # A bounded-degree test over the prime field

Each squarefree term reads at most one membership bit per variable in
its support. The augmentation filtration bounds the degree of the test
for the sum of the terms, independently of the number of terms.
-/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset GroupOptimization.Positive.Local GroupOptimization.Positive.Local.Prime
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}

/-- Each monomial of an absence polynomial depends only on the variables
in its support, including when some exponents exceed one. -/
theorem degree_of_low {K : Type} [CommRing K] {f : Finset V → K}
    (hf : Low univ d f) : Degree d f := by
  obtain ⟨P, hp, he⟩ := hf
  let term (a : V →₀ ℕ) (X : Finset V) :=
    P.coeff a * ∏ i ∈ a.support, absent X i ^ a i
  refine (Degree.sum (f := term) (s := P.support) ?_).congr ?_
  · intro a ha
    apply localDegree a.support
    · refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans hp)
      calc
        _ = ∑ _i ∈ a.support, 1 := by simp
        _ ≤ _ := sum_le_sum fun _ hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    intro X Y h
    apply congrArg (P.coeff a * ·)
    exact prod_congr rfl fun i hi ↦ by simp only [absent, h i hi]
  intro X
  rw [← he X (mem_univ _), MvPolynomial.eval_eq]

/-- Use one singleton support per relevant variable, with empty padding. -/
theorem Uses.reads {K : Type} {f : Finset V → K} {T : Finset V} (hf : Uses T f)
    (ht : T.card ≤ d) : Reads univ d f := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥T ≤ Fintype.card (Fin d) by simpa using ht)
  let C := fun i ↦ T.filter fun v ↦ ∃ h : v ∈ T, e ⟨v,h⟩ = i
  have unique (i) {x y} (hx : x ∈ C i) (hy : y ∈ C i) : x = y := by
    obtain ⟨hx', ex⟩ := (mem_filter.mp hx).2
    obtain ⟨hy', ey⟩ := (mem_filter.mp hy).2
    exact congrArg Subtype.val (e.injective (ex.trans ey.symm))
  refine ⟨C, ?_, ?_⟩
  · intro i X Y _ _
    rcases (X ∩ C i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl (h.symm ▸ empty_subset _)
    refine Or.inr fun y hy ↦ ?_
    rwa [unique i (mem_inter.mp hy).2 (mem_inter.mp hx).2]
  intro X _ Y _ h
  apply hf X Y
  intro v hv
  have hv' : v ∈ C (e ⟨v,hv⟩) := mem_filter.mpr ⟨hv, hv, rfl⟩
  simpa [hv'] using congrArg (fun Z ↦ v ∈ Z) (h (e ⟨v,hv⟩))

private theorem centered_budget {K : Type} [AddCommGroup K] {p N : ℕ} [Fact p.Prime]
    (H : Filtration p K N) {f : Finset V → K} (hf : Degree d f) :
    Budget H univ d (fun X ↦ f X - f ∅) := by
  obtain ⟨w, hw, he⟩ := hf
  let s := univ.filter fun T : Finset V ↦ T.card ≤ d
  let term := fun T X : Finset V ↦ if T ⊆ X then w T else 0
  have local_read : ∀ T ∈ s, Reads univ d (term T) := by
    intro T ht
    apply Uses.reads (T := T) _ (mem_filter.mp ht).2
    intro X Y h
    have eq : T ⊆ X ↔ T ⊆ Y :=
      ⟨fun hx i hi ↦ (h i hi).mp (hx hi), fun hy i hi ↦ (h i hi).mpr (hy hi)⟩
    simp only [term, eq]
  refine ((Budget.const (H := H) (-f ∅)).add_sum local_read).congr ?_
  intro X _
  rw [sub_eq_add_neg, add_comm, he X, evaluate_short hw]

theorem primeBit : PrimeBit := by
  intro K _ _ p n _ kill d
  have spans : ∀ g : K, ∃ x : K → ℕ, (∑ i, x i • i) = g := by
    intro g
    refine ⟨fun i ↦ if i = g then 1 else 0, ?_⟩
    simp [ite_smul]
  let H := generated (p := p) (fun _ : K ↦ n) id kill spans
  refine ⟨d * weight p (fun _ : K ↦ n), ?_⟩
  intro V _ _ f hf
  have low := centered_budget H hf (k := 0) (Q := 1) (by simp)
  rw [Nat.sub_zero] at low
  let h := fun X ↦ 1 - atZero (basis p (f X - f ∅))
  refine ⟨h, degree_of_low ?_, ?_, ?_⟩
  · exact ((Low.const 1).sub low).congr fun X _ ↦ by simp [h]
  · simp [h, atZero_basis]
  intro X hx
  simp [h, atZero_basis, sub_eq_zero, hx]

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Marks protecting a separately additive value on set lattices -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

/-- In each coordinate, sum the values obtained on singleton inputs. -/
def SeparateSum {I V K : Type} [DecidableEq I] [AddCommGroup K]
    (T : (I → Finset V) → K) : Prop :=
  ∀ X i, T X = ∑ v ∈ X i, T (Function.update X i {v})

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Mixed differences of bounded-degree Boolean functions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]

def alternating (J : Finset I) (g : Finset I → K) : K :=
  ∑ A ∈ J.powerset, (-1 : ℤ)^A.card • g A

/-- Difference by removing a selection of slots from a common anchor. -/
def sieve (f : Finset V → K) (J : Finset I) (B : Finset V) (D : I → Finset V) : K :=
  alternating J (fun A => f (B \ A.biUnion D))

def Apart (J : Finset I) (D : I → Finset V) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j)

def top [Fintype I] (f : Finset V → K) (D : I → Finset V) : K :=
  sieve f univ (univ.biUnion D) D

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Alternating sums keep precisely the monomials meeting every slot -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]
variable {d : ℕ} {f : Finset V → K} {B : Finset V} {J : Finset I} {D : I → Finset V}

omit [DecidableEq I] in
theorem alternating_congr {a b : Finset I → K}
    (h : ∀ A ⊆ J, a A = b A) : alternating J a = alternating J b :=
  sum_congr rfl fun A ha => congrArg _ (h A (mem_powerset.mp ha))

theorem alternating_cancel {i : I} (hi : i ∈ J) (g : Finset I → K)
    (h : ∀ A ⊆ J.erase i, g (insert i A) = g A) : alternating J g = 0 := by
  unfold alternating
  rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun A ha => ?_
  have h' := mem_powerset.mp ha
  have hn : i ∉ A := fun h => (notMem_erase _ _) (h' h)
  rw [card_insert_of_notMem hn, pow_succ, mul_neg_one, neg_smul, h A h', add_neg_cancel]

omit [DecidableEq I] in
theorem alternating_single (g : Finset I → K)
    (h : ∀ A ⊆ J, A.Nonempty → g A = 0) : alternating J g = g ∅ := by
  unfold alternating
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  intro A hA ha
  rw [h A (mem_powerset.mp hA) (nonempty_iff_ne_empty.mpr ha), smul_zero]

def Hits (J : Finset I) (D : I → Finset V) (S : Finset V) : Prop :=
  ∀ i ∈ J, ∃ v ∈ S, v ∈ D i

theorem sift (w : Finset V → K) (J : Finset I) (B : Finset V) (D : I → Finset V) :
    sieve (evaluate w) J B D =
      ∑ S ∈ B.powerset, if Hits J D S then w S else 0 := by
  let a (A : Finset I) (S : Finset V) := if Disjoint S (A.biUnion D) then w S else 0
  have eval (A : Finset I) : evaluate w (B \ A.biUnion D) = ∑ S ∈ B.powerset, a A S := by
    have he : B.powerset.filter (fun S => Disjoint S (A.biUnion D)) =
        (B \ A.biUnion D).powerset := by
      ext S
      simp [subset_sdiff]
    simp only [evaluate, a, ← sum_filter, he]
  unfold sieve
  rw [alternating]
  simp only [eval, Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  change alternating J (fun A => a A S) = _
  split
  next hh =>
    rw [alternating_single]
    · simp [a]
    intro A ha hne
    obtain ⟨i, hi⟩ := hne
    obtain ⟨v, hv, hvi⟩ := hh i (ha hi)
    exact ite_eq_right fun h => disjoint_left.mp h hv (mem_biUnion.mpr ⟨i,hi,hvi⟩)
  next hh =>
    unfold Hits at hh
    push Not at hh
    obtain ⟨i, hi, h⟩ := hh
    have hd : Disjoint S (D i) := disjoint_left.mpr h
    exact alternating_cancel hi _ fun A _ => by simp [a, hd]

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # A surviving term of top degree uses precisely one element of each slot -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]
variable {d : ℕ} {f : Finset V → K} {B : Finset V} {J : Finset I} {D : I → Finset V}

omit [DecidableEq V] [DecidableEq I] in
theorem Hits.choose' {S : Finset V} (h : Hits J D S) (ha : Apart J D) :
    ∃ g : ↥J → V, Function.Injective g ∧ ∀ i, g i ∈ S ∧ g i ∈ D i.val := by
  choose g hg hg' using fun i : ↥J => h i.val i.property
  refine ⟨g, ?_, fun i => ⟨hg i, hg' i⟩⟩
  intro i j e
  by_contra hn
  have hd := ha _ i.property _ j.property (fun he => hn (Subtype.ext he))
  exact disjoint_left.mp hd (hg' i) (e.symm ▸ hg' j)

omit [DecidableEq I] in
theorem Hits.count {S : Finset V} (h : Hits J D S) (ha : Apart J D) :
    J.card ≤ S.card ∧ (S.card ≤ J.card →
      S ⊆ J.biUnion D ∧ ∀ i ∈ J, ∃ v, S ∩ D i = {v}) := by
  obtain ⟨g, hg, hr⟩ := h.choose' ha
  have hs : univ.image g ⊆ S := image_subset_iff.mpr fun i _ => (hr i).1
  have hc : (univ.image g).card = J.card := by simp [card_image_of_injective _ hg]
  refine ⟨hc ▸ card_le_card hs, fun he => ?_⟩
  have hS := eq_of_subset_of_card_le hs (he.trans hc.ge)
  constructor
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hS.symm ▸ hv)
    exact mem_biUnion.mpr ⟨i.val, i.property, (hr i).2⟩
  intro i hi
  refine ⟨g ⟨i,hi⟩, ?_⟩
  apply Subset.antisymm
  · intro v hv
    obtain ⟨hvs, hvd⟩ := mem_inter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hS.symm ▸ hvs)
    by_cases h : j.val = i
    · exact mem_singleton.mpr (congrArg g (Subtype.ext h))
    exact False.elim (disjoint_left.mp (ha _ j.property _ hi h) (hr j).2 hvd)
  exact singleton_subset_iff.mpr (mem_inter.mpr (hr _))

theorem extraSlot :
    ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]
      {d : ℕ} {f : Finset V → K} {B : Finset V} {J : Finset I} {D : I → Finset V},
      Degree d f → d < J.card → Apart J D → sieve f J B D = 0 := by
  intro V I K _ _ _ d f B J D hf hd ha
  obtain ⟨w, hw, he⟩ := hf
  rw [funext he, sift]
  apply sum_eq_zero
  intro S _
  split
  next hh => exact hw S (hd.trans_le (hh.count ha).1)
  rfl

theorem anchorFree :
    ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
      {f : Finset V → K} {B : Finset V} {D : I → Finset V},
      Degree (Fintype.card I) f → Apart univ D → (∀ i, D i ⊆ B) →
      sieve f univ B D = top f D := by
  intro V I K _ _ _ _ f B D hf ha hB
  obtain ⟨w, hw, he⟩ := hf
  have hs : univ.biUnion D ⊆ B := biUnion_subset.mpr fun i _ => hB i
  rw [funext he, top, sift, sift]
  symm
  apply sum_subset (powerset_mono.mpr hs)
  intro S _ hn
  split
  next hh =>
    apply hw
    by_contra! he
    exact hn (mem_powerset.mpr ((hh.count ha).2 (by simpa using he)).1)
  rfl

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Separate additivity on the subslots of a disjoint domain -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]
variable {d : ℕ} {f : Finset V → K} {B : Finset V} {J : Finset I} {D : I → Finset V}

omit [DecidableEq V] [DecidableEq I] in
theorem Apart.mono {E : I → Finset V} (ha : Apart J D) (he : ∀ i, E i ⊆ D i) :
    Apart J E := fun i hi j hj hn => (ha i hi j hj hn).mono (he _) (he _)

omit [DecidableEq V] [DecidableEq I] in
theorem Hits.mono {E : I → Finset V} {S : Finset V}
    (h : Hits J E S) (he : ∀ i, E i ⊆ D i) : Hits J D S := by
  intro i hi
  obtain ⟨x,hx,he'⟩ := h i hi
  exact ⟨x,hx,he _ he'⟩

variable [Fintype I]

omit [DecidableEq I] in
private theorem hit_unique {S : Finset V} {v : I → V}
    (hv : ∀ i, S ∩ D i = {v i}) (X : I → Finset V) :
    Hits univ (fun j => D j ∩ X j) S ↔ ∀ i, v i ∈ X i := by
  constructor
  · intro h i
    obtain ⟨x,hx,hd⟩ := h i (mem_univ _)
    obtain ⟨hd,h'⟩ := mem_inter.mp hd
    have : x ∈ S ∩ D i := mem_inter.mpr ⟨hx,hd⟩
    rw [hv, mem_singleton] at this
    rwa [← this]
  intro h i _
  have hh : v i ∈ S ∩ D i := by simp [hv]
  exact ⟨v i, (mem_inter.mp hh).1, mem_inter.mpr ⟨(mem_inter.mp hh).2,h i⟩⟩

private theorem point_sum (v : I → V) (k : K) :
    SeparateSum (fun X => if ∀ j, v j ∈ X j then k else 0) := by
  intro X i
  by_cases hi : v i ∈ X i
  · rw [sum_eq_single_of_mem (v i) hi]
    · have h : (∀ j, v j ∈ Function.update X i {v i} j) ↔ (∀ j, v j ∈ X j) := by
        constructor <;> intro hh j
        · by_cases hj : j = i
          · exact hj.symm ▸ hi
          simpa [Function.update_of_ne hj] using hh j
        by_cases hj : j = i
        · simp [hj]
        simpa [Function.update_of_ne hj] using hh j
      simp only [h]
    intro b _ h
    exact ite_eq_right fun hh => h ((show v i = b by simpa using hh i).symm)
  rw [sum_eq_zero]
  · exact ite_eq_right fun h => hi (h i)
  intro b hb
  apply ite_eq_right
  intro hh
  have he : v i = b := by simpa using hh i
  exact hi (he.symm ▸ hb)

private theorem term_sum {w : Finset V → K} (ha : Apart univ D)
    (hw : OrderBound (Fintype.card I) w) (S : Finset V) :
    SeparateSum (fun X => if Hits univ (fun i => D i ∩ X i) S then w S else 0) := by
  by_cases h : Hits univ D S
  · by_cases hn : S.card ≤ Fintype.card I
    · have he := ((h.count ha).2 (by simpa using hn)).2
      choose v hv using fun i => he i (mem_univ i)
      intro X i
      simp only [hit_unique hv]
      exact point_sum v (w S) X i
    intro X i
    simp [hw S (lt_of_not_ge hn)]
  have hh (X : I → Finset V) : ¬ Hits univ (fun i => D i ∩ X i) S :=
    fun hn => h (hn.mono fun _ => inter_subset_left)
  intro X i
  simp [hh]

/-- The extension outside disjoint subslots only uses their intersections with the given domains. -/
theorem topAdditive :
    ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
      {f : Finset V → K} {D : I → Finset V}, Degree (Fintype.card I) f → Apart univ D →
      SeparateSum (fun X => top f (fun i => D i ∩ X i)) := by
  intro V I K _ _ _ _ f D hf ha X i
  obtain ⟨w, hw, he⟩ := hf
  have eqn (Y : I → Finset V) :
      top f (fun j => D j ∩ Y j) =
        ∑ S ∈ (univ.biUnion D).powerset,
          if Hits univ (fun j => D j ∩ Y j) S then w S else 0 := by
    have hh : ∀ j, D j ∩ Y j ⊆ univ.biUnion D := fun j =>
      inter_subset_left.trans (subset_biUnion_of_mem D (mem_univ j))
    rw [← anchorFree (show Degree (Fintype.card I) f from ⟨w,hw,he⟩)
      (ha.mono fun _ => inter_subset_left) hh, funext he, sift]
  simp only [eqn]
  rw [sum_comm (s := X i)]
  exact sum_congr rfl fun S _ => term_sum ha hw S X i

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Cumulative sums along a finite preorder -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

def cone {V : Type} (r : V → V → Prop) (D : Finset V) (v : V) : Finset V :=
  D.filter fun x ↦ r x v

def cell {V : Type} (r : V → V → Prop) (D : Finset V) (v : V) : Finset V :=
  D.filter fun x ↦ r x v ∧ r v x

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Detecting a nonzero cell sum by cumulative sums -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset Function
open scoped Classical

variable {V K : Type} {r : V → V → Prop} {D : Finset V} {x y : V}

theorem mem_cone : x ∈ cone r D y ↔ x ∈ D ∧ r x y := mem_filter

theorem mem_cell : x ∈ cell r D y ↔ x ∈ D ∧ r x y ∧ r y x := mem_filter

private theorem cone_mono (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (h : r x y) : cone r D x ⊆ cone r D y := by
  intro z hz
  obtain ⟨mem, le⟩ := mem_cone.mp hz
  exact mem_cone.mpr ⟨mem, trans le h⟩

/-- The fibers of the map to principal lower sets are exactly the cells,
even when the preorder does not distinguish all vertices. -/
private theorem cone_fiber [DecidableEq V] (refl : ∀ a, r a a)
    (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (hx : x ∈ cone r D y) :
    (cone r D y).filter (fun z ↦ cone r D z = cone r D x) = cell r D x := by
  obtain ⟨mem, le⟩ := mem_cone.mp hx
  ext z
  rw [mem_filter, mem_cell]
  constructor
  · rintro ⟨hz, eq⟩
    have zm := (mem_cone.mp hz).1
    have zx : z ∈ cone r D x := eq ▸ (mem_cone.mpr ⟨zm, refl z⟩ : z ∈ cone r D z)
    have xz : x ∈ cone r D z := eq.symm ▸ (mem_cone.mpr ⟨mem, refl x⟩ : x ∈ cone r D x)
    exact ⟨zm, (mem_cone.mp zx).2, (mem_cone.mp xz).2⟩
  · rintro ⟨zm, zx, xz⟩
    exact ⟨mem_cone.mpr ⟨zm, trans zx le⟩,
      Subset.antisymm (cone_mono trans zx) (cone_mono trans xz)⟩

/-- Choose a smallest lower set whose top cell has nonzero sum.
Every other cell in it sums to zero, so the whole lower set works. -/
private theorem detect_cone [DecidableEq V] [AddCommGroup K] (f : V → K)
    (refl : ∀ a, r a a) (trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (hx : x ∈ D) (nz : ∑ z ∈ cell r D x, f z ≠ 0) :
    ∃ y ∈ cone r D x, ∑ z ∈ cone r D y, f z ≠ 0 := by
  let A := (cone r D x).filter (fun v ↦ ∑ z ∈ cell r D v, f z ≠ 0)
  have start : x ∈ A := mem_filter.mpr ⟨mem_cone.mpr ⟨hx, refl x⟩, nz⟩
  obtain ⟨v, hv, least⟩ := A.exists_min_image (fun v ↦ (cone r D v).card) ⟨x, start⟩
  obtain ⟨vx, live⟩ := mem_filter.mp hv
  refine ⟨v, vx, ?_⟩
  have vv : v ∈ cone r D v := mem_cone.mpr ⟨(mem_cone.mp vx).1, refl v⟩
  have maps : ∀ w ∈ cone r D v, cone r D w ∈ (cone r D v).image (cone r D) :=
    fun _ hw ↦ mem_image_of_mem _ hw
  rw [← sum_fiberwise_of_maps_to maps, sum_eq_single_of_mem _ (maps v vv)]
  · rwa [cone_fiber refl trans vv]
  · intro S hS ne
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hS
    rw [cone_fiber refl trans hw]
    by_contra bad
    have sub : cone r D w ⊆ cone r D v := cone_mono trans (mem_cone.mp hw).2
    have small := card_lt_card (show cone r D w ⊂ cone r D v from
      ⟨sub, fun rev ↦ ne (Subset.antisymm sub rev)⟩)
    exact small.not_ge (least w (mem_filter.mpr
      ⟨cone_mono trans (mem_cone.mp vx).2 hw, bad⟩))

/-- Replace cells by lower sets one coordinate at a time, using the
current singleton evaluations as the weights for that coordinate. -/
theorem cumulative :
    ∀ {I V K : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [AddCommGroup K]
      (T : (I → Finset V) → K), SeparateSum T →
      ∀ (D : I → Finset V) (r : V → V → Prop),
        (∀ x, r x x) → (∀ ⦃x y z⦄, r x y → r y z → r x z) →
        ∀ u : I → V, (∀ i, u i ∈ D i) → T (fun i ↦ cell r (D i) (u i)) ≠ 0 →
        ∃ v : I → V, (∀ i, v i ∈ D i ∧ r (v i) (u i)) ∧ T (fun i ↦ cone r (D i) (v i)) ≠ 0 := by
  intro I V K _ _ _ _ T add D r refl trans u mem nz
  let mix := fun (F : Finset I) (v : I → V) i ↦
    if i ∈ F then cone r (D i) (v i) else cell r (D i) (u i)
  have partialSums : ∀ F : Finset I, ∃ v : I → V,
      (∀ i, v i ∈ cone r (D i) (u i)) ∧ T (mix F v) ≠ 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨u, fun i ↦ mem_cone.mpr ⟨mem i, refl _⟩, ?_⟩
      simpa [mix] using nz
    | @insert i F fresh ih =>
      obtain ⟨v, inside, live⟩ := ih
      have orig : mix F v i = cell r (D i) (u i) := by simp [mix, fresh]
      rw [add _ i, orig] at live
      obtain ⟨w, hw, nonzero⟩ := detect_cone _ refl trans (mem i) live
      refine ⟨update v i w, ?_, ?_⟩
      · intro j
        by_cases eq : j = i
        · subst j
          rwa [update_self]
        · rw [update_of_ne eq]
          exact inside j
      · have eq : mix (insert i F) (update v i w) =
            update (mix F v) i (cone r (D i) w) := by
          funext j
          by_cases same : j = i
          · subst j
            simp [mix]
          · simp [mix, same]
        rw [eq, add _ i]
        simpa using nonzero
  obtain ⟨v, inside, live⟩ := partialSums univ
  exact ⟨v, fun i ↦ mem_cone.mp (inside i), by simpa [mix] using live⟩

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Combining two reward scales under vertex deletion -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V : Type}

structure Reward [DecidableEq V] (L : Finset (Finset V)) (F : Finset V → ℚ) : Prop where
  empty : ∅ ∈ L
  union : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∪ Y ∈ L
  inter : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∩ Y ∈ L
  zero : F ∅ = 0
  sup : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → F X + F Y ≤ F (X ∩ Y) + F (X ∪ Y)

def Large (L : Finset (Finset V)) (F : Finset V → ℚ) (e : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card < e → ∃ S ∈ L, Disjoint S Z ∧ 0 < F S

def delete [DecidableEq V] (L : Finset (Finset V)) (P : Finset V) :=
  L.filter fun S ↦ Disjoint S P

def charge [DecidableEq V] (F : Finset V → ℚ) (c : ℚ) (S : Finset V) :=
  if S = ∅ then 0 else F S - c

def scaleSize (e u r : ℕ) := (u + 1) * e + 2 * r

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Reward amplification after two rounds of deletions

The scale from the real-valued transversal theorem is attained on a member
of its minimizing deletion, so the scale of a rational reward is rational.
-/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset GroupOptimization.Positive GroupOptimization.Positive.Local

variable {V : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}

@[simp] theorem mem_delete {S P : Finset V} :
    S ∈ delete L P ↔ S ∈ L ∧ Disjoint S P := mem_filter

theorem Reward.restrict (h : Reward L F) (P : Finset V) : Reward (delete L P) F where
  empty := mem_delete.mpr ⟨h.empty, by simp⟩
  union _ _ hx hy := by
    obtain ⟨hX, dx⟩ := mem_delete.mp hx
    obtain ⟨hY, dy⟩ := mem_delete.mp hy
    exact mem_delete.mpr ⟨h.union hX hY, disjoint_union_left.mpr ⟨dx, dy⟩⟩
  inter _ _ hx hy := mem_delete.mpr ⟨h.inter (mem_delete.mp hx).1 (mem_delete.mp hy).1,
    Disjoint.mono_left inter_subset_left (mem_delete.mp hx).2⟩
  zero := h.zero
  sup _ _ hx hy := h.sup (mem_delete.mp hx).1 (mem_delete.mp hy).1

theorem Reward.charged (h : Reward L F) {c : ℚ} (hc : 0 ≤ c) : Reward L (charge F c) where
  empty := h.empty
  union := h.union
  inter := h.inter
  zero := by simp [charge]
  sup X Y hx hy := by
    by_cases ex : X = ∅
    · simp [ex]
    by_cases ey : Y = ∅
    · simp [ey, add_comm]
    have eu : X ∪ Y ≠ ∅ := fun he ↦ ex (union_eq_empty.mp he).1
    have hs := h.sup hx hy
    simp only [charge, ex, ey, eu, ↓reduceIte]
    split
    · next hi =>
        rw [hi, h.zero] at hs
        linarith
    · linarith

omit [DecidableEq V] in
theorem Large.mono {a b : ℕ} (h : Large L F b) (hab : a ≤ b) : Large L F a :=
  fun Z hz ↦ h Z (hz.trans_le hab)

theorem Large.restrict {a b : ℕ} (h : Large L F b) {P : Finset V}
    (hp : a + P.card ≤ b) : Large (delete L P) F a := by
  intro Q hq
  obtain ⟨X, hx, hd, hf⟩ := h (Q ∪ P) ((card_union_le Q P).trans_lt (by omega))
  obtain ⟨dq, dp⟩ := disjoint_union_right.mp hd
  exact ⟨X, mem_delete.mpr ⟨hx, dp⟩, dq, hf⟩

private theorem hard_cast {a : ℕ} (ha : 0 < a) (P : Finset V) :
    Hard (avoid (minima L (fun S ↦ (F S : ℝ))) P) (a - 1) ↔ Large (delete L P) F a := by
  rw [hard_iff_positive]
  constructor
  · intro h Q hq
    obtain ⟨X, hx, hf, hd⟩ := h Q (by omega)
    exact ⟨X, hx, hd, by exact_mod_cast hf⟩
  intro h Q hq
  obtain ⟨X, hx, hd, hf⟩ := h Q (by omega)
  exact ⟨X, hx, by exact_mod_cast hf, hd⟩

/-- The first deletion provides a bounded reward scale. After any small
deletion of the original family, even a multiple of this scale can be charged
while keeping the transversal number above the deletion budget. -/
theorem scaleHit :
    ∀ {V : Type} [DecidableEq V] [Fintype V] {L : Finset (Finset V)} {F : Finset V → ℚ}
      {e u r : ℕ}, Reward L F → 0 < e → Large L F (scaleSize e u r) →
      ∃ (Z : Finset V) (M : ℚ), 0 < M ∧ Reward (delete L Z) F ∧ Large (delete L Z) F e ∧
        (∀ S ∈ delete L Z, F S ≤ M) ∧ ∀ P : Finset V, P.card ≤ r →
          Reward (delete L P) (charge F (u*M)) ∧ Large (delete L P) (charge F (u*M)) (r+1) := by
  intro V _ _ L F e u r h he hl
  unfold scaleSize at hl
  have he' : e ≤ (u + 1) * e := by rw [Nat.succ_mul]; omega
  let G := fun X ↦ (F X : ℝ)
  have hG : RewardSupermodular L G := by
    intro X Y hx hy
    dsimp only [G]
    exact_mod_cast h.sup hx hy
  have h0 : G ∅ = 0 := by simp [G, h.zero]
  have hard : Hard (minima L G) (e - 1) := by
    have hdel : Large (delete L ∅) F e := hl.restrict (by simp; omega)
    simpa [avoid, G] using (hard_cast he ∅).mpr hdel
  obtain ⟨R, hr⟩ := exists_scale h.empty hard
  obtain ⟨Z, hz, bound⟩ := hr.attained
  obtain ⟨A, ha, hA⟩ := hr.lower Z hz
  have eq : (F A : ℝ) = R := (bound A ha).antisymm hA
  have pos : 0 < F A := by exact_mod_cast eq.symm ▸ hr.pos
  refine ⟨Z, F A, pos, h.restrict Z, (hard_cast he Z).mp hz, ?_, ?_⟩
  · intro S hs
    have hs' : (F S : ℝ) ≤ F A := (bound S hs).trans_eq eq.symm
    exact_mod_cast hs'
  intro P hp
  refine ⟨(h.restrict P).charged (mul_nonneg (Nat.cast_nonneg _) pos.le), ?_⟩
  intro Q hq
  have hdel : Large (delete L (P ∪ Q)) F ((u + 1) * e) :=
    hl.restrict (by have := card_union_le P Q; omega)
  obtain ⟨X, hx, hh⟩ := hr.high ⟨h.union, h.inter⟩ h.empty hG h0 he (k := u+1)
    ((hard_cast (by omega : 0 < (u+1)*e) (P ∪ Q)).mpr hdel)
  obtain ⟨hxL, hd⟩ := mem_avoid.mp hx
  obtain ⟨dp, dq⟩ := disjoint_union_right.mp hd
  have gt : (u : ℚ) * F A < F X := by
    rw [← eq] at hh
    have lb : ((u : ℚ) + 1) * F A ≤ F X := by
      dsimp only [G] at hh
      exact_mod_cast hh
    linarith
  have ne : X ≠ ∅ := by
    intro heq
    rw [heq, h.zero] at gt
    exact gt.not_ge (mul_nonneg (Nat.cast_nonneg _) pos.le)
  exact ⟨X, mem_delete.mpr ⟨hxL, dp⟩, dq, by simpa [charge, ne] using sub_pos.mpr gt⟩

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Individually removable blocks in a set lattice -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

structure Tile (V I : Type) where
  common : Finset V
  slots : I → Finset V

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]

def Tile.cut (t : Tile V I) (A : Finset I) : Finset V :=
  t.common ∪ A.biUnion t.slots

def Tile.whole (t : Tile V I) : Finset V := t.cut univ

structure Tile.Good (t : Tile V I) (B : Finset V) (f : Finset V → K) : Prop where
  sub : t.whole ⊆ B
  apart : Apart univ t.slots
  free : ∀ i, Disjoint t.common (t.slots i)
  active : top f t.slots ≠ 0

/-- The cut of the empty selection removes the common part only. -/
def Tile.Offers (t : Tile V I) (L : Finset (Finset V)) (F : Finset V → ℚ)
    (B : Finset V) (z : ℚ) : Prop :=
  ∀ A, B \ t.cut A ∈ L ∧ z ≤ F (B \ t.cut A)

/-- Simultaneous deletion estimates will follow from the individual estimates. -/
structure Stock (L : Finset (Finset V)) (F : Finset V → ℚ)
    (f : Finset V → K) (g : Finset V → G) (B : Finset V) (t : J → Tile V I) (z : ℚ) : Prop where
  mem : B ∈ L
  primary : f B = f ∅
  second : g B = g ∅
  value : z ≤ F B
  split : ∀ i j, i ≠ j → Disjoint (t i).whole (t j).whole
  good : ∀ i, (t i).Good B f
  offers : ∀ i, (t i).Offers L F B z

def Tile.trim (t : Tile V I) (S : Finset V) : Tile V I :=
  ⟨t.common \ S, fun i => t.slots i \ S⟩

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Restricting blocks to a new part of the ground set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}

omit [DecidableEq I] in
theorem Tile.cut_sub (t : Tile V I) (A : Finset I) : t.cut A ⊆ t.whole := by
  exact union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ (subset_univ _))

omit [DecidableEq I] [Fintype I] in
@[simp] theorem Tile.cut_empty (t : Tile V I) : t.cut ∅ = t.common := by simp [cut]

omit [DecidableEq I] [Fintype I] in
@[simp] theorem Tile.cut_singleton (t : Tile V I) (i : I) :
    t.cut {i} = t.common ∪ t.slots i := by simp [cut]

omit [DecidableEq I] in
theorem Tile.Good.slot_sub (h : t.Good B f) (i : I) : t.slots i ⊆ B :=
  (subset_biUnion_of_mem t.slots (mem_univ i)).trans (subset_union_right.trans h.sub)

omit [DecidableEq I] [Fintype I] in
theorem union_restrict (D : I → Finset V) (A : Finset I) (B : Finset V) :
    (A.biUnion fun i => D i \ B) = A.biUnion D \ B := by
  ext x
  simp only [mem_biUnion, mem_sdiff]
  grind

omit [DecidableEq I] [Fintype I] in
theorem Tile.trim_cut (t : Tile V I) (B : Finset V) (A : Finset I) :
    (t.trim B).cut A = t.cut A \ B := by
  simp only [cut, trim, union_restrict, union_sdiff_distrib]

omit [DecidableEq I] in
theorem Tile.trim_whole (t : Tile V I) (B : Finset V) :
    (t.trim B).whole = t.whole \ B := t.trim_cut B univ

/-- Fixing the bits of B permits removing those bits from a new active block. -/
theorem tileTransfer :
    ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
      {B S : Finset V} {f : Finset V → K} {t : Tile V I},
      Degree (Fintype.card I) f → t.Good S (fun X => f (B ∪ X)) →
      (t.trim B).Good (B ∪ S) f := by
  intro V I K _ _ _ _ B S f t hf ht
  have ha : Apart univ (t.trim B).slots :=
    ht.apart.mono (fun _ => sdiff_subset)
  have hsub (i : I) : (t.trim B).slots i ⊆ B ∪ univ.biUnion t.slots :=
    sdiff_subset.trans ((subset_biUnion_of_mem t.slots (mem_univ i)).trans subset_union_right)
  refine ⟨by rw [Tile.trim_whole]; exact sdiff_subset.trans (ht.sub.trans subset_union_right),
    ha, fun i => (ht.free i).mono sdiff_subset sdiff_subset, ?_⟩
  have h : top (fun X => f (B ∪ X)) t.slots = top f (t.trim B).slots := by
    rw [← anchorFree hf ha hsub, top]
    apply alternating_congr
    intro A _
    exact congrArg f (by
      simp only [Tile.trim, union_restrict]
      ext x
      simp only [mem_union, mem_sdiff, mem_biUnion]
      grind)
  rw [← h]
  exact ht.active

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Membership profiles of minimal positive sets -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V : Type} [DecidableEq V]

/-- The inclusion-minimal positive members. -/
def rows (L : Finset (Finset V)) (F : Finset V → ℚ) :=
  L.filter fun X ↦ 0 < F X ∧ ∀ Y ∈ L, Y ⊂ X → F Y ≤ 0

def sky (R : Finset (Finset V)) := R.biUnion id

/-- Every row containing `x` contains `y`. -/
def higher (R : Finset (Finset V)) (x y : V) := ∀ S ∈ R, x ∈ S → y ∈ S

def Up (R : Finset (Finset V)) (A : Finset V) :=
  A ⊆ sky R ∧ ∀ x ∈ A, ∀ y, higher R x y → y ∈ A

def outside (R : Finset (Finset V)) (v : V) := sky (R.filter (v ∉ ·))

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Unions of rows and the lattice of upward closed sets -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V : Type} [DecidableEq V] {L R T : Finset (Finset V)} {F : Finset V → ℚ}
  {A B S : Finset V} {x y z v : V}

theorem mem_rows :
    S ∈ rows L F ↔ S ∈ L ∧ 0 < F S ∧ ∀ Y ∈ L, Y ⊂ S → F Y ≤ 0 := mem_filter

theorem rows_subset : rows L F ⊆ L := filter_subset _ _

theorem exists_row (hx : S ∈ L) (hf : 0 < F S) : ∃ X ∈ rows L F, X ⊆ S := by
  let C := L.filter fun Y ↦ Y ⊆ S ∧ 0 < F Y
  obtain ⟨X, hX, minX⟩ := C.exists_min_image card
    ⟨S, mem_filter.mpr ⟨hx, Subset.rfl, hf⟩⟩
  obtain ⟨hm, hs, hp⟩ := mem_filter.mp hX
  refine ⟨X, mem_rows.mpr ⟨hm, hp, ?_⟩, hs⟩
  intro Y hy hys
  exact le_of_not_gt fun h ↦ (card_lt_card hys).not_ge
    (minX Y (mem_filter.mpr ⟨hy, hys.1.trans hs, h⟩))

@[simp] theorem mem_sky : x ∈ sky R ↔ ∃ S ∈ R, x ∈ S := by simp [sky]

@[simp] theorem mem_outside : x ∈ outside R v ↔ ¬ higher R x v := by
  constructor
  · intro h p
    obtain ⟨S, hs, hx⟩ := mem_sky.mp h
    obtain ⟨hr, hv⟩ := mem_filter.mp hs
    exact hv (p S hr hx)
  intro h
  by_contra hn
  apply h
  intro S hs hx
  by_contra hv
  exact hn (mem_sky.mpr ⟨S, mem_filter.mpr ⟨hs, hv⟩, hx⟩)

omit [DecidableEq V] in
theorem higher.refl (R : Finset (Finset V)) (x : V) : higher R x x := fun _ _ h ↦ h

omit [DecidableEq V] in
theorem higher.trans (h : higher R x y) (k : higher R y z) : higher R x z :=
  fun S hs hx ↦ k S hs (h S hs hx)

theorem Up.union (h : Up R A) (k : Up R B) : Up R (A ∪ B) := by
  refine ⟨union_subset h.1 k.1, fun x hx y p ↦ mem_union.mpr ?_⟩
  exact (mem_union.mp hx).imp (fun ha ↦ h.2 x ha y p) (fun hb ↦ k.2 x hb y p)

theorem Up.inter (h : Up R A) (k : Up R B) : Up R (A ∩ B) := by
  refine ⟨inter_subset_left.trans h.1, fun x hx y p ↦ mem_inter.mpr ?_⟩
  exact ⟨h.2 x (mem_inter.mp hx).1 y p, k.2 x (mem_inter.mp hx).2 y p⟩

theorem up_of_mem (h : S ∈ R) : Up R S :=
  ⟨fun _ hx ↦ mem_sky.mpr ⟨_, h, hx⟩, fun _ hx _ p ↦ p _ h hx⟩

theorem up_union (h : T ⊆ R) : Up R (sky T) := by
  constructor
  · intro x hx
    obtain ⟨S, hs, hxs⟩ := mem_sky.mp hx
    exact (up_of_mem (h hs)).1 hxs
  intro x hx y p
  obtain ⟨S, hs, hxs⟩ := mem_sky.mp hx
  exact mem_sky.mpr ⟨S, hs, p S (h hs) hxs⟩

theorem up_sky (R : Finset (Finset V)) : Up R (sky R) := up_union Subset.rfl

theorem Reward.sky_mem (h : Reward L F) (ht : T ⊆ L) : sky T ∈ L := by
  induction T using Finset.induction_on with
  | empty => simpa [sky] using h.empty
  | @insert X T _ ih =>
    obtain ⟨hx, ht⟩ := insert_subset_iff.mp ht
    simpa only [sky, biUnion_insert, id_eq] using h.union hx (ih ht)

/-- The least lattice member containing a point of an upset stays inside the upset. -/
theorem Reward.up_mem_of_subset (h : Reward L F) (hr : R ⊆ L) (ha : Up R A) : A ∈ L := by
  let C := L.filter (· ⊆ A)
  have eq : sky C = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨S, hs, hxs⟩ := mem_sky.mp hx
      exact (mem_filter.mp hs).2 hxs
    intro hx
    obtain ⟨S, hs, hxs⟩ := mem_sky.mp (ha.1 hx)
    let D := L.filter (x ∈ ·)
    obtain ⟨X, hm, least⟩ := D.exists_min_image card ⟨S, mem_filter.mpr ⟨hr hs, hxs⟩⟩
    obtain ⟨hl, hX⟩ := mem_filter.mp hm
    refine mem_sky.mpr ⟨X, mem_filter.mpr ⟨hl, ?_⟩, hX⟩
    intro y hy
    apply ha.2 x hx y
    intro Y hY hxy
    have heq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left
      (least _ (mem_filter.mpr ⟨h.inter hl (hr hY), mem_inter.mpr ⟨hX, hxy⟩⟩))
    exact inter_eq_left.mp heq hy
  exact eq ▸ h.sky_mem (show C ⊆ L from filter_subset _ _)

theorem Reward.up_mem (h : Reward L F) (ha : Up (rows L F) A) : A ∈ L :=
  h.up_mem_of_subset rows_subset ha

/-- Every enlarging row has strictly positive marginal reward. -/
theorem Reward.row_gain (h : Reward L F) (ha : A ∈ L) (hs : S ∈ rows L F)
    (hne : ¬ S ⊆ A) : F A < F (S ∪ A) := by
  obtain ⟨hl, hp, hmin⟩ := mem_rows.mp hs
  have hlt : S ∩ A ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun he ↦ hne (inter_eq_left.mp he)⟩
  have hdiff := (hmin _ (h.inter hl ha) hlt).trans_lt hp
  exact lt_of_add_lt_add_left ((add_lt_add_left hdiff (F A)).trans_le (h.sup hl ha))

theorem Reward.row_union (h : Reward L F) (ht : T ⊆ rows L F) :
    Up (rows L F) (sky T) ∧ sky T ∈ L ∧ 0 ≤ F (sky T) := by
  refine ⟨up_union ht, h.up_mem (up_union ht), ?_⟩
  induction T using Finset.induction_on with
  | empty => simp [sky, h.zero]
  | @insert X T _ ih =>
    obtain ⟨hx, ht⟩ := insert_subset_iff.mp ht
    rw [show sky (insert X T) = X ∪ sky T from biUnion_insert]
    by_cases hx' : X ⊆ sky T
    · rw [union_eq_right.mpr hx']
      exact ih ht
    exact (ih ht).trans (h.row_gain (h.up_mem (up_union ht)) hx hx').le

theorem Reward.sky (h : Reward L F) :
    Up (rows L F) (sky (rows L F)) ∧ sky (rows L F) ∈ L ∧ 0 ≤ F (sky (rows L F)) :=
  h.row_union Subset.rfl

theorem Reward.outside (h : Reward L F) (v : V) :
    Up (rows L F) (outside (rows L F) v) ∧ outside (rows L F) v ∈ L ∧
      0 ≤ F (outside (rows L F) v) :=
  h.row_union (filter_subset _ _)

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Bounded-degree tests on a lattice with many positive sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]

/-- The primary test has a fixed, different value on positives passing the secondary test. -/
structure FixedOn (L : Finset (Finset V)) (F : Finset V → ℚ)
    (f : Finset V → K) (g : Finset V → G) (a : K) : Prop where
  diff : f ∅ ≠ a
  rule : ∀ X ∈ L, 0 < F X → g X = g ∅ → f X = a

def Escape (K G : Type) [AddCommGroup K] [AddCommGroup G] (d e : ℕ) : Prop :=
  ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {F : Finset V → ℚ}
    {f : Finset V → K} {g : Finset V → G} {a : K},
    Reward L F → Degree d f → Degree e g → FixedOn L F f g a → ¬ Large L F n

def Supply (K G : Type) [AddCommGroup K] [AddCommGroup G] (d e m : ℕ) : Prop :=
  ∃ n C : ℕ, 0 < n ∧ ∀ {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
    {f : Finset V → K} {g : Finset V → G} {a : K},
    Reward L F → 0 < M → (∀ S ∈ L, F S ≤ M) →
    Degree d f → Degree e g → FixedOn L F f g a → Large L F n →
    ∃ (B : Finset V) (t : Fin m → Tile V (Fin d)), Stock L F f g B t (-(C:ℚ)*M)

def PositiveReturn (G : Type) [AddCommGroup G] (e : ℕ) : Prop :=
  ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {g : Finset V → G},
    Reward L F → Degree e g → Large L F n →
    ∃ X ∈ L, 0 < F X ∧ g X = g ∅

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Restricting to a minimum scale and fixing the bits of its anchor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}
variable {d e m C : ℕ} {a : K} {Z P : Finset V} {b : ℚ}
  {T : Fin m → Tile V (Fin d)}

omit [AddCommGroup G] in
theorem Stock.lower {z z' : ℚ} (h : Stock L F f g B T z) (hz : z' ≤ z) :
    Stock L F f g B T z' :=
  ⟨h.mem,h.primary,h.second,hz.trans h.value,h.split,h.good,
    fun i A => ⟨(h.offers i A).1, hz.trans (h.offers i A).2⟩⟩

theorem charge_le (h : Reward L F) (hb : 0 ≤ b) (X : Finset V) : charge F b X ≤ F X := by
  unfold charge
  split
  next he => rw [he, h.zero]
  exact sub_le_self _ hb

theorem charge_above {X : Finset V} (h : 0 < charge F b X) : b < F X := by
  unfold charge at h
  split at h
  · exact (lt_irrefl _ h).elim
  exact sub_pos.mp h

theorem Degree.fixed [Fintype V] (hf : Degree d f) (B : Finset V) :
    Degree d (fun X => f (B ∪ X)) := by
  apply substitution hf
  intro v
  exact ⟨{v}, by simp, fun X Y h => by simp [h v (mem_singleton_self _)]⟩

theorem inside_delete (h : Reward L F) (hb : B ∈ delete L Z) (hs : S ∈ L) :
    B ∩ S ∈ delete L Z := mem_delete.mpr
  ⟨h.inter (mem_delete.mp hb).1 hs, (mem_delete.mp hb).2.mono_left inter_subset_left⟩

omit [AddCommGroup G] in
theorem Stock.shift (h : Stock (delete L Z) F f g B T (M-b))
    (hr : Reward L F) (hM : ∀ S ∈ delete L Z, F S ≤ M)
    (ha : FixedOn L F f g a) (P : Finset V) :
    FixedOn (delete L P) (charge F b) (fun X => f (B ∪ X)) (fun X => g (B ∪ X)) a := by
  constructor
  · simpa [h.primary] using ha.diff
  intro X hx hpos hg
  have hm := (mem_delete.mp hx).1
  apply ha.rule _ (hr.union (mem_delete.mp h.mem).1 hm)
  · have hu := hr.sup (mem_delete.mp h.mem).1 hm
    have hi := hM _ (inside_delete hr h.mem hm)
    linarith [charge_above hpos, h.value]
  simpa [h.second] using hg

omit [AddCommGroup K] [AddCommGroup G] in
theorem FixedOn.restrict (h : FixedOn L F f g a) (P : Finset V) :
    FixedOn (delete L P) F f g a :=
  ⟨h.diff, fun X hx => h.rule X (mem_delete.mp hx).1⟩

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Adjoining the new block to the old family -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}
variable {d e m C : ℕ} {a : K} {Z P : Finset V} {b : ℚ}
  {T : Fin m → Tile V (Fin d)}
variable {R z w : ℚ} {U : Fin 1 → Tile V (Fin d)}

theorem Reward.glue (hr : Reward L F) (hR : ∀ A ∈ L, F A ≤ R)
    (hB : B ∈ L) (hS : S ∈ L) (hb : z ≤ F B) (hs : w ≤ F S) :
    z + w - R ≤ F (B ∪ S) := by
  linarith [hr.sup hB hS, hR _ (hr.inter hB hS)]

omit [DecidableEq I] in
theorem Tile.Good.enlarge (h : t.Good B f) (he : B ⊆ S) : t.Good S f :=
  ⟨h.sub.trans he, h.apart, h.free, h.active⟩

omit [DecidableEq I] in
theorem Tile.Offers.raise (h : t.Offers L F B z) (hr : Reward L F)
    (hR : ∀ A ∈ L, F A ≤ R) (hS : S ∈ L) (hs : w ≤ F S)
    (hd : Disjoint t.whole S) : t.Offers L F (B ∪ S) (z+w-R) := by
  intro A
  obtain ⟨hm,hv⟩ := h A
  have he : (B ∪ S) \ t.cut A = (B \ t.cut A) ∪ S := by
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (hd.mono_left (t.cut_sub A)).symm]
  rw [he]
  exact ⟨hr.union hm hS, hr.glue hR hm hS hv hs⟩

omit [DecidableEq I] [Fintype I] in
theorem Tile.Offers.afterTrim (h : t.Offers L F S w) (hr : Reward L F)
    (hR : ∀ A ∈ L, F A ≤ R) (hB : B ∈ L) (hb : z ≤ F B) :
    (t.trim B).Offers L F (B ∪ S) (z+w-R) := by
  intro A
  obtain ⟨hm,hv⟩ := h A
  have he : (B ∪ S) \ (t.trim B).cut A = B ∪ (S \ t.cut A) := by
    rw [Tile.trim_cut]
    ext x
    simp only [mem_union, mem_sdiff]
    grind
  rw [he]
  exact ⟨hr.union hB hm, hr.glue hR hB hm hb hv⟩

omit [AddCommGroup G] in
theorem Stock.extend (old : Stock L F f g B T z)
    (next : Stock L F (fun X => f (B ∪ X)) (fun X => g (B ∪ X)) S U w)
    (hr : Reward L F) (hR : ∀ A ∈ L, F A ≤ R) (hf : Degree d f)
    (hd : ∀ i, Disjoint (T i).whole S) :
    ∃ T' : Fin (m+1) → Tile V (Fin d), Stock L F f g (B ∪ S) T' (z+w-R) := by
  let u := (U 0).trim B
  have hh : ∀ i, Disjoint (T i).whole u.whole := by
    intro i
    dsimp only [u]
    rw [Tile.trim_whole]
    exact (hd i).mono_right (sdiff_subset.trans (next.good _).sub)
  refine ⟨Fin.cons u T, hr.union old.mem next.mem, ?_, ?_,
    hr.glue hR old.mem next.mem old.value next.value, ?_, ?_, ?_⟩
  · simpa [old.primary] using next.primary
  · simpa [old.second] using next.second
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp
    · exact fun _ => (hh _).symm
    · exact hh _
    exact old.split _ _
  · intro i
    cases i using Fin.cases
    · simp only [Fin.cons_zero]
      exact tileTransfer (by simpa using hf : Degree (Fintype.card (Fin d)) f) (next.good 0)
    · simp only [Fin.cons_succ]
      exact (old.good _).enlarge subset_union_left
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]
    exact (next.offers 0).afterTrim hr hR old.mem old.value
  simp only [Fin.cons_succ]
  exact (old.offers _).raise hr hR next.mem next.value (hd _)

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Lifting positive returns through coprime factors -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

def CoprimeEscape : Prop :=
  ∀ {K G : Type} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
    {p q d e : ℕ}, p.Coprime q → (∀ x : K, p • x = 0) → (∀ x : G, q • x = 0) →
    PositiveReturn G e → Escape K G d e

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Positive returns for finite abelian groups by induction on an annihilator -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V G K H : Type} [AddCommGroup G] [AddCommGroup K] [AddCommGroup H]
  {e p q n : ℕ}

theorem Degree.map {g : Finset V → G} (deg : Degree e g) (f : G →+ K) :
    Degree e (fun S ↦ f (g S)) := by
  obtain ⟨w, bound, law⟩ := deg
  refine ⟨fun T ↦ f (w T), fun T h ↦ by simp [bound T h], ?_⟩
  intro S
  simp [law, evaluate, map_sum]

/-- Failure of a joint return forces the prime-field detector to equal
one on every positive member on which the secondary component returns. -/
private theorem combine_return [Fintype K] [Fintype H] [Fact p.Prime]
    (bit : PrimeBit) (escape : CoprimeEscape)
    (a : G →+ K) (b : G →+ H)
    (both : ∀ x y, a x = a y → b x = b y → x = y)
    (co : p.Coprime q) (left : ∀ x : K, (p ^ n) • x = 0)
    (right : ∀ x : H, q • x = 0) (ret : PositiveReturn H e) :
    PositiveReturn G e := by
  obtain ⟨d, detect⟩ := bit K left e
  have field : ∀ x : ZMod p, p • x = 0 := by
    intro x
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨N, rule⟩ := escape (d := d) co field right ret
  refine ⟨N, ?_⟩
  intro V _ _ L F g reward deg large
  obtain ⟨h, dh, start, change⟩ := detect (deg.map a)
  by_contra absent
  refine rule reward dh (deg.map b) (a := 1) ⟨?_, ?_⟩ large
  · rw [start]
    exact zero_ne_one
  · intro X member pos same
    exact change X (fun eq ↦ absent ⟨X, member, pos, both _ _ eq same⟩)

private theorem range_killed (kill : ∀ x : G, (p * q) • x = 0) :
    ∀ x : (nsmulAddMonoidHom (α := G) q).range, p • x = 0 := by
  intro x
  apply Subtype.ext
  change p • (x : G) = 0
  obtain ⟨y, eq⟩ := AddMonoidHom.mem_range.mp x.property
  rw [← eq]
  change p • q • y = 0
  rw [← mul_smul, kill]

private theorem common_return (co : p.Coprime q) (x y : G)
    (left : (nsmulAddMonoidHom (α := G) q).rangeRestrict x =
      (nsmulAddMonoidHom (α := G) q).rangeRestrict y)
    (right : (nsmulAddMonoidHom (α := G) p).rangeRestrict x =
      (nsmulAddMonoidHom (α := G) p).rangeRestrict y) : x = y := by
  have hq : q • x = q • y := congrArg Subtype.val left
  have hp : p • x = p • y := congrArg Subtype.val right
  have order : addOrderOf (x - y) ∣ Nat.gcd p q :=
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [smul_sub, hp, sub_self]))
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [smul_sub, hq, sub_self]))
  rw [co.gcd_eq_one, addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at order
  exact sub_eq_zero.mp order

/-- Split off an entire prime power at a time. The images under the two
scalar multiplications supply finite groups with the required annihilators. -/
private theorem lift_annihilator (bit : PrimeBit) (escape : CoprimeEscape) (e N : ℕ)
    (pos : 0 < N) : ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, N • x = 0) → PositiveReturn G e := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ kill
    by_cases unit : N = 1
    · subst N
      refine ⟨1, ?_⟩
      intro V _ _ L F g _ _ large
      obtain ⟨X, mem, _, good⟩ := large ∅ (by simp)
      exact ⟨X, mem, good, by simpa using (kill (g X)).trans (kill (g ∅)).symm⟩
    obtain ⟨p, prime, div⟩ := Nat.exists_prime_and_dvd unit
    obtain ⟨n, q, indiv, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p prime.ne_one
    have pq : p.Coprime q := prime.coprime_iff_not_dvd.mpr indiv
    have smaller : q < N := by
      have le := Nat.le_of_dvd pos (show q ∣ N by rw [eq]; exact dvd_mul_left _ _)
      exact lt_of_le_of_ne le fun same ↦ indiv (same.symm ▸ div)
    have qpos : 0 < q := Nat.pos_of_mul_pos_left (eq ▸ pos : 0 < p^n * q)
    have annihilates : ∀ x : G, (p^n * q) • x = 0 := by rw [← eq]; exact kill
    have left := range_killed annihilates
    have right := range_killed (p := q) (q := p^n) (G := G) (by
      rw [mul_comm]
      exact annihilates)
    have ret := ih q smaller qpos _ right
    let _ : Fact p.Prime := ⟨prime⟩
    exact combine_return bit escape _ _ (common_return (pq.pow_left n)) pq left right ret

theorem groupLift :
    PrimeBit → CoprimeEscape →
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (e : ℕ), PositiveReturn G e := by
  intro bit escape G _ _ e
  exact lift_annihilator bit escape e (Fintype.card G) Fintype.card_pos G
    (fun _ ↦ card_nsmul_eq_zero)

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Transversals for bounded-degree labels in finite abelian groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

def HitAt (H : Type) [AddCommGroup H] (d t : ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {f : Finset V → H},
    Reward L F → Degree d f → (∀ X ∈ L, f X = f ∅ → F X ≤ 0) →
    ∃ P : Finset V, P.card ≤ t ∧ ∀ X ∈ L, Disjoint X P → F X ≤ 0

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Minimal generators for upward closed sets of row profiles -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

instance {V : Type} [DecidableEq V] (R : Finset (Finset V)) (v x : V) :
    Decidable (higher R v x) := by unfold higher; infer_instance

/-- All points in the union of the rows having the same incident rows as v. -/
def profile {V : Type} [DecidableEq V] (R : Finset (Finset V)) (v : V) :=
  (sky R).filter fun x ↦ higher R v x ∧ higher R x v

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Minimal covers by principal upsets -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V : Type} [DecidableEq V] {R : Finset (Finset V)} {A S U : Finset V}
  {v x y : V}

theorem mem_profile : x ∈ profile R v ↔ x ∈ sky R ∧ higher R v x ∧ higher R x v :=
  mem_filter

theorem self_mem_profile (hv : v ∈ sky R) : v ∈ profile R v :=
  mem_profile.mpr ⟨hv, higher.refl _ _, higher.refl _ _⟩

theorem Up.profile_subset (h : Up R S) (hv : v ∈ S) : profile R v ⊆ S :=
  fun x hx ↦ h.2 v hv x (mem_profile.mp hx).2.1

theorem profile_disjoint (h : ¬ higher R x y) : Disjoint (profile R x) (profile R y) := by
  refine disjoint_left.mpr fun _ hx hy ↦ ?_
  exact h ((mem_profile.mp hx).2.1.trans (mem_profile.mp hy).2.2)

/-- A marked profile meets an upset precisely when its representative belongs to it. -/
theorem Up.subset_remove_iff (hu : Up R U) (hs : U ⊆ S) (A : Finset V) :
    U ⊆ S \ A.biUnion (profile R) ↔ Disjoint A U := by
  constructor
  · intro h
    exact disjoint_left.mpr fun x hx hu' ↦ (mem_sdiff.mp (h hu')).2
      (mem_biUnion.mpr ⟨x, hx, self_mem_profile (hu.1 hu')⟩)
  intro hd x hx
  refine mem_sdiff.mpr ⟨hs hx, fun h ↦ ?_⟩
  obtain ⟨v, hv, hvx⟩ := mem_biUnion.mp h
  exact disjoint_left.mp hd hv (hu.2 x hx v (mem_profile.mp hvx).2.2)

theorem Up.remove_profiles (hs : Up R S)
    (hm : ∀ j ∈ A, ∀ x ∈ S, higher R x j → higher R j x) :
    Up R (S \ A.biUnion (profile R)) := by
  refine ⟨sdiff_subset.trans hs.1, fun x hx y p ↦ ?_⟩
  obtain ⟨hxs, hxa⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hs.2 x hxs y p, fun hy ↦ ?_⟩
  obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
  have q := p.trans (mem_profile.mp hyj).2.2
  exact hxa (mem_biUnion.mpr ⟨j, hj, mem_profile.mpr ⟨hs.1 hxs, hm j hj x hxs q, q⟩⟩)

theorem profileBasis :
    ∀ {V : Type} [DecidableEq V] {R : Finset (Finset V)} {S : Finset V}, Up R S →
      ∃ J ⊆ S,
        (∀ x ∈ S, ∃ j ∈ J, higher R j x) ∧
        (∀ j ∈ J, ∀ k ∈ J, higher R j k → j = k) ∧
        (∀ j ∈ J, ∀ x ∈ S, higher R x j → higher R j x) ∧
        (∀ U, Up R U → U ⊆ S → ∀ A ⊆ J,
          Up R (S \ A.biUnion (profile R)) ∧ (U ⊆ S \ A.biUnion (profile R) ↔ Disjoint A U)) ∧
        (∀ U, Up R U → (S ⊆ U ↔ J ⊆ U)) := by
  intro V _ R S hs
  let C := S.powerset.filter fun (J : Finset V) ↦ ∀ x ∈ S, ∃ j ∈ J, higher R j x
  have hS : S ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl, fun x hx ↦ ⟨x, hx, higher.refl _ _⟩⟩
  obtain ⟨J, hJ, least⟩ := C.exists_min_image card ⟨S, hS⟩
  obtain ⟨hsub, cover⟩ := mem_filter.mp hJ
  have sub := mem_powerset.mp hsub
  have sep : ∀ j ∈ J, ∀ k ∈ J, higher R j k → j = k := by
    intro j hj k hk p
    by_contra hne
    apply (card_erase_lt_of_mem hk).not_ge
    apply least
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), ?_⟩
    intro x hx
    obtain ⟨y, hy, q⟩ := cover x hx
    by_cases e : y = k
    · subst y
      exact ⟨j, mem_erase.mpr ⟨hne, hj⟩, p.trans q⟩
    exact ⟨y, mem_erase.mpr ⟨e, hy⟩, q⟩
  have low : ∀ j ∈ J, ∀ x ∈ S, higher R x j → higher R j x := by
    intro j hj x hx p
    obtain ⟨k, hk, q⟩ := cover x hx
    rwa [← sep k hk j hj (q.trans p)]
  refine ⟨J, sub, cover, sep, low, ?_, ?_⟩
  · intro U hu hsub A ha
    exact ⟨hs.remove_profiles (fun j hj ↦ low j (ha hj)), hu.subset_remove_iff hsub A⟩
  intro U hu
  refine ⟨fun h ↦ sub.trans h, fun h x hx ↦ ?_⟩
  obtain ⟨j, hj, p⟩ := cover x hx
  exact hu.2 j (h hj) x p

end GroupOptimization.DeltaModularIP.Shared.PolyHit

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {L R : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {B : Finset V} {u : I → V}

private def cut (B : Finset V) (g : I → Finset V) (A : Finset I) :=
  B.filter fun x ↦ ∀ i ∈ A, x ∈ g i

omit [DecidableEq I] in
private theorem cut_mem {x : V} {g : I → Finset V} {A : Finset I} :
    x ∈ cut B g A ↔ x ∈ B ∧ ∀ i ∈ A, x ∈ g i := mem_filter

omit [DecidableEq V] in
private theorem cone_mem {r : V → V → Prop} {x y : V} :
    x ∈ cone r B y ↔ x ∈ B ∧ r x y := by simp only [cone, mem_filter]

omit [DecidableEq V] in
private theorem cell_mem {r : V → V → Prop} {x y : V} :
    x ∈ cell r B y ↔ x ∈ B ∧ r x y ∧ r y x := by simp only [cell, mem_filter]

private theorem price (h : Reward L F) (cap : ∀ X ∈ L, F X ≤ M)
    (base : B ∈ L) (g : I → Finset V) (ok : ∀ i, g i ∈ L ∧ 0 ≤ F (g i))
    (A : Finset I) :
    cut B g A ∈ L ∧ F B - A.card * M ≤ F (cut B g A) := by
  induction A using Finset.induction_on with
  | empty => simp [cut, base]
  | @insert i A hi ih =>
    have eq : cut B g (insert i A) = cut B g A ∩ g i := by
      ext x
      simp [cut, and_left_comm, and_comm]
    rw [eq, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    obtain ⟨mem, nonneg⟩ := ok i
    refine ⟨h.inter ih.1 mem, ?_⟩
    linarith only [ih.2, h.sup ih.1 mem, cap _ (h.union ih.1 mem), nonneg]

private theorem pair_price (h : Reward L F) (v w : V) :
    let Y := outside (rows L F) v ∪ outside (rows L F) w
    Y ∈ L ∧ 0 ≤ F Y := by
  let T := (rows L F).filter (v ∉ ·)
  let U := (rows L F).filter (w ∉ ·)
  have eq : sky (T ∪ U) = sky T ∪ sky U := by
    ext x
    simp [or_and_right, exists_or]
  have bound := (h.row_union (show T ∪ U ⊆ rows L F from
    union_subset (filter_subset _ _) (filter_subset _ _))).2
  rw [eq] at bound
  exact bound

variable [Fintype I]

/-- Retain exactly the points of the anchor below at most one selected profile. -/
private def core (R : Finset (Finset V)) (B : Finset V) (u : I → V) :=
  cut B (fun p : I × I ↦ outside R (u p.1) ∪ outside R (u p.2))
    (univ.filter fun p ↦ p.1 ≠ p.2)

private theorem core_mem {x : V} :
    x ∈ core R B u ↔ x ∈ B ∧ ∀ i j, higher R x (u i) → higher R x (u j) → i = j := by
  constructor
  · intro hx
    obtain ⟨xb, ok⟩ := cut_mem.mp hx
    refine ⟨xb, fun i j hi hj ↦ ?_⟩
    by_contra ne
    have meet := ok (i,j) (mem_filter.mpr ⟨mem_univ _, ne⟩)
    exact (mem_union.mp meet).elim (fun h ↦ mem_outside.mp h hi) (fun h ↦ mem_outside.mp h hj)
  rintro ⟨xb, ok⟩
  refine cut_mem.mpr ⟨xb, ?_⟩
  intro p hp
  rw [mem_union, mem_outside, mem_outside]
  exact or_iff_not_imp_left.mpr fun hi hj ↦
    (mem_filter.mp hp).2 (ok _ _ (not_not.mp hi) hj)

private theorem core_price (h : Reward L F) (pos : 0 ≤ M) (cap : ∀ X ∈ L, F X ≤ M)
    (base : B ∈ L) (u : I → V) :
    let T := core (rows L F) B u
    T ∈ L ∧ F B - (Fintype.card I : ℚ)^2 * M ≤ F T := by
  let A := (univ : Finset (I × I)).filter fun p ↦ p.1 ≠ p.2
  have bd : (A.card : ℚ) ≤ (Fintype.card I : ℚ)^2 := by
    have card := card_le_univ A
    rw [Fintype.card_prod, ← pow_two] at card
    exact_mod_cast card
  obtain ⟨mem, score⟩ := price h cap base
    (fun p : I × I ↦ outside (rows L F) (u p.1) ∪ outside (rows L F) (u p.2))
    (fun p ↦ pair_price h _ _) A
  exact ⟨mem, (sub_le_sub_left (mul_le_mul_of_nonneg_right bd pos) _).trans score⟩

private def slots (R : Finset (Finset V)) (B : Finset V) (u : I → V) (i : I) :=
  cone (higher R) (core R B u) (u i)

private theorem slot_mem {x : V} {i : I} :
    x ∈ slots R B u i ↔ x ∈ core R B u ∧ higher R x (u i) := by
  exact cone_mem

private theorem cut_eq (v : I → V) (below : ∀ i, higher R (v i) (u i)) (A : Finset I) :
    B \ ((B \ core R B u) ∪ A.biUnion (fun i ↦ cone (higher R) (slots R B u i) (v i))) =
      cut (core R B u) (fun i ↦ outside R (v i)) A := by
  ext x
  constructor
  · intro hx
    obtain ⟨xb, avoid⟩ := mem_sdiff.mp hx
    have xc : x ∈ core R B u := by
      by_contra hn
      exact avoid (mem_union_left _ (mem_sdiff.mpr ⟨xb, hn⟩))
    refine cut_mem.mpr ⟨xc, fun i hi ↦ mem_outside.mpr fun step ↦ ?_⟩
    exact avoid (mem_union_right _ (mem_biUnion.mpr ⟨i, hi,
      cone_mem.mpr ⟨slot_mem.mpr ⟨xc, step.trans (below i)⟩, step⟩⟩))
  intro hx
  obtain ⟨xc, avoid⟩ := cut_mem.mp hx
  refine mem_sdiff.mpr ⟨(core_mem.mp xc).1, ?_⟩
  intro removed
  rcases mem_union.mp removed with bad | bad
  · exact (mem_sdiff.mp bad).2 xc
  obtain ⟨i, hi, down⟩ := mem_biUnion.mp bad
  exact mem_outside.mp (avoid i hi) (cone_mem.mp down).2

theorem profileCones :
    ∀ {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
      {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
      {B : Finset V} {u : I → V},
      Reward L F → 0 ≤ M → (∀ X ∈ L, F X ≤ M) →
      Up (rows L F) B → (∀ i, u i ∈ B) →
      (∀ i j, higher (rows L F) (u i) (u j) → i = j) →
      ∃ (O : Finset V) (D : I → Finset V),
        O ⊆ B ∧ Apart univ D ∧
        (∀ i, u i ∈ D i ∧ D i ⊆ B ∧ Disjoint O (D i) ∧
          cell (higher (rows L F)) (D i) (u i) = profile (rows L F) (u i)) ∧
        ∀ v : I → V, (∀ i, v i ∈ D i ∧ higher (rows L F) (v i) (u i)) →
        ∀ A : Finset I,
          let S := B \ (O ∪ A.biUnion fun i ↦ cone (higher (rows L F)) (D i) (v i))
          S ∈ L ∧ F B - ((Fintype.card I : ℚ)^2 + Fintype.card I)*M ≤ F S := by
  intro V I _ _ _ L F M B u h pos cap up mem inc
  let R := rows L F
  refine ⟨B \ core R B u, slots R B u, sdiff_subset, ?_, ?_, ?_⟩
  · intro i _ j _ ne
    refine disjoint_left.mpr fun x xi xj ↦ ?_
    obtain ⟨xc, hi⟩ := slot_mem.mp xi
    exact ne ((core_mem.mp xc).2 i j hi (slot_mem.mp xj).2)
  · intro i
    have contained : profile R (u i) ⊆ slots R B u i := by
      intro x hx
      obtain ⟨_, ix, xi⟩ := mem_profile.mp hx
      exact slot_mem.mpr ⟨core_mem.mpr ⟨up.2 _ (mem i) _ ix,
        fun j k xj xk ↦ (inc i j (ix.trans xj)).symm.trans (inc i k (ix.trans xk))⟩, xi⟩
    refine ⟨contained (self_mem_profile (up.1 (mem i))),
      fun x hx ↦ (core_mem.mp (slot_mem.mp hx).1).1,
      disjoint_left.mpr (fun _ ho hd ↦ (mem_sdiff.mp ho).2 (slot_mem.mp hd).1), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨xd, xi, ix⟩ := cell_mem.mp hx
      exact mem_profile.mpr ⟨up.1 (core_mem.mp (slot_mem.mp xd).1).1, ix, xi⟩
    intro hx
    exact cell_mem.mpr ⟨contained hx, (mem_profile.mp hx).2.2, (mem_profile.mp hx).2.1⟩
  intro v hv A
  dsimp only
  rw [cut_eq v (fun i ↦ (hv i).2) A]
  obtain ⟨base, first⟩ := core_price h pos cap (h.up_mem up) u
  obtain ⟨ok, second⟩ := price h cap base (fun i ↦ outside R (v i))
    (fun i ↦ (h.outside (v i)).2) A
  have bd : (A.card : ℚ) ≤ (Fintype.card I : ℚ) := Nat.cast_le.mpr (card_le_univ A)
  refine ⟨ok, ?_⟩
  unfold R at second
  linarith only [first, second, mul_le_mul_of_nonneg_right bd pos]

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

/-! # Cost of removing part of a tile from its anchor -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit.TileCost

open Finset

variable {V I : Type} [DecidableEq V] [DecidableEq I] {L : Finset (Finset V)}
  {F : Finset V → ℚ} {M b c : ℚ} {B X Y O : Finset V}

def Paid (L : Finset (Finset V)) (F : Finset V → ℚ) (B : Finset V) (M : ℚ)
    (X : Finset V) (b : ℚ) : Prop :=
  B \ X ∈ L ∧ M - F (B \ X) ≤ b

theorem uncross (r : Reward L F) (M : ℚ) (hx : B \ X ∈ L) (hy : B \ Y ∈ L) :
    B \ (X ∪ Y) ∈ L ∧ B \ (X ∩ Y) ∈ L ∧
      (M - F (B \ (X ∪ Y))) + (M - F (B \ (X ∩ Y))) ≤
        (M - F (B \ X)) + (M - F (B \ Y)) := by
  have h1 : B \ (X ∪ Y) = (B \ X) ∩ (B \ Y) := by
    ext
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have h2 : B \ (X ∩ Y) = (B \ X) ∪ (B \ Y) := by
    ext
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  rw [h1, h2]
  exact ⟨r.inter hx hy, r.union hx hy, by linarith only [r.sup hx hy]⟩

theorem Paid.union (hx : Paid L F B M X b) (hy : Paid L F B M Y c)
    (r : Reward L F) (bound : ∀ S ∈ L, F S ≤ M) : Paid L F B M (X ∪ Y) (b+c) := by
  obtain ⟨hu, hi, h⟩ := uncross r M hx.1 hy.1
  exact ⟨hu, by linarith only [h, hx.2, hy.2, bound _ hi]⟩

theorem Paid.inter (hx : Paid L F B M X b) (hy : Paid L F B M Y c)
    (r : Reward L F) (bound : ∀ S ∈ L, F S ≤ M) : Paid L F B M (X ∩ Y) (b+c) := by
  obtain ⟨hu, hi, h⟩ := uncross r M hx.1 hy.1
  exact ⟨hi, by linarith only [h, hx.2, hy.2, bound _ hu]⟩

theorem Paid.parts (ho : Paid L F B M O b) (r : Reward L F)
    (bound : ∀ S ∈ L, F S ≤ M) {Z : I → Finset V}
    (hz : ∀ i, Paid L F B M (O ∪ Z i) c) (A : Finset I) :
    Paid L F B M (O ∪ A.biUnion Z) (b + A.card * c) := by
  induction A using Finset.induction_on with
  | empty => simpa using ho
  | @insert i A fresh ih =>
    have eq : O ∪ (Z i ∪ A.biUnion Z) = (O ∪ Z i) ∪ (O ∪ A.biUnion Z) := by
      ext
      simp only [mem_union]
      tauto
    rw [biUnion_insert, eq, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, ← add_assoc, add_comm _ c]
    exact (hz i).union ih r bound

end GroupOptimization.DeltaModularIP.Shared.PolyHit.TileCost

/-! # Telescoping the cost of preserving a lattice member -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V J : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}
  {M b : ℚ} {B S : Finset V}

private theorem cut_insert [DecidableEq J] (B : Finset V) (A : Finset J)
    (R : J → Finset V) (i : J) :
    B \ (insert i A).biUnion R = (B \ A.biUnion R) ∩ (B \ R i) := by
  rw [biUnion_insert]
  ext x
  simp only [mem_sdiff, mem_inter, mem_union]
  tauto

/-- Union of arbitrary removable sets. The anchor charge covers the
empty family, where the simultaneous removal leaves the anchor unchanged. -/
theorem removalUnion :
    ∀ {V J : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}
      {M : ℚ} {B : Finset V} (A : Finset J) (R : J → Finset V) (b : J → ℚ),
      Reward L F → (∀ X ∈ L, F X ≤ M) → B ∈ L →
      (∀ i ∈ A, B \ R i ∈ L ∧ M - F (B \ R i) ≤ b i) →
      B \ A.biUnion R ∈ L ∧ M - F (B \ A.biUnion R) ≤ (M - F B) + ∑ i ∈ A, b i := by
  classical
  intro V J _ L F M B A R b reward cap base cuts
  induction A using Finset.induction_on with
  | empty => simpa using base
  | @insert i A fresh ih =>
    obtain ⟨prev, cost⟩ := ih fun j hj ↦ cuts j (mem_insert_of_mem hj)
    obtain ⟨one, price⟩ := cuts i (mem_insert_self ..)
    rw [cut_insert, sum_insert fresh]
    refine ⟨reward.inter prev one, ?_⟩
    linarith only [reward.sup prev one, cap _ (reward.union prev one), cost, price]

/-- Starting from the intersection of the anchor and the protected set,
delete each block in turn. Previously deleted blocks miss the current
block. Consequently the union in the supermodular inequality is exactly
the anchor with the current block cut only outside the protected set. -/
private theorem cut_estimate (A : Finset J) (R : J → Finset V)
    (reward : Reward L F) (base : B ∈ L) (keep : S ∈ L)
    (disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (R i) (R j))
    (cuts : ∀ i ∈ A, B \ R i ∈ L ∧ M - F (B \ R i) ≤ b) :
    (∀ i ∈ A, B \ (R i \ S) ∈ L) ∧
    (B ∩ S) \ A.biUnion R ∈ L ∧
    (∑ i ∈ A, (M - F (B \ (R i \ S)))) ≤
      (A.card : ℚ) * b + (F ((B ∩ S) \ A.biUnion R) - F (B ∩ S)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using reward.inter base keep
  | @insert i A fresh ih =>
    obtain ⟨legal, prev, estimate⟩ := ih
      (fun j hj k hk ↦ disj j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj ↦ cuts j (mem_insert_of_mem hj))
    obtain ⟨one, price⟩ := cuts i (mem_insert_self ..)
    let C := (B ∩ S) \ A.biUnion R
    have union : C ∪ (B \ R i) = B \ (R i \ S) := by
      ext x
      have apart : x ∈ R i → x ∉ A.biUnion R := by
        intro hx hu
        obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hu
        exact disjoint_left.mp (disj i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj fresh).symm) hx hy
      simp only [C, mem_union, mem_sdiff, mem_inter]
      tauto
    have inter : C ∩ (B \ R i) = (B ∩ S) \ (insert i A).biUnion R := by
      rw [cut_insert]
      ext x
      simp only [C, mem_inter, mem_sdiff]
      tauto
    refine ⟨?_, inter ▸ reward.inter prev one, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact union ▸ reward.union prev one
      · exact legal j hj
    · rw [sum_insert fresh, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, ← inter, ← union]
      linarith only [reward.sup prev one, estimate, price]

/-- The total cost of cutting disjoint blocks outside `S` incurs just one
additional charge for the intersection of the anchor with `S`. -/
theorem removalSum :
    ∀ {V J : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}
      {M b : ℚ} {B S : Finset V} (A : Finset J) (R : J → Finset V),
      Reward L F → (∀ X ∈ L, F X ≤ M) → B ∈ L → S ∈ L →
      (∀ i ∈ A, R i ⊆ B) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (R i) (R j)) →
      (∀ i ∈ A, B \ R i ∈ L ∧ M - F (B \ R i) ≤ b) →
      (∀ i ∈ A, B \ (R i \ S) ∈ L) ∧
        (∑ i ∈ A, (M - F (B \ (R i \ S)))) ≤ (A.card : ℚ) * b + (M - F (B ∩ S)) := by
  intro V J _ L F M b B S A R reward cap base keep _ disj cuts
  obtain ⟨legal, rest, estimate⟩ := cut_estimate A R reward base keep disj cuts
  exact ⟨legal, estimate.trans (by linarith only [cap _ rest])⟩

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Reading a coefficient by removing minimal profiles

Use triangular expansion with coefficients supported on upsets. Among the
upsets below S, only S itself meets all its generating profiles. The sieve
therefore reads the coefficient of S even when its generators are few.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V K : Type} [DecidableEq V] [AddCommGroup K]
  {R : Finset (Finset V)} {S J : Finset V} {f : Finset V → K}

private def weight (R : Finset (Finset V)) (f : Finset V → K) (S : Finset V) : K :=
  if Up R S then f S - ∑ T ∈ (S.powerset.erase S).attach, weight R f T.1 else 0
termination_by S.card
decreasing_by
  obtain ⟨hne, hs⟩ := mem_erase.mp T.property
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hne⟩)

private theorem weight_up (h : weight R f S ≠ 0) : Up R S := by
  by_contra hn
  exact h (by rw [weight, ite_eq_right hn])

private theorem evaluate_weight (f : Finset V → K) (hs : Up R S) :
    evaluate (weight R f) S = f S := by
  unfold evaluate
  rw [← add_sum_erase _ _ (mem_powerset_self S), weight, ite_eq_left hs,
    sum_attach, sub_add_cancel]

private theorem read_weight (f : Finset V → K) (hs : Up R S) (hj : J ⊆ S)
    (lo : ∀ j ∈ J, ∀ x ∈ S, higher R x j → higher R j x)
    (gen : ∀ U, Up R U → (S ⊆ U ↔ J ⊆ U)) :
    sieve f J S (profile R) = weight R f S := by
  have e : sieve f J S (profile R) = sieve (evaluate (weight R f)) J S (profile R) := by
    apply alternating_congr
    intro A ha
    exact (evaluate_weight f (hs.remove_profiles (fun j h ↦ lo j (ha h)))).symm
  have hit : Hits J (profile R) S :=
    fun j h ↦ ⟨j, hj h, self_mem_profile (hs.1 (hj h))⟩
  rw [e, sift, sum_eq_single_of_mem S (mem_powerset_self S), ite_eq_left hit]
  intro U hu ne
  split
  · next hh =>
      by_contra hn
      have up := weight_up hn
      apply ne
      refine Subset.antisymm (mem_powerset.mp hu) ((gen U up).mpr ?_)
      intro j h
      obtain ⟨x, hx, hxj⟩ := hh j h
      exact up.2 x hx j (mem_profile.mp hxj).2.2
  · rfl

/-- If the degree cannot drop on the upsets below B, a top difference
is nonzero on a family of incomparable profiles. -/
theorem profileDegree :
    ∀ {V K : Type} [DecidableEq V] [Fintype V] [AddCommGroup K]
      {R : Finset (Finset V)} {B : Finset V} {d : ℕ} {f : Finset V → K},
      Up R B → Degree (d+1) f →
      (∃ g, Degree d g ∧ ∀ S, Up R S → S ⊆ B → g S = f S) ∨
      ∃ S J, Up R S ∧ S ⊆ B ∧ J ⊆ S ∧ J.card = d+1 ∧
        (∀ i ∈ J, ∀ j ∈ J, higher R i j → i = j) ∧ sieve f J S (profile R) ≠ 0 := by
  intro V K _ _ _ R B d f _ hf
  apply or_iff_not_imp_right.mpr
  intro no
  have small : ∀ S ∈ B.powerset, ∃ g : Finset V → K, Degree d g ∧
      ∀ U, Up R U → g U = if S ⊆ U then weight R f S else 0 := by
    intro S hs
    by_cases zero : weight R f S = 0
    · exact ⟨_, Degree.const 0, fun U _ ↦ by simp [zero]⟩
    have up := weight_up zero
    obtain ⟨J, hj, _, sep, lo, _, gen⟩ := profileBasis up
    have diff : sieve f J S (profile R) ≠ 0 := by
      rw [read_weight f up hj lo gen]
      exact zero
    have bound : J.card ≤ d := by
      by_contra! big
      have apart : Apart J (profile R) :=
        fun i hi j hj' ne ↦ profile_disjoint (fun p ↦ ne (sep i hi j hj' p))
      have le : J.card ≤ d + 1 := le_of_not_gt fun h ↦ diff (extraSlot hf h apart)
      exact no ⟨S, J, up, mem_powerset.mp hs, hj, le.antisymm big, sep, diff⟩
    refine ⟨fun U ↦ if J ⊆ U then weight R f S else 0, localDegree J _ bound ?_, ?_⟩
    · intro X Y h
      have e : J ⊆ X ↔ J ⊆ Y :=
        ⟨fun hx i hi ↦ (h i hi).mp (hx hi), fun hy i hi ↦ (h i hi).mpr (hy hi)⟩
      simp only [e]
    intro U hu
    simp only [gen U hu]
  choose! g hg ev using small
  refine ⟨_, Degree.sum (s := B.powerset) (f := g) hg, ?_⟩
  intro X hx sub
  have eq : B.powerset.filter (· ⊆ X) = X.powerset := by
    ext T
    simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun h ↦ h.trans sub
  rw [sum_congr rfl (fun S hs ↦ ev S hs X hx), ← sum_filter, eq]
  exact evaluate_weight f hx

end GroupOptimization.DeltaModularIP.Shared.PolyHit

end

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset
open scoped Classical

variable {V K : Type} [DecidableEq V] [AddCommGroup K] {J S : Finset V}
  {f : Finset V → K} {d : ℕ}

private theorem reindex (deg : Degree d f) (e : Fin d ≃ ↥J) (D : V → Finset V) :
    sieve f univ S (fun i ↦ D (e i)) = sieve f J S D := by
  obtain ⟨w, _, law⟩ := deg
  rw [funext law, sift, sift]
  apply sum_congr rfl
  intro X _
  have eq : Hits univ (fun i ↦ D (e i)) X ↔ Hits J D X := by
    constructor
    · intro h j hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j,hj⟩
      simpa [hi] using h i (mem_univ i)
    exact fun h i _ ↦ h _ (e i).property
  simp only [eq]

private theorem activeCones {u : Fin d → V} {D : Fin d → Finset V} {r : V → V → Prop}
    (deg : Degree (Fintype.card (Fin d)) f) (ap : Apart univ D)
    (refl : ∀ x, r x x) (trans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (mem : ∀ i, u i ∈ D i) (active : top f (fun i ↦ cell r (D i) (u i)) ≠ 0) :
    ∃ v : Fin d → V, (∀ i, v i ∈ D i ∧ r (v i) (u i)) ∧
      top f (fun i ↦ cone r (D i) (v i)) ≠ 0 := by
  let T := fun X : Fin d → Finset V ↦ top f (fun i ↦ D i ∩ X i)
  have cells (i) : D i ∩ cell r (D i) (u i) = cell r (D i) (u i) :=
    inter_eq_right.mpr (fun _ h ↦ (mem_cell.mp h).1)
  have nz : T (fun i ↦ cell r (D i) (u i)) ≠ 0 := by
    simpa only [T, cells] using active
  obtain ⟨v, hv, live⟩ := cumulative T (topAdditive deg ap) D r refl trans u mem nz
  have cones (i) : D i ∩ cone r (D i) (v i) = cone r (D i) (v i) :=
    inter_eq_right.mpr (fun _ h ↦ (mem_cone.mp h).1)
  exact ⟨v, hv, by simpa only [T, cones] using live⟩

theorem activeTile :
    ∀ {V K : Type} [DecidableEq V] [Fintype V] [AddCommGroup K]
      {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ} {B S J : Finset V}
      {f : Finset V → K} {d : ℕ},
      Reward L F → 0 ≤ M → (∀ X ∈ L, F X ≤ M) → Degree d f →
      Up (rows L F) B → Up (rows L F) S → S ⊆ B → J ⊆ S → J.card = d →
      (∀ i ∈ J, ∀ j ∈ J, higher (rows L F) i j → i = j) →
      sieve f J S (profile (rows L F)) ≠ 0 →
      ∃ t : Tile V (Fin d), t.Good B f ∧ t.Offers L F B (F B - ((d : ℚ)^2 + d)*M) := by
  intro V K _ _ _ L F M B S J f d h nonneg bound deg up us sub js size inc nz
  let e : Fin d ≃ ↥J := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let u (i : Fin d) := (e i).val
  let R := rows L F
  have present (i) : u i ∈ S := js (e i).property
  have incomparable (i j) (p : higher R (u i) (u j)) : i = j :=
    e.injective (Subtype.ext (inc _ (e i).property _ (e j).property p))
  obtain ⟨O, D, ob, ap, slots, offers⟩ :=
    profileCones h nonneg bound up (fun i ↦ sub (present i)) incomparable
  have deg' : Degree (Fintype.card (Fin d)) f := by simpa using deg
  have live : top f (fun i ↦ cell (higher R) (D i) (u i)) ≠ 0 := by
    have eq : (fun i ↦ cell (higher R) (D i) (u i)) =
        (fun i ↦ profile R (u i)) := funext fun i ↦ (slots i).2.2.2
    have sep : Apart univ (fun i ↦ profile R (u i)) :=
      fun i _ j _ ne ↦ profile_disjoint (fun p ↦ ne (incomparable i j p))
    rw [eq, ← anchorFree deg' sep (fun i ↦ us.profile_subset (present i)),
      reindex deg e (profile R)]
    exact nz
  obtain ⟨v, hv, active⟩ := activeCones deg' ap (higher.refl R)
    (fun _ _ _ a b ↦ a.trans b) (fun i ↦ (slots i).1) live
  let W i := cone (higher R) (D i) (v i)
  have wd (i) : W i ⊆ D i := fun _ hw ↦ (mem_cone.mp hw).1
  refine ⟨⟨O, W⟩, ⟨union_subset ob ?_, ap.mono wd,
    fun i ↦ (slots i).2.2.1.mono_right (wd i), active⟩, ?_⟩
  · intro x hx
    obtain ⟨i, _, xi⟩ := mem_biUnion.mp hx
    exact (slots i).2.1 (wd i xi)
  intro A
  simpa only [Fintype.card_fin, Tile.cut, W, R] using offers v hv A

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Shrinking disjoint tiles under one deletion budget -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

def tax (d : ℕ) := 6*d+2

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # At least half the blocks cost at most twice the average -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

private theorem select_half {m k : ℕ} (h : Fin m → ℚ) {q : ℚ}
    (hk : 2*k ≤ m) (hq : 0 ≤ q) (hn : ∀ i, 0 ≤ h i) (sum : (∑ i, h i) ≤ q) :
    ∃ U : Finset (Fin m), U.card = k ∧ ∀ i ∈ U, m * h i ≤ 2*q := by
  let A := univ.filter fun i ↦ m * h i ≤ 2*q
  suffices k ≤ A.card by
    obtain ⟨U, sub, eq⟩ := exists_subset_card_eq this
    exact ⟨U, eq, fun i hi ↦ (mem_filter.mp (sub hi)).2⟩
  by_contra! few
  have card := card_add_card_compl A
  rw [Fintype.card_fin] at card
  have ne : Aᶜ.Nonempty := card_pos.mp (by omega)
  have large : (m : ℚ) ≤ 2 * (Aᶜ.card : ℚ) := by exact_mod_cast (by omega : m ≤ 2 * Aᶜ.card)
  have strict : (∑ _i ∈ Aᶜ, 2*q) < ∑ i ∈ Aᶜ, m * h i := by
    apply sum_lt_sum_of_nonempty ne
    intro i hi
    exact lt_of_not_ge fun le ↦ mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, le⟩)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at strict
  have sub : (∑ i ∈ Aᶜ, h i) ≤ q :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ hn i)).trans sum
  linarith only [strict, mul_le_mul_of_nonneg_right large hq,
    mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg m)]

theorem cheapBlocks :
    ∀ {m d k : ℕ} {b z : ℚ} (h : Fin m → ℚ), 0 < k → 2*tax d*k ≤ m →
      0 ≤ b → 0 ≤ z → (∀ i, 0 ≤ h i) → (∑ i, h i) ≤ (m:ℚ)*b + z →
      ∃ U : Finset (Fin m), k ≤ U.card ∧ ∀ X ⊆ U,
        (∑ i ∈ X, (tax d:ℚ)*(h i+b)) ≤ ((4*tax d*k:ℕ):ℚ)*b + z := by
  intro m d k b z h hk room hb hz hn total
  have two : 2*k ≤ m :=
    (Nat.mul_le_mul_right k (show 2 ≤ 2*tax d by unfold tax; omega)).trans room
  have pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have mb := mul_nonneg pos.le hb
  obtain ⟨U, card, cheap⟩ := select_half h two (add_nonneg mb hz) hn total
  have rate : (2:ℚ)*tax d*k ≤ m := by exact_mod_cast room
  have bound : (∑ i ∈ U, (tax d:ℚ)*(h i+b)) ≤ ((4*tax d*k:ℕ):ℚ)*b + z := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_sum]
    have one (i) (hi : i ∈ U) :
        (m:ℚ) * (tax d * (h i+b)) ≤ tax d * (4*m*b+2*z) := by
      have estimate : (m:ℚ)*(h i+b) ≤ 4*m*b+2*z := by linarith only [cheap i hi, mb]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg _)
    refine (sum_le_sum one).trans ?_
    rw [sum_const, nsmul_eq_mul, card]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right rate hz]
  refine ⟨U, card.ge, fun X hx ↦ ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg hx fun i _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hn i) hb)).trans bound

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # Applying the deletion estimate before returning to the original lattice -/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

/-- The scale bounds rewards only on the deletion. The adjoined set
may be any member of the original lattice avoiding the selected tiles. -/
theorem joinReward :
    ∀ {V I J : Type} [DecidableEq V] [Fintype I] {L : Finset (Finset V)}
      {F : Finset V → ℚ} {M b : ℚ} {B S Z : Finset V}
      (X : Finset J) (t : J → Tile V I) (a : J → ℚ) (A : Finset I),
      Reward L F → (∀ Y ∈ delete L Z, F Y ≤ M) → B ∈ delete L Z → M - b ≤ F B → S ∈ L →
      (∀ i ∈ X, (t i).Offers (delete L Z) F B (M - a i)) →
      (∀ i ∈ X, Disjoint (t i).whole S) →
      let Y := (B ∪ S) \ X.biUnion (fun i ↦ (t i).cut A)
      Y ∈ L ∧ F S + (M - F (B ∩ S)) - (b + ∑ i ∈ X, a i) ≤ F Y := by
  intro V I J _ _ L F M b B S Z X t a A reward cap base price keep offers apart
  let R := fun i ↦ (t i).cut A
  have cuts : ∀ i ∈ X, B \ R i ∈ delete L Z ∧ M - F (B \ R i) ≤ a i := by
    intro i hi
    obtain ⟨leg, bound⟩ := offers i hi A
    exact ⟨leg, by dsimp [R]; linarith⟩
  obtain ⟨legal, cost⟩ := removalUnion X R a (reward.restrict Z) cap base cuts
  have clean : ∀ x ∈ S, x ∉ X.biUnion R := by
    intro x hx mem
    obtain ⟨i, hi, part⟩ := mem_biUnion.mp mem
    exact disjoint_left.mp (apart i hi) ((t i).cut_sub A part) hx
  have meet : (B \ X.biUnion R) ∩ S = B ∩ S := by
    ext x
    have := clean x
    simp only [mem_inter, mem_sdiff]
    tauto
  have join : (B ∪ S) \ X.biUnion R = (B \ X.biUnion R) ∪ S := by
    ext x
    have := clean x
    simp only [mem_union, mem_sdiff]
    tauto
  have old := (mem_delete.mp legal).1
  have gain := reward.sup old keep
  rw [meet] at gain
  change (B ∪ S) \ X.biUnion R ∈ L ∧
    F S + (M - F (B ∩ S)) - (b + ∑ i ∈ X, a i) ≤ F ((B ∪ S) \ X.biUnion R)
  rw [join]
  exact ⟨reward.union old keep, by linarith only [price, cost, gain]⟩

end GroupOptimization.DeltaModularIP.Shared.PolyHit

/-! # An additive test for the span of the membership classes

Split the overlap of each set with all the others into its intersections
with earlier and later sets. The two submodular estimates telescope in
opposite directions. This avoids sorting the family by lattice operations.
-/

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

variable {V K : Type} [DecidableEq V] [AddCommGroup K]
  {L : Finset (Finset V)} {c : Finset V → ℚ}

private structure CostLaws (L : Finset (Finset V)) (c : Finset V → ℚ) : Prop where
  empty : ∅ ∈ L
  join : ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L
  meet : ∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L
  nn : ∀ A ∈ L, 0 ≤ c A
  sub : ∀ A ∈ L, ∀ B ∈ L, c (A ∪ B) + c (A ∩ B) ≤ c A + c B

private theorem CostLaws.cover (h : CostLaws L c) {F : Finset (Finset V)} (hF : F ⊆ L) :
    F.biUnion id ∈ L := by
  induction F using Finset.induction_on with
  | empty => simpa using h.empty
  | @insert X F _ ih =>
    rw [biUnion_insert, id_eq]
    exact h.join _ (hF (mem_insert_self ..)) _ (ih (Subset.trans (subset_insert ..) hF))

/-- The union of the preceding sets is carried as `B`. If every remaining
overlap costs more than twice its set, the two final union costs together
are strictly less than the initial cost of `B`. -/
private theorem CostLaws.telescope (h : CostLaws L c) {F : Finset (Finset V)}
    (hF : F ⊆ L) (ne : F.Nonempty) {B : Finset V} (hB : B ∈ L)
    (bad : ∀ X ∈ F, 2 * c X < c (X ∩ (B ∪ (F.erase X).biUnion id))) :
    c (B ∪ F.biUnion id) + c (F.biUnion id) < c B := by
  induction F using Finset.induction_on generalizing B with
  | empty => simp at ne
  | @insert A F fresh ih =>
    have hA := hF (mem_insert_self A F)
    have sub : F ⊆ L := Subset.trans (subset_insert ..) hF
    have first := bad A (mem_insert_self ..)
    rw [erase_insert fresh] at first
    rw [biUnion_insert, id_eq, ← union_assoc]
    have fwd := h.sub _ hB _ hA
    rw [inter_comm B A] at fwd
    rcases F.eq_empty_or_nonempty with rfl | rest
    · simp at first ⊢
      linarith
    have tail := ih sub rest (h.join _ hB _ hA) (by
      intro X hX
      have step := bad X (mem_insert_of_mem hX)
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hX fresh).symm, biUnion_insert, id_eq,
        ← union_assoc] at step
      exact step)
    have hU := h.cover sub
    have left := h.meet _ hA _ hB
    have right := h.meet _ hA _ hU
    rw [inter_union_distrib_left] at first
    linarith only [tail, first, fwd, h.sub _ hA _ hU, h.sub _ left _ right,
      h.nn _ (h.meet _ left _ right)]

/-- Some set meets the union of the others in an affordable set. -/
private theorem CostLaws.overlap (h : CostLaws L c) {F : Finset (Finset V)}
    (hF : F ⊆ L) (ne : F.Nonempty) {t : ℚ} (ht : c ∅ ≤ t)
    (small : ∀ X ∈ F, c X ≤ t) :
    ∃ X ∈ F, c (X ∩ (F.erase X).biUnion id) ≤ 2 * t := by
  obtain ⟨A, hA⟩ := ne
  have pos := (h.nn _ h.empty).trans ht
  rcases (F.erase A).eq_empty_or_nonempty with empty | rest
  · refine ⟨A, hA, ?_⟩
    simp [empty]
    linarith
  by_contra! bad
  have tail := h.telescope (Subset.trans (erase_subset ..) hF) rest (hF hA) (by
    intro X hX
    obtain ⟨diff, mem⟩ := mem_erase.mp hX
    rw [← id_eq A, ← biUnion_insert, id_eq, erase_right_comm,
      insert_erase (mem_erase.mpr ⟨diff.symm, hA⟩)]
    linarith only [small X mem, bad X mem])
  have hU := h.cover (Subset.trans (erase_subset A F) hF)
  linarith only [tail, h.sub _ (hF hA) _ hU, h.nn _ (h.join _ (hF hA) _ hU),
    bad A hA, small A hA]

private theorem CostLaws.sum_union_zero (h : CostLaws L c) {t : ℚ} (ht : c ∅ ≤ t)
    (f : V → K) (zero : ∀ S ∈ L, c S ≤ 2 * t → ∑ x ∈ S, f x = 0)
    {F : Finset (Finset V)} (hF : F ⊆ L) (small : ∀ X ∈ F, c X ≤ t) :
    ∑ x ∈ F.biUnion id, f x = 0 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨A, mem, bound⟩ := h.overlap hF ne ht small
    have sub := Subset.trans (erase_subset A F) hF
    have tail := ih _ (erase_ssubset mem) sub (fun X hx ↦ small X (mem_of_mem_erase hx))
    have left := zero _ (hF mem) (by linarith [small A mem, h.nn _ h.empty])
    have right := zero _ (h.meet _ (hF mem) _ (h.cover sub)) bound
    rw [← insert_erase mem, biUnion_insert, id_eq]
    calc
      _ = (∑ x ∈ A ∪ (F.erase A).biUnion id, f x) +
          ∑ x ∈ A ∩ (F.erase A).biUnion id, f x := by rw [right, add_zero]
      _ = 0 := by rw [sum_union_inter, left, tail, add_zero]

/-- Keep a list of forbidden sets in addition to the membership tests.
Each positive membership test can be imposed by subtracting a forbidden
case from an unrestricted case. -/
private theorem sum_classes {D : Finset V} {P : Finset (Finset V)} (f : V → K)
    (avoid : ∀ U ⊆ P, ∑ x ∈ D.filter (fun x ↦ x ∉ U.biUnion id), f x = 0)
    (v : V) {H : Finset (Finset V)} (tests : H ⊆ P) {U : Finset (Finset V)}
    (forbid : U ⊆ P) :
    ∑ x ∈ D.filter (fun x ↦ x ∉ U.biUnion id ∧ ∀ S ∈ H, x ∈ S ↔ v ∈ S), f x = 0 := by
  induction H using Finset.induction_on generalizing U with
  | empty => simpa using avoid U forbid
  | @insert A H _ ih =>
    have sub : H ⊆ P := Subset.trans (subset_insert ..) tests
    have outside := ih sub (insert_subset (tests (mem_insert_self ..)) forbid)
    let E := D.filter (fun x ↦ x ∉ U.biUnion id ∧ ∀ S ∈ H, x ∈ S ↔ v ∈ S)
    have out : ∑ x ∈ E.filter (fun x ↦ x ∉ A), f x = 0 := by
      convert outside using 2
      ext x
      simp only [E, mem_filter, biUnion_insert, id_eq, mem_union]
      tauto
    by_cases hv : v ∈ A
    · have both := sum_filter_add_sum_filter_not E (fun x ↦ x ∈ A) f
      rw [out, add_zero, show ∑ x ∈ E, f x = 0 from ih sub forbid] at both
      convert both using 2
      ext x
      simp only [E, mem_filter, forall_mem_insert, hv, iff_true]
      tauto
    · convert out using 2
      ext x
      simp only [E, mem_filter, forall_mem_insert, hv, iff_false]
      tauto

/-- The annihilator formulation of the class span bound. The weights may take
values in any additive commutative group, in particular in any prime field. -/
theorem classSpan :
    ∀ {V K : Type} [DecidableEq V] [AddCommGroup K]
      (D : Finset V) (L : Finset (Finset V)) (c : Finset V → ℚ) (t : ℚ),
      ∅ ∈ L → D ∈ L → (∀ S ∈ L, S ⊆ D) →
      (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L) →
      (∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L) →
      (∀ S ∈ L, 0 ≤ c S) →
      (∀ A ∈ L, ∀ B ∈ L, c (A ∪ B) + c (A ∩ B) ≤ c A + c B) →
      c ∅ ≤ t → c D ≤ t →
      ∀ f : V → K, (∀ S ∈ L, c S ≤ 2 * t → ∑ x ∈ S, f x = 0) →
      ∀ v ∈ D, ∑ x ∈ D.filter (fun x ↦ ∀ S ∈ L, c S ≤ t → (x ∈ S ↔ v ∈ S)), f x = 0 := by
  intro V K _ _ D L c t empty full sub join meet nn sm low high f zero v _
  have h : CostLaws L c := ⟨empty, join, meet, nn, sm⟩
  let P := L.filter (fun S ↦ c S ≤ t)
  have avoid : ∀ U ⊆ P, ∑ x ∈ D.filter (fun x ↦ x ∉ U.biUnion id), f x = 0 := by
    intro U hU
    have inL : U ⊆ L := Subset.trans hU (filter_subset ..)
    have unionZero := h.sum_union_zero low f zero inL (fun _ hx ↦ (mem_filter.mp (hU hx)).2)
    have total := sum_filter_add_sum_filter_not D (fun x ↦ x ∈ U.biUnion id) f
    have eq : D.filter (fun x ↦ x ∈ U.biUnion id) = U.biUnion id := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hx ↦ sub _ (h.cover inL) hx))
    rw [eq, unionZero, zero_add, zero _ full (by linarith [nn _ empty])] at total
    exact total
  simpa [P] using sum_classes f avoid v (Subset.refl P) (empty_subset P)

end GroupOptimization.DeltaModularIP.Shared.PolyHit

namespace GroupOptimization.DeltaModularIP.Shared.PolyHit

open Finset

private def Uniform (d c : ℕ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
    ∀ f : Finset V → Fin c, ∃ T ⊆ S, T.card = m ∧
      ∃ a, ∀ A ⊆ T, A.card = d → f A = a

/-- Color each chosen vertex by the common color of all faces for which
it was the first vertex chosen. -/
private theorem vertexColors {d c : ℕ} (h : Uniform d c) (m : ℕ) :
    ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
      ∀ f : Finset V → Fin c, ∃ T ⊆ S, T.card = m ∧
        ∃ g : V → Fin c, ∀ A ⊆ T, A.card = d+1 → ∃ x ∈ A, f A = g x := by
  induction m with
  | zero =>
    refine ⟨0, fun S _ f ↦ ⟨∅, empty_subset _, rfl, fun _ ↦ f ∅, ?_⟩⟩
    intro A sub card
    have := card_le_card sub
    rw [card_empty] at this
    omega
  | succ m ih =>
    obtain ⟨n, pick⟩ := ih
    obtain ⟨k, thin⟩ := h n
    refine ⟨k+1, ?_⟩
    intro V _ S large f
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨U, us, size, a, same⟩ := thin (S.erase x)
      (by rw [card_erase_of_mem hx]; omega) (fun A ↦ f (insert x A))
    obtain ⟨T, tu, count, g, hit⟩ := pick U size.ge f
    have ts := tu.trans us
    have miss : x ∉ T := fun h ↦ notMem_erase x S (ts h)
    refine ⟨insert x T, insert_subset hx (ts.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem miss, count], fun y ↦ if y = x then a else g y, ?_⟩
    intro A sub card
    by_cases mem : x ∈ A
    · have small : A.erase x ⊆ T := by
        intro y hy
        obtain ⟨ne, hy⟩ := mem_erase.mp hy
        exact (mem_insert.mp (sub hy)).resolve_left ne
      have eq := same _ (small.trans tu) (by rw [card_erase_of_mem mem, card, Nat.add_sub_cancel])
      rw [insert_erase mem] at eq
      exact ⟨x, mem, by simpa using eq⟩
    · have small : A ⊆ T := by
        intro y hy
        exact (mem_insert.mp (sub hy)).resolve_left (fun eq ↦ mem (eq ▸ hy))
      obtain ⟨y, hy, eq⟩ := hit A small card
      have ne : y ≠ x := fun e ↦ mem (e ▸ hy)
      exact ⟨y, hy, by simpa [ne] using eq⟩

private theorem uniform (d c : ℕ) : Uniform d c := by
  induction d with
  | zero =>
    intro m
    refine ⟨m, ?_⟩
    intro V _ S large f
    obtain ⟨T, sub, size⟩ := exists_subset_card_eq large
    exact ⟨T, sub, size, f ∅, fun A _ h ↦ congrArg f (card_eq_zero.mp h)⟩
  | succ d ih =>
    intro m
    obtain ⟨n, pick⟩ := vertexColors ih (c*m+1)
    refine ⟨n, ?_⟩
    intro V _ S large f
    obtain ⟨T, sub, size, g, hit⟩ := pick S large f
    have many : (univ : Finset (Fin c)).card * m < T.card := by
      rw [card_univ, Fintype.card_fin, size]
      exact Nat.lt_succ_self _
    obtain ⟨a, _, big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := g) (fun _ _ ↦ mem_univ _) many
    obtain ⟨U, us, count⟩ := exists_subset_card_eq big.le
    have ut := us.trans (filter_subset _ _)
    refine ⟨U, ut.trans sub, count, a, ?_⟩
    intro A ha card
    obtain ⟨x, hx, eq⟩ := hit A (ha.trans ut) card
    exact eq.trans (mem_filter.mp (us (ha hx))).2

theorem homogeneous :
    ∀ d c m : ℕ, ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
      ∀ f : Finset V → Fin c, ∃ T ⊆ S, T.card = m ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.card ≤ d → f A = f B := by
  intro d c
  induction d with
  | zero =>
    intro m
    refine ⟨m, ?_⟩
    intro V _ S large f
    obtain ⟨T, sub, size⟩ := exists_subset_card_eq large
    refine ⟨T, sub, size, ?_⟩
    intro A _ B _ eq small
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero small),
      card_eq_zero.mp (eq.symm.trans (Nat.eq_zero_of_le_zero small))]
  | succ d ih =>
    intro m
    obtain ⟨k, lower⟩ := ih m
    obtain ⟨n, top⟩ := uniform (d+1) c k
    refine ⟨n, ?_⟩
    intro V _ S large f
    obtain ⟨T, sub, size, a, same⟩ := top S large f
    obtain ⟨U, us, count, agree⟩ := lower T size.ge f
    refine ⟨U, us.trans sub, count, ?_⟩
    intro A ha B hb eq small
    rcases small.eq_or_lt with last | lt
    · exact (same A (ha.trans us) last).trans (same B (hb.trans us) (eq.symm.trans last)).symm
    exact agree A ha B hb eq (Nat.le_of_lt_succ lt)

end GroupOptimization.DeltaModularIP.Shared.PolyHit
