import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictFinish

noncomputable section

/-!
# Deterministic search in a finite group

Paper II, Lemma 11.1. A list of integer representatives is enlarged by one
positive coordinate step, then reduced to one representative per distinct
label. Only an equality test on representatives is used. In particular,
the same procedure constructs a group table even when there is no efficient
enumeration of an ambient quotient type.

At each of k steps the list has length at most the group order, the expansion
has at most n+1 times that length, and representatives have coordinates between
zero and k. A bound on the order suffices to run the search. A separate
corollary uses the search to decide attainability and produce a preimage.
-/

namespace GroupOptimization.IP

open Polyhedra

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- Evaluation of a label vector. With rational labels this is the linear cost. -/
def labelHom (γ : Vec G n) : Vec ℤ n →+ G where
  toFun x := ∑ j, x j • γ j
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul, Finset.sum_add_distrib]

/-- Coordinate labels representing an additive map on integral vectors. -/
def coordinates (f : Vec ℤ n →+ G) : Vec G n := fun j ↦ f (Pi.single j 1)

theorem evaluate_coordinates (f : Vec ℤ n →+ G) (z : Vec ℤ n) :
    labelHom (coordinates f) z = f z := by
  change (∑ j, z j • f (Pi.single j 1)) = f z
  simp_rw [← map_zsmul, ← map_sum]
  exact congrArg f (pi_eq_sum_univ' z).symm

/-- Integer coefficients in a finite group require only their remainders. -/
def residue (G : Type) [Fintype G] (a : ℤ) : ℕ :=
  (a % (Fintype.card G : ℤ)).toNat

theorem residue_smul [Fintype G] (g : G) (a : ℤ) : residue G a • g = a • g := by
  have h : 0 < (Fintype.card G : ℤ) := by exact_mod_cast Fintype.card_pos
  rw [← natCast_zsmul, residue, Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne'), mod_card_zsmul]

/-- A version of label evaluation using only bounded multiples in the given group. -/
def boundedEvaluate [Fintype G] (γ : Vec G n) (x : Vec ℤ n) : G :=
  ∑ j, residue G (x j) • γ j

theorem boundedEvaluate_eq [Fintype G] (γ : Vec G n) (x : Vec ℤ n) :
    boundedEvaluate γ x = labelHom γ x := by
  simp [boundedEvaluate, residue_smul, labelHom]

namespace Search

section Unique

variable {α β : Type*} (same : α → α → Bool) (key : α → β)

/-- Retain one representative of each key without computing the key itself. -/
def unique : List α → List α
  | [] => []
  | a :: l =>
    let r := unique l
    if r.any (same a) then r else a :: r

theorem unique_subset (l : List α) : unique same l ⊆ l := by
  induction l with
  | nil => exact List.Subset.refl _
  | cons a l ih =>
    rw [unique]
    split
    · exact fun _ h ↦ List.mem_cons_of_mem _ (ih h)
    · exact List.cons_subset_cons _ ih

variable (test : ∀ x y, same x y ↔ key x = key y)
include test

theorem nodup_unique (l : List α) : ((unique same l).map key).Nodup := by
  induction l with
  | nil => simp [unique]
  | cons a l ih =>
    rw [unique]
    split
    · exact ih
    · rename_i h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro ha
      obtain ⟨y, hy, he⟩ := List.mem_map.mp ha
      exact h (List.any_eq_true.mpr ⟨y, hy, (test _ _).mpr he.symm⟩)

theorem unique_rep (l : List α) {x : α} (hx : x ∈ l) :
    ∃ y ∈ unique same l, key y = key x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [unique]
    rcases List.mem_cons.mp hx with rfl | hx
    · split
      · rename_i h
        obtain ⟨y, hy, he⟩ := List.any_eq_true.mp h
        exact ⟨y, hy, ((test _ _).mp he).symm⟩
      · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨y, hy, he⟩ := ih hx
      split
      · exact ⟨y, hy, he⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

end Unique

/-- One step of breadth-first expansion, retaining the old representatives too. -/
def expand (l : List (Vec ℤ n)) : List (Vec ℤ n) :=
  l ++ (l ×ˢ List.finRange n).map fun p ↦ p.1 + Pi.single p.2 1

variable (same : Vec ℤ n → Vec ℤ n → Bool)

/-- Representatives after k positive steps. -/
def reps : ℕ → List (Vec ℤ n)
  | 0 => [0]
  | k + 1 => unique same (expand (reps k))

theorem reps_bound {k : ℕ} {x : Vec ℤ n} (hx : x ∈ reps same k) (j : Fin n) :
    0 ≤ x j ∧ x j ≤ (k : ℤ) := by
  induction k generalizing x with
  | zero =>
    simp only [reps, List.mem_singleton] at hx
    simp [hx]
  | succ k ih =>
    rw [reps] at hx
    rcases List.mem_append.mp (unique_subset _ _ hx) with h | h
    · exact ⟨(ih h).1, (ih h).2.trans (by omega)⟩
    obtain ⟨⟨y, i⟩, hprod, rfl⟩ := List.mem_map.mp h
    have hy := ih (List.mem_product.mp hprod).1
    simp only [Pi.add_apply, Pi.single_apply]
    split <;> omega

variable (f : Vec ℤ n →+ G) (test : ∀ x y, same x y ↔ f x = f y)
include test

theorem reps_nodup (k : ℕ) : ((reps same k).map f).Nodup := by
  cases k with
  | zero => simp [reps]
  | succ => exact nodup_unique same f test _

theorem reps_length [Finite G] (k : ℕ) : (reps same k).length ≤ Nat.card G := by
  let := Fintype.ofFinite G
  simpa only [Nat.card_eq_fintype_card, List.length_map] using
    (reps_nodup same f test k).length_le_card

private theorem lift_rep {k l : ℕ} (h : k ≤ l) {x : Vec ℤ n} (hx : x ∈ reps same k) :
    ∃ y ∈ reps same l, f y = f x := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨_, hx, rfl⟩
  | succ l _ ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨z, hz, hzy⟩ := unique_rep same f test (expand (reps same l))
      (List.mem_append.mpr (Or.inl hy))
    exact ⟨z, hz, hzy.trans he⟩

/-- Any positive word of length at most k has a representative. The index type
for the word allows repetitions of a coordinate. -/
theorem word_rep {ι : Type} (s : Finset ι) (a : ι → Fin n) :
    ∃ x ∈ reps same s.card, f x = ∑ i ∈ s, coordinates f (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [reps], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, he⟩ := ih
    have hm : x + Pi.single (a i) 1 ∈ expand (reps same s.card) :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(x, a i),
        List.mem_product.mpr ⟨hx, List.mem_finRange _⟩, rfl⟩))
    obtain ⟨y, hy, h⟩ := unique_rep same f test _ hm
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    exact ⟨y, hy, by rw [h, map_add, he, add_comm]; rfl⟩

/-- The whole image is present after fewer steps than the order bound.
The long word and its compression are used only in the proof. -/
theorem reps_complete [Finite G] {k : ℕ} (hk : Nat.card G ≤ k + 1) (z : Vec ℤ n) :
    ∃ x ∈ reps same k, f x = f z := by
  let := Fintype.ofFinite G
  let I := Σ j : Fin n, Fin (residue G (z j))
  let a : I → Fin n := fun i ↦ i.1
  have full : (∑ i, coordinates f (a i)) = f z := by
    rw [Fintype.sum_sigma]
    simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, residue_smul]
    exact evaluate_coordinates f z
  obtain ⟨s, _, he, hs⟩ := short_subsum (fun i ↦ coordinates f (a i)) Finset.univ
  obtain ⟨x, hx, he'⟩ := word_rep same f test s a
  rw [Nat.card_eq_fintype_card] at hk
  obtain ⟨y, hy, hyx⟩ := lift_rep same f test (l := k) (by omega : s.card ≤ k) hx
  exact ⟨y, hy, hyx.trans (he'.trans (he.trans full))⟩

end Search

variable [DecidableEq G] [Fintype G]

/-- Search for a preimage of r, returning none for an unattainable label. -/
def preimage (γ : Vec G n) (r : G) : Option (Vec ℤ n) :=
  let same := fun x y ↦ decide (boundedEvaluate γ x = boundedEvaluate γ y)
  (Search.reps same (Fintype.card G - 1)).find? fun x ↦ decide (boundedEvaluate γ x = r)

theorem preimage_correct (γ : Vec G n) (r : G) :
    match preimage γ r with
    | none => ∀ x, labelHom γ x ≠ r
    | some x => labelHom γ x = r ∧
      ∀ j, 0 ≤ x j ∧ x j ≤ ((Fintype.card G - 1 : ℕ) : ℤ) := by
  let same := fun x y ↦ decide (boundedEvaluate γ x = boundedEvaluate γ y)
  have test : ∀ x y, same x y ↔ labelHom γ x = labelHom γ y := by
    simp [same, boundedEvaluate_eq]
  let k := Fintype.card G - 1
  let wanted := fun x ↦ decide (boundedEvaluate γ x = r)
  cases h : preimage γ r with
  | none =>
    change (Search.reps same k).find? wanted = none at h
    intro x hx
    obtain ⟨y, hy, he⟩ := Search.reps_complete same (labelHom γ) test (k := k)
      (by rw [Nat.card_eq_fintype_card]; unfold k; omega) x
    exact List.find?_eq_none.mp h y hy (by simp [wanted, boundedEvaluate_eq, he, hx])
  | some x =>
    change (Search.reps same k).find? wanted = some x at h
    exact ⟨by simpa [wanted, boundedEvaluate_eq] using List.find?_some h,
      Search.reps_bound _ (List.mem_of_find?_eq_some h)⟩

end GroupOptimization.IP

/-!
# Integral lattice labels

Paper II, Lemma 11.1. The quotient by the image of the **kernel of the label**
simultaneously expresses integrality in original coordinates and the prescribed
original label. This works without a product decomposition of the quotient.

The abstract quotient describes the mathematical output. Equality of its
representatives and recovery of preimages have explicit integer tests.
-/

namespace GroupOptimization.IP

open Polyhedra Matrix

variable {n : ℕ} {G : Type} [AddCommGroup G]

namespace Lattice

variable (B : Mat ℤ n n) (γ : Vec G n)

/-- Image of the zero-label lattice. -/
def lattice : AddSubgroup (Vec ℤ n) :=
  (labelHom γ).ker.map B.mulVecLin.toAddMonoidHom

/-- The single group encoding both conditions. -/
abbrev Label := Vec ℤ n ⧸ lattice B γ

def read : Vec ℤ n →+ Label B γ := QuotientAddGroup.mk' _

theorem read_surjective : Function.Surjective (read B γ) :=
  QuotientAddGroup.mk'_surjective _

theorem read_eq_iff (z w : Vec ℤ n) :
    read B γ z = read B γ w ↔ ∃ x, labelHom γ x = 0 ∧ B *ᵥ x = z - w := by
  rw [read, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_iff_sub_mem, lattice, AddSubgroup.mem_map]
  rfl

theorem read_zero_iff (z : Vec ℤ n) :
    read B γ z = 0 ↔ ∃ x, labelHom γ x = 0 ∧ B *ᵥ x = z := by
  simpa using read_eq_iff B γ z 0

/-- The order is the determinant magnitude times the size of the attained
label subgroup, even when the original group is larger. -/
theorem card (hB : B.det ≠ 0) :
    Nat.card (Label B γ) = B.det.natAbs * Nat.card (labelHom γ).range := by
  have hinj : Function.Injective B.mulVecLin.toAddMonoidHom :=
    B.mulVec_injective_of_det_ne_zero hB
  rw [← AddSubgroup.index_eq_card, lattice,
    AddSubgroup.index_map_of_injective _ hinj, AddSubgroup.index_ker,
    ← LinearMap.range_toAddSubgroup, AddSubgroup.index_eq_card]
  exact (congrArg (Nat.card (labelHom γ).range * ·) (latticeIndex n B hB).2).trans
    (Nat.mul_comm _ _)

theorem finite [Finite G] (hB : B.det ≠ 0) : Finite (Label B γ) := by
  apply Nat.finite_of_card_ne_zero
  rw [card B γ hB]
  exact mul_ne_zero (Int.natAbs_ne_zero.mpr hB) Nat.card_pos.ne'

theorem card_le [Finite G] (hB : B.det ≠ 0) :
    Nat.card (Label B γ) ≤ B.det.natAbs * Nat.card G := by
  rw [card B γ hB]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- A preimage of the desired label identifies the new target. No other
information about the original point is required. -/
theorem target_iff {r : G} {x₀ : Vec ℤ n} (hx : labelHom γ x₀ = r) (z : Vec ℤ n) :
    read B γ z = read B γ (B *ᵥ x₀) ↔ ∃ x, labelHom γ x = r ∧ B *ᵥ x = z := by
  rw [read_eq_iff]
  constructor
  · rintro ⟨d, hd, he⟩
    exact ⟨d + x₀, by rw [map_add, hd, zero_add, hx],
      by rw [mulVec_add, he, sub_add_cancel]⟩
  · rintro ⟨x, h, he⟩
    exact ⟨x - x₀, by rw [map_sub, h, hx, sub_self], by rw [mulVec_sub, he]⟩

/-- The sign-corrected adjugate, so the common denominator is positive. -/
def numerator : Mat ℤ n n := B.det.sign • B.adjugate

theorem numerator_mul : numerator B * B = (B.det.natAbs : ℤ) • (1 : Mat ℤ n n) := by
  rw [numerator, smul_mul_assoc, adjugate_mul, smul_smul, Int.sign_mul_self]

/-- Integer division is used only with positive denominator in the application.
An exact test for the original equations follows the division. -/
def decode (z : Vec ℤ n) : Vec ℤ n :=
  fun j ↦ (numerator B *ᵥ z) j / (B.det.natAbs : ℤ)

theorem decode_mul (hB : B.det ≠ 0) (x : Vec ℤ n) : decode B (B *ᵥ x) = x := by
  have hp : (B.det.natAbs : ℤ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hB
  funext j
  simp only [decode, mulVec_mulVec, numerator_mul, smul_mulVec, one_mulVec,
    Pi.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ hp

theorem test_iff (hB : B.det ≠ 0) (z : Vec ℤ n) (r : G) :
    (B *ᵥ decode B z = z ∧ labelHom γ (decode B z) = r) ↔
      ∃ x, labelHom γ x = r ∧ B *ᵥ x = z := by
  constructor
  · exact fun h ↦ ⟨_, h.2, h.1⟩
  · rintro ⟨x, hx, rfl⟩
    rw [decode_mul B hB]
    exact ⟨rfl, hx⟩

/-- Equality test on arbitrary representatives. Only integer operations and
label arithmetic appear, with no choice of quotient representative. -/
def equal [DecidableEq G] [Fintype G] (z w : Vec ℤ n) : Bool :=
  let x := decode B (z - w)
  decide (B *ᵥ x = z - w ∧ boundedEvaluate γ x = 0)

theorem equal_correct [DecidableEq G] [Fintype G] (hB : B.det ≠ 0) (z w : Vec ℤ n) :
    equal B γ z w ↔ read B γ z = read B γ w := by
  simp only [equal, boundedEvaluate_eq, decide_eq_true_eq, test_iff B γ hB, read_eq_iff]

end Lattice

end GroupOptimization.IP

/-!
# Constructing a finite lattice group

Paper II, Lemma 11.1. Starting from the determinant magnitude and the
sign-corrected adjugate supplied by linear algebra, build a list of integer
representatives, a canonicalization procedure, the group operations and the
coordinate labels. There is no quotient operation in these computations.

The determinant and adjugate are explicit inputs here. The complexity of
computing them and of the remaining list and matrix operations is separate.
-/

namespace GroupOptimization.IP.Lattice

open Polyhedra Matrix

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {B : Mat ℤ n n}

/-- The displayed integer data for applying an inverse matrix. -/
structure Inverse (B : Mat ℤ n n) where
  den : ℕ
  num : Mat ℤ n n
  pos : 0 < den
  den_eq : den = B.det.natAbs
  num_eq : num = numerator B

namespace Inverse

/-- Existence independent of any algorithm for computing the determinant. -/
def ofDet (hB : B.det ≠ 0) : Inverse B :=
  ⟨_, _, Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hB), rfl, rfl⟩

variable (D : Inverse B) (γ : Vec G n)

include D in
theorem det_ne : B.det ≠ 0 :=
  Int.natAbs_ne_zero.mp (D.den_eq ▸ D.pos.ne')

/-- Candidate preimage, correct whenever the input lies in the image lattice. -/
def solve (z : Vec ℤ n) : Vec ℤ n :=
  fun j ↦ (D.num *ᵥ z) j / (D.den : ℤ)

theorem solve_eq (z : Vec ℤ n) : D.solve z = decode B z := by
  unfold solve decode
  rw [D.num_eq, D.den_eq]

theorem solve_mul (x : Vec ℤ n) : D.solve (B *ᵥ x) = x := by
  rw [D.solve_eq]
  exact decode_mul B D.det_ne x

def same (z w : Vec ℤ n) : Bool :=
  let x := D.solve (z - w)
  decide (B *ᵥ x = z - w ∧ boundedEvaluate γ x = 0)

theorem test (z w : Vec ℤ n) :
    D.same γ z w ↔ read B γ z = read B γ w := by
  simp only [same, D.solve_eq]
  exact equal_correct B γ D.det_ne z w

/-- The search uses the order bound, without a prior enumeration of classes. -/
def representatives : List (Vec ℤ n) :=
  Search.reps (D.same γ) (D.den * Fintype.card G - 1)

theorem representatives_nodup :
    ((D.representatives γ).map (read B γ)).Nodup :=
  Search.reps_nodup _ _ (D.test γ) _

theorem representatives_complete (z : Vec ℤ n) :
    ∃ x ∈ D.representatives γ, read B γ x = read B γ z := by
  have := finite B γ D.det_ne
  refine Search.reps_complete _ _ (D.test γ) ?_ z
  have h := card_le B γ D.det_ne
  rw [D.den_eq, ← Nat.card_eq_fintype_card]
  omega

/-- An encoded label is an integer vector on the enumerated list. -/
structure Code where
  val : Vec ℤ n
  mem : val ∈ D.representatives γ

instance : DecidableEq (D.Code γ) := fun x y ↦
  decidable_of_iff (x.val = y.val) (by cases x; cases y; simp)

/-- A complete deterministic enumeration of encoded labels. -/
def codes : List (D.Code γ) :=
  (D.representatives γ).attach.map fun x ↦ ⟨x.val, x.property⟩

instance : Fintype (D.Code γ) :=
  Fintype.ofList (D.codes γ) fun x ↦
    List.mem_map.mpr ⟨⟨x.val, x.mem⟩, List.mem_attach _ _, rfl⟩

/-- Mathematical meaning of an encoded label. -/
def meaning (x : D.Code γ) : Label B γ := read B γ x.val

theorem injective : Function.Injective (D.meaning γ) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  have he := List.inj_on_of_nodup_map (D.representatives_nodup γ) hx hy h
  cases he
  rfl

private def lookup (z : Vec ℤ n) : Vec ℤ n :=
  ((D.representatives γ).find? (D.same γ z)).getD 0

private theorem lookup_spec (z : Vec ℤ n) :
    D.lookup γ z ∈ D.representatives γ ∧ read B γ (D.lookup γ z) = read B γ z := by
  unfold lookup
  cases h : (D.representatives γ).find? (D.same γ z) with
  | none =>
    obtain ⟨x, hx, he⟩ := D.representatives_complete γ z
    exact (List.find?_eq_none.mp h x hx ((D.test γ _ _).mpr he.symm)).elim
  | some y =>
    exact ⟨List.mem_of_find?_eq_some h, ((D.test γ _ _).mp (List.find?_some h)).symm⟩

/-- Canonical representative of an arbitrary integral vector. -/
def encode (z : Vec ℤ n) : D.Code γ :=
  ⟨D.lookup γ z, (D.lookup_spec γ z).1⟩

@[simp]
theorem meaning_encode (z : Vec ℤ n) : D.meaning γ (D.encode γ z) = read B γ z :=
  (D.lookup_spec γ z).2

theorem bijective : Function.Bijective (D.meaning γ) := by
  refine ⟨D.injective γ, fun a ↦ ?_⟩
  obtain ⟨z, rfl⟩ := read_surjective B γ a
  exact ⟨_, D.meaning_encode γ z⟩

instance : Zero (D.Code γ) := ⟨D.encode γ 0⟩
instance : Add (D.Code γ) := ⟨fun x y ↦ D.encode γ (x.val + y.val)⟩
instance : Neg (D.Code γ) := ⟨fun x ↦ D.encode γ (-x.val)⟩
instance : Sub (D.Code γ) := ⟨fun x y ↦ D.encode γ (x.val - y.val)⟩
instance : SMul ℕ (D.Code γ) := ⟨fun k x ↦ D.encode γ (k • x.val)⟩
instance : SMul ℤ (D.Code γ) := ⟨fun k x ↦ D.encode γ (k • x.val)⟩

instance : AddCommGroup (D.Code γ) :=
  (D.injective γ).addCommGroup _
    ((D.meaning_encode γ 0).trans (map_zero _))
    (fun x y ↦ (D.meaning_encode γ _).trans (map_add _ x.val y.val))
    (fun x ↦ (D.meaning_encode γ _).trans (map_neg _ x.val))
    (fun x y ↦ (D.meaning_encode γ _).trans (map_sub _ x.val y.val))
    (fun x k ↦ (D.meaning_encode γ _).trans (map_nsmul _ k x.val))
    (fun x k ↦ (D.meaning_encode γ _).trans (map_zsmul _ k x.val))

theorem card_code :
    Fintype.card (D.Code γ) = D.den * Nat.card (labelHom γ).range := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective _ (D.bijective γ)),
    card B γ D.det_ne, D.den_eq]

/-- Canonicalization as an additive map. -/
def quotient : Vec ℤ n →+ D.Code γ where
  toFun := D.encode γ
  map_zero' := rfl
  map_add' x y := by
    apply D.injective γ
    change D.meaning γ (D.encode γ (x + y)) =
      D.meaning γ (D.encode γ ((D.encode γ x).val + (D.encode γ y).val))
    rw [meaning_encode, meaning_encode, map_add, map_add]
    exact congrArg₂ (· + ·) (D.meaning_encode γ x).symm (D.meaning_encode γ y).symm

/-- The coordinate labels returned to the next optimization problem. -/
def labels : Vec (D.Code γ) n := coordinates (D.quotient γ)

theorem evaluate_labels (z : Vec ℤ n) :
    labelHom (D.labels γ) z = D.encode γ z :=
  evaluate_coordinates (D.quotient γ) z

/-- Detecting zero label on a ray is enough to decode an integral ray of
zero label on the original variables. -/
theorem labels_zero (z : Vec ℤ n) :
    labelHom (D.labels γ) z = 0 ↔ ∃ x, labelHom γ x = 0 ∧ B *ᵥ x = z := by
  rw [D.evaluate_labels, ← (D.injective γ).eq_iff, D.meaning_encode]
  have hz : D.meaning γ 0 = 0 := (D.meaning_encode γ 0).trans (map_zero _)
  rw [hz]
  exact read_zero_iff B γ z

/-- Reject an unattainable target, otherwise return the encoded target. -/
def target (r : G) : Option (D.Code γ) :=
  (preimage γ r).map fun x ↦ D.encode γ (B *ᵥ x)

/-- The output specification of Lemma 11.1. Both the zero and positive
dimensional cases are included. -/
theorem target_correct (r : G) :
    match D.target γ r with
    | none => ∀ x, labelHom γ x ≠ r
    | some ρ => ∀ z, labelHom (D.labels γ) z = ρ ↔
        ∃ x, labelHom γ x = r ∧ B *ᵥ x = z := by
  have h := preimage_correct γ r
  unfold target
  cases e : preimage γ r with
  | none => rwa [e] at h
  | some x =>
    rw [e] at h
    intro z
    rw [D.evaluate_labels, ← (D.injective γ).eq_iff, D.meaning_encode, D.meaning_encode]
    exact target_iff B γ h.1 z

end Inverse

end GroupOptimization.IP.Lattice

namespace GroupOptimization
open Polyhedra IP IP.Lattice GroupSFM Matrix

namespace IP.Lattice.Inverse

variable {n : ℕ} {B : Mat ℤ n n} {G : Type} [AddCommGroup G]
  [Fintype G] [DecidableEq G] (D : Inverse B) (γ : Vec G n)

/-- The concrete numbering used by all operations on the quotient. -/
def numbering : Fin (D.representatives γ).length ≃ D.Code γ where
  toFun i := ⟨_, (D.representatives γ).get_mem i⟩
  invFun x := ⟨_, List.idxOf_lt_length_of_mem x.mem⟩
  left_inv i := Fin.ext (List.get_idxOf (D.representatives_nodup γ).of_map i)
  right_inv := by
    rintro ⟨x, hx⟩
    simp only [List.idxOf_get]

theorem number_match (x : Vec ℤ n) (i : Fin (D.representatives γ).length) :
    D.same γ x ((D.representatives γ).get i) ↔
      i = (D.numbering γ).symm (D.encode γ x) := by
  rw [D.test, Equiv.eq_symm_apply, ← (D.injective γ).eq_iff, D.meaning_encode]
  exact eq_comm

theorem number_count :
    (D.representatives γ).length = D.den * Nat.card (labelHom γ).range := by
  rw [← D.card_code, ← Fintype.card_congr (D.numbering γ), Fintype.card_fin]

end IP.Lattice.Inverse

namespace IP.Lattice.Inverse

variable {n : ℕ} {B : Mat ℤ n n} {G : Type} [AddCommGroup G]
  [Fintype G] [DecidableEq G] (D : Inverse B) (γ : Vec G n)

/-- The table, the images of unit vectors and a chosen encoded target. -/
def labelling (ρ : D.Code γ) : Labelling.{0} n :=
  ⟨_, D.Code γ, inferInstance, D.numbering γ, D.labels γ, ρ⟩

theorem target_default (r : G) :
    (D.target γ r).getD 0 = D.encode γ (B *ᵥ (IP.preimage γ r).getD 0) := by
  rw [target]
  cases IP.preimage γ r with
  | none => simp only [Option.map_none, Option.getD_none, mulVec_zero]; rfl
  | some => rfl

end IP.Lattice.Inverse

end GroupOptimization
