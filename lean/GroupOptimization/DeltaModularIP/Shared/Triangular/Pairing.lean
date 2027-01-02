import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Splitting
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Binary triangular lists

We transpose the matrix so that labels index columns as in `Cap.Presents`. A cocycle is
recorded by its row coefficients, unique for a full binary row basis.
The disjointness and pairing tests impose no conditions below the diagonal.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix

variable {ι : Type} {r k : ℕ}

/-- An integral lift of a basis of the binary space on the same labels. -/
def Lifts (A : Matrix (Fin r) ι ℤ) (U : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row ∧ Binary.rowSpace A = U

/-- Binary word read by a row parameter. -/
def cocycle (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod 2) : ι → ZMod 2 :=
  t ᵥ* A.map (Int.castRingHom (ZMod 2))

/-- Disjoint supports, with the vanishing condition on the second word. -/
def Apart (x y : ι → ZMod 2) : Prop := ∀ e, x e ≠ 0 → y e = 0

/-- The integral representative with entries in {0,1}. -/
def digits (x : ι → ZMod 2) : ι → ℤ := fun e => (x e).val

variable [Fintype ι]

/-- For a cycle all entries of the matrix product are even. -/
def halfCycle (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) : Fin r → ℤ :=
  fun i => (A *ᵥ digits x) i / 2

/-- The pairing is used on a cycle and a disjoint cocycle. Its formula is
total to simplify restrictions to rectangles of disjoint pairs. -/
def pairing (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) (t : Fin r → ZMod 2) : ZMod 2 :=
  t ⬝ᵥ (fun i => (halfCycle A x i : ZMod 2))

/-- A length-`k` triangular list on a fixed lift. -/
structure IsList (A : Matrix (Fin r) ι ℤ)
    (x : Fin k → ι → ZMod 2) (t : Fin k → Fin r → ZMod 2) : Prop where
  cycle : ∀ i, x i ∈ Binary.dual (Binary.rowSpace A)
  apart : ∀ i j, i ≤ j → Apart (x i) (cocycle A (t j))
  diagonal : ∀ i, pairing A (x i) (t i) ≠ 0
  upper : ∀ i j, i < j → pairing A (x i) (t j) = 0

/-- The greatest length on this lift. We prove attainment on every lift. -/
def maxLength (A : Matrix (Fin r) ι ℤ) : ℕ :=
  sSup {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, IsList A x t}

/-- The minimum over all integral lifts of binary bases. -/
def tau (U : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ :=
  sInf {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A = m}

end GroupOptimization.DeltaModularIP.Shared.Triangular

end

/-! # Cycles, row parameters and the binary pairing -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Submodule

variable {ι : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {x y : ι → ZMod 2} {t : Fin r → ZMod 2}

@[simp] theorem digits_zero : digits (0 : ι → ZMod 2) = 0 := by
  funext e
  simp [digits]

@[simp] theorem cast_digits (x : ι → ZMod 2) (e : ι) :
    (digits x e : ZMod 2) = x e := by simp [digits]

theorem mem_rowSpace_iff :
    y ∈ Binary.rowSpace A ↔ ∃ t, cocycle A t = y := by
  simp only [Binary.rowSpace, mem_span_range_iff_exists_fun, cocycle, vecMul_eq_sum]
  rfl

theorem cocycle_mem (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod 2) :
    cocycle A t ∈ Binary.rowSpace A :=
  mem_rowSpace_iff.mpr ⟨t, rfl⟩

theorem Lifts.cocycle_injective {U : Submodule (ZMod 2) (ι → ZMod 2)} (h : Lifts A U) :
    Function.Injective (cocycle A) := by
  intro s t he
  have hz : (s - t) ᵥ* A.map (Int.castRingHom (ZMod 2)) = 0 := by
    rw [sub_vecMul, sub_eq_zero]
    exact he
  rw [vecMul_eq_sum] at hz
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h.1 (s - t) hz))

variable [Fintype ι]

theorem cycle_iff :
    x ∈ Binary.dual (Binary.rowSpace A) ↔ A.map (Int.castRingHom (ZMod 2)) *ᵥ x = 0 := by
  constructor
  · intro h
    exact funext fun i => Binary.mem_dual.mp h _ (subset_span ⟨i, rfl⟩)
  · intro h
    apply Binary.mem_dual.mpr
    intro y hy
    obtain ⟨t, rfl⟩ := mem_rowSpace_iff.mp hy
    rw [cocycle, ← dotProduct_mulVec, h, dotProduct_zero]

theorem twice_halfCycle (hx : x ∈ Binary.dual (Binary.rowSpace A)) :
    (2 : ℤ) • halfCycle A x = A *ᵥ digits x := by
  funext i
  apply Int.mul_ediv_cancel'
  have hi : (((A *ᵥ digits x) i : ℤ) : ZMod 2) = 0 := by
    simpa [mulVec, dotProduct] using congrFun (cycle_iff.mp hx) i
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi

theorem pairing_add_right (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2)
    (s t : Fin r → ZMod 2) :
    pairing A x (s + t) = pairing A x s + pairing A x t := by
  simp only [pairing, add_dotProduct]

theorem pairing_eq_lift (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2)
    {u : Fin r → ℤ} (hu : ∀ i, (u i : ZMod 2) = t i) :
    pairing A x t = ((u ⬝ᵥ halfCycle A x : ℤ) : ZMod 2) := by
  simp [pairing, dotProduct, hu]

/-- Any integral cycle representative can be used if it is supported where
the cocycle vanishes. In particular this includes lifts supported on the
cycle itself, as well as sums of lifts in a disjoint rectangle. -/
theorem pairing_eq_of_twice (hx : x ∈ Binary.dual (Binary.rowSpace A))
    (hd : Apart x (cocycle A t)) {u : ι → ℤ} (hu : ∀ e, (u e : ZMod 2) = x e)
    (hs : ∀ e, cocycle A t e ≠ 0 → u e = 0) {w : Fin r → ℤ}
    (hw : (2 : ℤ) • w = A *ᵥ u) :
    pairing A x t = t ⬝ᵥ (fun i => (w i : ZMod 2)) := by
  have he (e : ι) : (2 : ℤ) ∣ u e - digits x e := by
    have hz : ((u e - digits x e : ℤ) : ZMod 2) = 0 := by simp [hu]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  choose z hz using he
  have hz' : u - digits x = (2 : ℤ) • z := funext hz
  have eq : w - halfCycle A x = A *ᵥ z := by
    have h2 : (2 : ℤ) • (w - halfCycle A x) = (2 : ℤ) • A *ᵥ z := by
      rw [smul_sub, hw, twice_halfCycle hx, ← mulVec_sub, hz', mulVec_smul]
    exact funext fun i => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrFun h2 i)
  have hm : (fun i => (w i : ZMod 2)) - (fun i => (halfCycle A x i : ZMod 2)) =
      A.map (Int.castRingHom (ZMod 2)) *ᵥ (fun e => (z e : ZMod 2)) := by
    funext i
    simpa [mulVec, dotProduct] using congrArg (Int.cast : ℤ → ZMod 2) (congrFun eq i)
  symm
  rw [pairing, ← sub_eq_zero, ← dotProduct_sub, hm, dotProduct_mulVec]
  change cocycle A t ⬝ᵥ _ = 0
  apply Finset.sum_eq_zero
  intro e _
  by_cases hy : cocycle A t e = 0
  · simp [hy]
  · have hx0 := not_ne_iff.mp (fun he => hy (hd e he))
    have hze := hz e
    rw [hs e hy, digits, hx0] at hze
    simp at hze
    simp [hze]

theorem pairing_add_left (hx : x ∈ Binary.dual (Binary.rowSpace A))
    (hy : y ∈ Binary.dual (Binary.rowSpace A))
    (hdx : Apart x (cocycle A t)) (hdy : Apart y (cocycle A t)) :
    pairing A (x + y) t = pairing A x t + pairing A y t := by
  have hs (e : ι) (he : cocycle A t e ≠ 0) : x e = 0 ∧ y e = 0 :=
    ⟨not_ne_iff.mp (fun h => he (hdx e h)), not_ne_iff.mp (fun h => he (hdy e h))⟩
  have hd : Apart (x + y) (cocycle A t) := by
    intro e he
    by_contra hc
    exact he (by simp [(hs e hc).1, (hs e hc).2])
  rw [pairing_eq_of_twice (u := digits x + digits y) (w := halfCycle A x + halfCycle A y)
      (Submodule.add_mem _ hx hy) hd (by intro e; simp)
      (by intro e he; simp [digits, (hs e he).1, (hs e he).2])
      (by rw [smul_add, twice_halfCycle hx, twice_halfCycle hy, mulVec_add])]
  simp [pairing, dotProduct, mul_add, Finset.sum_add_distrib]

/-- The original integral formula, allowing arbitrary lifts of the parameter
and arbitrary support-preserving lifts of the cycle. -/
theorem pairing_eq_div_two (hx : x ∈ Binary.dual (Binary.rowSpace A))
    (hd : Apart x (cocycle A t)) {u : ι → ℤ} {b : Fin r → ℤ}
    (hu : ∀ e, (u e : ZMod 2) = x e) (hs : ∀ e, x e = 0 → u e = 0)
    (hb : ∀ i, (b i : ZMod 2) = t i) :
    pairing A x t = (((b ⬝ᵥ A *ᵥ u) / 2 : ℤ) : ZMod 2) := by
  have he (i : Fin r) : (2 : ℤ) ∣ (A *ᵥ u) i := by
    have hi : (((A *ᵥ u) i : ℤ) : ZMod 2) = 0 := by
      simpa [mulVec, dotProduct, hu] using congrFun (cycle_iff.mp hx) i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
  choose w hw using he
  have hw' : (2 : ℤ) • w = A *ᵥ u := (funext hw).symm
  rw [pairing_eq_of_twice hx hd hu
      (fun e h => hs e (not_ne_iff.mp (fun he => h (hd e he)))) hw',
    ← hw', dotProduct_smul, smul_eq_mul, Int.mul_ediv_cancel_left _ (by decide)]
  simp [dotProduct, hb]

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# Attainment of the maximum and minimum triangular lengths

The cycles at distinct positions must differ by the two tests against the
later cocycle. This bounds all lengths on a finite ground set. Conversely,
a binary basis always has an integral representative, so the minimum over
lifts is nonempty as well.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Module Submodule

variable {ι : Type} [Fintype ι] {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}

theorem IsList.injective (h : IsList A x t) : Function.Injective x := by
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (h.diagonal j (he ▸ h.upper i j hij))
  · exact hij
  · exact False.elim (h.diagonal i (he.symm ▸ h.upper j i hij))

private theorem lengths_bdd (A : Matrix (Fin r) ι ℤ) :
    BddAbove {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, IsList A x t} := by
  classical
  refine ⟨Fintype.card (ι → ZMod 2), ?_⟩
  rintro k ⟨x, t, h⟩
  simpa using Fintype.card_le_of_injective x h.injective

theorem IsList.le_maxLength (h : IsList A x t) : k ≤ maxLength A :=
  le_csSup (lengths_bdd A) ⟨x, t, h⟩

theorem exists_longest (A : Matrix (Fin r) ι ℤ) :
    ∃ x : Fin (maxLength A) → ι → ZMod 2, ∃ t, IsList A x t := by
  have hn : {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, IsList A x t}.Nonempty :=
    ⟨0, Fin.elim0, Fin.elim0, by constructor <;> intro i <;> exact i.elim0⟩
  exact Nat.sSup_mem hn (lengths_bdd A)

theorem exists_lift (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U := by
  let b := finBasis (ZMod 2) U
  let A := Matrix.of fun i => digits (b i).val
  have he : (A.map (Int.castRingHom (ZMod 2))).row = U.subtype ∘ b := by
    funext i e
    exact cast_digits (b i).val e
  refine ⟨_, A, ?_, ?_⟩
  · rw [he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  · rw [Binary.rowSpace, he, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

theorem exists_optimal (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A = tau U := by
  obtain ⟨r, A, hA⟩ := exists_lift U
  have hn : {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A = m}.Nonempty :=
    ⟨_, r, A, hA, rfl⟩
  exact Nat.sInf_mem hn

theorem Lifts.tau_le (h : Lifts A U) : tau U ≤ maxLength A :=
  Nat.sInf_le (s := {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A = m})
    ⟨r, A, h, rfl⟩

/-- Vanishing of the pairing throughout its domain is the zero-length case. -/
theorem maxLength_eq_zero_iff : maxLength A = 0 ↔
    ∀ u ∈ Binary.dual (Binary.rowSpace A), ∀ s, Apart u (cocycle A s) → pairing A u s = 0 := by
  constructor
  · intro hz u hu s hd
    by_contra hn
    have h : IsList A (fun _ : Fin 1 => u) (fun _ => s) :=
      ⟨fun _ => hu, fun _ _ _ => hd, fun _ => hn, fun i j hij => by omega⟩
    have := h.le_maxLength
    omega
  · intro h
    obtain ⟨x, t, hl⟩ := exists_longest A
    by_contra hn
    let i : Fin (maxLength A) := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact hl.diagonal i (h _ (hl.cycle i) _ (hl.apart i i le_rfl))

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# Rational bases adapted to the successive cycle supports

At each stage extend the independent set chosen at the preceding stage.
Extending once more on all labels produces a full basis without dropping
any of the witnesses to earlier spanning conditions.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Submodule Module

variable {ι : Type} {r k : ℕ} {A : Matrix (Fin r) ι ℤ} {L : Submodule ℚ (ι → ℚ)}

/-- Union of the supports of the first `n` words. -/
def initialSupport (x : Fin k → ι → ZMod 2) (n : ℕ) : Set ι :=
  {e | ∃ i, i.val < n ∧ x i e ≠ 0}

theorem initialSupport_mono (x : Fin k → ι → ZMod 2) : Monotone (initialSupport x) := by
  rintro _ _ h e ⟨i, hi, he⟩
  exact ⟨i, hi.trans_le h, he⟩

/-- The selected columns in each initial support span all columns there
over the rationals. No assumption of binary nonsingularity is imposed. -/
structure Adapted (A : Matrix (Fin r) ι ℤ)
    (x : Fin k → ι → ZMod 2) (I : Fin r → ι) : Prop where
  nonsingular : (A.submatrix id I).det ≠ 0
  covers : ∀ j : Fin k, ∀ e ∈ initialSupport x (j.val + 1),
    (A.map (Int.castRingHom ℚ)).col e ∈
      span ℚ (((A.map (Int.castRingHom ℚ)).col ∘ I) '' (I ⁻¹' initialSupport x (j.val + 1)))

private theorem extend_along_chain {V : Type} [AddCommGroup V] [Module ℚ V]
    (v : ι → V) (S : ℕ → Set ι) (hs : Monotone S) (n : ℕ) :
    ∃ B ⊆ S n, LinearIndepOn ℚ v B ∧ ∀ j < n,
      v '' S (j + 1) ⊆ span ℚ (v '' (B ∩ S (j + 1))) := by
  induction n with
  | zero => exact ⟨∅, Set.empty_subset _, linearIndepOn_empty ℚ v, by simp⟩
  | succ n ih =>
    obtain ⟨B, hb, hi, hc⟩ := ih
    obtain ⟨C, hC, hbc, hsp, hli⟩ :=
      exists_linearIndepOn_extension hi (hb.trans (hs (Nat.le_succ n)))
    refine ⟨C, hC, hli, ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact (hc j h).trans (span_mono (Set.image_mono (Set.inter_subset_inter_left _ hbc)))
    · rwa [Set.inter_eq_left.mpr hC]

/-- An adapted basis exists for every finite sequence of words, including
the empty sequence and the rank-zero case. -/
theorem exists_adapted [Fintype ι] (h : Cap.Presents A L) (x : Fin k → ι → ZMod 2) :
    ∃ I, Adapted A x I := by
  classical
  let M := A.map (Int.castRingHom ℚ)
  obtain ⟨B, _, hb, hc⟩ :=
    extend_along_chain M.col (initialSupport x) (initialSupport_mono x) k
  obtain ⟨C, _, hbc, hsp, hi⟩ := exists_linearIndepOn_extension hb (Set.subset_univ _)
  rw [Set.image_univ] at hsp
  have he : span ℚ (Set.range (M.col ∘ (Subtype.val : C → ι))) =
      span ℚ (Set.range M.col) := by
    rw [Set.range_comp, Subtype.range_coe]
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr hsp)
  have hl : LinearIndependent ℚ (M.col ∘ (Subtype.val : C → ι)) := hi
  have hr : Fintype.card (Fin r) = Fintype.card C := by
    rw [← finrank_span_eq_card h.1, ← finrank_span_eq_card hl, he,
      ← M.rank_eq_finrank_span_cols, M.rank_eq_finrank_span_row]
  let a := Fintype.equivOfCardEq hr
  let I := (Subtype.val : C → ι) ∘ a
  refine ⟨I, ?_, ?_⟩
  · have hind : LinearIndependent ℚ (M.submatrix id I).col := hl.comp a a.injective
    have hn := ((isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp hind)).ne_zero
    apply Int.cast_ne_zero (α := ℚ) |>.mp
    rw [Int.cast_det]
    exact hn
  · intro j e he
    apply span_mono _ (hc j.val j.isLt (Set.mem_image_of_mem M.col he))
    rintro _ ⟨l, ⟨hl, hs⟩, rfl⟩
    obtain ⟨i, hi⟩ := a.surjective ⟨l, hbc hl⟩
    have hie : I i = l := congrArg Subtype.val hi
    exact ⟨i, show I i ∈ _ from hie.symm ▸ hs, congrArg M.col hie⟩

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# Cycles on a restricted coordinate space

Pin a set of labels to zero and pull the remaining coordinates back along
a map. On cycles, extend the pullback transpose by corrections supported
on the pinned labels. A right inverse on the span of the pinned columns
makes this choice linear and independent of the individual cycle.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Submodule Binary

variable {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C : Set ι} {f : κ → ι}

/-- A parameter whose cocycle vanishes on the pinned labels. -/
def Pinned (A : Matrix (Fin r) ι ℤ) (C : Set ι) (t : Fin r → ZMod 2) : Prop :=
  ∀ e ∈ C, cocycle A t e = 0

/-- Project to the indicated coordinates after imposing the zero constraints. -/
def Restriction (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) : Prop :=
  ∀ y, y ∈ V ↔ ∃ t, Pinned A C t ∧ cocycle A t ∘ f = y

/-- Integer matrix of the coordinate map. -/
def select (f : κ → ι) : Matrix ι κ ℤ := by
  classical
  exact Matrix.of fun i j => if f j = i then 1 else 0

variable [Fintype ι]

theorem vecMul_select (x : ι → ZMod 2) (f : κ → ι) :
    x ᵥ* (select f).map (Int.castRingHom (ZMod 2)) = x ∘ f := by
  classical
  funext j
  simp [vecMul, dotProduct, select]

variable [Fintype κ]

private theorem Restriction.mem_range [Fintype C] (h : Restriction A C f V)
    {x : κ → ZMod 2} (hx : x ∈ dual V) :
    let R := A.map (Int.castRingHom (ZMod 2))
    let D := R * (select (Subtype.val : C → ι)).map (Int.castRingHom (ZMod 2))
    let J := R * (select f).map (Int.castRingHom (ZMod 2))
    J *ᵥ x ∈ LinearMap.range D.mulVecLin := by
  intro R D J
  rw [← dual_dual (LinearMap.range _)]
  apply mem_dual.mpr
  intro t ht
  have hp : Pinned A C t := by
    have hz : t ᵥ* D = 0 := by
      funext i
      rw [range_mulVecLin] at ht
      rw [vecMul, dotProduct_comm]
      exact mem_dual.mp ht _ (subset_span ⟨i, rfl⟩)
    unfold D at hz
    rw [← vecMul_vecMul, vecMul_select] at hz
    exact fun e he => congrFun hz ⟨e, he⟩
  unfold J
  rw [dotProduct_mulVec, ← vecMul_vecMul, vecMul_select]
  exact mem_dual.mp hx _ ((h _).mpr ⟨t, hp, rfl⟩)

/-- A correction supported only in the pinned coordinates. -/
theorem Restriction.correction [Fintype C] (h : Restriction A C f V) :
    ∃ K : Matrix C κ ℤ, ∀ x ∈ dual V,
      ((select f - select (Subtype.val : C → ι) * K).map (Int.castRingHom (ZMod 2))) *ᵥ x ∈
        dual (Binary.rowSpace A) := by
  classical
  let R := A.map (Int.castRingHom (ZMod 2))
  let D := R * (select (Subtype.val : C → ι)).map (Int.castRingHom (ZMod 2))
  let J := R * (select f).map (Int.castRingHom (ZMod 2))
  obtain ⟨p, hp⟩ := D.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    D.mulVecLin.range_rangeRestrict
  obtain ⟨q, hq⟩ := p.exists_extend
  let N := LinearMap.toMatrix' (q.comp J.mulVecLin)
  let K := Matrix.of fun i => digits (N i)
  have hk : K.map (Int.castRingHom (ZMod 2)) = N := by
    ext i j
    exact cast_digits _ _
  refine ⟨K, ?_⟩
  intro x hx
  let y : LinearMap.range D.mulVecLin := ⟨J *ᵥ x, h.mem_range hx⟩
  have he : N *ᵥ x = p y := by
    unfold N
    rw [LinearMap.toMatrix'_mulVec]
    exact DFunLike.congr_fun hq y
  rw [cycle_iff, Matrix.map_sub, Matrix.map_mul, hk, sub_mulVec, mulVec_sub,
    ← mulVec_mulVec, he, mulVec_mulVec, mulVec_mulVec, sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun hp y).symm
  exact map_sub _

/-- Integral columns implementing the extension of cycles, with a prescribed
support pattern and the transpose action on cocycles. -/
structure CycleMap (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (H : Matrix ι κ ℤ) : Prop where
  support : ∀ e ∉ C, ∀ j, f j ≠ e → H e j = 0
  read : ∀ t, Pinned A C t →
    cocycle A t ᵥ* H.map (Int.castRingHom (ZMod 2)) = cocycle A t ∘ f
  cycle : ∀ x ∈ dual V, H.map (Int.castRingHom (ZMod 2)) *ᵥ x ∈ dual (Binary.rowSpace A)

theorem Restriction.exists_cycleMap (h : Restriction A C f V) :
    ∃ H, CycleMap A C f V H := by
  classical
  obtain ⟨K, hK⟩ := h.correction
  refine ⟨_, ?_, ?_, hK⟩
  · intro e he j hj
    have hz (i : C) : (i.val : ι) ≠ e := fun hi => he (hi ▸ i.property)
    simp [select, Matrix.mul_apply, hj, hz]
  · intro t ht
    have hz : cocycle A t ∘ (Subtype.val : C → ι) = 0 := funext fun i => ht _ i.property
    rw [Matrix.map_sub, Matrix.map_mul, vecMul_sub, ← vecMul_vecMul,
      vecMul_select, vecMul_select, hz, zero_vecMul, sub_zero]
    exact map_sub _

end GroupOptimization.DeltaModularIP.Shared.Triangular

end

/-!
# Choosing parameter lifts with a vanishing test

A minor basis can be lifted row by row. When the active pair is available,
lift each row in the kernel of its cycle test. Every linear combination
then lies in the same kernel. This builds the correction
directly into the choice of lifted parameters.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Submodule Binary

variable {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ} {H : Matrix ι κ ℤ}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C : Set ι} {f : κ → ι}

/-- Each minor cocycle admits a lift annihilated by the test `q`. -/
def Vanishing (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (q : Fin r → ZMod 2) : Prop :=
  ∀ y ∈ V, ∃ t, Pinned A C t ∧ cocycle A t ∘ f = y ∧ t ⬝ᵥ q = 0

theorem Restriction.vanishing_zero (h : Restriction A C f V) :
    Vanishing A C f V 0 := by
  intro y hy
  obtain ⟨t, ht, he⟩ := (h y).mp hy
  exact ⟨t, ht, he, dotProduct_zero _⟩

theorem Restriction.vanishing_of_active (h : Restriction A C f V)
    {t₀ q : Fin r → ZMod 2} (hp : Pinned A C t₀) (hz : cocycle A t₀ ∘ f = 0)
    (ha : t₀ ⬝ᵥ q ≠ 0) : Vanishing A C f V q := by
  intro y hy
  obtain ⟨t, ht, he⟩ := (h y).mp hy
  by_cases hq : t ⬝ᵥ q = 0
  · exact ⟨t, ht, he, hq⟩
  have heq : t ⬝ᵥ q = t₀ ⬝ᵥ q :=
    (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ hq ha
  have hc : cocycle A (t - t₀) = cocycle A t - cocycle A t₀ := sub_vecMul _ _ _
  refine ⟨t - t₀, ?_, ?_, by rw [sub_dotProduct, heq, sub_self]⟩
  · intro e hC
    rw [hc, Pi.sub_apply, ht e hC, hp e hC, sub_self]
  · funext j
    rw [hc, Function.comp_apply, Pi.sub_apply]
    have hz' : cocycle A t₀ (f j) = 0 := congrFun hz j
    rw [hz', sub_zero]
    exact congrFun he j

variable [Fintype ι] [Fintype κ]

/-- Choose an integral matrix of lifted parameters. Each parameter upstairs
is pinned and annihilates the same test. -/
theorem CycleMap.exists_parameters (h : CycleMap A C f V H) {q : Fin r → ZMod 2}
    (hv : Vanishing A C f V q) :
    ∃ (s : ℕ) (P : Matrix (Fin s) (Fin r) ℤ), Lifts (P * A * H) V ∧
      ∀ t : Fin s → ZMod 2, Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod 2))) ∧
        (t ᵥ* P.map (Int.castRingHom (ZMod 2))) ⬝ᵥ q = 0 := by
  obtain ⟨s, B, hB⟩ := exists_lift V
  let M := B.map (Int.castRingHom (ZMod 2))
  have hm (i : Fin s) : M.row i ∈ V := by
    rw [← hB.2]
    exact subset_span ⟨i, rfl⟩
  choose p hp he hq using fun i => hv _ (hm i)
  let P := Matrix.of fun i => digits (p i)
  have hP : P.map (Int.castRingHom (ZMod 2)) = Matrix.of p := by
    ext i j
    exact cast_digits _ _
  have hM : (P * A * H).map (Int.castRingHom (ZMod 2)) = M := by
    rw [Matrix.map_mul, Matrix.map_mul, hP]
    ext i j
    exact congrFun ((h.read _ (hp i)).trans (he i)) j
  refine ⟨s, P, ?_, ?_⟩
  · rw [Lifts, Binary.rowSpace, hM]
    exact hB
  · intro t
    rw [hP]
    constructor
    · intro e hC
      rw [cocycle, vecMul_vecMul]
      have hz : ((Matrix.of p) * A.map (Int.castRingHom (ZMod 2))).col e = 0 :=
        funext fun i => hp i _ hC
      exact (congrArg (dotProduct t) hz).trans (dotProduct_zero _)
    · have hz : Matrix.of p *ᵥ q = 0 := funext hq
      rw [← dotProduct_mulVec, hz, dotProduct_zero]

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # Transporting triangular lists from a coordinate minor -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r s k : ℕ}
  {A : Matrix (Fin r) ι ℤ} {H : Matrix ι κ ℤ} {P : Matrix (Fin s) (Fin r) ℤ}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C : Set ι} {f : κ → ι}

private theorem CycleMap.vanish (h : CycleMap A C f V H) {x : κ → ZMod 2}
    {t : Fin r → ZMod 2} (hp : Pinned A C t) (hd : Apart x (cocycle A t ∘ f)) :
    ∀ e, cocycle A t e ≠ 0 → (H *ᵥ digits x) e = 0 := by
  intro e he
  apply Finset.sum_eq_zero
  intro j _
  by_cases hje : f j = e
  · have hx : x j = 0 := by
      by_contra hn
      exact he (hje ▸ (show cocycle A t (f j) = 0 from hd j hn))
    simp [digits, hx]
  · simp [h.support e (fun hC => he (hp e hC)) j hje]

omit [Fintype ι] in
private theorem cast_product (H : Matrix ι κ ℤ) (x : κ → ZMod 2) (e : ι) :
    (((H *ᵥ digits x) e : ℤ) : ZMod 2) =
      (H.map (Int.castRingHom (ZMod 2)) *ᵥ x) e := by
  simp [mulVec, dotProduct]

theorem CycleMap.transfer (h : CycleMap A C f V H) (hl : Lifts (P * A * H) V)
    {x : κ → ZMod 2} (hx : x ∈ dual V) {t : Fin s → ZMod 2}
    (hp : Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod 2))))
    (hd : Apart x (cocycle (P * A * H) t)) :
    let u := t ᵥ* P.map (Int.castRingHom (ZMod 2))
    let y := H.map (Int.castRingHom (ZMod 2)) *ᵥ x
    Apart y (cocycle A u) ∧ pairing A y u = pairing (P * A * H) x t := by
  intro u y
  have hr : cocycle (P * A * H) t = cocycle A u ∘ f := by
    rw [cocycle, Matrix.map_mul, Matrix.map_mul, ← vecMul_vecMul, ← vecMul_vecMul]
    exact h.read u hp
  rw [hr] at hd
  have hv := h.vanish hp hd
  have hd' : Apart y (cocycle A u) := by
    intro e he
    by_contra hn
    exact he ((cast_product H x e).symm.trans (by rw [hv e hn, Int.cast_zero]))
  refine ⟨hd', ?_⟩
  have hy : y ∈ dual (Binary.rowSpace A) := h.cycle x hx
  have he (i : Fin r) : (2 : ℤ) ∣ (A *ᵥ H *ᵥ digits x) i := by
    have he' : (((A *ᵥ H *ᵥ digits x) i : ℤ) : ZMod 2) = 0 := by
      have hcast : (Int.castRingHom (ZMod 2)) ∘ (H *ᵥ digits x) = y :=
        funext (cast_product H x)
      change (Int.castRingHom (ZMod 2)) _ = 0
      rw [RingHom.map_mulVec, hcast]
      exact congrFun (cycle_iff.mp hy) i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he'
  choose w hw using he
  have hw' : (2 : ℤ) • w = A *ᵥ H *ᵥ digits x := (funext hw).symm
  have hc : x ∈ dual (Binary.rowSpace (P * A * H)) := by rw [hl.2]; exact hx
  have hhalf : halfCycle (P * A * H) x = P *ᵥ w := by
    have h2 : (2 : ℤ) • halfCycle (P * A * H) x = (2 : ℤ) • P *ᵥ w := by
      rw [twice_halfCycle hc, ← mulVec_smul, hw', mulVec_mulVec, mulVec_mulVec]
    exact funext fun i => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrFun h2 i)
  rw [pairing_eq_of_twice hy hd' (cast_product H x) hv hw', pairing, hhalf]
  unfold u
  rw [← dotProduct_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

/-- Lift a longest list from a suitable basis of the minor. Its length is
at least the minimum for the minor. Every cycle is supported in the pinned
or retained labels, and every parameter satisfies the given linear test. -/
theorem Restriction.lift_list (h : Restriction A C f V) {q : Fin r → ZMod 2}
    (hv : Vanishing A C f V q) :
    ∃ (k : ℕ) (x : Fin k → ι → ZMod 2) (t : Fin k → Fin r → ZMod 2),
      tau V ≤ k ∧ IsList A x t ∧
      (∀ i e, e ∉ C → e ∉ Set.range f → x i e = 0) ∧
      (∀ i, Pinned A C (t i) ∧ t i ⬝ᵥ q = 0) := by
  obtain ⟨H, hH⟩ := h.exists_cycleMap
  obtain ⟨s, P, hl, hp⟩ := hH.exists_parameters hv
  obtain ⟨x, t, hlist⟩ := exists_longest (P * A * H)
  let X := fun i => H.map (Int.castRingHom (ZMod 2)) *ᵥ x i
  let T := fun i => t i ᵥ* P.map (Int.castRingHom (ZMod 2))
  have hx (i) : x i ∈ dual V := by rw [← hl.2]; exact hlist.cycle i
  have ht (i j) (hij : i ≤ j) :
      Apart (X i) (cocycle A (T j)) ∧ pairing A (X i) (T j) = pairing (P * A * H) (x i) (t j) :=
    hH.transfer hl (hx i) (hp (t j)).1 (hlist.apart i j hij)
  refine ⟨_, X, T, hl.tau_le, ?_, ?_, fun i => hp (t i)⟩
  · refine ⟨fun i => hH.cycle _ (hx i), fun i j hij => (ht i j hij).1, ?_, ?_⟩
    · intro i
      rw [(ht i i le_rfl).2]
      exact hlist.diagonal i
    · intro i j hij
      rw [(ht i j hij.le).2]
      exact hlist.upper i j hij
  · intro i e he hn
    apply Finset.sum_eq_zero
    intro j _
    simp [hH.support e he j (fun hj => hn ⟨j, hj⟩)]

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # A power of two from successive lattice extensions -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Submodule

/-- Adjoining the vectors one by one costs an even relative index at each
step. The test at step `j` only needs to vanish on the part of the original
lattice in `U j`, provided this subspace contains the prefix through `j`. -/
theorem pow_two_dvd_index {E : Type} [AddCommGroup E] {k : ℕ}
    (P : Submodule ℤ E) (v : Fin k → E) (U : Fin k → Submodule ℤ E)
    (f : Fin k → E →ₗ[ℤ] ZMod 2) (hv : ∀ i j, i ≤ j → v i ∈ U j)
    (hp : ∀ j u, u ∈ P → u ∈ U j → f j u = 0)
    (hu : ∀ i j, i < j → f j (v i) = 0) (hd : ∀ j, f j (v j) ≠ 0) :
    2 ^ k ∣ P.toAddSubgroup.index := by
  let B := fun n : ℕ => span ℤ (v '' {i | i.val < n})
  let H := fun n => (P ⊔ B n).toAddSubgroup
  have hstep (j : Fin k) : 2 * (H (j.val + 1)).index ∣ (H j.val).index := by
    have hb : B j.val ≤ B (j.val + 1) :=
      span_mono (Set.image_mono (fun _ hi => Nat.lt_succ_of_lt hi))
    have hle : H j.val ≤ H (j.val + 1) := sup_le_sup_left hb P
    have hm : v j ∈ H (j.val + 1) :=
      mem_sup_right (subset_span ⟨j, Nat.lt_succ_self j.val, rfl⟩)
    let d := (H j.val).relIndex (H (j.val + 1))
    have hmem : d • v j ∈ P ⊔ B j.val := (H j.val).nsmul_relIndex_mem hm
    obtain ⟨a, ha, b, hb', he⟩ := mem_sup.mp hmem
    have hB : B j.val ≤ U j ⊓ LinearMap.ker (f j) := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hv i j (le_of_lt (show i < j from hi)), hu i j hi⟩
    have ha' : a ∈ U j := by
      rw [eq_sub_of_add_eq he]
      exact (U j).sub_mem ((U j).nsmul_mem (hv j j le_rfl) _) (hB hb').1
    have heven : 2 ∣ d := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have hz := congrArg (f j) he
      rw [map_add, hp j a ha ha', LinearMap.mem_ker.mp (hB hb').2, zero_add,
        map_nsmul, nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz.symm).resolve_right (hd j)
    rw [← AddSubgroup.relIndex_mul_index hle]
    exact mul_dvd_mul_right heven _
  have hdiv (n : ℕ) (hn : n ≤ k) : 2 ^ n * (H n).index ∣ P.toAddSubgroup.index := by
    induction n with
    | zero =>
      have hz : B 0 = ⊥ := by simp [B]
      simp [H, hz]
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_dvd_mul_left _ (hstep ⟨n, hn⟩)).trans (ih (by omega))
  exact (dvd_mul_right _ _).trans (hdiv k le_rfl)

/-- The index of the column lattice of a nonsingular integer matrix. -/
theorem index_span_cols {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    (span ℤ (Set.range A.col)).toAddSubgroup.index = A.det.natAbs := by
  let b := Module.Basis.span (Matrix.linearIndependent_cols_of_det_ne_zero hA)
  change Nat.card ((ι → ℤ) ⧸ span ℤ (Set.range A.col)) = _
  rw [← natAbs_det_basis_change (Pi.basisFun ℤ ι) _ b, Module.Basis.det_apply]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, b]

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# Divisibility on adapted bases

The integer span of an independent family meets the rational span of a
subfamily in exactly its integer span. This makes the cocycle test vanish
on the part of the selected lattice supported in a prefix. Testing the
half-cycle vectors then supplies the even indices from `pow_two_dvd_index`.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Submodule

variable {ι : Type} {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2} {I : Fin r → ι}

/-- Entrywise rational inclusion. -/
private def ratVec : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℚ) where
  toFun u i := u i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem ratVec_mem {v : ι → Fin r → ℤ} {S : Set ι} {u : Fin r → ℤ}
    (h : u ∈ span ℤ (v '' S)) : ratVec u ∈ span ℚ ((ratVec ∘ v) '' S) := by
  let U := (span ℚ ((ratVec ∘ v) '' S)).restrictScalars ℤ
  suffices hle : span ℤ (v '' S) ≤ U.comap ratVec from hle h
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact subset_span ⟨i, hi, rfl⟩

private theorem mem_integer_span_of_mem_rational_span {v : ι → Fin r → ℤ}
    (h : LinearIndependent ℚ (ratVec ∘ v)) {S : Set ι} {u : Fin r → ℤ}
    (hu : u ∈ span ℤ (Set.range v)) (hq : ratVec u ∈ span ℚ ((ratVec ∘ v) '' S)) :
    u ∈ span ℤ (v '' S) := by
  have he : Set.range v = (v '' S) ∪ (v '' Sᶜ) := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ]
  rw [he, span_union] at hu
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hu
  have hz : ratVec b = 0 := by
    apply disjoint_def.mp (h.disjoint_span_image (disjoint_compl_right (a := S))) _ _
      (ratVec_mem hb)
    rw [map_add] at hq
    exact (Submodule.add_mem_iff_right _ (ratVec_mem ha)).mp hq
  have hb0 : b = 0 := by
    funext i
    exact Int.cast_eq_zero.mp (congrFun hz i : (b i : ℚ) = 0)
  simpa [hb0] using ha

/-- The mod-two test associated to a row parameter. -/
private def test (s : Fin r → ZMod 2) : (Fin r → ℤ) →ₗ[ℤ] ZMod 2 where
  toFun w := s ⬝ᵥ (fun i => (w i : ZMod 2))
  map_add' u v := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp [dotProduct, Finset.mul_sum, mul_left_comm]

private def prefixSpace (A : Matrix (Fin r) ι ℤ) (x : Fin k → ι → ZMod 2)
    (I : Fin r → ι) (j : Fin k) : Submodule ℤ (Fin r → ℤ) :=
  ((span ℚ (((A.map (Int.castRingHom ℚ)).col ∘ I) ''
    (I ⁻¹' initialSupport x (j.val + 1)))).restrictScalars ℤ).comap ratVec

variable [Fintype ι]

private theorem prefix_test_eq_zero (h : IsList A x t) (ha : Adapted A x I)
    (j : Fin k) (u : Fin r → ℤ) (hu : u ∈ span ℤ (Set.range (A.submatrix id I).col))
    (hq : u ∈ prefixSpace A x I j) : test (t j) u = 0 := by
  have hi : LinearIndependent ℚ (ratVec ∘ (A.submatrix id I).col) := by
    apply Matrix.linearIndependent_cols_of_det_ne_zero
      (A := (A.submatrix id I).map (fun z => (z : ℚ)))
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr ha.nonsingular
  have hm := mem_integer_span_of_mem_rational_span (S := I ⁻¹' initialSupport x (j.val + 1))
    hi hu hq
  suffices hle : span ℤ ((A.submatrix id I).col '' (I ⁻¹' initialSupport x (j.val + 1))) ≤
      LinearMap.ker (test (t j)) from hle hm
  apply span_le.mpr
  rintro _ ⟨l, ⟨i, hi, he⟩, rfl⟩
  exact h.apart i j (Nat.le_of_lt_succ hi) (I l) he

private theorem halfCycle_mem_prefix (h : IsList A x t) (ha : Adapted A x I)
    (i j : Fin k) (hij : i ≤ j) : halfCycle A (x i) ∈ prefixSpace A x I j := by
  let V := span ℚ (((A.map (Int.castRingHom ℚ)).col ∘ I) '' (I ⁻¹' initialSupport x (j.val + 1)))
  change ratVec (halfCycle A (x i)) ∈ V
  have he : (2 : ℚ) • ratVec (halfCycle A (x i)) =
      ∑ e, ((digits (x i) e : ℤ) : ℚ) • (A.map (Int.castRingHom ℚ)).col e := by
    funext l
    have he' := congrArg (Int.cast : ℤ → ℚ) (congrFun (twice_halfCycle (h.cycle i)) l)
    simpa [ratVec, Finset.sum_apply, mulVec, dotProduct, mul_comm] using he'
  have hm : (2 : ℚ) • ratVec (halfCycle A (x i)) ∈ V := by
    rw [he]
    apply V.sum_mem
    intro e _
    by_cases hx : x i e = 0
    · simp [digits, hx]
    exact V.smul_mem _ (ha.covers j e ⟨i, Nat.lt_succ_of_le hij, hx⟩)
  simpa using V.smul_mem (2 : ℚ)⁻¹ hm

/-- Every adapted full determinant absorbs a factor of two for each
position of the list, with no condition on its lower triangle. -/
theorem IsList.pow_two_dvd_magnitude (h : IsList A x t) (ha : Adapted A x I) :
    2 ^ k ∣ Cap.magnitude A I := by
  rw [Cap.magnitude, ← index_span_cols _ ha.nonsingular]
  exact pow_two_dvd_index _ (fun i => halfCycle A (x i)) (prefixSpace A x I)
    (fun j => test (t j)) (halfCycle_mem_prefix h ha) (prefix_test_eq_zero h ha)
    h.upper h.diagonal

end GroupOptimization.DeltaModularIP.Shared.Triangular
