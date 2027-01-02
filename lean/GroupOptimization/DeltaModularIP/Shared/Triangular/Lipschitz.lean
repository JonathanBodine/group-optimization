import GroupOptimization.DeltaModularIP.Shared.Flag.Tangle
import GroupOptimization.DeltaModularIP.Shared.Triangular.Chart

/-! # Monotonicity under coordinate minors and replication -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary Replication

variable {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}
  {C : Set ι} {f : κ → ι}

theorem Lifts.restriction_copies (h : Lifts A U) (f : κ → ι) :
    Restriction A ∅ f (copies U f) := by
  intro y
  rw [mem_copies, ← h.2]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := mem_rowSpace_iff.mp hz
    exact ⟨t, fun _ he => he.elim, rfl⟩
  · rintro ⟨t, _, rfl⟩
    exact ⟨_, cocycle_mem A t, rfl⟩

theorem Lifts.restriction_grade (h : Lifts A U) (C D : Set ι) :
    Restriction A C (Subtype.val : ↥(D \ C) → ι) (Flag.grade U C D) := by
  intro y
  rw [Flag.mem_grade, ← h.2]
  constructor
  · rintro ⟨z, hz, hp, he⟩
    obtain ⟨t, rfl⟩ := mem_rowSpace_iff.mp hz
    exact ⟨t, hp, funext he⟩
  · rintro ⟨t, hp, rfl⟩
    exact ⟨_, cocycle_mem A t, hp, fun _ => rfl⟩

theorem Lifts.restriction_section (h : Lifts A U) (S : Set ι) :
    Restriction A Sᶜ (Subtype.val : S → ι) (sectionSpace U S) := by
  intro y
  rw [mem_sectionSpace, ← h.2]
  constructor
  · rintro ⟨z, hz, hp, rfl⟩
    obtain ⟨t, rfl⟩ := mem_rowSpace_iff.mp hz
    exact ⟨t, fun e he => congrFun hp ⟨e, he⟩, rfl⟩
  · rintro ⟨t, hp, rfl⟩
    exact ⟨_, cocycle_mem A t, funext fun i => hp _ i.property, rfl⟩

variable [Fintype ι] [Fintype κ]

theorem Restriction.tau_le_maxLength (h : Restriction A C f V) :
    tau V ≤ maxLength A := by
  obtain ⟨_, _, _, hk, hl, _⟩ := h.lift_list h.vanishing_zero
  exact hk.trans hl.le_maxLength

theorem tau_copies_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (f : κ → ι) :
    tau (copies U f) ≤ tau U := by
  obtain ⟨_, _, hA, he⟩ := exists_optimal U
  exact (hA.restriction_copies f).tau_le_maxLength.trans_eq he

theorem tau_project_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) [Fintype S] :
    tau (project U S) ≤ tau U :=
  tau_copies_le U (Subtype.val : S → ι)

theorem tau_sectionSpace_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) [Fintype S] :
    tau (sectionSpace U S) ≤ tau U := by
  obtain ⟨_, _, hA, he⟩ := exists_optimal U
  exact (hA.restriction_section S).tau_le_maxLength.trans_eq he

theorem tau_minor_le (h : Minor U V) : tau V ≤ tau U := by
  rename_i e g
  revert g
  induction h with
  | refl =>
    intro g
    obtain rfl := Subsingleton.elim g e
    exact le_rfl
  | @project κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    exact (tau_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    exact (tau_sectionSpace_le V S).trans ih

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# Strict descent across an active gap

The fixed cycle determines a test on parameters. On the middle interval,
subtract its paired parameter from the lifted rows where needed. On the
suffix, the test already vanishes. In either case prepend the active pair
to obtain a strictly longer list on the original lift.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary Function

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}
  {x : ι → ZMod 2} {t : Fin r → ZMod 2} {C D : Set ι} {f : κ → ι}

/-- An active pair for a fixed lift. -/
structure Active (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) (t : Fin r → ZMod 2) : Prop where
  cycle : x ∈ dual (Binary.rowSpace A)
  apart : Apart x (cocycle A t)
  nonzero : pairing A x t ≠ 0

/-- Nonregularity detected on a projection yields a cycle supported there. -/
theorem exists_active_of_nonregular_project (hl : Lifts A U)
    (S : Set ι) (hn : ¬ Regular (project U S)) :
    ∃ x t, Active A x t ∧ support x ⊆ S := by
  classical
  have h : Restriction A ∅ (Subtype.val : S → ι) (project U S) :=
    hl.restriction_copies _
  obtain ⟨m, X, T, hm, hL, hs, _⟩ := h.lift_list h.vanishing_zero
  have hm0 : 0 < m := lt_of_lt_of_le
    (Nat.pos_of_ne_zero (fun he => hn (tau_eq_zero_iff.mp he))) hm
  let i : Fin m := ⟨0, hm0⟩
  refine ⟨X i, T i, ⟨hL.cycle i, hL.apart i i le_rfl, hL.diagonal i⟩, ?_⟩
  intro e he
  by_contra hne
  apply he (hs i e (by simp) ?_)
  rintro ⟨j, rfl⟩
  exact hne j.property

theorem Active.prepend (ha : Active A x t) {X : Fin k → ι → ZMod 2}
    {T : Fin k → Fin r → ZMod 2} (hl : IsList A X T)
    (hd : ∀ j, Apart x (cocycle A (T j))) (hz : ∀ j, pairing A x (T j) = 0) :
    IsList A (Fin.cons x X) (Fin.cons t T) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ha.cycle
    | succ i => exact hl.cycle i
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ha.apart
      | succ j => exact hd j
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j => exact hl.apart i j (Fin.succ_le_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases with
    | zero => exact ha.nonzero
    | succ i => exact hl.diagonal i
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact hz j
      | succ i => exact hl.upper i j (Fin.succ_lt_succ_iff.mp hij)

theorem Active.strict_of_vanishing (ha : Active A x t) (hs : support x ⊆ C)
    (h : Restriction A C f V)
    (hv : Vanishing A C f V (fun i => (halfCycle A x i : ZMod 2))) :
    tau V < maxLength A := by
  obtain ⟨_, X, T, hk, hL, _, ht⟩ := h.lift_list hv
  have hl := ha.prepend hL (fun j e he => (ht j).1 e (hs he)) (fun j => (ht j).2)
  exact lt_of_le_of_lt hk hl.le_maxLength

/-- Contract a superset of the cycle support and delete a superset of the
cocycle support. The resulting grade has strictly smaller length. -/
theorem Active.strict_grade (ha : Active A x t) (hl : Lifts A U)
    (hs : support x ⊆ C) (hCD : C ⊆ D) (hy : Pinned A D t) [Fintype ↥(D \ C)] :
    tau (Flag.grade U C D) < maxLength A := by
  have h := hl.restriction_grade C D
  exact ha.strict_of_vanishing hs h
    (h.vanishing_of_active (fun e he => hy e (hCD he)) (funext fun i => hy _ i.property.1)
      ha.nonzero)

/-- A suffix also costs a position when the test vanishes on every
parameter pinned at the beginning of that suffix. -/
theorem Active.strict_suffix (ha : Active A x t) (hl : Lifts A U)
    (hs : support x ⊆ C) (hz : ∀ u, Pinned A C u → pairing A x u = 0)
    [Fintype ↥((Set.univ : Set ι) \ C)] :
    tau (Flag.grade U C Set.univ) < maxLength A := by
  have h := hl.restriction_grade C Set.univ
  apply ha.strict_of_vanishing hs h
  intro y hy
  obtain ⟨u, hp, he⟩ := (h y).mp hy
  exact ⟨u, hp, he, hz u hp⟩

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-!
# Bounding the number of consecutive nonregular grades

For the step from `c` to `c+1`, test a single cut at `m = 2^(c+1)`. The
cycle from the first layer either pairs nontrivially with a parameter
pinned on the cut, or vanishes on all such parameters. In the first case
the middle interval already has `m-1` nonregular grades at length at most
`c`, a contradiction. In the second case the suffix has at most `m-2`
such grades. This implements the two descents
without having to maximize over possible cuts.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Binary GroupOptimization.DeltaModularIP.Shared.Flag Function

/-- Transport the indicated stretch of a chain into a single grade. -/
private theorem interval_nonregular {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {F : ℕ → Set ι} {k a n : ℕ} {B : Set ι} (hf : Monotone F)
    (hn : ∀ i, i < k → ¬ Regular (grade U (F i) (F (i+1))))
    (hak : a + n ≤ k) (hb : F (a + n) ⊆ B) :
    let G := fun j => (Subtype.val : ↥(B \ F a) → ι) ⁻¹' F (a + j)
    Monotone G ∧ ∀ j, j < n → ¬ Regular (grade (grade U (F a) B) (G j) (G (j+1))) := by
  intro G
  constructor
  · intro i j hij
    exact Set.preimage_mono (hf (by omega : a + i ≤ a + j))
  · intro j hj
    exact nonregular_grade_grade U (hf (Nat.le_add_right a j)) (hf (Nat.le_succ _))
      ((hf (by omega : a + j + 1 ≤ a + n)).trans hb) (hn _ (by omega))

private theorem chain_bound (c : ℕ) {ι : Type} [Fintype ι]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) (F : ℕ → Set ι) (k : ℕ)
    (hf : Monotone F) (hn : ∀ i, i < k → ¬ Regular (grade U (F i) (F (i+1))))
    (hc : tau U ≤ c) : k ≤ 2 ^ (c + 1) - 2 := by
  classical
  induction c generalizing ι k with
  | zero =>
    have hu := tau_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
    by_cases hk : 0 < k
    · exact False.elim (hn 0 hk (regular_grade U (hf (by decide)) hu))
    · omega
  | succ c ih =>
    let m := 2 ^ (c + 1)
    have hm : 2 ≤ m := by unfold m; rw [pow_succ]; have := Nat.two_pow_pos c; omega
    rw [pow_succ]
    change k ≤ m * 2 - 2
    by_cases hk : k ≤ m
    · omega
    obtain ⟨_, A, hl, hlen⟩ := exists_optimal U
    have hn₁ : ¬ Regular (project U (F 1)) :=
      fun h => hn 0 (by omega) (regular_grade_of_regular_project U (hf (by decide)) h)
    obtain ⟨x, t, ha, hs⟩ := exists_active_of_nonregular_project hl _ hn₁
    have hs' : support x ⊆ F m := hs.trans (hf (by omega))
    by_cases hz : ∀ u, Pinned A (F m) u → pairing A x u = 0
    · have hsuf := ha.strict_suffix hl hs' hz
      obtain ⟨hg, hbad⟩ := interval_nonregular (a := m) (n := k - m) (B := Set.univ)
        hf hn (by omega) (Set.subset_univ _)
      have : k - m ≤ m - 2 := ih _ _ (k - m) hg hbad (by omega)
      omega
    · push Not at hz
      obtain ⟨u, hp, hu⟩ := hz
      have hau : Active A x u := ⟨ha.cycle, fun e he => hp e (hs' he), hu⟩
      have hmid := hau.strict_grade hl hs (hf (by omega : 1 ≤ m)) hp
      obtain ⟨hg, hbad⟩ := interval_nonregular (a := 1) (n := m - 1) (B := F m)
        hf hn (by omega) (hf (by omega))
      have : m - 1 ≤ m - 2 := ih _ _ (m - 1) hg hbad (by omega)
      omega

/-- Arbitrary consecutive nonregular layers, with no endpoint conditions. -/
theorem nonregular_chain_le {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (F : ℕ → Set ι) (k : ℕ) (hf : Monotone F)
    (hn : ∀ i, i < k → ¬ Regular (grade U (F i) (F (i+1)))) :
    k ≤ 2 ^ (tau U + 1) - 2 :=
  chain_bound _ U F k hf hn le_rfl

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # Attainment and the zero criterion for fully cross-disjoint lists -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Binary

variable {ι : Type} [Fintype ι] {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}

private theorem full_lengths_bdd (A : Matrix (Fin r) ι ℤ) :
    BddAbove {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, FullList A x t} := by
  refine ⟨maxLength A, ?_⟩
  rintro _ ⟨_, _, h⟩
  exact h.toIsList.le_maxLength

theorem FullList.le_fullLength (h : FullList A x t) : k ≤ fullLength A :=
  le_csSup (full_lengths_bdd A) ⟨x, t, h⟩

theorem exists_longest_full (A : Matrix (Fin r) ι ℤ) :
    ∃ x : Fin (fullLength A) → ι → ZMod 2, ∃ t, FullList A x t := by
  have hn : {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, FullList A x t}.Nonempty :=
    ⟨0, Fin.elim0, Fin.elim0, ⟨by constructor <;> intro i <;> exact i.elim0,
      fun i => i.elim0⟩⟩
  exact Nat.sSup_mem hn (full_lengths_bdd A)

theorem fullLength_le_maxLength (A : Matrix (Fin r) ι ℤ) : fullLength A ≤ maxLength A := by
  obtain ⟨_, _, h⟩ := exists_longest_full A
  exact h.toIsList.le_maxLength

theorem exists_optimal_full (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ fullLength A = sigma U := by
  obtain ⟨r, A, hA⟩ := exists_lift U
  have hn : {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ fullLength A = m}.Nonempty :=
    ⟨_, r, A, hA, rfl⟩
  exact Nat.sInf_mem hn

theorem Lifts.sigma_le (h : Lifts A U) : sigma U ≤ fullLength A :=
  Nat.sInf_le (s := {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ fullLength A = m})
    ⟨r, A, h, rfl⟩

theorem sigma_le_tau (U : Submodule (ZMod 2) (ι → ZMod 2)) : sigma U ≤ tau U := by
  obtain ⟨_, A, h, he⟩ := exists_optimal U
  exact (h.sigma_le.trans (fullLength_le_maxLength A)).trans_eq he

theorem Lifts.exists_active (h : Lifts A U) (hn : ¬ Regular U) :
    ∃ x t, Active A x t := by
  by_contra h₀
  apply hn (h.regular_of_zero (maxLength_eq_zero_iff.mpr ?_))
  intro x hx t hd
  by_contra hp
  exact h₀ ⟨x, t, hx, hd, hp⟩

theorem sigma_eq_zero_iff : sigma U = 0 ↔ Regular U := by
  constructor
  · intro hz
    obtain ⟨_, A, h, he⟩ := exists_optimal_full U
    by_contra hn
    obtain ⟨x, t, ha⟩ := h.exists_active hn
    have hs : FullList A (fun _ : Fin 1 => x) (fun _ => t) :=
      ⟨⟨fun _ => ha.cycle, fun _ _ _ => ha.apart, fun _ => ha.nonzero,
        fun i j hij => by omega⟩, fun _ _ => ha.apart⟩
    exact Nat.not_succ_le_zero 0 (hs.le_fullLength.trans_eq (he.trans hz))
  · intro h
    exact Nat.eq_zero_of_le_zero ((sigma_le_tau U).trans_eq (tau_eq_zero_iff.mpr h))

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # Full lists under restriction and active-gap descent

Cycle corrections are supported on C. Parameter lifts can vanish on a
larger set D. For a direct summand we will use C empty and D the entire
opposite summand, so that both words stay on the chosen side.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary Replication Function

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r k : ℕ}
  {A : Matrix (Fin r) ι ℤ} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C D : Set ι} {f : κ → ι}
  {x : ι → ZMod 2} {t q : Fin r → ZMod 2}

theorem Restriction.lift_full_list (h : Restriction A C f V) (hCD : C ⊆ D)
    (hv : Vanishing A D f V q) :
    ∃ (k : ℕ) (X : Fin k → ι → ZMod 2) (T : Fin k → Fin r → ZMod 2),
      sigma V ≤ k ∧ FullList A X T ∧
      (∀ i e, e ∉ C → e ∉ Set.range f → X i e = 0) ∧
      (∀ i, Pinned A D (T i) ∧ T i ⬝ᵥ q = 0) := by
  obtain ⟨H, hH⟩ := h.exists_cycleMap
  have hD : CycleMap A D f V H :=
    ⟨fun e he => hH.support e (fun hc => he (hCD hc)),
      fun u hu => hH.read u (fun e he => hu e (hCD he)), hH.cycle⟩
  obtain ⟨s, P, hl, hp⟩ := hD.exists_parameters hv
  obtain ⟨x, t, hlist⟩ := exists_longest_full (P * A * H)
  let X := fun i => H.map (Int.castRingHom (ZMod 2)) *ᵥ x i
  let T := fun i => t i ᵥ* P.map (Int.castRingHom (ZMod 2))
  have hx (i) : x i ∈ dual V := by rw [← hl.2]; exact hlist.cycle i
  have ht (i j) :
      Apart (X i) (cocycle A (T j)) ∧ pairing A (X i) (T j) = pairing (P * A * H) (x i) (t j) :=
    hD.transfer hl (hx i) (hp (t j)).1 (hlist.cross i j)
  refine ⟨_, X, T, hl.sigma_le, ⟨?_, fun i j => (ht i j).1⟩, ?_, fun i => hp (t i)⟩
  · refine ⟨fun i => hH.cycle _ (hx i), fun i j _ => (ht i j).1, ?_, ?_⟩
    · intro i
      rw [(ht i i).2]
      exact hlist.diagonal i
    · intro i j hij
      rw [(ht i j).2]
      exact hlist.upper i j hij
  · intro i e he hn
    apply Finset.sum_eq_zero
    intro j _
    simp [hH.support e he j (fun hj => hn ⟨j, hj⟩)]

theorem Restriction.sigma_le_fullLength (h : Restriction A C f V) :
    sigma V ≤ fullLength A := by
  obtain ⟨_, _, _, hk, hl, _⟩ := h.lift_full_list (Set.Subset.refl _) h.vanishing_zero
  exact hk.trans hl.le_fullLength

theorem sigma_copies_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (f : κ → ι) :
    sigma (copies U f) ≤ sigma U := by
  obtain ⟨_, _, hA, he⟩ := exists_optimal_full U
  exact (hA.restriction_copies f).sigma_le_fullLength.trans_eq he

theorem sigma_project_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) [Fintype S] :
    sigma (project U S) ≤ sigma U :=
  sigma_copies_le U (Subtype.val : S → ι)

theorem sigma_sectionSpace_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) [Fintype S] :
    sigma (sectionSpace U S) ≤ sigma U := by
  obtain ⟨_, _, hA, he⟩ := exists_optimal_full U
  exact (hA.restriction_section S).sigma_le_fullLength.trans_eq he

theorem sigma_minor_le (h : Minor U V) : sigma V ≤ sigma U := by
  rename_i e g
  revert g
  induction h with
  | refl =>
    intro g
    obtain rfl := Subsingleton.elim g e
    exact le_rfl
  | @project κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    exact (sigma_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    exact (sigma_sectionSpace_le V S).trans ih

theorem Active.prepend_full (ha : Active A x t) {X : Fin k → ι → ZMod 2}
    {T : Fin k → Fin r → ZMod 2} (hl : FullList A X T)
    (hd : ∀ j, Apart x (cocycle A (T j))) (hz : ∀ j, pairing A x (T j) = 0)
    (hd' : ∀ i, Apart (X i) (cocycle A t)) :
    FullList A (Fin.cons x X) (Fin.cons t T) := by
  refine ⟨ha.prepend hl.toIsList hd hz, ?_⟩
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact ha.apart
    | succ j => exact hd j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact hd' i
    | succ j => exact hl.cross i j

theorem Active.strict_sigma (ha : Active A x t) (hs : support x ⊆ C)
    (h : Restriction A C f V) (hp : Pinned A C t) (he : cocycle A t ∘ f = 0) :
    sigma V < fullLength A := by
  obtain ⟨_, X, T, hk, hL, hx, ht⟩ := h.lift_full_list (Set.Subset.refl _)
    (h.vanishing_of_active hp he ha.nonzero)
  have hd (i) : Apart (X i) (cocycle A t) := by
    intro e hn
    by_cases hc : e ∈ C
    · exact hp e hc
    have hr : e ∈ Set.range f := by
      by_contra hne
      exact hn (hx i e hc hne)
    obtain ⟨j, rfl⟩ := hr
    exact congrFun he j
  have hl := ha.prepend_full hL (fun j e hne => (ht j).1 e (hs hne)) (fun j => (ht j).2) hd
  exact lt_of_le_of_lt hk hl.le_fullLength

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # Removing a nonregular summand costs at least one position

The lift is arbitrary and need not be block diagonal. The left projection
has the same image with and without pinning the right coordinates. Thus we
can lift a left cycle without corrections on the right, yet still lift a
left parameter with zero right word. The right summand then survives the
active gap intact.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Binary Function

variable {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) (ι ⊕ κ) ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Lifts.restriction_inl (h : Lifts A (directSum U V))
    {C : Set (ι ⊕ κ)} (hc : C ⊆ Set.range Sum.inr) :
    Restriction A C Sum.inl U := by
  intro y
  constructor
  · intro hy
    have hm : Sum.elim y (0 : κ → ZMod 2) ∈ Binary.rowSpace A := by
      rw [h.2]
      exact mem_directSum.mpr ⟨hy, V.zero_mem⟩
    obtain ⟨t, ht⟩ := mem_rowSpace_iff.mp hm
    refine ⟨t, ?_, by rw [ht]; rfl⟩
    intro e he
    obtain ⟨j, rfl⟩ := hc he
    rw [ht]
    rfl
  · rintro ⟨t, _, rfl⟩
    exact (mem_directSum.mp (h.2 ▸ cocycle_mem A t)).1

theorem Lifts.restriction_inr (h : Lifts A (directSum U V))
    {C : Set (ι ⊕ κ)} (hc : C ⊆ Set.range Sum.inl) :
    Restriction A C Sum.inr V := by
  intro y
  constructor
  · intro hy
    have hm : Sum.elim (0 : ι → ZMod 2) y ∈ Binary.rowSpace A := by
      rw [h.2]
      exact mem_directSum.mpr ⟨U.zero_mem, hy⟩
    obtain ⟨t, ht⟩ := mem_rowSpace_iff.mp hm
    refine ⟨t, ?_, by rw [ht]; rfl⟩
    intro e he
    obtain ⟨j, rfl⟩ := hc he
    rw [ht]
    rfl
  · rintro ⟨t, _, rfl⟩
    exact (mem_directSum.mp (h.2 ▸ cocycle_mem A t)).2

variable [Fintype ι] [Fintype κ]

theorem Lifts.active_inl (h : Lifts A (directSum U V)) (hn : ¬ Regular U) :
    ∃ x t, Active A x t ∧ support x ⊆ Set.range Sum.inl ∧ cocycle A t ∘ Sum.inr = 0 := by
  have h₁ := h.restriction_inl (Set.empty_subset _)
  have h₂ := h.restriction_inl (Set.Subset.refl _)
  obtain ⟨k, X, T, hk, hl, hx, ht⟩ :=
    h₁.lift_full_list (Set.empty_subset _) h₂.vanishing_zero
  have hp : 0 < k := (Nat.pos_of_ne_zero (fun hz => hn (sigma_eq_zero_iff.mp hz))).trans_le hk
  let i : Fin k := ⟨0, hp⟩
  refine ⟨X i, T i, ⟨hl.cycle i, hl.cross i i, hl.diagonal i⟩, ?_, ?_⟩
  · intro e he
    by_contra hne
    exact he (hx i e (by simp) hne)
  · exact funext fun j => (ht i).1 _ ⟨j, rfl⟩

theorem sigma_lt_directSum (hn : ¬ Regular U) (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    sigma V < sigma (directSum U V) := by
  obtain ⟨_, _, h, he⟩ := exists_optimal_full (directSum U V)
  obtain ⟨x, t, ha, hx, ht⟩ := h.active_inl hn
  exact (ha.strict_sigma (Set.Subset.refl _) (h.restriction_inr hx) ha.apart ht).trans_eq he

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # Lifting one added binary row

After the new coefficient has been cleared, dropping it preserves both
the cocycle and the pairing with every cycle.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary Submodule

variable {ι : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {v : ι → ZMod 2}

def extendRow (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2) : Matrix (Fin (r+1)) ι ℤ :=
  Matrix.of (Fin.cons (digits v) A.row)

private theorem extendRow_rows :
    ((extendRow A v).map (Int.castRingHom (ZMod 2))).row =
      Fin.cons v (A.map (Int.castRingHom (ZMod 2))).row := by
  funext i j
  cases i using Fin.cases <;> simp [extendRow]

theorem extendRow_space (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2) :
    Binary.rowSpace (extendRow A v) = Binary.rowSpace A ⊔ span (ZMod 2) {v} := by
  rw [Binary.rowSpace, extendRow_rows, Fin.range_cons, span_insert, sup_comm]
  rfl

theorem Lifts.extendRow (h : Lifts A U) (hv : v ∉ U) :
    Lifts (Triangular.extendRow A v) (U ⊔ span (ZMod 2) {v}) := by
  constructor
  · rw [extendRow_rows, linearIndependent_finCons]
    exact ⟨h.1, fun hm => hv (h.2 ▸ (show v ∈ Binary.rowSpace A from hm))⟩
  · rw [extendRow_space, h.2]

theorem cocycle_tail (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2)
    {t : Fin (r+1) → ZMod 2} (h : t 0 = 0) :
    cocycle A (fun i => t i.succ) = cocycle (extendRow A v) t := by
  funext j
  simp [cocycle, vecMul, dotProduct, Fin.sum_univ_succ, h, extendRow]

theorem pairing_tail [Fintype ι] (A : Matrix (Fin r) ι ℤ) (v x : ι → ZMod 2)
    {t : Fin (r+1) → ZMod 2} (h : t 0 = 0) :
    pairing A x (fun i => t i.succ) = pairing (extendRow A v) x t := by
  simp [pairing, dotProduct, halfCycle, mulVec, Fin.sum_univ_succ, h, extendRow]

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # Losing at most one list entry when a coefficient is removed

Discard the last index whose parameter uses the new row, or an arbitrary
index if none does. Clear each earlier use by subtracting the discarded
parameter. The correction comes strictly later, so it leaves every
required pairing unchanged. Full disjointness is also preserved.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary

variable {ι : Type} {r k : ℕ}

private theorem clear_last (t : Fin (k+1) → Fin (r+1) → ZMod 2) :
    ∃ p : Fin (k+1), ∀ j ≠ p, ∃ u : Fin (r+1) → ZMod 2,
      u 0 = 0 ∧ (u = t j ∨ (j < p ∧ u = t j - t p)) := by
  let F := Finset.univ.filter (fun j => t j 0 ≠ 0)
  by_cases h : F.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image F id h
    have hone : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hp1 := hone _ (Finset.mem_filter.mp hp).2
    refine ⟨p, fun j hj => ?_⟩
    by_cases hz : t j 0 = 0
    · exact ⟨_, hz, Or.inl rfl⟩
    have hle : j ≤ p := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    exact ⟨t j - t p, by simp [hp1, hone _ hz], Or.inr ⟨lt_of_le_of_ne hle hj, rfl⟩⟩
  · refine ⟨0, fun j _ => ⟨t j, ?_, Or.inl rfl⟩⟩
    by_contra hn
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩

variable [Fintype ι] {A : Matrix (Fin r) ι ℤ} {v : ι → ZMod 2}
  {x : Fin (k+1) → ι → ZMod 2} {t : Fin (k+1) → Fin (r+1) → ZMod 2}

theorem IsList.shorten (h : IsList (extendRow A v) x t) :
    ∃ y : Fin k → ι → ZMod 2, ∃ s, IsList A y s ∧
      ((∀ i j, Apart (x i) (cocycle (extendRow A v) (t j))) →
        ∀ i j, Apart (y i) (cocycle A (s j))) := by
  obtain ⟨p, hp⟩ := clear_last t
  choose u hu hz using fun j => hp _ (p.succAbove_ne j)
  let f := p.succAbove
  let s := fun j i => u j (Fin.succ i)
  have hmono : StrictMono f := Fin.strictMono_succAbove p
  have hdis (i : Fin (k+1)) (j : Fin k)
      (ha : ∀ m, f j ≤ m → Apart (x i) (cocycle (extendRow A v) (t m))) :
      Apart (x i) (cocycle A (s j)) := by
    unfold s
    rw [cocycle_tail A v (hu j)]
    rcases hz j with he | ⟨hlt, he⟩
    · rw [he]
      exact ha _ le_rfl
    · rw [he, cocycle, sub_vecMul]
      intro e hn
      exact sub_eq_zero.mpr ((ha _ le_rfl e hn).trans (ha _ hlt.le e hn).symm)
  have heq (i j : Fin k) (hij : i ≤ j) :
      pairing A (x (f i)) (s j) = pairing (extendRow A v) (x (f i)) (t (f j)) := by
    unfold s
    rw [pairing_tail A v _ (hu j)]
    rcases hz j with he | ⟨hlt, he⟩
    · rw [he]
    · have hupp := h.upper _ p (lt_of_le_of_lt (hmono.monotone hij) hlt)
      rw [he, pairing, sub_dotProduct]
      rw [pairing] at hupp
      rw [hupp, sub_zero]
      rfl
  refine ⟨x ∘ f, s, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hc := h.cycle (f i)
    rw [extendRow_space] at hc
    exact dual_antitone le_sup_left hc
  · intro i j hij
    exact hdis _ _ (fun m hm => h.apart _ _ ((hmono.monotone hij).trans hm))
  · intro i
    rw [Function.comp_apply, heq i i le_rfl]
    exact h.diagonal _
  · intro i j hij
    rw [Function.comp_apply, heq i j hij.le]
    exact h.upper _ _ (hmono hij)
  · exact fun hall i j => hdis _ j (fun m _ => hall _ m)

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # Orthogonal duality for fully cross-disjoint lists

Reverse the list and exchange its cycles with the cocycles. Orthogonal
integer lifts transpose the pairing on every disjoint pair.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Binary Saturation

variable {ι : Type} [Fintype ι] {r s k : ℕ}
  {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) ι ℤ}

theorem FullList.dual_exists {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}
    (h : FullList A x t) (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A)) :
    ∃ y : Fin k → ι → ZMod 2, ∃ u, FullList B y u := by
  have he (i : Fin k) : ∃ u, cocycle B u = x i := by
    rw [← mem_rowSpace_iff, ha]
    exact h.cycle i
  choose u hu using he
  have hd (i j : Fin k) : Apart (cocycle B (u j.rev)) (cocycle A (t i.rev)) := by
    rw [hu]
    exact h.cross _ _
  refine ⟨fun i => cocycle A (t i.rev), fun j => u j.rev,
    ⟨⟨?_, fun i j _ => (hd i j).symm, ?_, ?_⟩, fun i j => (hd i j).symm⟩⟩
  · intro i
    rw [ha, dual_dual]
    exact cocycle_mem _ _
  · intro i
    rw [← pairing_dual ho ha (hd i i), hu]
    exact h.diagonal i.rev
  · intro i j hij
    rw [← pairing_dual ho ha (hd i j), hu]
    exact h.upper _ _ (Fin.rev_lt_rev.mpr hij)

theorem fullLength_dual_le (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A)) :
    fullLength A ≤ fullLength B := by
  obtain ⟨_, _, h⟩ := exists_longest_full A
  obtain ⟨_, _, hb⟩ := h.dual_exists ho ha
  exact hb.le_fullLength

theorem sigma_dual_le (U : Submodule (ZMod 2) (ι → ZMod 2)) : sigma (dual U) ≤ sigma U := by
  obtain ⟨r, A, hA, he⟩ := exists_optimal_full U
  obtain ⟨s, B, hp, hi, hb⟩ := exists_simultaneous_presentation (dual (Cap.rowSpace A))
  have hB : Lifts B (dual U) := by
    refine ⟨hi, ?_⟩
    rw [modTwo_dual, hA.modTwo_eq] at hb
    exact hb
  have ho : B * Aᵀ = 0 := by
    simpa using congrArg Matrix.transpose (hA.presents.orthogonal hp)
  rw [← he]
  apply hB.sigma_le.trans
  exact fullLength_dual_le ho (by rw [hB.2, dual_dual, hA.2])

@[simp] theorem sigma_dual (U : Submodule (ZMod 2) (ι → ZMod 2)) : sigma (dual U) = sigma U :=
  le_antisymm (sigma_dual_le U) (by simpa using sigma_dual_le (dual U))

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # A one-row extension costs at most one for each parameter -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Matrix Submodule

variable {ι : Type} [Fintype ι] {r : ℕ}

theorem maxLength_extendRow (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2) :
    maxLength (extendRow A v) ≤ maxLength A + 1 := by
  have h := exists_longest (extendRow A v)
  cases he : maxLength (extendRow A v) with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [he] at h
    obtain ⟨x, t, hl⟩ := h
    obtain ⟨_, _, hs, _⟩ := hl.shorten
    exact Nat.succ_le_succ hs.le_maxLength

theorem fullLength_extendRow (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2) :
    fullLength (extendRow A v) ≤ fullLength A + 1 := by
  have h := exists_longest_full (extendRow A v)
  cases he : fullLength (extendRow A v) with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [he] at h
    obtain ⟨x, t, hl⟩ := h
    obtain ⟨y, u, hs, hc⟩ := hl.toIsList.shorten
    have hf : FullList A y u := ⟨hs, hc hl.cross⟩
    exact Nat.succ_le_succ hf.le_fullLength

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {v : ι → ZMod 2}

theorem tau_insert (hv : v ∉ U) : tau (U ⊔ span (ZMod 2) {v}) ≤ tau U + 1 := by
  obtain ⟨_, A, h, he⟩ := exists_optimal U
  rw [← he]
  exact (h.extendRow hv).tau_le.trans (maxLength_extendRow A v)

theorem sigma_insert (hv : v ∉ U) : sigma (U ⊔ span (ZMod 2) {v}) ≤ sigma U + 1 := by
  obtain ⟨_, A, h, he⟩ := exists_optimal_full U
  rw [← he]
  exact (h.extendRow hv).sigma_le.trans (fullLength_extendRow A v)

end GroupOptimization.DeltaModularIP.Shared.Triangular

/-! # The two Lipschitz estimates and distance lower bounds -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Triangular

open Binary

variable {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2))

theorem tau_lipschitz : tau U ≤ tau W + codimSum U W :=
  lipschitz_of_insert tau (fun _ _ hv => tau_insert hv) tau_dual U W

theorem sigma_lipschitz : sigma U ≤ sigma W + codimSum U W :=
  lipschitz_of_insert sigma (fun _ _ hv => sigma_insert hv) sigma_dual U W

theorem tau_le_regularCost : tau U ≤ regularCost U := by
  obtain ⟨R, hr, he⟩ := exists_min_cost U
  simpa only [tau_eq_zero_iff.mpr hr, zero_add, he] using tau_lipschitz U R

theorem sigma_le_regularCost : sigma U ≤ regularCost U :=
  (sigma_le_tau U).trans (tau_le_regularCost U)

theorem tau_le_twice_regularDistance : tau U ≤ 2 * regularDistance U :=
  (tau_le_regularCost U).trans (regularCost_le_twice_regularDistance U)

theorem sigma_le_twice_regularDistance : sigma U ≤ 2 * regularDistance U :=
  (sigma_le_regularCost U).trans (regularCost_le_twice_regularDistance U)

theorem lipschitzBounds :
    ∀ {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2)),
      tau U ≤ tau W + codimSum U W ∧
      sigma U ≤ sigma W + codimSum U W ∧
      sigma (dual U) = sigma U ∧
      tau U ≤ regularCost U ∧ sigma U ≤ regularCost U ∧
      tau U ≤ 2 * regularDistance U ∧ sigma U ≤ 2 * regularDistance U :=
  fun U W => ⟨tau_lipschitz U W, sigma_lipschitz U W, sigma_dual U, tau_le_regularCost U,
    sigma_le_regularCost U, tau_le_twice_regularDistance U, sigma_le_twice_regularDistance U⟩

end GroupOptimization.DeltaModularIP.Shared.Triangular
