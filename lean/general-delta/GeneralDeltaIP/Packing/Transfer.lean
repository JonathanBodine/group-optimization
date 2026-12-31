import GeneralDeltaIP.Packing.Basic

/-! # Full lists under restriction and active-gap descent

Cycle corrections are supported on C. Parameter lifts can vanish on a
larger set D. For a direct summand we will use C empty and D the entire
opposite summand, so that both words stay on the chosen side.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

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

/-- Strict descent for σ across the active gap in 2adcffdd0703a29d(1). -/
theorem Active.sigma_gap (ha : Active A x t) (hl : Lifts A U)
    [Fintype ↥((support (cocycle A t))ᶜ \ support x)] :
    sigma (Flag.grade U (support x) (support (cocycle A t))ᶜ) < fullLength A :=
  ha.strict_sigma (Set.Subset.refl _) (hl.restriction_grade _ _) ha.apart
    (funext fun i => not_ne_iff.mp i.property.1)

end GroupOptimization.GeneralDeltaIP.Triangular
