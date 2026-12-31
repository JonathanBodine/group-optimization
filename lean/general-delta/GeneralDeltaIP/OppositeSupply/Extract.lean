import GeneralDeltaIP.RootCount.Results
import GeneralDeltaChallenges.Localization

/-! # Keeping the opposite atoms of value zero

An opposite atom avoiding the boundary lies in the region because it
touches a fixed interior trace coordinate. The regional cap bounds the
number of such atoms lost by imposing the value-zero condition.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OppositeSupply

open Matrix Finset Gain

variable {N n e d C k m : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}
  {σ : Fin 3 → Fin n} {t : Transfer}

private theorem subload {m : ℕ} (f : Fin m → Fin n → ℤ)
    (nn : ∀ i a, 0 ≤ f i (D.π a)) (load : ∀ a, ∑ i, f i (D.π a) ≤ 1)
    (S : Finset (Fin m)) (a : Fin N) :
    ∑ i, f ((S.orderIsoOfFin rfl i).val) (D.π a) ≤ 1 := by
  let e := S.orderIsoOfFin rfl
  calc
    _ = ∑ i ∈ S.attach, f i.val (D.π a) :=
      Fintype.sum_equiv e.toEquiv (fun i ↦ f (e i).val (D.π a))
        (fun j ↦ f j.val (D.π a)) fun _ ↦ rfl
    _ = ∑ i ∈ S, f i (D.π a) := sum_attach S (fun j ↦ f j (D.π a))
    _ ≤ ∑ i, f i (D.π a) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ ↦ nn i a)
    _ ≤ 1 := load a

theorem extract (sealed : D.Seal R B) (cap : D.Cap R k)
    (inside : ∃ j, σ j ∈ R ∧ t j ≠ 0) (f : Fin m → Fin n → ℤ)
    (atoms : ∀ i, Atom D.E (f i)) (nn : ∀ i a, 0 ≤ f i (D.π a))
    (load : ∀ a, ∑ i, f i (D.π a) ≤ 1) :
    ∃ (l : ℕ) (g : Fin l → Fin n → ℤ),
      (∀ i, D.Work R (g i) ∧ Atom D.E (g i) ∧ g i ∘ σ = -t ∧ D.val (g i) = 0) ∧
      (∀ a, ∑ i, g i (D.π a) ≤ 1) ∧ (opposite f σ B t).card ≤ k + l := by
  let S := opposite f σ B t
  have good (i) (hi : i ∈ S) : D.Work R (f i) ∧ f i ∘ σ = -t := by
    obtain ⟨_, tr, off⟩ := mem_filter.mp hi
    refine ⟨⟨(atoms i).ker, ?_, nn i⟩, tr⟩
    rcases sealed.2 _ (atoms i) off with left | right
    · exact left
    obtain ⟨j, hj, nz⟩ := inside
    have eq : f i (σ j) = -t j := congrFun tr j
    rw [right _ (by simpa using hj)] at eq
    exact (nz (neg_eq_zero.mp eq.symm)).elim
  let quiet (i) := D.val (f i) = 0
  let A := S.filter quiet
  let U := S.filter (fun i ↦ ¬ quiet i)
  have active : U.card ≤ k := by
    apply cap _ (fun i ↦ f (U.orderIsoOfFin rfl i).val) _ (subload f nn load U)
    intro i
    obtain ⟨mem, nz⟩ := mem_filter.mp (U.orderIsoOfFin rfl i).property
    exact ⟨(good _ mem).1, nz⟩
  refine ⟨A.card, fun i ↦ f (A.orderIsoOfFin rfl i).val, ?_, subload f nn load A, ?_⟩
  · intro i
    obtain ⟨mem, zero⟩ := mem_filter.mp (A.orderIsoOfFin rfl i).property
    exact ⟨(good _ mem).1, atoms _, (good _ mem).2, zero⟩
  have total : A.card + U.card = S.card := card_filter_add_card_filter_not quiet
  change S.card ≤ k + A.card
  omega

end GroupOptimization.GeneralDeltaIP.Packing.OppositeSupply
