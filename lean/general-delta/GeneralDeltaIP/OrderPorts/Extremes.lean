import GeneralDeltaIP.OrderPorts.Cuts
import GeneralDeltaIP.Extremes.Results

/-!
# Extreme classes in the comparison preorder

Distinct minimal classes give disjoint lower sets. Although two such
classes can touch the same occurrence, their indicator sum is binary
at each vertex. Passing to complements reverses differences. Duality
gives the same estimate for maximal classes.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OrderPort

open Finset

variable {V : Type} [Preorder V] {k : ℕ}

private def GlobalLimit (V : Type) [Preorder V] (k : ℕ) : Prop :=
  ∀ m : ℕ, ∀ U : Fin m → Set V, (∀ i, UpCut (U i)) →
    (∀ x y, |∑ r, (bit (U r) y - bit (U r) x)| ≤ 1) → m ≤ k

omit [Preorder V] in
private theorem flip (U : Set V) (x y : V) :
    bit Uᶜ y - bit Uᶜ x = bit U x - bit U y := by
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [bit, hx, hy]

private theorem dual_limit (lim : GlobalLimit V k) : GlobalLimit Vᵒᵈ k := by
  intro m U up osc
  let C (i) : Set V := (U i)ᶜ
  have proper (i) : UpCut (C i) := by
    obtain ⟨x, hx⟩ := (up i).2.1
    exact ⟨fun _ _ le h v ↦ h ((up i).1 le v), (up i).2.2, x, fun h ↦ h hx⟩
  apply lim m C proper
  intro x y
  change |∑ r, (bit (U r)ᶜ (OrderDual.toDual y) - bit (U r)ᶜ (OrderDual.toDual x))| ≤ 1
  simp only [flip]
  exact osc (OrderDual.toDual y) (OrderDual.toDual x)

private theorem minimal_bound (lim : GlobalLimit V k) (A : Finset V)
    (minimal : ∀ x ∈ A, ∀ y, y ≤ x → x ≤ y)
    (anti : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) : A.card ≤ k + 1 := by
  classical
  by_cases small : A.card ≤ 1
  · omega
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let L (i : Fin A.card) : Set V := {x | x ≤ (f i).val}
  have proper (i) : UpCut (L i)ᶜ := by
    obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
    refine ⟨fun _ _ h he lt ↦ he (h.trans lt), ?_, (f i).val, fun h ↦ h le_rfl⟩
    by_contra empty
    have all (x : V) : x ∈ L i := by_contra fun no ↦ empty ⟨x, no⟩
    exact ne ((anti u hu _ (f i).property (all u)).trans
      (anti v hv _ (f i).property (all v)).symm)
  have bound (x : V) : (∑ r, bit (L r) x) = 0 ∨ (∑ r, bit (L r) x) = 1 := by
    by_cases any : ∃ i, x ∈ L i
    · obtain ⟨i, hi⟩ := any
      right
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [bit, hi]
      intro j _ ne
      refine ite_eq_right (fun hj ↦ ne (f.injective (Subtype.ext ?_)))
      exact anti _ (f j).property _ (f i).property
        ((minimal _ (f j).property x hj).trans hi)
    · push Not at any
      left
      simp [bit, any]
  refine (lim A.card (fun i ↦ (L i)ᶜ) proper ?_).trans (Nat.le_succ _)
  intro x y
  simp only [flip, sum_sub_distrib]
  rw [abs_le]
  have hx := bound x
  have hy := bound y
  omega

private theorem extreme_bound [Fintype V] (lim : GlobalLimit V k) : Extremes V (k + 1) := by
  apply extremes_of_antichains (minimal_bound lim)
  intro A maximal anti
  exact minimal_bound (dual_limit lim) A maximal fun x hx y hy le ↦
    (anti y hy x hx le).symm

theorem extremes {I : Type} {a n v K : ℕ} {D : Ports I a n}
    {G : StarRefinement.Graph v a} {P : (Fin n → ℝ) → Prop}
    (h : D.Valid (.cographic v G) K P) (base : Fin v) :
    @Extremes (Fin v) (order D G) (K + 1) := by
  apply @extreme_bound _ (order D G) K _
  exact fun m U proper osc ↦ packed_cuts h base m U proper (fun _ x _ y _ ↦ osc x y)

end GroupOptimization.GeneralDeltaIP.Packing.OrderPort
