import GeneralDeltaIP.Grid.Color

/-! # Counting the edges of the opposite color

The two edge families can be counted separately. An edge in the first
family with the opposite color needs a mixed row, and one in the second
needs a mixed column. Each such line contributes at most n+1 edges.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Grid

variable {n : ℕ} {S : Set (Edge n)}

private theorem off_line (A : Set (Fin n)) (h : Nat.card A < n) : ∃ i, i ∉ A := by
  by_contra! hn
  rw [Set.eq_univ_of_forall hn] at h
  simp at h

private theorem opposite_card (T : Set (Edge n)) (hi : ∀ i j, Sum.inl (i, j) ∈ T → i ∈ rows S)
    (hj : ∀ i j, Sum.inr (i, j) ∈ T → j ∈ cols S) :
    Nat.card T ≤ (Nat.card (rows S) + Nat.card (cols S)) * (n+1) := by
  let f : (↥(rows S) × Fin (n+1)) ⊕ (Fin (n+1) × ↥(cols S)) → Edge n :=
    Sum.map (fun e => (e.1.val, e.2)) (fun e => (e.1, e.2.val))
  have hs : T ⊆ Set.range f := by
    rintro (⟨i,j⟩ | ⟨i,j⟩) he
    · exact ⟨.inl (⟨i, hi i j he⟩, j), rfl⟩
    · exact ⟨.inr (i, ⟨j, hj i j he⟩), rfl⟩
  refine (Nat.card_mono (Set.finite_range f) hs).trans ?_
  have h := Nat.card_le_card_of_surjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_fin, mul_comm (n+1), ← add_mul] at h
  exact h

theorem card_edges (n : ℕ) : Nat.card (Edge n) = 2 * (n * (n+1)) := by
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  ring

/-- Each edge in the minority color needs a mixed line in the relevant
direction, unless that color already contains both kinds of pure lines.
Counting the color outside the pure lines suffices in either case. -/
theorem small_side (S : Set (Edge n)) (k : ℕ) (hr : Nat.card (rows S) ≤ k)
    (hc : Nat.card (cols S) ≤ k) :
    min (Nat.card S) (Nat.card ↥(Sᶜ : Set (Edge n))) ≤ (2 * k) * (n+1) := by
  classical
  by_cases hn : n ≤ k
  · have h := Set.ncard_add_ncard_compl S
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,card_edges] at h
    rw [mul_assoc]
    have := Nat.mul_le_mul_right (n+1) hn
    omega
  obtain ⟨i, hi⟩ := off_line (rows S) (by omega)
  obtain ⟨j, hj⟩ := off_line (cols S) (by omega)
  have hrow (u : Fin n) (v : Fin (n+1)) (hu : u ∉ rows S) :
      Sum.inl (u, v) ∈ S ↔ Sum.inl (i, 0) ∈ S :=
    (row_color hu v).trans ((common_color hu hj).trans (common_color hi hj).symm)
  have hcol (u : Fin (n+1)) (v : Fin n) (hv : v ∉ cols S) :
      Sum.inr (u, v) ∈ S ↔ Sum.inl (i, 0) ∈ S :=
    (col_color hv u).trans (common_color hi hv).symm
  refine le_trans ?_ (Nat.mul_le_mul_right (n+1)
    (show Nat.card (rows S) + Nat.card (cols S) ≤ 2*k by omega))
  by_cases h : Sum.inl (i, 0) ∈ S
  · exact (min_le_right _ _).trans (opposite_card Sᶜ
      (fun u v he => by_contra fun hu => he ((hrow u v hu).mpr h))
      (fun u v he => by_contra fun hv => he ((hcol u v hv).mpr h)))
  · exact (min_le_left _ _).trans (opposite_card S
      (fun u v he => by_contra fun hu => h ((hrow u v hu).mp he))
      (fun u v he => by_contra fun hv => h ((hcol u v hv).mp he)))

theorem bisection : Bisection := by
  intro n k S hs hr hc
  have h := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,card_edges] at h
  have he := small_side S k hr hc
  exact Nat.le_of_mul_le_mul_right (by omega : n * (n+1) ≤ 2*k*(n+1)) (Nat.succ_pos n)

end GroupOptimization.GeneralDeltaIP.Grid
