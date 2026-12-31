import GeneralDeltaChallenges.Main

/-! # Reconciling full column minors with Paper II's rank-order promise -/

namespace GroupOptimization.GeneralDeltaIP

open Matrix Polyhedra IP

variable {I : Instance} {Δ D : ℕ}

theorem Instance.Promised.mono (h : I.Promised Δ) (hΔ : Δ ≤ D) : I.Promised D :=
  ⟨h.1, fun rows ↦ (h.2 rows).trans hΔ⟩

/-- Bounding minors with distinct rows is enough. -/
theorem Instance.promised_iff_embeddings :
    I.Promised Δ ↔ (overQ I.A).rank = I.n ∧
      ∀ rows : Fin I.n ↪ Fin I.m, |(I.A.submatrix rows id).det| ≤ (Δ : ℤ) := by
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun rows ↦ ?_⟩
    rw [← Int.natCast_natAbs,Int.ofNat_le]
    exact h rows
  rintro ⟨hr,h⟩
  refine ⟨hr,fun rows ↦ ?_⟩
  by_cases hi : Function.Injective rows
  · rw [← Int.ofNat_le,Int.natCast_natAbs]
    exact h ⟨rows,hi⟩
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hi
  rw [det_zero_of_row_eq hne (by ext k; simp [hij])]
  exact Nat.zero_le _

/-- The column ordering is immaterial. This is the arbitrary-bound version of
the permutation step in `TrimodularIP.Short.rank_minors`. -/
theorem Instance.Promised.rankMinors (h : I.Promised Δ) : RankMinors I.A Δ := by
  intro r hr
  have he := hr.trans h.1
  clear hr
  subst r
  intro rows cols
  by_cases hc : Function.Injective cols
  · let σ := Equiv.ofBijective cols (Finite.injective_iff_bijective.mp hc)
    have hd : (I.A.submatrix rows cols).det =
        (Equiv.Perm.sign σ : ℤ) * (I.A.submatrix rows id).det :=
      det_permute' σ (I.A.submatrix rows id)
    rw [hd,Int.natAbs_mul,Int.natAbs_of_isUnit (Units.isUnit _),one_mul]
    exact h.2 rows
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hc
  rw [det_zero_of_column_eq hne (fun k ↦ by simp [hij])]
  exact Nat.zero_le _

theorem Instance.promised_iff_rankMinors :
    I.Promised Δ ↔ (overQ I.A).rank = I.n ∧ RankMinors I.A Δ :=
  ⟨fun h ↦ ⟨h.1,h.rankMinors⟩,fun ⟨hr,h⟩ ↦ ⟨hr,fun rows ↦ h _ hr.symm rows id⟩⟩

/-- The empty determinant still imposes the lower bound one. -/
theorem Instance.promised_zero_columns {m : ℕ} (A : Mat ℤ m 0) (b : Vec ℤ m) (c : Vec ℤ 0) :
    (Instance.mk m 0 A b c).Promised Δ ↔ 1 ≤ Δ := by
  have hr : (overQ A).rank = 0 := by
    have := rank_le_card_width (overQ A)
    simpa using this
  simp [Promised,hr,det_fin_zero]

/-- A program for the larger bound works verbatim for the smaller promise. -/
theorem SolvableAt.of_le (h : SolvableAt D) (hΔ : Δ ≤ D) : SolvableAt Δ := by
  obtain ⟨q,d,e,run⟩ := h
  exact ⟨q,d,e,fun I hi ↦ run I (hi.mono hΔ)⟩

end GroupOptimization.GeneralDeltaIP
