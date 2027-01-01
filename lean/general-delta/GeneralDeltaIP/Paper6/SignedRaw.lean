import GeneralDeltaIP.Paper6.SignedMaximum

/-! # Exact raw and normalized spectra of a signed catalogue -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Finset Function Module Gain.Reading Stable.Clause Cap
open scoped Classical

variable {t m p : ℕ} {A : Mat ℤ m t}

theorem packing (h : Maximum A univ p) : Packing (physical A) p :=
  fun P dis bad ↦ h.2 P ⟨dis,fun i ↦ ⟨subset_univ _,bad i⟩⟩

theorem exponent (s : ∀ i, Simple (A i)) (hp : Maximum A univ p) (J : Fin t → Fin m)
    (nz : magnitude Aᵀ J ≠ 0) :
    loss (A.submatrix J id) ≤ p ∧ magnitude Aᵀ J = 2^(loss (A.submatrix J id)) := by
  rw [magnitude,← transpose_submatrix,det_transpose] at nz ⊢
  have e := Int.natAbs_ne_zero.mp nz
  exact ⟨nullity A J p s (packing hp) e,
    ThreeRead.signedDet _ (fun i ↦ s (J i)) e⟩

theorem loss_bound (s : ∀ i, Simple (A i)) (h : LinearIndependent ℚ (overQ A).col)
    (hp : Maximum A univ p) : loss A ≤ p := by
  obtain ⟨J,nz,_⟩ := minimum h
  exact (loss_le J).trans (nullity A J p s (packing hp) nz)

theorem realizes (s : ∀ i, Simple (A i)) (h : LinearIndependent ℚ (overQ A).col)
    (hp : Maximum A univ p) (k : ℕ) (lo : loss A ≤ k) (hi : k ≤ p) :
    ∃ J, magnitude Aᵀ J = 2^k := by
  obtain ⟨L,nz,small⟩ := minimum h
  obtain ⟨P,hP⟩ := hp.1
  obtain ⟨R,large⟩ := maximum s h P hP
  have e : (A.submatrix R id).det ≠ 0 :=
    Int.natAbs_ne_zero.mp (Nat.ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)).trans_le large))
  have a : loss (A.submatrix L id) ≤ k := by
    unfold loss
    rw [show ((A.submatrix L id).map (Int.castRingHom (ZMod 2))).rank =
      (A.map (Int.castRingHom (ZMod 2))).rank from small]
    exact lo
  have b : k ≤ loss (A.submatrix R id) := by
    rw [ThreeRead.signedDet (A.submatrix R id) (fun i ↦ s (R i)) e] at large
    exact hi.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp large)
  obtain ⟨X,hX,members,d⟩ := between nz e (Set.range A)
    (fun i ↦ ⟨L i,rfl⟩) (fun i ↦ ⟨R i,rfl⟩) k a b
  choose J hJ using members
  have eq : A.submatrix J id = X := by ext i j; exact congrFun (hJ i) j
  refine ⟨J,?_⟩
  rw [magnitude,← transpose_submatrix,det_transpose,eq,
    ThreeRead.signedDet _ (fun i ↦ by rw [← hJ i]; exact s _) hX,← d]
  rfl

theorem rawSpectrum : RawSpectrum := by
  intro m t p A s h hp
  have low := loss_bound s h hp
  have cont : content Aᵀ = 2^(loss A) := by
    apply Nat.dvd_antisymm
    · obtain ⟨J,e⟩ := realizes s h hp _ le_rfl low
      rw [← e]
      exact content_dvd _ _
    apply Finset.dvd_gcd
    intro J _
    by_cases nz : magnitude Aᵀ J = 0
    · rw [nz]; exact dvd_zero _
    rw [(exponent s hp J nz).2]
    exact pow_dvd_pow 2 (loss_le J)
  refine ⟨?_,cont,?_⟩
  · ext d
    constructor
    · rintro ⟨ne,J,rfl⟩
      have e := exponent s hp J ne
      exact ⟨_,loss_le J,e.1,e.2.symm⟩
    rintro ⟨k,lo,hi,rfl⟩
    exact ⟨pow_ne_zero _ (by decide),realizes s h hp k lo hi⟩
  have pres := presents_transpose A (by change (overQ A).rank = t; rw [rank_eq_finrank_span_cols,
    finrank_span_eq_card h,Fintype.card_fin])
  rw [pres.spectrum_eq]
  ext d
  constructor
  · rintro ⟨nz,J,rfl⟩
    obtain ⟨le,eq⟩ := exponent s hp J ((normalized_ne_zero_iff _ _).mp nz)
    refine ⟨loss (A.submatrix J id) - loss A,Nat.sub_le_sub_right le _,?_⟩
    apply Nat.eq_of_mul_eq_mul_left pres.content_pos
    rw [content_mul_normalized,cont,← pow_add,Nat.add_sub_of_le (loss_le J),eq]
  rintro ⟨k,hk,rfl⟩
  obtain ⟨J,hJ⟩ := realizes s h hp (loss A + k) (by omega) (by omega)
  refine ⟨pow_ne_zero _ (by decide),J,?_⟩
  apply Nat.eq_of_mul_eq_mul_left pres.content_pos
  rw [content_mul_normalized,cont,← pow_add,hJ]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
