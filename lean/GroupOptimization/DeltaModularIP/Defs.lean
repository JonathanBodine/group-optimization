import Challenges.DeltaModularIP.Approximation
import Challenges.DeltaModularIP.Tree
import GroupOptimization.DeltaModularIP.Shared.Reduction
import GroupOptimization.DeltaModularIP.Shared.SignTable.SignRegular

/-!
# Row and column presentations for Paper IV

The shared definitions use both row and column presentations. A matrix presenting a
space in rows corresponds to a basis matrix in columns after transposition.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Shared Matrix GroupSFM.Machine

variable {E X K : Type} [Field K] {r : ℕ}

/-- The numerical bound on Δ(A) is equivalent to the universal rank-order promise. -/
theorem rankMinorMax_le_iff {I : Type} [Fintype I] [Fintype E] (A : Matrix I E ℤ) (Δ : ℕ) :
    rankMinorMax A ≤ Δ ↔ DeltaModular A Δ := by
  simp only [rankMinorMax, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · rintro h _ rfl
    exact h
  · exact fun h ↦ h _ rfl

/-- Row and column presentations of a rational basis. -/
theorem integralBasis_iff (Φ : Matrix E (Fin r) ℤ) (L : RationalSpace E) :
    IntegralBasis Φ L ↔ Cap.Presents Φᵀ L := Iff.rfl

/-- The absolute value of the signed minor agrees with the row convention. -/
theorem natAbs_π [Fintype E] (Φ : Matrix E (Fin r) ℤ) (J : Fin r → E) :
    (π Φ J).natAbs = Cap.normalized Φᵀ J := by
  have h : Cap.magnitude Φᵀ J = (Φ.submatrix J id).det.natAbs := by
    rw [Cap.magnitude, ← transpose_submatrix, det_transpose]
  have hd : (content Φᵀ : ℤ) ∣ (Φ.submatrix J id).det := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, ← h]
    exact Cap.content_dvd _ _
  rw [π, Int.natAbs_ediv_of_dvd hd, Int.natAbs_natCast, Cap.normalized, h]
  rfl

/-- Section 2.2, with arbitrary row bases in both spectra. -/
theorem spectrum_eq [Fintype E] (L : RationalSpace E) : spectrum L = Cap.spectrum L := rfl

/-- The maximal-minor ratio equals `Cap.rho` for the same row space. -/
theorem μ_eq_rho [Fintype E] (L : RationalSpace E) : μ L = Cap.rho L := rfl

/-- Change from a numerical bound on μ to an existential presentation. -/
theorem μ_le_iff [Fintype E] {L : RationalSpace E} {D : ℕ} :
    μ L ≤ D ↔ Cap.AtMost L D := Cap.rho_le_iff

/-- Both reductions take the saturated lattice before reducing. -/
theorem bin_eq (L : RationalSpace E) : bin L = Saturation.modTwo L := rfl

/-- Section 2.1, with S denoting the retained coordinates. -/
theorem proj_eq (U : Submodule K (E → K)) (S : Set E) :
    proj U S = Binary.project U S := rfl

/-- Section 2.1, with the complement of S pinned to zero. -/
theorem sect_eq (U : Submodule K (E → K)) (S : Set E) :
    sect U S = Binary.sectionSpace U S := rfl

/-- The two formulas for connectivity in Section 2.1. -/
theorem conn_eq [Fintype E] (U : Submodule K (E → K)) (S : Set E) :
    conn U S = Binary.cutOrder U S := by
  rw [conn, proj_eq, sect_eq, ← Binary.cutOrder_add_finrank_sectionSpace, Nat.add_sub_cancel]

/-- Orthogonality for the standard bilinear form. -/
theorem dual_eq [Fintype E] (U : Submodule K (E → K)) : dual U = Binary.dual U := rfl

/-- Lemma 2.1, maximum of the two codimensions. -/
theorem dist_eq (U V : Submodule K (E → K)) : dist U V = Binary.distance U V := rfl

/-- Lemma 2.1, sum of the two codimensions. -/
theorem dsym_eq (U V : Submodule K (E → K)) : dsym U V = Binary.codimSum U V := rfl

/-- The same choices on disjoint labels give both coordinate direct sums. -/
theorem directSum_eq (U : Submodule K (E → K)) (V : Submodule K (X → K)) :
    directSum U V = Binary.directSum U V := rfl

/-- Direct sum reassembled on the original labels. -/
theorem cutSum_eq (S : Set E) (U : Submodule K (S → K)) (V : Submodule K (↥(Sᶜ) → K)) :
    cutSum S U V = Binary.cutSum S U V := rfl

/-- The binary span of the rows of T. -/
theorem row₂_eq (T : Matrix (Fin r) E ℤ) : row₂ T = Binary.rowSpace T := rfl

/-- Realizing its own binary row space requires precisely a full-row-rank TU matrix. -/
theorem realizes_iff {n : ℕ} (T : Matrix (Fin r) (Fin n) ℤ) :
    SignTable.Realizes (row₂ T) T ↔ TU T ∧ LinearIndependent ℚ (overQ T).row :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, rfl⟩⟩

/-- The same class of regular comparison spaces occurs in both minima. -/
theorem regular_iff (V : BinarySpace E) : Regular V ↔ Binary.Regular V := Iff.rfl

/-- Distance to regularity in Lemma 2.2. -/
theorem dreg_eq (V : BinarySpace E) : dreg V = Binary.regularDistance V := rfl

/-- Symmetric distance to regularity in Part II. -/
theorem sdreg_eq (V : BinarySpace E) : sdreg V = Binary.regularCost V := rfl

/-- Definition 5.1 counts the nonregular grades of the flag of prefixes. -/
theorem layers_eq (V : BinarySpace E) : layers V = Flag.nonregularity V := rfl

/-- Section 6.2. The only difference in the recursive layouts is the formula for order. -/
theorem layout_iff [Fintype E] {U : Submodule K (E → K)} {w : ℕ} {S : Set E} :
    Layout U w S ↔ Binary.Layout U w S := by
  constructor
  · intro h
    induction h with
    | leaf hs hc => exact .leaf hs (by rwa [← conn_eq])
    | fork hd _ _ hc ih₁ ih₂ => exact .fork hd ih₁ ih₂ (by rwa [← conn_eq])
  · intro h
    induction h with
    | leaf hs hc => exact .leaf hs (by rwa [conn_eq])
    | fork hd _ _ hc ih₁ ih₂ => exact .fork hd ih₁ ih₂ (by rwa [conn_eq])

/-- Both branch-width conventions count the edge order without adding one. -/
theorem branchWidth_eq [Fintype E] (U : Submodule K (E → K)) :
    branchWidth U = Binary.branchWidth U :=
  congrArg sInf (Set.ext fun _ ↦ layout_iff)

/-- Appendix B.4. Pointwise form of bijectivity. Only zero vanishes on B, and
the restriction of every ambient vector is attained on B. -/
def IsCoordinateBasis.Pointwise (T : Submodule K (E → K)) (B : Set E) : Prop :=
  (∀ x ∈ T, (∀ i ∈ B, x i = 0) → x = 0) ∧
  ∀ y : E → K, ∃ x ∈ T, ∀ i ∈ B, x i = y i

open scoped Classical in
/-- To pass from ambient assignments to arbitrary assignments on B, extend by zero. -/
theorem IsCoordinateBasis.pointwise_iff (T : Submodule K (E → K)) (B : Set E) :
    IsCoordinateBasis.Pointwise T B ↔ IsCoordinateBasis T B := by
  constructor
  · rintro ⟨sees, onto⟩
    constructor
    · intro a b h
      exact Subtype.ext (sub_eq_zero.mp (sees _ (T.sub_mem a.property b.property)
        (fun j hj ↦ sub_eq_zero.mpr (congrFun h ⟨j, hj⟩))))
    intro y
    obtain ⟨x, hx, eq⟩ := onto (fun i ↦ if h : i ∈ B then y ⟨i, h⟩ else 0)
    exact ⟨⟨x, hx⟩, funext fun i ↦ (eq _ i.property).trans (dite_eq_left i.property)⟩
  rintro ⟨inj, onto⟩
  constructor
  · intro x hx h
    exact congrArg Subtype.val (inj (a₁ := (⟨x, hx⟩ : T)) (a₂ := 0)
      (funext fun i ↦ h i i.property))
  intro y
  obtain ⟨x, eq⟩ := onto (fun i ↦ y i)
  exact ⟨x.val, x.property, fun i hi ↦ congrFun eq ⟨i, hi⟩⟩

/-- Definition 6.9(1). The two versions use the same zero-extended domains. -/
theorem graphicAmalgam_iff (V : BinarySpace E) (S : Set E) :
    GraphicAmalgam V S ↔ Pair.Join V S := Iff.rfl

/-- Section 2.1. A section followed by the indicated read of distinct coordinates. -/
theorem coordinateMinor_iff (U : Submodule K (E → K)) (V : Submodule K (X → K)) :
    CoordinateMinor U V ↔ ∃ (Y : Set E) (f : X ↪ ↥(Yᶜ)),
      Replication.copies (Binary.sectionSpace U Yᶜ) f = V := Iff.rfl

/-- Paper II's oracle-free integer programs are available with unchanged charges. -/
theorem strongRun_code {q : ICode} {d e s : ℕ} {input : Value} {accept : Value → Prop} :
    StrongRun (.code q) d e s input accept ↔
      GroupConstrainedIP.Runs q d e s (start input) accept := by
  constructor
  · rintro ⟨t, out, run, hc, ht, hb, ha⟩
    cases run with
    | code h => exact ⟨t, out, h, hc, by simpa using ht, by simpa using hb, ha⟩
  · rintro ⟨t, out, run, hc, ht, hb, ha⟩
    exact ⟨t, out, .code run, hc, by simpa using ht, by simpa using hb, ha⟩

end GroupOptimization.DeltaModularIP

