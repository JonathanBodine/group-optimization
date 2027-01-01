import GeneralDeltaIP.AstraTree.Equations
import GeneralDeltaIP.AstraBasics.Small

/-! # Small equations for a leaf and the system defining one interface fiber -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S6.Slice Binary GroupConstrainedIP.Certificates TrimodularIP.Program

variable {J : Box} {S : J.Side}

open Module

variable {D k g W : ℕ}

def Leaf (J : Box) (S : J.Side) (D k : ℕ) : Prop :=
  Cap.AtMost (sectionSpace J.I.space (S : Set (Fin J.N))) D ∧ cutOrder J.I.space S ≤ k

def H (J : Box) (S : J.Side) := (masked S (eqns J.I).sys.Tᵀ)ᵀ

theorem h_space : Cap.rowSpace (J.H S) = proj (dual J.I.space) S := by
  have b' := congrArg Binary.dual ((Cap.dual_rowSpace (eqns J.I).sys.T).trans (kernel J.I))
  rw [dual_dual] at b'
  rw [H, masked_space, transpose_transpose, b']
  rfl

theorem h_small (hp : J.Leaf S D k) : Cap.AtMost (Chart.space false (J.H S)) D := by
  change Cap.AtMost (Cap.rowSpace (J.H S)) D
  rw [h_space, ← Cap.rho_le_iff]
  change Cap.rho (padded (dual J.I.space) S) ≤ D
  have key (A : Set (Fin J.N)) : Cap.AtMost (sectionSpace J.I.space A) D →
      Cap.rho (padded (dual J.I.space) A) ≤ D := by
    rw [cap_padded, ← dual_sectionSpace, Cap.rho_le_iff, Cap.atMost_dual_iff]
    exact id
  have cast {Y : Type} (U : Submodule ℚ (Y → ℚ)) {i j : Fintype Y} :
      @Cap.AtMost Y i U D → @Cap.AtMost Y j U D := by rw [Subsingleton.elim i j]; exact id
  apply key (S : Set (Fin J.N))
  exact cast _ hp.1

theorem h_detect : Detects J.I.space S (J.H S) := by
  intro x hx
  have e : overQ (J.H S) *ᵥ x = overQ (eqns J.I).sys.T *ᵥ pad S x := by
    ext i
    simp only [mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S <;> simp [H, masked, hj, overQ]
  rw [e, Proj.known hx]
  exact (show x ∈ LinearMap.ker (overQ (eqns J.I).sys.T).mulVecLin ↔ x ∈ J.I.space from
    by rw [kernel])

theorem detects_basis {m : ℕ} {A : Mat ℤ m J.N} (ha : Cap.Presents A (Cap.rowSpace (J.H S))) :
    Detects J.I.space S A := by
  have ker := congrArg Binary.dual ha.2
  rw [Cap.dual_rowSpace,Cap.dual_rowSpace] at ker
  change LinearMap.ker (overQ A).mulVecLin = LinearMap.ker (overQ (J.H S)).mulVecLin at ker
  intro x hx
  exact (show x ∈ LinearMap.ker (overQ A).mulVecLin ↔
    x ∈ LinearMap.ker (overQ (J.H S)).mulVecLin from by rw [ker]).trans (h_detect x hx)

abbrev dim (J : Box) (S : J.Side) := cutOrder J.I.space S

/-- One row per independent reading, in the ambient coordinates. -/
structure Panel (J : Box) (S : J.Side) (D : ℕ) where
  A : Mat ℤ (J.dim S) J.N
  size : small A D
  detects : Detects J.I.space S A

theorem face_span (J : Box) (S : J.Side) :
    Cap.rowSpace (J.face S).convert.matᵀ = proj J.I.space S :=
  (J.face S).convert_ok.2.trans (J.face_space S)

def panel {m : ℕ} {A : Mat ℤ m J.N} (ha : Cap.Presents A (Cap.rowSpace (J.H S))) (sm : small A D) :
    J.Panel S D :=
  ⟨rows (detects_basis ha) (J.face_span S),fun i j ↦ sm (pick (detects_basis ha) (J.face_span S) i) j,
    detects_rows (detects_basis ha) (J.face_span S)⟩

theorem stacked {p q n : ℕ} (M : Mat ℤ p n) (N : Mat ℤ q n) (x : Vec ℤ n) (b : Vec ℤ p)
    (d : Vec ℤ q) : stack M N *ᵥ x = Fin.append b d ↔ M *ᵥ x = b ∧ N *ᵥ x = d := by
  have e : stack M N *ᵥ x = Fin.append (M *ᵥ x) (N *ᵥ x) := by
    ext j
    cases j using Fin.addCases <;> simp [mulVec,dotProduct]
  rw [e]
  constructor
  · intro h
    exact ⟨funext fun i ↦ by simpa using congrFun h (i.castAdd q),
      funext fun i ↦ by simpa using congrFun h (Fin.natAdd p i)⟩
  rintro ⟨h,g⟩
  rw [h,g]

theorem stacked_ker {p q n : ℕ} (M : Mat ℤ p n) (N : Mat ℤ q n) :
    LinearMap.ker (overQ (stack M N)).mulVecLin =
      LinearMap.ker (overQ M).mulVecLin ⊓ LinearMap.ker (overQ N).mulVecLin := by
  ext x
  simp only [Submodule.mem_inf,LinearMap.mem_ker,mulVecLin_apply,funext_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa [mulVec,dotProduct,overQ] using h (i.castAdd q),
      fun i ↦ by simpa [mulVec,dotProduct,overQ] using h (Fin.natAdd p i)⟩
  rintro ⟨a,b⟩ j
  cases j using Fin.addCases with
  | left i => simpa [mulVec,dotProduct,overQ] using a i
  | right i => simpa [mulVec,dotProduct,overQ] using b i

namespace Panel

variable (F : J.Panel S D)

abbrev matrix := stack (eqns (J.face S)).sys.T F.A

theorem ker : LinearMap.ker (overQ F.matrix).mulVecLin = sect J.I.space S := by
  rw [matrix,stacked_ker,kernel,face_space,F.detects.ker]

theorem independent : LinearIndependent ℚ (overQ F.matrix).row := by
  have base := LinearMap.finrank_range_add_finrank_ker (overQ F.matrix).mulVecLin
  have b := LinearMap.finrank_range_add_finrank_ker (overQ (eqns (J.face S)).sys.T).mulVecLin
  have i : LinearIndependent ℚ (overQ (eqns (J.face S)).sys.T).row := (Paper.S1.Box.scaled (given (J.face S))).1
  rw [kernel,face_space] at b
  rw [F.ker] at base
  have d := dims J.I.space S
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← rank_eq_finrank_span_row]
  change _ + J.dim S = finrank ℚ (LinearMap.range (overQ F.matrix).mulVecLin)
  have a : finrank ℚ (LinearMap.range (overQ (eqns (J.face S)).sys.T).mulVecLin) =
      (eqns (J.face S)).p := by
    change (overQ (eqns (J.face S)).sys.T).rank = _
    rw [rank_eq_finrank_span_row, finrank_span_eq_card i, Fintype.card_fin]
  rw [a, ← d] at b
  exact Nat.add_right_cancel (show _ + finrank ℚ (sect J.I.space S) = _ from
    (Nat.add_assoc _ _ _).trans (b.trans base.symm))

theorem bounded (h : J.Leaf S D k) : Cap.AtMost (Cap.rowSpace F.matrix) D := by
  rw [← Cap.atMost_dual_iff,(Cap.dual_rowSpace F.matrix).trans F.ker,← Cap.rho_le_iff,cap_sect,Cap.rho_le_iff]
  exact h.1

end Panel

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
