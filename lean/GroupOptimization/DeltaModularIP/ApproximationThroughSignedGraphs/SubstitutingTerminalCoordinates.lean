import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SubstitutingTerminalCoordinatesHelpers
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.TerminalTest

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section SubstitutionProof

open Shared Shared.PortMinor Shared.PortSign Shared.Schur
  GroupConstrainedIP.MinorBounds

open Approx

variable {X : Type} [Fintype X] {s : ℕ}

private theorem substitutingTerminalCoordinates_aux_link (B : Block X) (hB : B.Good) :
    linked (Shared.Binary.dual (Cap.rowSpace B.T)) := by
  refine (chartLinked _ _ hB.1.2).mpr ?_
  intro S h
  have same (u v : X) : u ∈ S ↔ v ∈ S := by
    obtain ⟨w⟩ := hB.2.1.preconnected u v
    induction w with
    | nil => rfl
    | cons he _ ih =>
      apply Iff.trans _ ih
      rcases he.2 with ⟨i, rfl, _, ne⟩ | ⟨i, rfl, _, ne⟩
      · exact h _ _ ne
      · exact (h _ _ ne).symm
  rcases S.eq_empty_or_nonempty with hs | ⟨u, hu⟩
  · exact .inl hs
  · exact .inr (Set.eq_univ_of_forall fun v ↦ (same u v).mp hu)

private theorem substitutingTerminalCoordinates_aux_part (B : Block X) (hB : B.Good)
    (C : Matrix (Fin s) (Fin B.r) ℤ) :
    ∃ P : Part X B.b s, P.Good ∧ P.T = B.T ∧ inject P.a P.b P.u P.v = overQ (C * B.A) ∧
      (∀ j, (namedMatrix P.u P.v).col j = 0 ∨
        ∃ k, (overQ (C * J B.r)).col k = (namedMatrix P.u P.v).col j) ∧
      (∀ k, ∃ j, (namedMatrix P.u P.v).col j = (overQ (C * J B.r)).col k) := by
  have link := substitutingTerminalCoordinates_aux_link B hB
  rcases B with ⟨b, r, I, T, A⟩
  obtain ⟨⟨tu, piv⟩, _, hr, _, full, aug⟩ := hB
  dsimp only [Block.withPorts, Block.stack] at *
  interval_cases r
  · refine ⟨⟨T, 0, 0, 0, 0⟩, ⟨.none tu (full.comp Sum.inl Sum.inl_injective), link⟩, rfl,
      ?_, ?_, ?_⟩
    · ext i j
      simp [inject, overQ]
    · intro j
      left
      change trio (0 : Fin s → ℚ) 0 j = 0
      fin_cases j
      · rfl
      · rfl
      · exact add_zero _
    · exact fun k ↦ Fin.elim0 k
  · let f : Fin (b+1) → Fin b ⊕ Fin 1 := Fin.cases (.inr 0) Sum.inl
    have inj : Function.Injective f := by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [f]
    have eq : PortSign.append T (A 0) = (T.fromRows A).submatrix f id := by
      ext i j
      cases i using Fin.cases <;> rfl
    have ht : TU (PortSign.append T (A 0)) := by
      rw [eq]
      have eq' : T.fromRows A = (fromBlocks T 0 A (J 1)).submatrix id Sum.inl := by
        ext (i | i) j <;> rfl
      rw [eq']
      exact aug.submatrix f Sum.inl
    have li : LinearIndependent ℚ (rat (PortSign.append T (A 0))).row := by
      rw [eq]
      exact full.comp f inj
    refine ⟨⟨T, A 0, 0, (overQ C).col 0, 0⟩, ⟨.edge _ _ ht li, link⟩, rfl, ?_, ?_, ?_⟩
    · ext i j
      simp [inject, overQ, Matrix.mul_apply]
    · intro j
      fin_cases j
      · exact .inr ⟨⟨0, by decide⟩, by ext; simp [namedMatrix, trio, overQ, Matrix.mul_apply, Approx.J]⟩
      · exact .inl rfl
      · exact .inr ⟨⟨0, by decide⟩, by ext; simp [namedMatrix, trio, overQ, Matrix.mul_apply, Approx.J]⟩
    · intro k
      have hk : k.val = 0 := by have : k.val < 1 := k.isLt; omega
      exact ⟨0, by ext; simp [namedMatrix, trio, overQ, Matrix.mul_apply, Approx.J, hk]⟩
  · let f : Fin (b+2) → Fin b ⊕ Fin 2 :=
      Fin.cases (.inr 0) (Fin.cases (.inr 1) Sum.inl)
    have inj : Function.Injective f := by
      intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp
        | succ j => cases j using Fin.cases <;> simp only [f, Fin.cases_zero, Fin.cases_succ] <;> simp
      | succ i =>
        cases j using Fin.cases with
        | zero => cases i using Fin.cases <;> simp only [f, Fin.cases_zero, Fin.cases_succ] <;> simp
        | succ j => cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [f, Fin.cases_zero, Fin.cases_succ] <;> simp
    have eq : twin T (A 0) (A 1) = (T.fromRows A).submatrix f id := by
      ext i j
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    have ht : TU (layout T (A 0) (A 1)) := by
      have e : layout T (A 0) (A 1) = (fromBlocks T 0 A (J 2)).submatrix f id := by
        ext i (j | j)
        · cases i using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases <;> rfl
        · cases i using Fin.cases with
          | zero => fin_cases j <;> rfl
          | succ i => cases i using Fin.cases <;> fin_cases j <;> rfl
      rw [e]
      exact aug.submatrix f id
    have li : LinearIndependent ℚ (rat (twin T (A 0) (A 1))).row := by
      rw [eq]
      exact full.comp f inj
    refine ⟨⟨T, A 0, A 1, (overQ C).col 0, (overQ C).col 1⟩, ⟨.pair _ _ _ _ ht li, link⟩,
      rfl, ?_, ?_⟩
    · ext i j
      simp [inject, overQ, Matrix.mul_apply, Fin.sum_univ_two]
    have cols (j : Fin 3) : (namedMatrix ((overQ C).col 0) ((overQ C).col 1)).col j =
        (overQ (C * J 2)).col j := by
      ext i
      change trio ((overQ C).col 0) ((overQ C).col 1) j i = ((C * J 2) i j : ℚ)
      erw [Matrix.mul_apply, Fin.sum_univ_two]
      have m (a : Fin 2) (t : Fin 3) : J 2 a t = if t.val = a.val ∨ t.val = 2 then 1 else 0 := rfl
      fin_cases j <;> norm_num [trio, overQ, m]
    exact ⟨fun j ↦ .inr ⟨j, (cols j).symm⟩, fun j ↦ ⟨j, cols j⟩⟩

variable {ι E₀ : Type} [Fintype ι] [Fintype E₀] {Y : ι → Type} [∀ i, Fintype (Y i)]
  (B : ∀ i, Block (Y i)) (C : Matrix (Fin s) (Approx.Channels B E₀) ℤ)

omit [∀ i, Fintype (Y i)] in
private theorem substitutingTerminalCoordinates_aux_right {Z : ι → Type}
    (M : ∀ i, Matrix (Fin (B i).r) (Z i) ℤ) (x : Fin s) (y : E₀) :
    (C * fromBlocks (blockDiagonal' M) 0 0 (1 : Matrix E₀ E₀ ℤ)) x (.inr y) = C x (.inr y) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private theorem substitutingTerminalCoordinates_aux_minors {R F : Type} [Fintype R] [DecidableEq R]
    (M : Matrix R F ℤ) (a : ℕ) :
    a ∈ maximalMinors M ↔ (a : ℚ) ∈ magnitudes (overQ M) := by
  have eq (f : R → F) : |((overQ M).submatrix id f).det| = ((M.submatrix id f).det.natAbs : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_det]; rfl
  constructor
  · rintro ⟨nz, f, rfl⟩
    exact ⟨Nat.cast_ne_zero.mpr nz, f, eq f⟩
  · rintro ⟨nz, f, he⟩
    exact ⟨Nat.cast_ne_zero.mp nz, f, Nat.cast_injective ((eq f).symm.trans he)⟩

private theorem substitutingTerminalCoordinates_aux_spectrum (hB : ∀ i, (B i).Good) :
    magnitudes (overQ ((privateCharts B E₀).fromRows (C * terminalRows B E₀))) =
      magnitudes (overQ (C * intervalSum B E₀)) := by
  let D := substitutingTerminalCoordinates_aux_channel B C
  choose P good same ch forward back using
    fun i ↦ substitutingTerminalCoordinates_aux_part (B i) (hB i) (D i)
  let F := (overQ C).submatrix id Sum.inr
  let e := Equiv.sumComm (Fin s) (Rows fun i ↦ (B i).b)
  let M := (privateCharts B E₀).fromRows (C * terminalRows B E₀)
  have big : (overQ M).submatrix e (Equiv.refl _) = expanded P F := by
    ext (a | ⟨i,a⟩) (⟨j,x⟩ | y)
    · change ((C * terminalRows B E₀) a (.inl ⟨j, x⟩) : ℚ) = inject (P j).a (P j).b (P j).u (P j).v a x
      rw [ch]
      exact congrArg (fun N ↦ ((N a x : ℤ) : ℚ))
        (substitutingTerminalCoordinates_aux_diag B C (fun i ↦ (B i).A) j)
    · exact congrArg (Int.cast (R := ℚ))
        (substitutingTerminalCoordinates_aux_right B C (fun i ↦ (B i).A) a y)
    · change ((blockDiagonal' (fun i ↦ (B i).T) ⟨i, a⟩ ⟨j, x⟩ : ℤ) : ℚ) =
        privateRows P ⟨i, a⟩ ⟨j, x⟩
      by_cases he : i = j
      · subst j
        simp [privateRows, same]
      · simp [blockDiagonal'_apply_ne _ _ _ he, privateRows, he]
    · exact Int.cast_zero
  rw [← PortMinor.permute (overQ M) e (Equiv.refl _), big, multiple P F good,
    ← volumeRange, ← volumeRange]
  let N := overQ (C * intervalSum B E₀)
  have cols (i) (k) : N.col (.inl ⟨i, k⟩) = (overQ (D i * J (B i).r)).col k := by
    funext a
    exact congrArg (fun M ↦ ((M a k : ℤ) : ℚ))
      (substitutingTerminalCoordinates_aux_diag B C (fun i ↦ J (B i).r) i)
  have last (y) : N.col (.inr y) = (compact P F).col (.inr y) := by
    funext a
    exact congrArg (Int.cast (R := ℚ))
      (substitutingTerminalCoordinates_aux_right B C (fun i ↦ J (B i).r) a y)
  apply Set.Subset.antisymm
  · apply of_permits
    rintro _ ⟨(⟨i,j⟩ | y), rfl⟩
    · rcases forward i j with hz | ⟨k, hk⟩
      · exact .inl hz
      exact .inr (.inl ⟨.inl ⟨i,k⟩, (cols i k).trans hk⟩)
    exact .inr (.inl ⟨.inr y, last y⟩)
  · apply of_permits
    rintro _ ⟨(⟨i,k⟩ | y), rfl⟩
    · obtain ⟨j, hj⟩ := back i k
      exact .inr (.inl ⟨.inl (i,j), hj.trans (cols i k).symm⟩)
    exact .inr (.inl ⟨.inr y, (last y).symm⟩)

private theorem substitutingTerminalCoordinates_aux_rank (hB : ∀ i, (B i).Good)
    (hC : LinearIndependent ℚ (overQ C).row) :
    LinearIndependent ℚ (overQ ((privateCharts B E₀).fromRows (C * terminalRows B E₀))).row := by
  let f (i) (k : Fin (B i).r) : Fin (portCount (B i).r) :=
    ⟨k.val, by unfold portCount; split <;> omega⟩
  let g : Approx.Channels B E₀ → (Σ i, Fin (portCount (B i).r)) ⊕ E₀ :=
    Sum.map (fun x ↦ ⟨x.1, f x.1 x.2⟩) id
  let N := C * intervalSum B E₀
  have sub : N.submatrix id g = C := by
    ext a (⟨i,k⟩ | y)
    · have hi : (J (B i).r).col (f i k) = (1 : Matrix (Fin (B i).r) (Fin (B i).r) ℤ).col k := by
        ext j
        have hr := (hB i).2.2.1
        simp only [Matrix.col_apply, Approx.J, of_apply, Matrix.one_apply, f]
        split_ifs <;> first | rfl | omega
      let D := substitutingTerminalCoordinates_aux_channel B C i
      change (N.submatrix id (fun t ↦ Sum.inl ⟨i, t⟩)) a (f i k) = D a k
      have eq : N.submatrix id (fun t ↦ Sum.inl ⟨i, t⟩) = D * J (B i).r :=
        substitutingTerminalCoordinates_aux_diag B C (fun j ↦ J (B j).r) i
      rw [eq]
      change D.row a ⬝ᵥ (J (B i).r).col (f i k) = _
      rw [hi]
      exact congrArg (fun M ↦ M a k) (Matrix.mul_one D)
    · exact substitutingTerminalCoordinates_aux_right B C (fun i ↦ J (B i).r) a y
  let M := (privateCharts B E₀).fromRows (C * terminalRows B E₀)
  have ne : (magnitudes (overQ M)).Nonempty := by
    rw [substitutingTerminalCoordinates_aux_spectrum B C hB]
    obtain ⟨I, hI⟩ := (independent_iff_square (overQ C)ᵀ).mp hC
    rw [← transpose_submatrix, det_transpose, ← sub] at hI
    exact ⟨_, abs_ne_zero.mpr hI, g ∘ I, rfl⟩
  obtain ⟨_, nz, I, rfl⟩ := ne
  let ev : (((Σ i, Y i) ⊕ E₀) → ℚ) →ₗ[ℚ] ((Rows (fun i ↦ (B i).b) ⊕ Fin s) → ℚ) :=
    { toFun := fun x ↦ x ∘ I
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearIndependent.of_comp ev
  exact linearIndependent_rows_of_det_ne_zero
    (A := (overQ M).submatrix id I) (abs_ne_zero.mp nz)

private theorem substitutingTerminalCoordinates_aux_circuit (B : Block X) (h : B.Good)
    (D : Matrix (Fin s) (Fin B.r) ℤ) (z : X → ℤ) (hz : Circuit (kernel B.T) z) :
    (D * B.A) *ᵥ z = 0 ∨ ∃ t, (D * B.A) *ᵥ z = (D * J B.r).col t ∨
      (D * B.A) *ᵥ z = -(D * J B.r).col t := by
  obtain ⟨ht, _, hr, zero, _, aug⟩ := h
  have hu : (fromBlocks (overQ B.T) 0 (overQ B.A) (overQ (J B.r))).IsTotallyUnimodular := by
    have eq : fromBlocks (overQ B.T) 0 (overQ B.A) (overQ (J B.r)) = overQ B.withPorts := by
      ext (i | i) (j | j) <;> simp [overQ, Block.withPorts]
    rw [eq]
    exact substitutingTerminalCoordinates_aux_cast aug
  have test := (terminalTest B.T B.I (overQ B.A) ht hr (by simp [overQ, zero])).mp hu z hz
  have cast (i) : (overQ B.A *ᵥ (fun e ↦ (z e : ℚ))) i = ((B.A *ᵥ z) i : ℚ) := by
    simp [overQ, Matrix.mulVec, dotProduct]
  rw [← Matrix.mulVec_mulVec]
  rcases test with he | ⟨t, he | he⟩
  · have eq : B.A *ᵥ z = 0 := by
      ext i
      exact Int.cast_injective (α := ℚ) (by rw [← cast, he]; simp)
    left
    rw [eq, mulVec_zero]
  · have eq : B.A *ᵥ z = (J B.r).col t := by
      ext i
      exact Int.cast_injective (α := ℚ) (by rw [← cast, he]; rfl)
    exact .inr ⟨t, .inl (by rw [eq]; rfl)⟩
  · have eq : B.A *ᵥ z = -(J B.r).col t := by
      ext i
      exact Int.cast_injective (α := ℚ) (by rw [← cast, he, Pi.neg_apply, Pi.neg_apply, Int.cast_neg]; rfl)
    exact .inr ⟨t, .inr (by rw [eq, mulVec_neg]; rfl)⟩

/-- Lemma 10.7 (Substituting terminal coordinates). The stack after substitution
has full row rank. Each private circuit maps to zero or a signed column of C₀J
of that block, and the stack and C₀J have equal nonzero absolute maximal minors.
The disjoint union tags make the physical blocks and E₀ disjoint. -/
theorem substitutingTerminalCoordinates {ι E₀ : Type} [Fintype ι] [Fintype E₀]
    {Y : ι → Type} [∀ i, Fintype (Y i)] (B : ∀ i, Block (Y i)) (hB : ∀ i, (B i).Good)
    {s : ℕ} (C₀ : Matrix (Fin s) (Channels B E₀) ℤ) (hC : LinearIndependent ℚ (overQ C₀).row) :
    let P := C₀ * terminalRows B E₀
    let M := (privateCharts B E₀).fromRows P
    let N := C₀ * intervalSum B E₀
    LinearIndependent ℚ (overQ M).row ∧
    (∀ i z, Circuit (kernel (B i).T) z →
      let a := (P.submatrix id (fun e ↦ Sum.inl ⟨i, e⟩)) *ᵥ z
      a = 0 ∨ ∃ t, a = N.col (.inl ⟨i, t⟩) ∨ a = -N.col (.inl ⟨i, t⟩)) ∧
    maximalMinors M = maximalMinors N := by
  refine ⟨substitutingTerminalCoordinates_aux_rank B C₀ hB hC, ?_, ?_⟩
  · intro i z hz
    let D := substitutingTerminalCoordinates_aux_channel B C₀ i
    have e : (C₀ * terminalRows B E₀).submatrix id (fun e ↦ Sum.inl ⟨i, e⟩) = D * (B i).A :=
      substitutingTerminalCoordinates_aux_diag B C₀ (fun j ↦ (B j).A) i
    have f (t) : (C₀ * intervalSum B E₀).col (.inl ⟨i,t⟩) = (D * J (B i).r).col t :=
      congrArg (fun M ↦ M.col t)
        (substitutingTerminalCoordinates_aux_diag B C₀ (fun j ↦ J (B j).r) i)
    simp only [e, f]
    exact substitutingTerminalCoordinates_aux_circuit (B i) (hB i) D z hz
  · ext a
    rw [substitutingTerminalCoordinates_aux_minors, substitutingTerminalCoordinates_aux_minors,
      substitutingTerminalCoordinates_aux_spectrum B C₀ hB]

end SubstitutionProof
end GroupOptimization.DeltaModularIP
end
