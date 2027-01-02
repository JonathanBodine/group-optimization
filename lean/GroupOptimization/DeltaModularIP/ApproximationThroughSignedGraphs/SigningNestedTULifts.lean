import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SubstitutingTerminalCoordinatesHelpers
import GroupOptimization.DeltaModularIP.Shared.PortSign.PortCharts
import GroupOptimization.DeltaModularIP.TreesSigningAndSignedLifts

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section Signing

open Shared

variable {Y : Type} {I : Type}

private def signingNestedTULifts_aux_D (Ξ : Y → ℤˣ) : (Y → ℚ) →ₗ[ℚ] (Y → ℚ) where
  toFun x i := x i * (Ξ i : ℤ)
  map_add' _ _ := funext fun _ ↦ add_mul _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_assoc _ _ _

private theorem signingNestedTULifts_aux_twice (Ξ : Y → ℤˣ) (x : Y → ℚ) :
    signingNestedTULifts_aux_D Ξ (signingNestedTULifts_aux_D Ξ x) = x := by
  ext i
  simp [signingNestedTULifts_aux_D, mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self]

private theorem signingNestedTULifts_aux_map (T : Matrix I Y ℤ) (Ξ : Y → ℤˣ) :
    row (signColumns T Ξ) = (row T).map (signingNestedTULifts_aux_D Ξ) := by
  rw [row, row, Submodule.map_span, ← Set.range_comp]
  congr 2
  ext i j
  simp [overQ, signColumns, signingNestedTULifts_aux_D]

variable [Fintype Y]

private theorem signingNestedTULifts_aux_exists {T : Matrix I Y ℤ} {U : RationalSpace Y}
    [Fintype I] (ht : TU T) (hU : μ U = 1) (he : bin U = bin (row T)) :
    ∃ Ξ, row (signColumns T Ξ) = U := by
  let e := (Fintype.equivFin I).symm
  have eq : row (T.submatrix e id) = row T := by
    change Submodule.span ℚ (Set.range ((overQ T).row ∘ e)) = _
    rw [e.surjective.range_comp]
    rfl
  have h : μ (row T) = 1 := by
    rw [← eq]
    exact le_antisymm (μ_le_iff.mpr (Binary.tu_lift (ht.submatrix e id)).1) (Cap.rho_pos _)
  obtain ⟨X, matchX⟩ := PortSign.singleMatch (row T) U h hU he.symm
  let Ξ : Y → ℤˣ := fun i ↦ if i ∈ X then -1 else 1
  have eqD (x) : signingNestedTULifts_aux_D Ξ x = PortSign.flip X x := by
    ext j
    by_cases hj : j ∈ X <;> simp [signingNestedTULifts_aux_D, Ξ, PortSign.flip, hj]
  refine ⟨Ξ, ?_⟩
  rw [signingNestedTULifts_aux_map]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [eqD]
    exact (matchX x).mp hx
  intro y hy
  refine ⟨_, (matchX (signingNestedTULifts_aux_D Ξ y)).mpr ?_,
    signingNestedTULifts_aux_twice Ξ y⟩
  rwa [← eqD, signingNestedTULifts_aux_twice]

private theorem signingNestedTULifts_aux_interval {r : ℕ} (hr : r ≤ 2) :
    ∃ f, ApproxApp.J r = (overQ (J r)).submatrix id f := by
  let f : {p : Fin r × Fin r // p.1 ≤ p.2} → Fin (portCount r) :=
    fun p ↦ if h : p.val.1 = p.val.2 then
      ⟨p.val.1.val, by unfold portCount; split <;> omega⟩
    else ⟨2, by have := p.property; unfold portCount; split <;> omega⟩
  refine ⟨f, ?_⟩
  ext i p
  have := p.property
  have e : p.val.1 ≤ i ∧ i ≤ p.val.2 ↔ (f p).val = i.val ∨ (f p).val = 2 := by
    dsimp [f]
    split <;> dsimp <;> omega
  simp only [ApproxApp.J, overQ, Approx.J, submatrix_apply, map_apply, of_apply, id_eq,
    Int.coe_castRingHom, apply_ite Int.cast, Int.cast_zero, Int.cast_one, e]

private theorem signingNestedTULifts_aux_invariant (B : Block Y) (hb : B.Good)
    (ψ : Y → ℚ) (hψ : ∀ w ∈ row B.T, w ᵥ* diagonal ψ ∈ row B.stack) :
    ∀ w ∈ row B.stack, w ᵥ* diagonal ψ ∈ row B.stack := by
  obtain ⟨⟨tu, piv⟩, conn, rank, zero, full, aug⟩ := hb
  have inj : Function.Injective B.I := by
    intro i j eq
    have he : (B.T.submatrix id B.I) i i = (B.T.submatrix id B.I) i j := by
      simp [eq]
    rw [piv, Matrix.one_apply, Matrix.one_apply, ite_eq_left rfl] at he
    by_contra ne
    simp [ne] at he
  let e : Fin B.b ↪ Y := ⟨B.I, inj⟩
  have pivot : (overQ B.T).submatrix id e = 1 := by
    change overQ (B.T.submatrix id B.I) = 1
    rw [piv]
    ext i j
    simp [overQ, Matrix.one_apply]
  have graph : ApproxApp.chartGraph (overQ B.T) e = chartGraph B.T B.I := by
    ext u v
    simp [ApproxApp.chartGraph, chartGraph, e, overQ, SimpleGraph.fromRel]
  have test : (fromBlocks (overQ B.T) 0 (overQ B.A) (ApproxApp.J B.r)).IsTotallyUnimodular := by
    obtain ⟨f, hf⟩ := signingNestedTULifts_aux_interval rank
    have eq : fromBlocks (overQ B.T) 0 (overQ B.A) (ApproxApp.J B.r) =
        (overQ B.withPorts).submatrix id (Sum.map id f) := by
      rw [hf]
      ext (i | i) (j | j) <;> simp [overQ, Block.withPorts]
    rw [eq]
    exact (substitutingTerminalCoordinates_aux_cast aug).submatrix _ _
  have hA : (overQ B.A).submatrix id e = 0 := by
    ext i j
    simp [e, overQ, zero]
  have stack : (overQ B.T).fromRows (overQ B.A) = overQ B.stack := by
    ext (i | i) j <;> rfl
  have h := diagonalInvariance (overQ B.T) e (overQ B.A)
    (substitutingTerminalCoordinates_aux_cast tu) pivot (graph.symm ▸ conn) rank hA
    (by rw [stack]; exact full) test ψ
  rw [stack] at h
  exact h hψ

private theorem signingNestedTULifts_aux_both (B : Block Y) (U' U'' : RationalSpace Y)
    (hb : B.Good) (hn : Nested B U' U'') :
    (∀ Ξ, row (signColumns B.T Ξ) = U' → row (signColumns B.stack Ξ) = U'') ∧
      ∃ Ξ, Matches B U' U'' Ξ := by
  have hs : TU B.stack := by
    have eq : B.stack = B.withPorts.submatrix id Sum.inl := by
      ext (i | i) j <;> rfl
    rw [eq]
    exact hb.2.2.2.2.2.submatrix _ _
  obtain ⟨inc, h₁, h₂, e₁, e₂⟩ := hn
  obtain ⟨Ξ₀, h₀⟩ := signingNestedTULifts_aux_exists hb.1.1 h₁ e₁
  obtain ⟨Ξ', h'⟩ := signingNestedTULifts_aux_exists hs h₂ e₂
  suffices all : ∀ Ξ, row (signColumns B.T Ξ) = U' → row (signColumns B.stack Ξ) = U'' from
    ⟨all, Ξ₀, h₀, all Ξ₀ h₀⟩
  intro Ξ h
  rw [signingNestedTULifts_aux_map] at h h' ⊢
  let D := signingNestedTULifts_aux_D (Y := Y)
  let ψ := fun i ↦ ((Ξ i : ℤ) : ℚ) * (Ξ' i : ℤ)
  have comp (w : Y → ℚ) : w ᵥ* diagonal ψ = D Ξ' (D Ξ w) := by
    ext i
    rw [vecMul_diagonal]
    exact (mul_assoc _ _ _).symm
  have inv (w : Y → ℚ) : D Ξ' (D Ξ (D Ξ' (D Ξ w))) = w := by
    ext i
    rcases Int.units_eq_one_or (Ξ i) with h | h <;>
      rcases Int.units_eq_one_or (Ξ' i) with k | k <;>
      simp [D, signingNestedTULifts_aux_D, h, k]
  have small (w) (hw : w ∈ row B.T) : w ᵥ* diagonal ψ ∈ row B.stack := by
    have hu : D Ξ w ∈ U'' := inc (h ▸ Submodule.mem_map_of_mem hw)
    rw [← h'] at hu
    obtain ⟨x, hx, e⟩ := hu
    rw [comp, ← e]
    exact (signingNestedTULifts_aux_twice Ξ' x).symm ▸ hx
  have stable (w) (hw : w ∈ row B.stack) : D Ξ' (D Ξ w) ∈ row B.stack := by
    rw [← comp]
    exact signingNestedTULifts_aux_invariant B hb ψ small w hw
  rw [← h']
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, stable w hw, signingNestedTULifts_aux_twice Ξ' _⟩
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨_, stable w hw, ?_⟩
  have e := congrArg (D Ξ') (inv w)
  exact (signingNestedTULifts_aux_twice Ξ' _).symm.trans e

private theorem signingNestedTULifts_aux_ker {K : Type} [Field K]
    (T : Matrix I Y K) (x : Y → K) :
    T *ᵥ x = 0 ↔ x ∈ dual (Submodule.span K (Set.range T.row)) := by
  rw [dual_eq, Binary.mem_dual]
  constructor
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact congrFun h i
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h₁ h₂ => rw [add_dotProduct, h₁, h₂, add_zero]
    | smul a _ _ h => rw [smul_dotProduct, h, smul_zero]
  exact fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem signingNestedTULifts_aux_real (T : Matrix I Y ℤ) (x : Y → ℚ) :
    overQ T *ᵥ x = 0 ↔ Circuits.realMat T *ᵥ (fun i ↦ (x i : ℝ)) = 0 := by
  have e (i : I) : (((overQ T *ᵥ x) i : ℚ) : ℝ) =
      (Circuits.realMat T *ᵥ (fun j ↦ (x j : ℝ))) i := by
    simp [overQ, Circuits.realMat, mulVec, dotProduct]
  simp only [funext_iff, Pi.zero_apply, ← e, Rat.cast_eq_zero]

private theorem signingNestedTULifts_aux_program :
    ∃ (q : ICode) (d e : ℕ), ∀ {n r s : ℕ} (T : Matrix (Fin r) (Fin n) ℤ)
      (S : Matrix (Fin s) (Fin n) ℤ), TU T → TU S → row₂ T = row₂ S →
      GroupConstrainedIP.Runs q d e (n + r + s)
        (.pair (.idx n) (.pair (.integerMatrix T) (.integerMatrix S))) fun out ↦
          ∃ Ξ, row (signColumns T Ξ) = row S ∧
            out = .vec n (fun i ↦ .bit (decide (Ξ i = -1))) := by
  obtain ⟨q, d, e, run⟩ := GroupConstrainedIP.signingTwoRepresentations
  refine ⟨q, d, e, ?_⟩
  intro n r s T S ht hs he
  obtain ⟨t, out, exec, calls, time, bits, neg, result, _, kernels⟩ :=
    run n r s T S ht hs (fun x ↦ by
      rw [signingNestedTULifts_aux_ker, signingNestedTULifts_aux_ker]
      change x ∈ dual (row₂ T) ↔ x ∈ dual (row₂ S)
      rw [he])
  rw [show n + r + s = r + s + n by omega]
  let Ξ : Fin n → ℤˣ := fun i ↦ if neg i then -1 else 1
  refine ⟨t, out, exec, calls, time, bits, Ξ, ?_, result.trans ?_⟩
  · rw [← Binary.dual_dual (row (signColumns T Ξ)), ← Binary.dual_dual (row S)]
    congr 1
    ext x
    change x ∈ dual (row (signColumns T Ξ)) ↔ x ∈ dual (row S)
    rw [row, row, ← signingNestedTULifts_aux_ker, ← signingNestedTULifts_aux_ker,
      signingNestedTULifts_aux_real, signingNestedTULifts_aux_real]
    have eq : signColumns T Ξ = T * diagonal (fun i ↦ if neg i then (-1 : ℤ) else 1) := by
      ext i j
      cases h : neg j <;> simp [signColumns, Ξ, mul_diagonal, h]
    rw [eq]
    exact kernels _
  · refine congrArg (Value.vec n) (funext fun i ↦ ?_)
    cases h : neg i <;> simp [Ξ, h]

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

private structure signingNestedTULifts_aux_task where
  n : ℕ
  r : ℕ
  s : ℕ
  T : Matrix (Fin r) (Fin n) ℤ
  S : Matrix (Fin s) (Fin n) ℤ
  ht : TU T
  hs : TU S
  same : row₂ T = row₂ S

private theorem signingNestedTULifts_aux_run :
    ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (T : Matrix (Fin r) (Fin n) ℤ)
      (S : Matrix (Fin s) (Fin n) ℤ), TU T → TU S → row₂ T = row₂ S →
      StrongRun q d e (n + r + s)
        (.pair (.idx n) (.pair (.integerMatrix T) (.integerMatrix S))) fun out ↦
          ∃ Ξ, row (signColumns T Ξ) = row S ∧
            out = .vec n (fun i ↦ .bit (decide (Ξ i = -1))) := by
  let Ω := signingNestedTULifts_aux_task
  let N := fun i : Ω ↦ i.n + i.r + i.s
  let src := fun i : Ω ↦ start (.pair (.idx i.n) (.pair (.integerMatrix i.T) (.integerMatrix i.S)))
  have words : Time N (fun i ↦ (src i).words) := by
    have n : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold N; omega
    have r : Time N (fun i ↦ i.r) := Small.base.mono fun i ↦ by unfold N; omega
    have s : Time N (fun i ↦ i.s) := Small.base.mono fun i ↦ Nat.le_add_left ..
    have m := ((r.mul ((n.add n).add (.const 1))).add r).add (.const 1)
    have t := ((s.mul ((n.add n).add (.const 1))).add s).add (.const 1)
    simp only [src, start, Value.integerMatrix, Value.words, Value.integerVector,
      Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((Small.const _).add (((n.add (.const 1)).add
      ((m.add t).add (.const 1))).add (.const 1))).add (.const 1)
  let F := make N src words
  have arg : Act F src := Act.arg _ rfl
  obtain ⟨_, _, _, test⟩ := signingNestedTULifts_aux_program
  obtain ⟨_, code, ok⟩ := subroutine arg.snd (s := N) Small.base
    fun i ↦ test i.T i.S i.ht i.hs i.same
  obtain ⟨q, d, e, run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i out ↦ ∃ Ξ, row (signColumns i.T Ξ) = row i.S ∧
      out = .vec i.n (fun j ↦ .bit (decide (Ξ j = -1)))) code ok
  exact ⟨.code q, d, e, fun {_ _ _} T S ht hs he ↦
    strongRun_code.mpr (run ⟨_, _, _, T, S, ht, hs, he⟩)⟩

/-- Lemma 10.8 (Signing nested TU lifts). Every signing matching the smaller
space also matches the larger one. Such a signing exists and can be found in
polynomial time given just T and a TU basis of the smaller space. The output
uses one negative-sign bit per column. -/
theorem signingNestedTULifts :
    (∀ {Y : Type} [Fintype Y] (B : Block Y) (U' U'' : RationalSpace Y),
      B.Good → Nested B U' U'' →
      (∀ Ξ, row (signColumns B.T Ξ) = U' → row (signColumns B.stack Ξ) = U'') ∧
      ∃ Ξ, Matches B U' U'' Ξ) ∧
    ∃ (q : Program) (d e : ℕ), ∀ {n s : ℕ} (B : Block (Fin n))
      (U' U'' : RationalSpace (Fin n)) (S : Matrix (Fin s) (Fin n) ℤ),
      B.Good → Nested B U' U'' → TU S → IntegralBasis Sᵀ U' →
      BitRun q d e (n + B.b + s)
        (.pair (.idx n) (.pair (.integerMatrix B.T) (.integerMatrix S))) fun out ↦
          ∃ Ξ, Matches B U' U'' Ξ ∧ out = .vec n (fun i ↦ .bit (decide (Ξ i = -1))) := by
  refine ⟨fun B U' U'' ↦ signingNestedTULifts_aux_both B U' U'', ?_⟩
  obtain ⟨q, d, e, run⟩ := signingNestedTULifts_aux_run
  refine ⟨q, d, e, ?_⟩
  intro n s B U' U'' S hb hn ht hs
  have eq : row S = U' := hs.2
  have same : row₂ B.T = row₂ S := by
    have h₁ : bin (row B.T) = row₂ B.T := (Binary.tu_lift hb.1.1).2
    have h₂ : bin (row S) = row₂ S := (Binary.tu_lift ht).2
    rw [← h₁, ← h₂, eq, hn.2.2.2.1]
  obtain ⟨t, out, exec, calls, time, bits, Ξ, signed, result⟩ := run B.T S hb.1.1 ht same
  have first := signed.trans eq
  refine ⟨t, out, exec, calls, time.trans (Nat.pow_le_pow_left ?_ _), bits, Ξ,
    ⟨first, (signingNestedTULifts_aux_both B U' U'' hb hn).1 Ξ first⟩, result⟩
  omega

end Signing
end GroupOptimization.DeltaModularIP
end
