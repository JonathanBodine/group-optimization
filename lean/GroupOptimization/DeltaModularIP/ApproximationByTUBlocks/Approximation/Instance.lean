import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.AbsorbingCenterPorts
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.ApproximationBySignedIncidence
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.ApproximationSplitCost
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.ComponentPortCopies
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SmallChartsAtFixedMu
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SubstitutingTerminalCoordinates
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.Distances
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.DualProjectionSection
import GroupOptimization.DeltaModularIP.Shared.ChartReach
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.ShoreSpectrum
import GroupOptimization.DeltaModularIP.Shared.RowSpectrum
import GroupOptimization.DeltaModularIP.Shared.ThreeRead.ThreeAuto

/-!
# Theorem B. Approximation by TU blocks coupled through a signed graph
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open GroupConstrainedIP.Certificates TrimodularIP.Program Approx
open scoped Classical

/-! ## Composition and the fixed-ratio reduction -/

private def approximationByTUBlocks_aux_bits (cB : ℕ) : Prop :=
  ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
    (Φ : Matrix (Fin n) (Fin s) ℤ) (T : Matrix (Fin r) (Fin n) ℤ),
    IntegralBasis Φ L → TU T →
    BitRun q d e (n + r + s) (comparisonInput Φ T) (Approximation L (cB * β L T))

/-- A common scalar clears the fractions in the chart of Lemma 10.10. -/
private theorem approximationByTUBlocks_aux_clear {n s D : ℕ} {L : RationalSpace (Fin n)}
    {I : Fin s → Fin n} (A : Fin s → IP.Fractions n)
    (h : Chart L I (Matrix.of fun i ↦ (A i).val)ᵀ)
    (b : ∀ i j, ((A i).num j).natAbs ≤ D ∧ 1 ≤ (A i).den j ∧ (A i).den j ≤ D) :
    ∃ Φ : Matrix (Fin n) (Fin s) ℤ,
      overQ Φ = (D.factorial : ℚ) • (Matrix.of fun i ↦ (A i).val)ᵀ ∧
      IntegralBasis Φ L ∧ ∀ j i, (Φ j i).natAbs ≤ D * D.factorial := by
  let Φ : Matrix (Fin n) (Fin s) ℤ := Matrix.of fun j i ↦
    (A i).num j * ((D.factorial / (A i).den j : ℕ) : ℤ)
  have eq : overQ Φ = (D.factorial : ℚ) • (Matrix.of fun i ↦ (A i).val)ᵀ := by
    ext j i
    have dv := Nat.dvd_factorial (A i |>.pos j) (b i j).2.2
    have nz : ((A i).den j : ℚ) ≠ 0 := by exact_mod_cast ((A i).pos j).ne'
    simp only [overQ, Φ, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_natCast, Nat.cast_div dv nz, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, IP.Fractions.val]
    ring
  refine ⟨Φ, eq, ?_, fun j i ↦ ?_⟩
  · rw [IntegralBasis, eq]
    have unit : (D.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos D).ne'
    refine ⟨h.1.1.units_smul (fun _ ↦ Units.mk0 _ unit), ?_⟩
    rw [← h.1.2]
    apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i, rfl⟩
    · exact Submodule.smul_mem _ (D.factorial : ℚ) (Submodule.subset_span ⟨i,rfl⟩)
    · let v := (Matrix.of fun k ↦ (A k).val)ᵀ.col i
      have hv : (D.factorial : ℚ) • v ∈
          Submodule.span ℚ (Set.range ((D.factorial : ℚ) • (Matrix.of fun k ↦ (A k).val)ᵀ).col) :=
        Submodule.subset_span ⟨i, rfl⟩
      have hh := Submodule.smul_mem _ (D.factorial : ℚ)⁻¹ hv
      rw [inv_smul_smul₀ unit] at hh
      exact hh
  · simp only [Φ, Matrix.of_apply, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (b i j).1 (Nat.div_le_self ..)

private theorem approximationByTUBlocks_aux_width {n r s D : ℕ}
    {Φ : Matrix (Fin n) (Fin s) ℤ} {T : Matrix (Fin r) (Fin n) ℤ}
    (b : ∀ j i, (Φ j i).natAbs ≤ D) (tu : TU T) :
    (start (comparisonInput Φ T)).width ≤ max 4 (D.size + 2) := by
  refine max_le (le_trans (by decide : (Value.pair (.idx 1) (.rat 1)).width ≤ 4)
    (le_max_left ..)) (max_le ?_ ?_)
  · refine le_trans (Value.mat_width (A := overQ Φ) (B := D.size + 2) ?_) (le_max_right ..)
    intro j i
    change RationalTape.ratSize (Φ j i : ℚ) ≤ D.size + 2
    have := Nat.size_le_size (b j i)
    simp only [RationalTape.ratSize, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
    omega
  · refine le_trans (Value.mat_width (A := overQ T) (B := 4) ?_) (le_max_left ..)
    intro u v
    obtain ⟨a, e⟩ := tu.apply u v
    change RationalTape.ratSize (T u v : ℚ) ≤ 4
    rw [← e]
    cases a <;> decide

section

variable {Ω : Type} {E : Env Ω} {n r s : Ω → ℕ}
  {L : ∀ i, RationalSpace (Fin (n i))}
  {Φ : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ} {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}

/-- Read the number of basis columns also when the ground set is empty. -/
theorem approximationByTUBlocks_aux_transpose
    (input : Act E (fun i ↦ start (comparisonInput (Φ i) (T i))))
    (h : ∀ i, IntegralBasis (Φ i) (L i)) :
    Act E (fun i ↦ start (.pair (.idx (n i)) (.integerMatrix (Φ i)ᵀ))) := by
  refine input.fst.pair (input.snd.fst.len.pair ?_)
  refine mapAct input.fst input.snd.fst fun F data ↦ ?_
  have a : SP F (fun i ↦ .mat (overQ (Φ i))) := data
  have dim (i) : (overQ (Φ i)).rank = s i := by
    rw [rank_eq_finrank_span_cols, ← Set.finrank,
      ← (linearIndependent_iff_card_eq_finrank_span.mp (h i).1), Fintype.card_fin]
  exact a.transposed (a.matrixRank.congr fun i ↦ congrArg Value.idx (dim i))

private theorem approximationByTUBlocks_aux_encode {D : ℕ}
    {A : ∀ i, Fin (s i) → IP.Fractions (n i)}
    (unit : Act E (fun _ ↦ Seed.seed true))
    (len : Act E (fun i ↦ .idx (n i)))
    (data : Act E (fun i ↦ .vec (s i) fun j ↦ .fractions (A i j)))
    (eq : ∀ i, overQ (Φ i) = (D.factorial : ℚ) • (Matrix.of fun j ↦ (A i j).val)ᵀ) :
    Act E (fun i ↦ .integerMatrix (Φ i)) := by
  refine mapAct unit (len.pair data) fun F x ↦ ?_
  have mat : SP F (fun i ↦ .mat (Matrix.of fun j ↦ (A i j).val)) := by
    refine x.snd.len.vec fun _ f j ↦ ?_
    exact Run.fractionValues (w := fun i : Steps s ↦ A i.1 i.2)
      ((x.snd.pull f).get (i := fun i ↦ i.2) j)
  have scale := (mat.transposed x.fst).matrixScale (Run.const F D.factorial).castQ
  exact scale.congr fun i ↦ congrArg Value.mat (eq i).symm

/-- Call the bit-time program on the rescaled chart. The input width of this
call is bounded solely in terms of D, independently of the original basis. -/
private theorem approximationByTUBlocks_aux_fixed {D cB : ℕ}
    (bits : approximationByTUBlocks_aux_bits cB) (hD : 1 ≤ D)
    (input : Act E (fun i ↦ start (comparisonInput (Φ i) (T i))))
    (dim : Time E.N (fun i ↦ n i + r i + s i))
    (h : ∀ i, IntegralBasis (Φ i) (L i)) (tu : ∀ i, TU (T i)) (cap : ∀ i, μ (L i) ≤ D) :
    ProgramBounds.ComputesProgram E (fun i ↦
      Approximation (L i) (cB * β (L i) (T i))) := by
  obtain ⟨p, a, b, charts⟩ := smallChartsAtFixedMu D hD
  have first := approximationByTUBlocks_aux_transpose input h
  have call : ProgramBounds.ComputesProgram E
      (fun i ↦ SmallCharts D (L i) (s i)) := by
    apply ProgramBounds.call (q := p) (d := a) (e := b)
      first (dim.mono (x := fun i ↦ s i + n i) fun i ↦ by omega)
    intro i
    have eq : row (Φ i)ᵀ = L i := (h i).2
    rw [← eq]
    exact charts _ (h i).1 (eq.symm ▸ cap i)
  refine ProgramBounds.recover input call fun z ok F size _ src ans ↦ ?_
  choose I C good bounds _ _ _ repr using ok
  let A (i : Ω) (j : Fin (s i)) : IP.Fractions (n i) :=
    ⟨fun k ↦ (C i j k).num, fun k ↦ (C i j k).den, fun k ↦ (C i j k).den_pos⟩
  have chart (i) : Chart (L i) (I i) (Matrix.of fun j ↦ (A i j).val)ᵀ := by
    have val : (Matrix.of fun j ↦ (A i j).val) = C i := by
      ext j k
      exact Rat.num_div_den (C i j k)
    rw [val]
    exact good i
  choose Ψ eq basis small using fun i ↦
    approximationByTUBlocks_aux_clear (D := D) (A i) (chart i) (bounds i)
  have rows := (actCongr ans repr).fst
  have prep := approximationByTUBlocks_aux_encode (A := A) src.fst src.snd.fst.len rows eq
  have data : Act F (fun i ↦ start (comparisonInput (Ψ i) (T i))) :=
    src.fst.pair (prep.pair src.snd.snd)
  obtain ⟨q, d, e, run⟩ := bits
  have width : Time F.N (fun i ↦ (start (comparisonInput (Ψ i) (T i))).width) :=
    (Small.const (max 4 ((D * D.factorial).size + 2))).mono fun i ↦
      approximationByTUBlocks_aux_width (small i) (tu i)
  rw [← size] at dim
  refine ProgramBounds.call (q := q) (d := d) (e := e)
    data (dim.add width) fun i ↦ ?_
  obtain ⟨t, y, exec, silent, cost, bw, out⟩ := run _ _ _ (basis i) (tu i)
  exact ⟨t, y, exec, silent, cost, bw.trans (Nat.pow_le_pow_left (by omega) _), out⟩

end

structure approximationByTUBlocks_aux_instance (P : ℕ → Prop) where
  n : ℕ
  r : ℕ
  s : ℕ
  L : RationalSpace (Fin n)
  Φ : Matrix (Fin n) (Fin s) ℤ
  T : Matrix (Fin r) (Fin n) ℤ
  basis : IntegralBasis Φ L
  tu : TU T
  cap : P (μ L)

theorem approximationByTUBlocks_aux_words {P : ℕ → Prop} :
    Time (fun i : approximationByTUBlocks_aux_instance P ↦ i.n + i.r + i.s)
      (fun i ↦ (start (comparisonInput i.Φ i.T)).words) := by
  let Ω := approximationByTUBlocks_aux_instance P
  let N := fun i : Ω ↦ i.n + i.r + i.s
  let src := fun i : Ω ↦ start (comparisonInput i.Φ i.T)
  have words : Time N (fun i ↦ (src i).words) := by
    have n : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold N; omega
    have r : Time N (fun i ↦ i.r) := Small.base.mono fun i ↦ by unfold N; omega
    have s : Time N (fun i ↦ i.s) := Small.base.mono fun i ↦ by unfold N; omega
    have a := ((n.mul ((s.add s).add (.const 1))).add n).add (.const 1)
    have b := ((r.mul ((n.add n).add (.const 1))).add r).add (.const 1)
    simp only [src, start, comparisonInput, Value.integerMatrix, Value.words, Value.integerVector,
      Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((Small.const _).add ((a.add b).add (.const 1))).add (.const 1)
  exact words

private theorem approximationByTUBlocks_aux_bound {cB : ℕ}
    (bits : approximationByTUBlocks_aux_bits cB) : ApproximationBound cB := by
  refine ⟨bits, ?_⟩
  intro D hD
  let Ω := approximationByTUBlocks_aux_instance (· ≤ D)
  let N := fun i : Ω ↦ i.n + i.r + i.s
  let src := fun i : Ω ↦ start (comparisonInput i.Φ i.T)
  have words : Time N (fun i ↦ (src i).words) := approximationByTUBlocks_aux_words
  let E := make N src words
  have input : Act E src := Act.arg _ rfl
  obtain ⟨q,t,y,exec,hc,ht,⟨e,hb⟩,ok⟩ := approximationByTUBlocks_aux_fixed bits hD
    (Φ := fun i : Ω ↦ i.Φ) (T := fun i ↦ i.T) (L := fun i ↦ i.L)
    input Small.base (fun i ↦ i.basis) (fun i ↦ i.tu) (fun i ↦ i.cap)
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,?_⟩
  intro n r s L Φ T basis tu cap
  let i : Ω := ⟨n,r,s,L,Φ,T,basis,tu,cap⟩
  exact ⟨t i, y i, exec i, hc i, hd i, hb i (src i).width le_rfl, ok i⟩

/-! ## Defect and the recursion tree -/

section

variable {E : Type} [Fintype E] {L : RationalSpace E} {V : BinarySpace E}

/-- A cut with two bad sides admits the choices of the splitting rule. -/
private theorem approximationByTUBlocks_aux_choices {X : Set E}
    (l : Bad L V X) (r : Bad L V Xᶜ) : ∃ i j, SplitChoice L V X i j := by
  by_cases a : ∃ i, Exact (optionAt L X i) (optionAt V X i)
  · obtain ⟨i, hi⟩ := a
    by_cases b : ∃ j, Exact (optionAt L Xᶜ j) (optionAt V Xᶜ j)
    · obtain ⟨j, hj⟩ := b
      exact ⟨i, j, l, r, .inl ⟨hi, hj⟩⟩
    · exact ⟨i, i, l, r, .inr (.inl ⟨hi, not_exists.mp b, rfl⟩)⟩
  · by_cases b : ∃ j, Exact (optionAt L Xᶜ j) (optionAt V Xᶜ j)
    · obtain ⟨j, hj⟩ := b
      exact ⟨j, j, l, r, .inr (.inr (.inl ⟨hj, not_exists.mp a, rfl⟩))⟩
    · exact ⟨false, true, l, r, .inr (.inr (.inr ⟨not_exists.mp a, not_exists.mp b, by decide⟩))⟩

/-- Both complementary cuts are needed when exactly one side has an exact option. -/
private theorem approximationByTUBlocks_aux_drop {X : Set E} {i j : Bool}
    (choice : SplitChoice L V X i j) :
    let a := defect (optionAt L X i) (optionAt V X i)
    let b := defect (optionAt L Xᶜ j) (optionAt V Xᶜ j)
    a + b ≤ defect L V ∧ a < defect L V ∧ b < defect L V := by
  have p := splittingDefect L V X
  have q : defect (proj L Xᶜ) (proj V Xᶜ) + defect (sect L X) (sect V X) ≤ defect L V := by
    have swap (Y Z : Set E) (u : Fintype Y) (v : Fintype Z) (e : Y = Z) :
        @defect _ u (sect L Y) (sect V Y) = @defect _ v (sect L Z) (sect V Z) := by
      subst Z
      congr 1
      exact Subsingleton.elim _ _
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) (splittingDefect L V Xᶜ)
    · congr 1
      exact Subsingleton.elim _ _
    · exact @swap _ _ _ _ (compl_compl X).symm
  cases i <;> cases j <;>
    simp [SplitChoice, Bad, Exact, optionAt, Bool.exists_bool, Bool.forall_bool] at choice ⊢ <;>
    omega

open Shared
open private dyadic_sum from GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.ShoreSpectrum

private theorem approximationByTUBlocks_aux_minors {X : Set E}
    {U : RationalSpace X} {W : RationalSpace ↥(Xᶜ)} {a b : ℕ}
    (hu : μ U ≤ 2 ^ a) (hw : μ W ≤ 2 ^ b)
    (du : ThreeRead.dyadic U) (dw : ThreeRead.dyadic W) :
    μ (cutSum X U W) ≤ 2 ^ (a + b) ∧ ThreeRead.dyadic (cutSum X U W) := by
  rw [cutSum_eq, μ_eq_rho, ThreeRead.dyadic,
    ← Replication.rho_copies (Equiv.Set.sumCompl X).surjective,
    ← Replication.spectrum_copies (Equiv.Set.sumCompl X).surjective, Binary.copies_cutSum,
    pow_add]
  exact ⟨(Cap.DisjointCap.upper U W).trans (Nat.mul_le_mul hu hw), dyadic_sum du dw⟩

/-- A recursion tree records the sum of the packing budgets of the leaves
and the number of splits. At a graphic leaf k is the actual lift bound. -/
inductive approximationByTUBlocks_aux_tree (c₀ : ℕ) :
    {E : Type} → [Fintype E] → RationalSpace E → BinarySpace E → RationalSpace E → ℕ → ℕ → Prop
  | trivial {E : Type} [Fintype E] {L : RationalSpace E} {V : BinarySpace E}
      (h : Exact L V ∨ L = ⊥) : approximationByTUBlocks_aux_tree c₀ L V L 0 0
  | exceptional {E : Type} [Fintype E] {L R : RationalSpace E} {V : BinarySpace E}
      (h : ¬ Exact L V) (close : dist L R ≤ defect L V + 5) (unit : μ R = 1) :
      approximationByTUBlocks_aux_tree c₀ L V R 0 0
  | graphic {E : Type} [Fintype E] {L R : RationalSpace E} {V : BinarySpace E} {k : ℕ}
      (cost : k ≤ 4 * c₀ * defect L V) (close : dist L R ≤ k)
      (cap : μ R ≤ 2 ^ k) (powers : ThreeRead.dyadic R) :
      approximationByTUBlocks_aux_tree c₀ L V R k 0
  | relabel {E F : Type} [Fintype E] [Fintype F] {L R : RationalSpace E} {V : BinarySpace E}
      {k m : ℕ} (e : F ≃ E)
      (t : approximationByTUBlocks_aux_tree c₀ (Replication.copies L e) (Replication.copies V e)
        (Replication.copies R e) k m) :
      approximationByTUBlocks_aux_tree c₀ L V R k m
  | split {E : Type} [Fintype E] {L : RationalSpace E} {V : BinarySpace E}
      {X : Set E} {i j : Bool} {U : RationalSpace X} {W : RationalSpace ↥(Xᶜ)}
      {a b m n : ℕ} (reg : Regular V) (nz : L ≠ ⊥) (h : ¬ Exact L V)
      (order : conn V X ≤ 2) (choice : SplitChoice L V X i j)
      (left : approximationByTUBlocks_aux_tree c₀ (optionAt L X i) (optionAt V X i) U a m)
      (right : approximationByTUBlocks_aux_tree c₀ (optionAt L Xᶜ j) (optionAt V Xᶜ j) W b n) :
      approximationByTUBlocks_aux_tree c₀ L V (cutSum X U W) (a+b) (m+n+1)

theorem approximationByTUBlocks_aux_unit (h : Exact L V ∨ L = ⊥) : μ L = 1 := by
  rcases h with h | rfl
  · have z : Nat.log 2 (μ L) = 0 := by unfold Exact defect at h; omega
    have lo : 0 < μ L := Cap.rho_pos L
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (μ L)
    rw [z] at hi
    norm_num at hi
    omega
  · exact Cap.rho_bot

private theorem approximationByTUBlocks_aux_unitDyadic (h : μ L = 1) :
    ThreeRead.dyadic L := by
  intro d hd
  have hi := Cap.atMost_iff_spectrum.mp (μ_le_iff.mp h.le) d hd
  have lo := Cap.pos_of_mem_spectrum hd
  exact ⟨0, by rw [pow_zero]; omega⟩

end

private def approximationByTUBlocks_aux_leafRate (c₀ : ℕ) := max 6 (4 * c₀)

private def approximationByTUBlocks_aux_rate (c₀ : ℕ) :=
  max (8 * c₀) (16 + 2 * approximationByTUBlocks_aux_leafRate c₀)

open Shared

private theorem approximationByTUBlocks_aux_account {a b d m n x y z c : ℕ}
    (charge : z ≤ 2 + d + x + y) (sum : a + b ≤ d) (lt : a < d) (rt : b < d)
    (left : x ≤ m * (2 + a) + c * a) (right : y ≤ n * (2 + b) + c * b) :
    z ≤ (m+n+1) * (2 + d) + c * d := by
  have hl := left.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m
    (Nat.add_le_add_left lt.le 2)) _)
  have hr := right.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n
    (Nat.add_le_add_left rt.le 2)) _)
  have hc := Nat.mul_le_mul_left c sum
  rw [mul_add] at hc
  rw [add_mul, add_mul, one_mul]
  omega

/-- Distance pays once for each split and linearly at the leaves. The cap and
the packing budget pay only at graphic leaves. -/
private theorem approximationByTUBlocks_aux_totals {E : Type} [Fintype E]
    {L R : RationalSpace E} {V : BinarySpace E} {c₀ k m : ℕ}
    (t : approximationByTUBlocks_aux_tree c₀ L V R k m) :
    m ≤ 2 * defect L V - 1 ∧ k ≤ 4 * c₀ * defect L V ∧
    dist L R ≤ m * (2 + defect L V) + approximationByTUBlocks_aux_leafRate c₀ * defect L V ∧
    μ R ≤ 2 ^ k ∧ ThreeRead.dyadic R := by
  induction t with
  | trivial h =>
    have u := approximationByTUBlocks_aux_unit h
    exact ⟨Nat.zero_le _, Nat.zero_le _, by rw [dist, inf_idem, max_self, Nat.sub_self]; exact Nat.zero_le _, by rw [u, pow_zero],
      approximationByTUBlocks_aux_unitDyadic u⟩
  | @exceptional E _ L R V h close unit =>
    have nz : defect L V ≠ 0 := h
    have lower : 6 ≤ approximationByTUBlocks_aux_leafRate c₀ := le_max_left ..
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_, by rw [unit, pow_zero],
      approximationByTUBlocks_aux_unitDyadic unit⟩
    simpa only [zero_mul, zero_add] using close.trans
      (le_trans (by omega : defect L V + 5 ≤ 6 * defect L V) (Nat.mul_le_mul_right _ lower))
  | graphic cost close cap powers =>
    refine ⟨Nat.zero_le _, cost, ?_, cap, powers⟩
    rw [zero_mul, zero_add]
    exact (close.trans cost).trans (Nat.mul_le_mul_right _ (le_max_right ..))
  | @relabel E F _ _ L R V k m e _ ih =>
    have eq : defect (Replication.copies L e) (Replication.copies V e) = defect L V := by
      simp only [defect,dsym_eq,bin_eq,μ_eq_rho,Replication.rho_copies e.surjective,
        Replication.modTwo_copies e.surjective,Binary.codimSum_equiv]
    have le : dist L R ≤ dist (Replication.copies L e) (Replication.copies R e) := by
      have h := Binary.distance_map_le (Replication.copies L e) (Replication.copies R e)
        (Replication.read ℚ e.symm)
      have hr : Function.RightInverse e.symm e := e.apply_symm_apply
      change dist (Replication.copies (Replication.copies L e) e.symm)
        (Replication.copies (Replication.copies R e) e.symm) ≤ _ at h
      rwa [Replication.copies_leftInverse _ hr,Replication.copies_leftInverse _ hr] at h
    rw [eq,μ_eq_rho,Replication.rho_copies e.surjective,ThreeRead.dyadic,
      Replication.spectrum_copies e.surjective] at ih
    exact ⟨ih.1,ih.2.1,le.trans ih.2.2.1,ih.2.2.2⟩
  | @split E _ L V X i j U W a b m n reg nz h order choice _ _ ih jh =>
    obtain ⟨sum, lt, rt⟩ := approximationByTUBlocks_aux_drop choice
    obtain ⟨hm, ha, left, hu, du⟩ := ih
    obtain ⟨hn, hb, right, hw, dw⟩ := jh
    refine ⟨by omega, ?_, approximationByTUBlocks_aux_account
      (approximationSplitCost L V reg nz h X order i j choice U W) sum lt rt left right,
      approximationByTUBlocks_aux_minors hu hw du dw⟩
    apply (Nat.add_le_add ha hb).trans
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ sum

private theorem approximationByTUBlocks_aux_beta {n r : ℕ}
    (L : RationalSpace (Fin n)) (T : Matrix (Fin r) (Fin n) ℤ) :
    defect L (row₂ T) ≤ 2 * β L T := by
  rw [defect, β, mul_add, dsym_eq, dist_eq]
  exact Nat.add_le_add_right (Binary.codimSum_le_twice_distance ..) _

private theorem approximationByTUBlocks_aux_budget {c₀ m k d b : ℕ}
    (splits : m ≤ 2 * d - 1) (packing : k ≤ 4 * c₀ * d) (hd : d ≤ 2 * b) :
    let C := approximationByTUBlocks_aux_rate c₀
    k ≤ C * b ∧ m * (2 + d) + approximationByTUBlocks_aux_leafRate c₀ * d ≤ (C * b)^2 ∧
      2 * m + 1 ≤ 1 + 8 * b := by
  let c := approximationByTUBlocks_aux_leafRate c₀
  let C := approximationByTUBlocks_aux_rate c₀
  have big : 16 + 2 * c ≤ C := le_max_right ..
  refine ⟨?_, ?_, by omega⟩
  · calc
      k ≤ 4 * c₀ * (2 * b) := packing.trans (Nat.mul_le_mul_left _ hd)
      _ = 8 * c₀ * b := by ring
      _ ≤ C * b := Nat.mul_le_mul_right _ (le_max_left ..)
  · by_cases hb : b = 0
    · have : d = 0 := by omega
      have : m = 0 := by omega
      simp_all
    calc
      _ ≤ 4 * b * (2 * b + 2 * b) + c * (2 * b) := Nat.add_le_add
        (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul_left _ hd)
      _ ≤ (16 + 2 * c) * b ^ 2 := by
        have hh := Nat.mul_le_mul_left (2*c) (show b ≤ b^2 from Nat.le_self_pow (by decide) _)
        nlinarith
      _ ≤ C ^ 2 * b ^ 2 := Nat.mul_le_mul_right _ (big.trans (Nat.le_self_pow (by decide) _))
      _ = (C * b) ^ 2 := (mul_pow ..).symm

/-! ## Packing in the output partition -/

section

variable {ι : Type} {V E : ι → Type} (H : ∀ i, SignedGraph (V i) (E i))

private theorem approximationByTUBlocks_aux_cycle
    (C : (SignedGraph.disjointUnion H).Cycle) (bad : C.Unbalanced) :
    ∃ i, ∃ D : (H i).Cycle, D.Unbalanced ∧
      ∀ v ∈ Set.range D.vertex, (⟨i,v⟩ : Σ i, V i) ∈ Set.range C.vertex := by
  have same (j) : (C.edge j).1 = (C.vertex j).1 ∧
      (C.edge j).1 = (C.vertex (SignedGraph.next j)).1 := by
    rcases C.follows j with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨congrArg Sigma.fst a, congrArg Sigma.fst b⟩
    · exact ⟨congrArg Sigma.fst b, congrArg Sigma.fst a⟩
  let i := (C.vertex ⟨0, C.positive⟩).1
  have tag : ∀ j, (C.vertex j).1 = i := by
    rintro ⟨j,hj⟩
    induction j with
    | zero => rfl
    | succ j ih =>
      let k : Fin C.length := ⟨j, by omega⟩
      have hn : SignedGraph.next k = ⟨j+1,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [← hn, ← (same k).2, (same k).1]
      exact ih k.isLt
  have extract {A : ι → Type} (f : Fin C.length ↪ Σ i, A i) (hf : ∀ j, (f j).1 = i) :
      ∃ g : Fin C.length ↪ A i, ∀ j, f j = ⟨i, g j⟩ := by
    have ex (j) : ∃ x : A i, f j = ⟨i, x⟩ := by
      generalize he : f j = a
      have ha := hf j
      rw [he] at ha
      rcases a with ⟨k,x⟩
      change k = i at ha
      subst k
      exact ⟨x,rfl⟩
    choose g hg using ex
    exact ⟨⟨g, fun u v h ↦ f.injective (by rw [hg, hg, h])⟩, hg⟩
  obtain ⟨v,hv⟩ := extract C.vertex tag
  obtain ⟨e,he⟩ := extract C.edge fun j ↦ (same j).1.trans (tag j)
  have follows (j) : (H i).Joins (e j) (v j) (v (SignedGraph.next j)) := by
    have g := C.follows j
    rw [he, hv, hv] at g
    simpa [SignedGraph.Joins, SignedGraph.disjointUnion] using g
  refine ⟨i, ⟨C.length, C.positive, v, e, follows⟩, ?_, ?_⟩
  · change ∏ j, (H i).σ (e j) = -1
    exact (Finset.prod_congr rfl fun j _ ↦
      show (H i).σ (e j) = (SignedGraph.disjointUnion H).σ (C.edge j) by rw [he]; rfl).trans bad
  · rintro _ ⟨j,rfl⟩
    exact ⟨j,hv j⟩

private theorem approximationByTUBlocks_aux_packing [Fintype ι] (b : ι → ℕ)
    (bound : ∀ i, (H i).PackingAtMost (b i)) {k : ℕ} (hk : ∑ i, b i ≤ k) :
    (SignedGraph.disjointUnion H).PackingAtMost k := by
  rintro ⟨C,bad,disj⟩
  choose tag D neg incl using fun j ↦ approximationByTUBlocks_aux_cycle H (C j) (bad j)
  let S (i : ι) := Finset.univ.filter fun j ↦ tag j = i
  have size (i) : (S i).card ≤ b i := by
    by_contra! gt
    obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq (show b i + 1 ≤ (S i).card from gt)
    let f := U.orderEmbOfFin card
    have ex (j : Fin (b i + 1)) : ∃ W : (H i).Cycle, W.Unbalanced ∧
        ∀ v ∈ Set.range W.vertex, (⟨i,v⟩ : Σ i, V i) ∈ Set.range (C (f j)).vertex := by
      have hi : tag (f j) = i :=
        (Finset.mem_filter.mp (sub (U.orderEmbOfFin_mem card j))).2
      generalize f j = a at hi ⊢
      rw [← hi]
      exact ⟨D a, neg a, incl a⟩
    choose W hw hsub using ex
    apply bound i
    refine ⟨W, hw, fun j l ne ↦ Set.disjoint_left.mpr fun v hj hl ↦ ?_⟩
    exact Set.disjoint_left.mp (disj (f.injective.ne ne)) (hsub j v hj) (hsub l v hl)
  have count : ∑ i, (S i).card = k + 1 := by
    simpa [S] using Finset.sum_fiberwise (Finset.univ : Finset (Fin (k+1))) tag (fun _ ↦ 1 : _ → ℕ)
  have le := (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ size i).trans hk
  omega

end

def approximationByTUBlocks_aux_output {n : ℕ} (c₀ : ℕ)
    (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n)) (y : Value) : Prop :=
  ∃ (R : RationalSpace (Fin n)) (F : EdgeSum n) (b : Fin F.count → ℕ) (m : ℕ),
    approximationByTUBlocks_aux_tree c₀ L V R (∑ i, b i) m ∧ F.Presents R ∧
    (∀ i, (F.system i).linkGraph.PackingAtMost (b i)) ∧ y = F.output

private theorem approximationByTUBlocks_aux_accept {n r c₀ : ℕ} {L : RationalSpace (Fin n)}
    {T : Matrix (Fin r) (Fin n) ℤ} {y : Value}
    (ans : approximationByTUBlocks_aux_output c₀ L (row₂ T) y) :
    Approximation L (approximationByTUBlocks_aux_rate c₀ * β L T) y := by
  obtain ⟨R,F,b,m,t,form,pack,eq⟩ := ans
  obtain ⟨splits,charge,close,cap,powers⟩ := approximationByTUBlocks_aux_totals t
  obtain ⟨budget,cost,_⟩ := approximationByTUBlocks_aux_budget splits charge
    (approximationByTUBlocks_aux_beta L T)
  have limit := cap.trans (Nat.pow_le_pow_right (by decide : 0 < 2) budget)
  refine ⟨R,F,close.trans cost,?_,limit,form,
    approximationByTUBlocks_aux_packing _ b pack budget,eq⟩
  intro a ha
  obtain ⟨j,hj⟩ := powers a ha
  have hle := Cap.atMost_iff_spectrum.mp (μ_le_iff.mp limit) _ ha
  rw [hj] at hle
  exact ⟨j, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle, hj⟩

theorem approximationByTUBlocks_aux_finish {c₀ : ℕ}
    (run : ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
      (Φ : Matrix (Fin n) (Fin s) ℤ) (T : Matrix (Fin r) (Fin n) ℤ),
      IntegralBasis Φ L → TU T → BitRun q d e (n + r + s) (comparisonInput Φ T)
        (approximationByTUBlocks_aux_output c₀ L (row₂ T))) :
    ∃ cB : ℕ, 0 < cB ∧ ApproximationBound cB := by
  obtain ⟨q,d,e,h⟩ := run
  refine ⟨approximationByTUBlocks_aux_rate c₀,
    lt_of_lt_of_le (by omega : 0 < 16 + 2 * approximationByTUBlocks_aux_leafRate c₀)
      (le_max_right ..), approximationByTUBlocks_aux_bound ⟨q,d,e,?_⟩⟩
  intro n r s L Φ T hΦ hT
  obtain ⟨t,y,exec,silent,time,bits,ok⟩ := h L Φ T hΦ hT
  exact ⟨t,y,exec,silent,time,bits,approximationByTUBlocks_aux_accept ok⟩

/-! ## The terminal case of the recursion -/

section

variable {n s : ℕ}

private abbrev approximationByTUBlocks_aux_block (A : Matrix (Fin s) (Fin n) ℤ) :
    TUBlocks n :=
  ⟨s, 0, 1, A, 0, fun _ ↦ Finset.univ, fun _ ↦ ⟨true, Fin.elim0⟩⟩

private theorem approximationByTUBlocks_aux_block_ok {A : Matrix (Fin s) (Fin n) ℤ}
    (hn : 0 < n) (tu : TU A) (ind : LinearIndependent ℚ (overQ A).row) :
    (approximationByTUBlocks_aux_block A).EdgeForm ∧
      (approximationByTUBlocks_aux_block A).space false = row A := by
  let S := approximationByTUBlocks_aux_block A
  let e := Equiv.sumEmpty (Fin s) (Fin 0)
  have eq : (overQ (S.M.fromRows S.P)).row = (overQ A).row ∘ e := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  change S.EdgeForm ∧ row (S.M.fromRows S.P) = row A
  refine ⟨⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [TUBlocks.Independent, eq]
    exact ind.comp e e.injective
  · exact fun _ ↦ ⟨⟨⟨0,hn⟩, Finset.mem_univ _⟩, tu.submatrix _ _⟩
  · exact fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))
  · exact fun _ ↦ ⟨0, fun j hj ↦ False.elim (hj (Finset.mem_univ _))⟩
  · exact fun j h ↦ False.elim (h 0 (Finset.mem_univ j))
  · intro i
    refine ⟨rfl, ?_, ?_⟩
    · unfold TerminalList.arity
      exact Finset.card_le_univ _ |>.trans (by rw [Fintype.card_fin]; exact (by decide : (0:ℕ) ≤ 3))
    · have h := ((kernel (S.block i)).map (overQ (S.coupling i)).mulVecLin).finrank_le
      rw [Module.finrank_pi, Fintype.card_fin] at h
      exact h.trans (by decide : 0 ≤ 2)
  · exact fun _ _ _ ↦ Or.inl (funext fun i ↦ Fin.elim0 i)
  · rw [row, eq, e.surjective.range_comp]
    rfl

private def approximationByTUBlocks_aux_return (A : Matrix (Fin s) (Fin n) ℤ) : Value :=
  if n = 0 then .vec 0 Fin.elim0 else
    .vec 1 fun _ ↦ .pair (.vec n fun j ↦ .idx j.val)
      (.pair (.bit false) (approximationByTUBlocks_aux_block A).input)

private theorem approximationByTUBlocks_aux_trivial {A : Matrix (Fin s) (Fin n) ℤ}
    {L R : RationalSpace (Fin n)} {V : BinarySpace (Fin n)} (c₀ : ℕ)
    (h : approximationByTUBlocks_aux_tree c₀ L V R 0 0) (tu : TU A) (basis : IntegralBasis Aᵀ R) :
    approximationByTUBlocks_aux_output c₀ L V (approximationByTUBlocks_aux_return A) := by
  unfold approximationByTUBlocks_aux_return
  split
  · subst n
    let F : EdgeSum 0 :=
      ⟨0, Fin.elim0, fun i ↦ (Fin.elim0 i : False).elim, Equiv.equivOfIsEmpty _ _,
        fun i ↦ (Fin.elim0 i : False).elim, Fin.elim0⟩
    refine ⟨R, F, fun _ ↦ 0, 0, by rw [Finset.sum_const_zero]; exact h,
      ⟨fun i ↦ Fin.elim0 i, ?_⟩, fun i ↦ Fin.elim0 i, ?_⟩
    · intro x
      have eq : x = 0 := funext fun j ↦ Fin.elim0 j
      exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ eq.symm ▸ R.zero_mem⟩
    · unfold EdgeSum.output
      congr 1
      exact funext fun i ↦ Fin.elim0 i
  · rename_i hn
    have pos := Nat.pos_of_ne_zero hn
    let e : (Σ _ : Fin 1, Fin n) ≃ Fin n :=
      ⟨fun x ↦ x.2, fun j ↦ ⟨0, j⟩, by rintro ⟨i,j⟩; fin_cases i; rfl, fun _ ↦ rfl⟩
    let S := approximationByTUBlocks_aux_block A
    let F : EdgeSum n := ⟨1, fun _ ↦ n, fun _ ↦ pos, e, fun _ ↦ S, fun _ ↦ false⟩
    obtain ⟨form,eq⟩ := approximationByTUBlocks_aux_block_ok pos tu basis.1
    refine ⟨R,F,fun _ ↦ 0,0, by rw [Finset.sum_const_zero]; exact h,
      ⟨fun _ ↦ form, ?_⟩, ?_, rfl⟩
    · intro x
      change x ∈ R ↔ ∀ _ : Fin 1, x ∈ S.space false
      have same : S.space false = R := eq.trans basis.2
      simp [same]
    · rintro i ⟨C,_,_⟩
      exact Fin.elim0 ((C 0).vertex ⟨0,(C 0).positive⟩)

private theorem approximationByTUBlocks_aux_empty {Ω : Type} (F : Env Ω)
    {f : Ω → Fin 0 → Value} : SP F (fun i ↦ .vec 0 (f i)) :=
  (Run.zero F).vec fun _ _ hi ↦ hi.congr fun i ↦ Fin.elim0 i.2

private theorem approximationByTUBlocks_aux_returnCode {Ω : Type} {F : Env Ω}
    {n s : Ω → ℕ} {A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (len : SP F (fun i ↦ .idx (n i))) (mat : SP F (fun i ↦ .integerMatrix (A i))) :
    SP F (fun i ↦ approximationByTUBlocks_aux_return (A i)) := by
  unfold approximationByTUBlocks_aux_return
  refine (len.eq (Run.zero F)).ite (approximationByTUBlocks_aux_empty F) ?_
  have ids : SP F (fun i ↦ .vec (n i) fun j ↦ .idx j.val) :=
    len.vec fun _ _ j ↦ j
  have tab : SP F (fun i ↦ (approximationByTUBlocks_aux_block (A i)).input) := by
    unfold TUBlocks.input approximationByTUBlocks_aux_block TerminalList.input
    refine len.both (mat.both (Run.both (P := fun _ _ ↦ True)
      (Q := fun _ _ ↦ True) (approximationByTUBlocks_aux_empty F) ?_))
    exact (Run.one F).vec fun D l _ ↦
      (len.univ.pull l).both ((Run.yes D).both (approximationByTUBlocks_aux_empty D))
  exact (Run.one F).vec fun _ l _ ↦ (ids.both ((Run.no F).both tab)).pull l

end

private theorem approximationByTUBlocks_aux_base {Ω : Type} {E : Env Ω} {n r s : Ω → ℕ}
    {L : ∀ i, RationalSpace (Fin (n i))}
    {Φ : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ} {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (c₀ : ℕ) (input : Act E (fun i ↦ start (comparisonInput (Φ i) (T i))))
    (dim : Time E.N (fun i ↦ n i + r i + s i)) (h : ∀ i, IntegralBasis (Φ i) (L i))
    {U : ∀ i, RationalSpace (Fin (n i))} {V : ∀ i, BinarySpace (Fin (n i))}
    (one : ∀ i, μ (L i) = 1)
    (stop : ∀ i, approximationByTUBlocks_aux_tree c₀ (U i) (V i) (L i) 0 0) :
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_output c₀ (U i) (V i)) := by
  obtain ⟨p,a,b,charts⟩ := smallChartsAtFixedMu 1 le_rfl
  have first := approximationByTUBlocks_aux_transpose input h
  have call : ProgramBounds.ComputesProgram E (fun i ↦ SmallCharts 1 (L i) (s i)) := by
    apply ProgramBounds.call (q := p) (d := a) (e := b)
      first (dim.mono (x := fun i ↦ s i + n i) fun i ↦ by omega)
    intro i
    have eq : row (Φ i)ᵀ = L i := (h i).2
    rw [← eq]
    exact charts _ (h i).1 ((congrArg μ eq).trans (one i)).le
  refine ProgramBounds.recover input call fun z ok F _ _ src ans ↦ ?_
  choose I C good _ _ _ _ repr using ok
  have tu (i) := (spacesWithMuOne.1 (L i)).2.1.mp (one i) _ _ (good i)
  choose B hB eq using fun i ↦ Saturation.integral_of_rational_tu (tu i)
  have basis (i) : IntegralBasis (B i)ᵀ (L i) := by
    change BasisMatrix ((B i).map (Int.castRingHom ℚ))ᵀ (L i)
    rw [eq]
    exact (good i).1
  have rows : Act F (fun i ↦ .mat (C i)) := (actCongr ans repr).snd
  have code : Act F (fun i ↦ approximationByTUBlocks_aux_return (B i)) := by
    have mat : Act F (fun i ↦ .integerMatrix (B i)) :=
      actCongr rows fun i ↦ congrArg Value.mat (eq i).symm
    exact mapAct src.fst (src.snd.fst.len.pair mat) fun _ data ↦
      approximationByTUBlocks_aux_returnCode data.fst data.snd
  obtain ⟨q,t,exec,time,width⟩ := code
  exact ⟨.code q,t,_,fun i ↦ .code (exec i),fun i ↦ (Seed.Integral.noCalls (exec i)).1,
    time,width,fun i ↦ approximationByTUBlocks_aux_trivial c₀ (stop i) (hB i) (basis i)⟩

def approximationByTUBlocks_aux_step {n : ℕ} (c₀ : ℕ)
    (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n)) (z : Value) : Prop :=
  (∃ y, z = .pair (.bit true) y ∧ approximationByTUBlocks_aux_output c₀ L V y) ∨
  (∃ (X : Set (Fin n)) (a b : Bool),
    z = .pair (.bit false) (.pair (.vec n fun j ↦ .bit (decide (j ∈ X)))
      (.pair (.bit a) (.bit b))) ∧ L ≠ ⊥ ∧ ¬ Exact L V ∧ conn V X ≤ 2 ∧ SplitChoice L V X a b)

def approximationByTUBlocks_aux_stepProgram (c₀ : ℕ) : Prop :=
  ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
    (Φ : Matrix (Fin n) (Fin s) ℤ) (T : Matrix (Fin r) (Fin n) ℤ),
    IntegralBasis Φ L → TU T →
      BitRun q d e (n + r + s) (comparisonInput Φ T)
        (approximationByTUBlocks_aux_step c₀ L (row₂ T))

theorem approximationByTUBlocks_aux_done {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {L : ∀ i, RationalSpace (Fin (n i))} {V : ∀ i, BinarySpace (Fin (n i))} {c₀ : ℕ}
    (seed : Act E (fun _ ↦ Seed.seed true))
    (prog : ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_output c₀ (L i) (V i))) :
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_step c₀ (L i) (V i)) := by
  refine ProgramBounds.recover seed prog fun z ok F _ _ unit y ↦ ?_
  have tag : Act F (fun _ ↦ .bit true) := mapAct unit unit fun G _ ↦ Run.yes G
  obtain ⟨q,t,exec,time,bits⟩ := tag.pair y
  exact ⟨.code q,t,_,fun i ↦ .code (exec i),fun i ↦ (Seed.Integral.noCalls (exec i)).1,
    time,bits,fun i ↦ .inl ⟨_,rfl,ok i⟩⟩

def approximationByTUBlocks_aux_nontrivial (c₀ : ℕ) : Prop :=
  ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
    (Φ : Matrix (Fin n) (Fin s) ℤ) (T : Matrix (Fin r) (Fin n) ℤ),
    IntegralBasis Φ L → TU T → (¬ Exact L (row₂ T)) → L ≠ ⊥ →
    BitRun q d e (n + r + s) (comparisonInput Φ T)
      (approximationByTUBlocks_aux_step c₀ L (row₂ T))

/-- Test exactness using Lemma 10.3(c), and handle the zero space independently
of the comparison. Both branches are charged relative to the original input. -/
theorem approximationByTUBlocks_aux_dispatch {c₀ : ℕ}
    (hard : approximationByTUBlocks_aux_nontrivial c₀) :
    approximationByTUBlocks_aux_stepProgram c₀ := by
  let Ω := approximationByTUBlocks_aux_instance (fun _ ↦ True)
  let src := fun i : Ω ↦ start (comparisonInput i.Φ i.T)
  let size := fun i : Ω ↦ i.n + i.r + i.s
  let N := fun i ↦ size i + (src i).width
  let goal := fun i : Ω ↦ approximationByTUBlocks_aux_step c₀ i.L (row₂ i.T)
  let stop := fun i : Ω ↦ Exact i.L (row₂ i.T) ∨ i.L = ⊥
  have dim : Time N size := Small.base.mono fun i ↦ Nat.le_add_right ..
  have width : Time N (fun i ↦ (src i).width) := Small.base.mono fun i ↦ Nat.le_add_left ..
  have words : Time N (fun i ↦ (src i).words) := by
    obtain ⟨a,ha⟩ := Time.bound (approximationByTUBlocks_aux_words (P := fun _ ↦ True))
    exact ((dim.add (.const 2)).pow a).mono ha
  let E := make N src words
  have input : Act E src := Act.arg _ rfl
  obtain ⟨test,d,e,ht⟩ := spacesWithMuOne.2
  have call : ProgramBounds.ComputesProgram E
      (fun i y ↦ y = .bit (decide (Exact i.L (row₂ i.T)))) := by
    refine ProgramBounds.call (q := test) (d := d) (e := e)
      (x := fun i ↦ comparisonInput i.Φ i.T) input dim fun i ↦ ?_
    have t := ht i.L i.Φᵀ i.T i.basis i.tu
    rw [show i.n + i.s + i.r = size i by unfold size; omega] at t
    exact t
  have proc : ProgramBounds.ComputesProgram E goal := by
    refine ProgramBounds.recover input call fun z ok F hF _ data reply ↦ ?_
    have tr := approximationByTUBlocks_aux_transpose (Φ := fun i : Ω ↦ i.Φ)
      (T := fun i ↦ i.T) (L := fun i ↦ i.L) data (fun i ↦ i.basis)
    have guard : Act F (fun i ↦ .bit (decide (stop i))) := by
      have both := (actCongr reply ok).pair tr.snd.snd.len.empty
      have flag : Act F (fun i ↦ .bit (decide (Exact i.L (row₂ i.T)) || decide (i.s = 0))) :=
        both.reg .or .or (fun _ ↦ rfl) (fun _ ↦ rfl)
      refine actCongr flag fun i ↦ ?_
      have pres : Cap.Presents i.Φᵀ i.L := i.basis
      simp only [stop, ← Submodule.finrank_eq_zero, pres.dim]
      by_cases cond : Exact i.L (row₂ i.T) <;> simp [cond]
    have hf : Time F.N size := hF.symm ▸ dim
    have hw : Time F.N (fun i ↦ (src i).width) := hF.symm ▸ width
    apply ProgramBounds.branch (C := stop) guard
    · apply approximationByTUBlocks_aux_done (actOn data.fst stop)
      exact approximationByTUBlocks_aux_base (E := F.on stop)
        (Φ := fun i ↦ i.1.Φ) (T := fun i ↦ i.1.T)
        (L := fun i ↦ i.1.L) c₀ (actOn data stop) (hf.pull Subtype.val)
        (fun i ↦ i.1.basis) (U := fun i ↦ i.1.L) (V := fun i ↦ row₂ i.1.T)
        (fun i ↦ approximationByTUBlocks_aux_unit i.2) (fun i ↦ .trivial i.2)
    · obtain ⟨q,a,b,run⟩ := hard
      refine ProgramBounds.call (q := q) (d := a) (e := b)
        (x := fun i ↦ comparisonInput i.1.Φ i.1.T) (actOn data (fun i ↦ ¬ stop i))
        ((hf.add hw).pull Subtype.val) fun i ↦ ?_
      obtain ⟨t,y,exec,silent,cost,bw,ans⟩ := run _ _ _ i.1.basis i.1.tu
        (fun h ↦ i.2 (.inl h)) (fun h ↦ i.2 (.inr h))
      exact ⟨t,y,exec,silent,cost,bw.trans (Nat.pow_le_pow_left (by
        change size i.1 + (src i.1).width + 2 ≤ size i.1 + (src i.1).width + (src i.1).width + 2
        omega) _),ans⟩
  obtain ⟨q,t,y,exec,hc,ht,⟨e,hb⟩,ok⟩ := proc
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e * 2,?_⟩
  intro n r s L Φ T basis tu
  let i : Ω := ⟨n,r,s,L,Φ,T,basis,tu,trivial⟩
  refine ⟨t i,y i,exec i,hc i,hd i,(hb i (src i).width le_rfl).trans ?_,ok i⟩
  change (N i + (src i).width + 2)^e ≤ (N i + 2)^(e * 2)
  rw [mul_comm e, pow_mul]
  apply Nat.pow_le_pow_left
  have lt : (src i).width ≤ N i := Nat.le_add_left ..
  nlinarith

/-! ## Selecting the split or the center -/

section

variable {n v : ℕ} (S : ComparisonTree n v)

theorem approximationByTUBlocks_aux_compl {u w : Fin v} (edge : S.graph.Adj u w) :
    S.side w u = (S.side u w)ᶜ := by
  have sep := SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp S.tree.isAcyclic edge)
  ext e
  simp only [ComparisonTree.side, Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [show s(w,u) = s(u,w) from Sym2.eq_swap]
  constructor
  · exact fun a b ↦ sep (b.trans a.symm)
  · intro h
    by_contra hn
    obtain ⟨p,hp,_⟩ := S.tree.existsUnique_path u (S.owner e)
    exact hp.isTrail.notMem_edges_of_not_reachable sep (fun r ↦ hn r.symm)
      (p.mem_edges_of_not_reachable_deleteEdges h)

/-- If every node had a bad branch, choosing one per node would send
the nodes injectively to edges, unless an edge was chosen at both ends. -/
theorem approximationByTUBlocks_aux_fork
    (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n)) :
    (∃ u w, S.graph.Adj u w ∧ ∃ i j, SplitChoice L V (S.side u w) i j) ∨
    ∃ c, ∀ u, S.graph.Adj c u → ¬ Bad L V (S.side u c) := by
  by_cases ready : ∃ c, ∀ u, S.graph.Adj c u → ¬ Bad L V (S.side u c)
  · exact .inr ready
  left
  push Not at ready
  choose f edge bad using ready
  let pick : Fin v → S.graph.edgeSet := fun c ↦ ⟨s(c, f c), S.graph.mem_edgeSet.mpr (edge c)⟩
  have coll : ¬ Function.Injective pick := by
    intro inj
    have le := Nat.card_le_card_of_injective pick inj
    rw [Nat.card_coe_set_eq] at le
    have := S.tree.ncard_edgeSet_add_one
    omega
  rw [Function.Injective] at coll
  push Not at coll
  obtain ⟨u,w,same,ne⟩ := coll
  have eq : s(u, f u) = s(w, f w) := congrArg Subtype.val same
  rcases Sym2.eq_iff.mp eq with h | ⟨a,b⟩
  · exact (ne h.1).elim
  have uw : S.graph.Adj u w := b ▸ edge u
  have l : Bad L V (S.side u w) := by rw [a]; exact bad w
  have r : Bad L V (S.side w u) := by rw [← b]; exact bad u
  refine ⟨u,w,uw,approximationByTUBlocks_aux_choices l ?_⟩
  have swap (Y Z : Set (Fin n)) (a : Fintype Y) (b : Fintype Z) (e : Y = Z) :
      @Bad _ L V Y a = @Bad _ L V Z b := by
    subst Z
    congr 1
    exact Subsingleton.elim _ _
  exact (swap _ _ _ _ (approximationByTUBlocks_aux_compl S uw)).mp r

private theorem approximationByTUBlocks_aux_branches {k : ℕ} {c : Fin v}
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    (good : ∀ u, S.graph.Adj c u → ¬ Bad L V (S.side u c))
    (D : Ports n k) (u : Fin k ≃ S.graph.neighborSet c)
    (sides : ∀ j, D.X j = S.side (u j).val c) : D.ExactBranches L V := by
  intro j
  have h : ¬ Bad L V (D.X j) := by
    have swap (Y Z : Set (Fin n)) (a : Fintype Y) (b : Fintype Z) (e : Y = Z) :
        @Bad _ L V Y a = @Bad _ L V Z b := by
      subst Z
      congr 1
      exact Subsingleton.elim _ _
    rw [swap _ _ _ _ (sides j)]
    exact good _ (u j).property
  exact ⟨Classical.byContradiction fun a ↦ h ⟨false,a⟩, Classical.byContradiction fun a ↦ h ⟨true,a⟩⟩

end

/-! ## The signed matrix in Step 5 -/

section

variable {n m : ℕ} {H : Graph (Fin n)} (P : H.Lift) (e : Fin m ≃ P.keep)

/-- The numbering of the retained vertices can be chosen after the lift. -/
private theorem approximationByTUBlocks_aux_shape (f : Fin n) :
    TUBlocks.EdgeShape ((P.matrix.submatrix e id).col f) := by
  let term (u : Fin H.vertices) (s : ℤˣ) := fun i ↦
    if u = (e i).val then (s : ℤ) else 0
  have yes (u : Fin H.vertices) (s : ℤˣ) (hu : u ∈ P.keep) :
      term u s = signedUnit (e.symm ⟨u,hu⟩) s := by
    funext i
    simp only [term, signedUnit, Equiv.eq_symm_apply, Subtype.ext_iff, eq_comm]
  have no (u : Fin H.vertices) (s : ℤˣ) (hu : u ∉ P.keep) : term u s = 0 := by
    funext i
    exact ite_eq_right (fun h : u = (e i).val ↦ hu (h.symm ▸ (e i).property))
  by_cases loop : H.left f = H.right f
  · exact .inl (funext fun i ↦ ite_eq_left loop)
  have eq : (P.matrix.submatrix e id).col f =
      term (H.left f) (P.ε f) + term (H.right f) (P.ε' f) := funext fun i ↦ ite_eq_right loop
  rw [eq]
  by_cases a : H.left f ∈ P.keep
  · rw [yes _ _ a]
    by_cases b : H.right f ∈ P.keep
    · rw [yes _ _ b]
      exact .inr (.inr ⟨_,_,_,_,fun h ↦ loop (congrArg Subtype.val (e.symm.injective h)),rfl⟩)
    · rw [no _ _ b, add_zero]
      exact .inr (.inl ⟨_,_,rfl⟩)
  · rw [no _ _ a, zero_add]
    by_cases b : H.right f ∈ P.keep
    · rw [yes _ _ b]
      exact .inr (.inl ⟨_,_,rfl⟩)
    · exact .inl (no _ _ b)

private theorem approximationByTUBlocks_aux_simple {x : Fin m → ℤ}
    (h : TUBlocks.EdgeShape x) : Gain.Reading.Simple x := by
  let lit (v : Fin m) (s : ℤˣ) := (v, decide (s = 1))
  have unit (v : Fin m) (s : ℤˣ) : signedUnit v s = Gain.Reading.unit (lit v s) := by
    funext j
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [signedUnit, Gain.Reading.unit, lit, Stable.Box.act]
  rcases h with h | ⟨v,s,rfl⟩ | ⟨u,v,a,b,ne,rfl⟩
  · exact .inl h
  · exact .inr (.inl ⟨_,unit _ _⟩)
  · exact .inr (.inr ⟨lit u a,lit v b,ne,congrArg₂ (· + ·) (unit _ _) (unit _ _)⟩)

/-- The support of a pair column consists exactly of its two incident vertices. -/
private theorem approximationByTUBlocks_aux_pair (f : {f // P.Pair f}) (x : P.keep) :
    P.matrix x f.val ≠ 0 ↔ x = P.pairs.left f ∨ x = P.pairs.right f := by
  change _ ↔ x = (⟨H.left f.val, f.property.2.1⟩ : P.keep) ∨
    x = (⟨H.right f.val, f.property.2.2⟩ : P.keep)
  simp only [Graph.Lift.matrix, Matrix.of_apply, ite_eq_right f.property.1, Subtype.ext_iff]
  have h := f.property.1
  split_ifs with a b b
  · exact False.elim (h (a.trans b.symm))
  · simp [a.symm]
  · simp [b.symm]
  · exact iff_of_false (by simp) (not_or.mpr ⟨Ne.symm a, Ne.symm b⟩)

private theorem approximationByTUBlocks_aux_ground (root : P.Rooted) :
    Gain.Reading.grounded (P.matrix.submatrix e id)ᵀ := by
  intro S ne
  by_contra missing
  have half (x : P.keep) (f : Fin n) (h : Function.support (P.matrix.col f) = {x}) :
      e.symm x ∈ S := by
    by_contra out
    apply missing
    refine ⟨e.symm x,f,out,?_,?_⟩
    · change e (e.symm x) ∈ Function.support (P.matrix.col f)
      rw [h, e.apply_symm_apply]
      exact Set.mem_singleton _
    · intro j diff nz
      change e j ∈ Function.support (P.matrix.col f) at nz
      rw [h, Set.mem_singleton_iff] at nz
      exact False.elim (diff (e.eq_symm_apply.mpr nz))
  have step (x y : P.keep) (f : {f // P.Pair f}) (edge : P.pairs.Joins f x y)
      (member : e.symm y ∈ S) : e.symm x ∈ S := by
    have support (v) : P.matrix v f.val ≠ 0 ↔ v = x ∨ v = y := by
      rw [approximationByTUBlocks_aux_pair]
      rcases edge with ⟨a,b⟩ | ⟨a,b⟩
      · rw [a,b]
      · rw [a,b,or_comm]
    by_contra out
    apply missing
    refine ⟨e.symm x,f.val,out,?_,?_⟩
    · exact (support _).mpr (.inl (e.apply_symm_apply _))
    · intro j diff nz
      have hj := ((support (e j)).mp nz).resolve_left fun h ↦ diff (e.eq_symm_apply.mpr h)
      exact (e.eq_symm_apply.mpr hj).symm ▸ member
  apply ne
  refine Finset.eq_univ_of_forall fun i ↦ ?_
  obtain ⟨y,f,path,hy⟩ := root (e i)
  have back : e.symm y ∈ S → e.symm (e i) ∈ S := by
    clear hy
    induction path with
    | refl => exact id
    | tail _ edge ih =>
      obtain ⟨g,hg⟩ := edge
      exact fun h ↦ ih (step _ _ g hg h)
  simpa using back (half y f hy)

/-- Apply the signed incidence determinant theorem to the retained rows. -/
private theorem approximationByTUBlocks_aux_powers (root : P.Rooted) :
    LinearIndependent ℚ (overQ (P.matrix.submatrix e id)).row ∧ ThreeRead.dyadic (row P.matrix) := by
  obtain ⟨ind,dyadic⟩ := ThreeRead.powers (P.matrix.submatrix e id)ᵀ
    (fun f ↦ approximationByTUBlocks_aux_simple (approximationByTUBlocks_aux_shape P e f))
    (approximationByTUBlocks_aux_ground P e root)
  have eq : row (P.matrix.submatrix e id) = row P.matrix := by
    change Submodule.span ℚ (Set.range ((overQ P.matrix).row ∘ e)) = _
    rw [e.surjective.range_comp]
    rfl
  rw [← eq]
  exact ⟨ind, dyadic⟩

end

section

variable {E F I R S : Type} [Fintype I]

/-- To bound the distance it suffices to read the unit columns, substitute the
terminal rows, and add the common space of private rows. -/
private theorem approximationByTUBlocks_aux_distance [Fintype E] [Fintype F] {T : Type}
    (M : Matrix T E ℤ) (A : Matrix I E ℤ) (g : I → F)
    (N : Matrix R F ℤ) (P : Matrix S F ℤ) :
    dist (row (M.fromRows (N.submatrix id g * A))) (row (M.fromRows (P.submatrix id g * A))) ≤
      dist (row N) (row P) := by
  let f := (overQ A).vecMulLinear.comp (read ℚ g)
  have h := Binary.distance_map_le ((row M).prod (row N)) ((row M).prod (row P))
    ((LinearMap.id : (E → ℚ) →ₗ[ℚ] E → ℚ).coprod f)
  rw [LinearMap.map_coprod_prod, LinearMap.map_coprod_prod, Submodule.map_id,
    Binary.distance_prod_left] at h
  rw [RowSpectrum.stackRows, RowSpectrum.stackRows,
    ← RowSpectrum.mapRows, ← RowSpectrum.mapRows]
  exact h

end

section

variable {ι E₀ : Type} [Fintype ι] [Fintype E₀] {Y : ι → Type} [∀ i, Fintype (Y i)]
  (B : ∀ i, Block (Y i))

theorem approximationByTUBlocks_aux_substitution {s : ℕ}
    (good : ∀ i, (B i).Good) (C : Matrix (Fin s) (Channels B E₀) ℤ)
    (full : LinearIndependent ℚ (overQ C).row) :
    let M := (privateCharts B E₀).fromRows (C * terminalRows B E₀)
    let N := C * intervalSum B E₀
    LinearIndependent ℚ (overQ M).row ∧ spectrum (row M) = spectrum (row N) := by
  obtain ⟨h,_,eq⟩ := substitutingTerminalCoordinates B good C full
  exact ⟨h,RowSpectrum.sameSpectrum _ _ h eq⟩

end

def approximationByTUBlocks_aux_lift (c₀ : ℕ) : Prop :=
  ∃ (q : Program) (d e : ℕ), ∀ {n r m : ℕ}
    (B : Matrix (Fin r) (Fin n) ℤ) (H : Graph (Fin n)) (R : Fin m → IP.Fractions n)
    (δ : ℕ), LinearIndependent ℚ (overQ B).row →
    (∀ i, (R i).val ∈ dual (row B)) → (∀ i, (H.touched (R i).val).ncard ≤ 3) →
    H.β' (row B) ≤ δ →
    StrongRun q d e (n + r + H.vertices + m) (H.liftInput B R) fun out ↦
      ∃ (P : H.Lift) (k : ℕ), k ≤ 4 * c₀ * δ ∧ P.Rooted ∧ P.pairs.PackingAtMost k ∧
        (∀ i, overQ P.matrix *ᵥ (R i).val = 0) ∧ dist (row B) (row P.matrix) ≤ k ∧
        μ (row P.matrix) ≤ 2^k ∧ ThreeRead.dyadic (row P.matrix) ∧
        (∀ {p : ℕ} (e : Fin p ≃ P.keep), LinearIndependent ℚ (overQ (P.matrix.submatrix e id)).row ∧
          ∀ f, TUBlocks.EdgeShape ((P.matrix.submatrix e id).col f)) ∧ out = P.output

/-- Use the triangle relations at width three. The packing, distance and
minor bound are charged against the same number, also for an empty graph. -/
theorem approximationByTUBlocks_aux_liftProgram :
    ∃ c₀, 0 < c₀ ∧ approximationByTUBlocks_aux_lift c₀ := by
  obtain ⟨c,q,d,e,pos,run⟩ := approximationBySignedIncidence.1
  refine ⟨c,pos,q,d,e,?_⟩
  intro n r m B H R δ ind rel touch le
  obtain ⟨a,y,exec,silent,time,bits,P,root,pack,eq,close,bound,out⟩ :=
    run B H R 3 ind rel touch
  refine ⟨a,y,exec,silent,time,bits,P,_,?_,root,pack,eq,close,bound,
    (approximationByTUBlocks_aux_powers P (Fintype.equivFin P.keep).symm root).2,
    fun e ↦ ⟨(approximationByTUBlocks_aux_powers P e root).1,
      approximationByTUBlocks_aux_shape P e⟩,out⟩
  rw [mul_comm c]
  exact Nat.mul_le_mul_left _ le

theorem approximationByTUBlocks_aux_error {E F : Type} [Fintype E] [Fintype F]
    (L : RationalSpace E) (V : BinarySpace E) (U : RationalSpace F) (H : Graph F)
    (ψ : (E → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2))
    (hl : (bin L).map ψ = bin U) (hv : V.map ψ = H.cut) (hu : μ U = μ L) :
    H.β' U ≤ defect L V := by
  have le := ((distances (bin L) V V ∅).2.2.1 ψ).1
  rw [hl,hv] at le
  have cmp : dist (bin L) V ≤ dsym (bin L) V := by
    rw [dist, dsym, inf_comm V]
    have a := Submodule.finrank_mono (inf_le_left : bin L ⊓ V ≤ bin L)
    have b := Submodule.finrank_mono (inf_le_right : bin L ⊓ V ≤ V)
    omega
  rw [Graph.β',hu,defect]
  omega

/-! ## The choice of orientation at a graphic center -/

private theorem approximationByTUBlocks_aux_dual {E : Type} [Fintype E]
    (L : RationalSpace E) (V : BinarySpace E) :
    defect (dual L) (dual V) = defect L V := by
  obtain ⟨_,_,size,_,red⟩ := latticeBasesAndDuality L
  rw [defect,defect,size,red,(distances (bin L) V V ∅).2.2.2.2.2.2.2.2.1]

private theorem approximationByTUBlocks_aux_dualBranches {n k : ℕ} (D : Ports n k)
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    (good : D.ExactBranches L V) : D.ExactBranches (dual L) (dual V) := by
  intro j
  obtain ⟨p,s⟩ := dualProjectionSection L (D.X j)
  obtain ⟨p',s'⟩ := dualProjectionSection V (D.X j)
  rw [← s,← s',← p,← p',Exact,Exact,approximationByTUBlocks_aux_dual,
    approximationByTUBlocks_aux_dual]
  exact (good j).symm

theorem approximationByTUBlocks_aux_returnDual {E : Type} [Fintype E]
    {L R : RationalSpace E} {V : BinarySpace E} {k c₀ : ℕ}
    (cost : k ≤ 4 * c₀ * defect (dual L) (dual V)) (close : dist (dual L) R ≤ k)
    (cap : μ R ≤ 2 ^ k) (powers : ThreeRead.dyadic R) :
    approximationByTUBlocks_aux_tree c₀ L V (dual R) k 0 := by
  rw [approximationByTUBlocks_aux_dual] at cost
  refine .graphic cost ?_ ?_ ?_
  · rw [← (distances L (dual R) L ∅).2.2.2.2.2.2.2.1, dual_eq (dual R), dual_eq R,
      Binary.dual_dual]
    exact close
  · rwa [(latticeBasesAndDuality R).2.2.1]
  · rw [ThreeRead.dyadic, dual_eq, Cap.spectrum_dual]
    exact powers

private theorem approximationByTUBlocks_aux_graphic {n k : ℕ} (D : Ports n k)
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    {H : Graph D.Center} {W : ∀ j, BinarySpace (D.Side j)}
    (bad : ¬ Exact L V) (reg : Regular V) (part : D.Partition)
    (order : ∀ j, conn V (D.X j) ≤ 2) (good : D.ExactBranches L V)
    (edges : D.PortEdges H) (branches : ∀ j, Regular (W j))
    (ports : D.Readings H.cut W) (useDual : Bool)
    (join : D.Join (if useDual then dual V else V) H.cut W) :
    D.GraphicCenter (if useDual then dual L else L) (if useDual then dual V else V) H W := by
  cases useDual
  · exact ⟨bad,reg,part,order,good,edges,branches,ports,join⟩
  · refine ⟨?_,Binary.Regular.dual reg,part,?_,approximationByTUBlocks_aux_dualBranches D good,
      edges,branches,ports,join⟩
    · change ¬ Exact (dual L) (dual V)
      rwa [Exact,approximationByTUBlocks_aux_dual]
    · intro j
      change conn (dual V) (D.X j) ≤ 2
      rw [conn_eq,dual_eq,Binary.cutOrder_dual,← conn_eq]
      exact order j

section

variable {n k : ℕ} (D : Ports n k) (H : Graph D.Center)

def approximationByTUBlocks_aux_joins (e : D.Center) (u v : Fin H.vertices) : Prop :=
  (H.left e = u ∧ H.right e = v) ∨ (H.left e = v ∧ H.right e = u)

/-- Delete all the ports at one branch before testing its absorbable readings. -/
def approximationByTUBlocks_aux_edges (j : Fin k) :=
  Finset.univ.filter fun p : Fin H.vertices × Fin H.vertices ↦
    ∃ e ∉ Set.range (D.port j), approximationByTUBlocks_aux_joins D H e p.1 p.2

private theorem approximationByTUBlocks_aux_cut (z : D.Center → ZMod 2) :
    z ∈ H.cut ↔ ∃ p : Fin H.vertices → ZMod 2,
      ∀ e, p (H.right e) - p (H.left e) = z e := by
  rw [Graph.cut,row₂,Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro p
  rw [funext_iff]
  apply forall_congr'
  intro e
  simp [Finset.sum_apply,mul_sub,Finset.sum_sub_distrib,
    show ∀ u v : ZMod 2, u + v = v - u by decide]

theorem approximationByTUBlocks_aux_canKeep (j : Fin k) (a : Fin (D.p j)) :
    Stable.CanReach (approximationByTUBlocks_aux_edges D H j)
      (H.left (D.port j a)) (H.right (D.port j a)) ↔
      ∀ x ∈ D.absorbed H.cut j, x a = 0 := by
  let left := H.left (D.port j a)
  let path := Stable.CanReach (approximationByTUBlocks_aux_edges D H j) left
  constructor
  · rintro reach _ ⟨z,hz,supp,rfl⟩
    obtain ⟨p,hp⟩ := (approximationByTUBlocks_aux_cut D H z).mp hz
    have agree {u v : Fin H.vertices} (h : (u,v) ∈ approximationByTUBlocks_aux_edges D H j) :
        p u = p v := by
      obtain ⟨e,ne,edge⟩ := (Finset.mem_filter.mp h).2
      have off : z e = 0 := Classical.byContradiction fun h ↦ ne (supp h)
      have eq := sub_eq_zero.mp ((hp e).trans off)
      rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact eq.symm
      · exact eq
    have same {u v} (h : Stable.CanReach (approximationByTUBlocks_aux_edges D H j) u v) :
        p u = p v := by
      induction h with
      | refl => rfl
      | tail _ last ih => exact ih.trans (agree last)
    exact (hp _).symm.trans (sub_eq_zero.mpr (same reach).symm)
  · intro vanish
    let p : Fin H.vertices → ZMod 2 := fun u ↦ if path u then 1 else 0
    let z : D.Center → ZMod 2 := fun e ↦ p (H.right e) - p (H.left e)
    have mem : z ∈ H.cut := (approximationByTUBlocks_aux_cut D H z).mpr ⟨p,fun _ ↦ rfl⟩
    have supp : Function.support z ⊆ Set.range (D.port j) := by
      intro e he
      by_contra ne
      have iff : path (H.right e) ↔ path (H.left e) := by
        constructor
        · exact fun h ↦ Relation.ReflTransGen.tail h (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,e,ne,.inr ⟨rfl,rfl⟩⟩)
        · exact fun h ↦ Relation.ReflTransGen.tail h (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,e,ne,.inl ⟨rfl,rfl⟩⟩)
      apply he
      simp [z,p,iff]
    have eq := vanish (z ∘ D.port j) ⟨z,mem,supp,rfl⟩
    have start : path left := Relation.ReflTransGen.refl
    change p (H.right (D.port j a)) - p left = 0 at eq
    by_contra h
    change ¬ path (H.right (D.port j a)) at h
    simp [p,start,h] at eq

def approximationByTUBlocks_aux_kept (j : Fin k) :=
  Finset.univ.filter fun a ↦ ∀ x ∈ D.absorbed H.cut j, x a = 0

def approximationByTUBlocks_aux_retained : D.Retained H.cut where
  p j := (approximationByTUBlocks_aux_kept D H j).card
  keep j := ((approximationByTUBlocks_aux_kept D H j).orderEmbOfFin rfl).toEmbedding
  range j := by
    ext a
    change a ∈ Set.range ((approximationByTUBlocks_aux_kept D H j).orderEmbOfFin rfl) ↔ _
    rw [Finset.range_orderEmbOfFin]
    simp [approximationByTUBlocks_aux_kept]

end

/-- Number the surviving ports by the coordinates which vanish on the
absorbed subspace, then apply Claim 10.A to the resulting projections. -/
theorem approximationByTUBlocks_aux_reduce {n k : ℕ} (D : Ports n k)
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    {H : Graph D.Center} {W : ∀ j, BinarySpace (D.Side j)}
    (h : D.GraphicCenter L V H W) :
    let P := approximationByTUBlocks_aux_retained D H
    P.reduced.Join V P.center (P.branch W) ∧
      (∀ j, P.center.map (read _ (P.reduced.port j)) = P.readings j ∧
        (P.branch W j).map (read _ Sum.inr) = P.readings j ∧
        P.reduced.Determined j (P.branch W j)) ∧
      P.reduced.PhysicalParts V (P.branch W) ∧ P.reduced.Extends P.center (P.branch W) := by
  exact absorbingCenterPorts L V D H W h (approximationByTUBlocks_aux_retained D H)

/-! ## Exactness on the connected components -/

section

variable {E : Type} [Fintype E] {L : RationalSpace E} {V : BinarySpace E}

private theorem approximationByTUBlocks_aux_binary (h : Exact L V) : bin L = V := by
  have z : dsym (bin L) V = 0 := by unfold Exact defect at h; omega
  rw [dsym,inf_comm V] at z
  apply (Binary.distance_eq_zero_iff _ _).mp
  rw [← dist_eq,dist]
  omega

theorem approximationByTUBlocks_aux_copies {F : Type} [Fintype F]
    (g : F → E) (hg : Function.Surjective g) (unit : μ L = 1) (red : bin L = V) :
    μ (Replication.copies L g) = 1 ∧ bin (Replication.copies L g) = Replication.copies V g := by
  rw [μ_eq_rho,Replication.rho_copies hg,bin_eq,Replication.modTwo_copies hg,← bin_eq,red]
  exact ⟨unit,rfl⟩

private theorem approximationByTUBlocks_aux_projectionOn {F : Type} [Fintype F]
    (S : Set E) (g : F → S) (surj : Function.Surjective g) (h : Exact L V) :
    μ (Replication.copies (proj L S) g) = 1 ∧
      bin (Replication.copies (proj L S) g) = Replication.copies (proj V S) g := by
  have hunit : μ L = 1 := approximationByTUBlocks_aux_unit (.inl h)
  have info := (spacesWithMuOne.1 L).2.2.2 hunit S
  refine approximationByTUBlocks_aux_copies g surj info.1 ?_
  rw [info.2.2.1,approximationByTUBlocks_aux_binary h]

private theorem approximationByTUBlocks_aux_labels {F : Type} [Fintype F]
    (f : F → E) (h : Exact L V) :
    μ (Replication.copies L f) = 1 ∧ bin (Replication.copies L f) = Replication.copies V f := by
  let S : Set E := {x | ∃ i, f i = x}
  let g : F → S := fun i ↦ ⟨f i,i,rfl⟩
  have surj : Function.Surjective g := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  have eq {K : Type} [Field K] (U : Submodule K (E → K)) :
      Replication.copies U f = Replication.copies (proj U S) g := by
    change _ = Replication.copies (Replication.copies U (Subtype.val : S → E)) g
    rw [Replication.copies_comp]
    rfl
  rw [eq L,eq V]
  exact approximationByTUBlocks_aux_projectionOn S g surj h

private theorem approximationByTUBlocks_aux_proj {X Y : Set E} (sub : Y ⊆ X)
    (h : Exact (proj L X) (proj V X)) : μ (proj L Y) = 1 ∧ bin (proj L Y) = proj V Y := by
  let f : Y → X := fun y ↦ ⟨y.val,sub y.property⟩
  have eq {K : Type} [Field K] (U : Submodule K (E → K)) :
      proj U Y = Replication.copies (proj U X) f :=
    (Replication.copies_comp U (Subtype.val : X → E) f).symm
  rw [eq L,eq V]
  exact approximationByTUBlocks_aux_labels f h

private theorem approximationByTUBlocks_aux_sect {X Y : Set E} (sub : Y ⊆ X)
    (h : Exact (sect L X) (sect V X)) : μ (sect L Y) = 1 ∧ bin (sect L Y) = sect V Y := by
  have d : Exact (proj (dual L) X) (proj (dual V) X) := by
    rw [← (dualProjectionSection L X).2,← (dualProjectionSection V X).2,Exact,
      approximationByTUBlocks_aux_dual]
    exact h
  obtain ⟨u,b⟩ := approximationByTUBlocks_aux_proj sub d
  rw [← (dualProjectionSection L Y).2, (latticeBasesAndDuality _).2.2.1] at u
  rw [← (dualProjectionSection L Y).2,← (dualProjectionSection V Y).2,
    (latticeBasesAndDuality _).2.2.2.2] at b
  have hh := congrArg Binary.dual b
  rw [dual_eq,dual_eq,Binary.dual_dual,Binary.dual_dual] at hh
  exact ⟨u,hh⟩

end

/-- Component port copies identify both binary minors. The two exact lifts
then supply the hypotheses of the simultaneous signing algorithm. -/
theorem approximationByTUBlocks_aux_components {n k l : ℕ}
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)} {E₀ : Set (Fin n)}
    {C : Charts n k} {H₀ : Graph (C.ports E₀).Center}
    (h : C.BranchCharts E₀ L V H₀) {Y : Charts n l} (P : Components C Y E₀) :
    let D := Y.ports E₀
    let H := P.graph H₀
    (D.Join V H.cut Y.spaces ∧ D.Extends H.cut Y.spaces) ∧
      ∀ i, Nested (Y.block i) (sect L (Y.X i)) (proj L (Y.X i)) ∧ D.Determined i (Y.spaces i) := by
  obtain ⟨join,parts⟩ := componentPortCopies L V E₀ C H₀ h Y P
  refine ⟨join,fun i ↦ ?_⟩
  have sub : Y.X i ⊆ C.X (P.parent i) := by
    intro e he
    rw [← show (P.incl i ⟨e,he⟩).val = e from P.labels i _]
    exact (P.incl i ⟨e,he⟩).property
  obtain ⟨p,s⟩ := h.1.2.2.2.2.1 (P.parent i)
  obtain ⟨u,b⟩ := approximationByTUBlocks_aux_proj sub p
  obtain ⟨u',b'⟩ := approximationByTUBlocks_aux_sect sub s
  obtain ⟨a,c,d⟩ := parts i
  exact ⟨⟨Binary.sectionSpace_le_project ..,u',u,b'.trans a,b.trans c⟩,d⟩

/-! ## The exceptional center -/

section

variable {E : Type} {K : Type} [Field K]

def approximationByTUBlocks_aux_pin (U : Submodule K (E → K)) (X : Set E) :=
  U ⊓ LinearMap.ker (read K (Subtype.val : ↥(Xᶜ) → E))

local notation "Pinned" => approximationByTUBlocks_aux_pin

theorem approximationByTUBlocks_aux_zeroOff (U : Submodule K (E → K))
    {X : Set E} {x : E → K} (hx : x ∈ Pinned U X) (i : E) (hi : i ∉ X) : x i = 0 :=
  congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩

private theorem approximationByTUBlocks_aux_reassemble (U : Submodule K (E → K))
    (X : Set E) (Q : Submodule K (E → K)) (h : ∀ x ∈ Q, ∀ e ∈ X, x e = 0) :
    Pinned U X ⊔ Q = cutSum X (sect U X) (proj Q Xᶜ) := by
  ext x
  rw [cutSum_eq,Binary.mem_cutSum]
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨y,hy,?_⟩,⟨z,hz,?_⟩⟩
    · funext i
      change y i = y i + z i
      rw [h z hz _ i.property,add_zero]
    · funext i
      change z i = y i + z i
      rw [approximationByTUBlocks_aux_zeroOff U hy _ i.property,zero_add]
  · rintro ⟨⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩
    refine Submodule.mem_sup.mpr ⟨y,hy,z,hz,?_⟩
    funext i
    rw [Pi.add_apply]
    by_cases hi : i ∈ X
    · rw [h z hz i hi,add_zero]
      exact congrFun ey ⟨i,hi⟩
    · rw [approximationByTUBlocks_aux_zeroOff U hy i hi,zero_add]
      exact congrFun ez ⟨i,hi⟩

/-- Adjoin the sections one at a time. Disjointness makes their sum a
coordinate direct sum, so the cap stays one. -/
private theorem approximationByTUBlocks_aux_capSections [Fintype E] {k : ℕ}
    (L : RationalSpace E) (X : Fin k → Set E) (disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (unit : ∀ i, μ (sect L (X i)) = 1) (S : Finset (Fin k)) :
    μ (S.sup fun i ↦ Pinned L (X i)) = 1 := by
  apply le_antisymm _ (Cap.rho_pos _)
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,μ_eq_rho,Cap.rho_bot]
  | @insert j S hj ih =>
    let Q := S.sup fun i ↦ Pinned L (X i)
    have zero : Q ≤ LinearMap.ker (read ℚ (Subtype.val : X j → E)) := by
      refine Finset.sup_le fun i hi x hx ↦ LinearMap.mem_ker.mpr ?_
      funext e
      exact approximationByTUBlocks_aux_zeroOff L hx _
        (fun he ↦ Set.disjoint_left.mp (disj (show j ≠ i from fun e ↦ hj (e.symm ▸ hi)))
          e.property he)
    rw [Finset.sup_insert,approximationByTUBlocks_aux_reassemble L _ Q
      (fun x hx i hi ↦ congrFun (LinearMap.mem_ker.mp (zero hx)) ⟨i,hi⟩)]
    have hq : μ (proj Q (X j)ᶜ) ≤ 1 := (Cap.rho_project_le Q (X j)ᶜ).trans ih
    exact (approximationByTUBlocks_aux_minors (X := X j) (a := 0) (b := 0)
      (unit j).le hq (approximationByTUBlocks_aux_unitDyadic (unit j))
      (approximationByTUBlocks_aux_unitDyadic (le_antisymm hq (Cap.rho_pos _)))).1

end

section

variable {n k : ℕ} (D : Ports n k)
  {V : BinarySpace (Fin n)} {V₀ : BinarySpace D.Center}
  {W : ∀ j, BinarySpace (D.Side j)}

/-- Pairs of a physical vector and a center vector arising from a tuple. -/
private def approximationByTUBlocks_aux_relation (V₀ : BinarySpace D.Center)
    (W : ∀ j, BinarySpace (D.Side j)) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (D.Center → ZMod 2)) where
  carrier := {p | ∃ w, D.Tuple V₀ W p.2 w ∧ (∀ e : D.E₀, p.1 e = p.2 (.inl e)) ∧
    ∀ j (e : D.X j), p.1 e = w j (.inl e)}
  zero_mem' := ⟨0,⟨V₀.zero_mem,fun j ↦ ⟨(W j).zero_mem,fun _ ↦ rfl⟩⟩,
    fun _ ↦ rfl,fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro p q ⟨w,⟨hp,hw⟩,h,h'⟩ ⟨u,⟨hq,hu⟩,g,g'⟩
    exact ⟨w+u,⟨V₀.add_mem hp hq,fun j ↦ ⟨(W j).add_mem (hw j).1 (hu j).1,
      fun a ↦ congrArg₂ (· + ·) ((hw j).2 a) ((hu j).2 a)⟩⟩,
      fun e ↦ congrArg₂ (· + ·) (h e) (g e),fun j e ↦ congrArg₂ (· + ·) (h' j e) (g' j e)⟩
  smul_mem' := by
    rintro a p ⟨w,⟨hp,hw⟩,h,h'⟩
    exact ⟨a • w,⟨V₀.smul_mem a hp,fun j ↦ ⟨(W j).smul_mem a (hw j).1,
      fun b ↦ congrArg (a • ·) ((hw j).2 b)⟩⟩,
      fun e ↦ congrArg (a • ·) (h e),fun j e ↦ congrArg (a • ·) (h' j e)⟩

private theorem approximationByTUBlocks_aux_zeroCenter (part : D.Partition)
    (join : D.Join V V₀ W) (x : Fin n → ZMod 2)
    (hx : (x,0) ∈ approximationByTUBlocks_aux_relation D V₀ W) (j : Fin k) :
    (D.X j).indicator x ∈ approximationByTUBlocks_aux_pin V (D.X j) := by
  obtain ⟨w,⟨_,hw⟩,_,g⟩ := hx
  let w' : ∀ i, D.Side i → ZMod 2 := Function.update 0 j (w j)
  refine ⟨(join _).mpr ⟨0,w',⟨V₀.zero_mem,?_⟩,?_,?_⟩,LinearMap.mem_ker.mpr ?_⟩
  · intro i
    by_cases h : i = j
    · subst i
      rw [show w' j = w j from Function.update_self ..]
      exact hw j
    rw [show w' i = 0 from Function.update_of_ne h ..]
    exact ⟨(W i).zero_mem,fun _ ↦ rfl⟩
  · intro e
    have he : e.val ∈ (⋃ j, D.X j)ᶜ := (Set.ext_iff.mp part.2 e.val).mp e.property
    exact Set.indicator_of_notMem (fun h ↦ he (Set.mem_iUnion.mpr ⟨j,h⟩)) x
  · intro i e
    by_cases h : i = j
    · subst i
      rw [show w' j = w j from Function.update_self ..,Set.indicator_of_mem e.property]
      exact g j e
    rw [show w' i = 0 from Function.update_of_ne h ..]
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (part.1 h) e.property) x
  · funext e
    exact Set.indicator_of_notMem e.property x

private theorem approximationByTUBlocks_aux_dimension {X Y : Type} [Fintype X] [Fintype Y]
    (T : Submodule (ZMod 2) ((X → ZMod 2) × (Y → ZMod 2)))
    (A B : BinarySpace X) (C : BinarySpace Y)
    (onto : ∀ x ∈ A, ∃ y, (x,y) ∈ T)
    (center : ∀ p ∈ T, p.2 ∈ C) (pinned : ∀ x, (x,0) ∈ T → x ∈ B) :
    finrank (ZMod 2) A ≤ finrank (ZMod 2) C + finrank (ZMod 2) B := by
  let f := LinearMap.fst (ZMod 2) (X → ZMod 2) (Y → ZMod 2)
  let g := LinearMap.snd (ZMod 2) (X → ZMod 2) (Y → ZMod 2)
  let U := T ⊓ LinearMap.ker g
  have left : A ≤ T.map f := by
    intro x hx
    obtain ⟨y,hy⟩ := onto x hx
    exact ⟨(x,y),hy,rfl⟩
  have right : T.map g ≤ C := by
    rintro _ ⟨p,hp,rfl⟩
    exact center p hp
  have ker : U.map f ≤ B := by
    rintro _ ⟨⟨x,y⟩,⟨h,h'⟩,rfl⟩
    have eq : y = 0 := LinearMap.mem_ker.mp h'
    exact pinned x (eq ▸ h)
  have zero : U ⊓ LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨x,y⟩ ⟨⟨_,hy⟩,hx⟩
    exact Prod.ext (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)
  have eq := Binary.finrank_map_add_finrank_inf_ker U f
  rw [zero,finrank_bot,add_zero] at eq
  apply (Submodule.finrank_mono left).trans
  apply (Submodule.finrank_map_le f T).trans
  rw [← Binary.finrank_map_add_finrank_inf_ker T g]
  exact Nat.add_le_add (Submodule.finrank_mono right) (eq.ge.trans (Submodule.finrank_mono ker))

end

private theorem approximationByTUBlocks_aux_liftPin {E : Type} {L : RationalSpace E}
    {V : BinarySpace E} {X : Set E} (h : bin (sect L X) = sect V X) :
    approximationByTUBlocks_aux_pin V X ≤ bin (approximationByTUBlocks_aux_pin L X) := by
  intro x hx
  have mem : read (ZMod 2) (Subtype.val : X → E) x ∈ bin (sect L X) := by
    rw [h]
    exact ⟨x,hx,rfl⟩
  obtain ⟨z,⟨y,hy,ey⟩,ez⟩ := Saturation.mem_modTwo.mp mem
  let t : E → ℤ := fun i ↦ if hi : i ∈ X then z ⟨i,hi⟩ else 0
  refine Saturation.mem_modTwo.mpr ⟨t,?_,?_⟩
  · have eq : (fun i ↦ (t i : ℚ)) = y := by
      funext i
      by_cases hi : i ∈ X
      · rw [show t i = z ⟨i,hi⟩ from dite_eq_left hi]
        exact (congrFun ey ⟨i,hi⟩).symm
      · rw [show t i = 0 from dite_eq_right hi,Int.cast_zero]
        exact (approximationByTUBlocks_aux_zeroOff L hy i hi).symm
    rw [eq]
    exact hy
  · funext i
    by_cases hi : i ∈ X
    · rw [show t i = z ⟨i,hi⟩ from dite_eq_left hi]
      exact congrFun ez ⟨i,hi⟩
    · rw [show t i = 0 from dite_eq_right hi,Int.cast_zero]
      exact (approximationByTUBlocks_aux_zeroOff V hx i hi).symm

def approximationByTUBlocks_aux_sections {n k : ℕ} (D : Ports n k)
    (L : RationalSpace (Fin n)) :=
  Finset.univ.sup fun j ↦ approximationByTUBlocks_aux_pin L (D.X j)

/-- At an exceptional center the kernel of the center projection lies
in the binary reduction of the direct sum of the rational sections. -/
private theorem approximationByTUBlocks_aux_exceptional {n k c₀ : ℕ} (D : Ports n k)
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    {V₀ : BinarySpace D.Center} {W : ∀ j, BinarySpace (D.Side j)}
    (bad : ¬ Exact L V) (part : D.Partition) (join : D.Join V V₀ W)
    (good : D.ExactBranches L V) (h : D.ParallelR10 V₀) :
    let R := approximationByTUBlocks_aux_sections D L
    R ≤ L ∧ μ R = 1 ∧ approximationByTUBlocks_aux_tree c₀ L V R 0 0 := by
  let R := approximationByTUBlocks_aux_sections D L
  have le : R ≤ L := Finset.sup_le fun _ _ ↦ inf_le_left
  have unit : μ R = 1 := approximationByTUBlocks_aux_capSections L D.X part.1
    (fun j ↦ approximationByTUBlocks_aux_unit (.inl (good j).2)) _
  refine ⟨le,unit,.exceptional bad ?_ unit⟩
  let T := approximationByTUBlocks_aux_relation D V₀ W
  have rank : finrank (ZMod 2) V ≤ finrank (ZMod 2) V₀ + finrank (ZMod 2) (bin R) := by
    apply approximationByTUBlocks_aux_dimension T
    · intro x hx
      obtain ⟨z,w,tuple,a,b⟩ := (join x).mp hx
      exact ⟨z,w,tuple,a,b⟩
    · rintro p ⟨_,⟨hz,_⟩,_⟩
      exact hz
    · intro x hx
      have eq : x = ∑ j, (D.X j).indicator x := by
        funext i
        rw [Finset.sum_apply]
        by_cases hi : i ∈ ⋃ j, D.X j
        · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun l _ ne ↦
            Set.indicator_of_notMem (Set.disjoint_left.mp (part.1 ne.symm) hj) x)]
          exact (Set.indicator_of_mem hj x).symm
        · have he : i ∈ D.E₀ := by rw [part.2]; exact hi
          rw [Finset.sum_eq_zero (fun j _ ↦ Set.indicator_of_notMem
            (fun hi' ↦ hi (Set.mem_iUnion.mpr ⟨j,hi'⟩)) x)]
          obtain ⟨_,_,a,_⟩ := hx
          exact a ⟨i,he⟩
      rw [eq]
      refine (bin R).sum_mem fun j hj ↦ ?_
      have sub : approximationByTUBlocks_aux_pin L (D.X j) ≤ R :=
        Finset.le_sup (f := fun i ↦ approximationByTUBlocks_aux_pin L (D.X i)) hj
      exact Saturation.modTwo_mono sub (approximationByTUBlocks_aux_liftPin
        (approximationByTUBlocks_aux_binary (good j).2)
        (approximationByTUBlocks_aux_zeroCenter D part join x hx j))
  rw [h.1,bin_eq,Saturation.finrank_modTwo] at rank
  have upper : finrank (ZMod 2) (bin L) ≤ finrank (ZMod 2) V + dsym (bin L) V := by
    exact (Binary.finrank_le_finrank_add_distance _ _).trans
      (Nat.add_le_add_left (Binary.distance_le_codimSum _ _) _)
  rw [bin_eq,Saturation.finrank_modTwo] at upper
  change dist L R ≤ _
  rw [dist_eq,Binary.distance_comm,Binary.distance_of_le le,defect,bin_eq]
  omega

section

variable {ι E₀ : Type} [Fintype ι] [Fintype E₀] {Y : ι → Type} [∀ i, Fintype (Y i)]
    (B : ∀ i, Block (Y i))

def approximationByTUBlocks_aux_first (E₀ : Type) :
    Channels B E₀ → ((Σ i, Fin (portCount (B i).r)) ⊕ E₀) :=
  Sum.map (fun a ↦ ⟨a.1, ⟨a.2.val, by have := a.2.isLt; unfold portCount; split <;> omega⟩⟩) id

omit [∀ i, Fintype (Y i)] in
theorem approximationByTUBlocks_aux_readUnit (good : ∀ i, (B i).Good) {R : Type}
    (A : Matrix R (Channels B E₀) ℤ) :
    (A * intervalSum B E₀).submatrix id (approximationByTUBlocks_aux_first B E₀) = A := by
  have cols : (intervalSum B E₀).submatrix id (approximationByTUBlocks_aux_first B E₀) = 1 := by
    ext a b
    rcases a with ⟨i,x⟩|a <;> rcases b with ⟨j,y⟩|b
    · by_cases eq : i = j
      · subst j
        have small : y.val ≠ 2 := by have := (good i).2.2.1; omega
        simp [intervalSum,approximationByTUBlocks_aux_first,Matrix.one_apply,Approx.J,
          small,← Fin.ext_iff,eq_comm]
      · simp [intervalSum,approximationByTUBlocks_aux_first,
          blockDiagonal'_apply_ne _ _ _ eq,eq]
    · simp [intervalSum,approximationByTUBlocks_aux_first]
    · simp [intervalSum,approximationByTUBlocks_aux_first]
    · simp [intervalSum,approximationByTUBlocks_aux_first,Matrix.one_apply]
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,cols,submatrix_id_id,Matrix.mul_one]

/-- The graphic leaf after restoring the private coordinates. Reading the
unit columns is a left inverse of the interval expansion. -/
theorem approximationByTUBlocks_aux_restore {r s k : ℕ}
    (good : ∀ i, (B i).Good)
    (C : Matrix (Fin r) (Channels B E₀) ℤ) (P : Matrix (Fin s) (Channels B E₀) ℤ)
    (full : LinearIndependent ℚ (overQ (P * intervalSum B E₀)).row)
    (close : dist (row (C * intervalSum B E₀)) (row (P * intervalSum B E₀)) ≤ k)
    (cap : μ (row (P * intervalSum B E₀)) ≤ 2^k)
    (powers : ThreeRead.dyadic (row (P * intervalSum B E₀))) :
    let M := (privateCharts B E₀).fromRows (P * terminalRows B E₀)
    LinearIndependent ℚ (overQ P).row ∧ LinearIndependent ℚ (overQ M).row ∧
      dist (row ((privateCharts B E₀).fromRows (C * terminalRows B E₀))) (row M) ≤ k ∧
      μ (row M) ≤ 2^k ∧ ThreeRead.dyadic (row M) := by
  have hp : LinearIndependent ℚ (overQ P).row := by
    apply LinearIndependent.of_comp (overQ (intervalSum B E₀)).vecMulLinear
    have eq : (overQ (intervalSum B E₀)).vecMulLinear ∘ (overQ P).row =
        (overQ (P * intervalSum B E₀)).row := by
      funext i j
      exact ((Int.castRingHom ℚ).map_vecMul (intervalSum B E₀) (P.row i) j).symm
    rwa [eq]
  obtain ⟨ind,spec⟩ := approximationByTUBlocks_aux_substitution B good P hp
  refine ⟨hp,ind,?_,?_,?_⟩
  · have bound := approximationByTUBlocks_aux_distance (privateCharts B E₀) (terminalRows B E₀)
      (approximationByTUBlocks_aux_first B E₀) (C * intervalSum B E₀) (P * intervalSum B E₀)
    rw [approximationByTUBlocks_aux_readUnit B good,approximationByTUBlocks_aux_readUnit B good] at bound
    exact bound.trans close
  · rw [μ_le_iff,Cap.atMost_iff_spectrum,← spectrum_eq,spec,spectrum_eq]
    exact Cap.atMost_iff_spectrum.mp (μ_le_iff.mp cap)
  · rw [ThreeRead.dyadic,← spectrum_eq,spec]
    exact powers

end

section

variable {n k : ℕ} (D : Ports n k)

def approximationByTUBlocks_aux_branchMasks : Value :=
  .pair (.vec n fun i ↦ .bit (decide (i ∈ D.E₀)))
    (.vec k fun j ↦ .vec n fun i ↦ .bit (decide (i ∈ D.X j)))

private def approximationByTUBlocks_aux_equations (M : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + k * n)) (Fin n) ℤ :=
  Matrix.of (Graphic.Grid.join
    (fun i e ↦ if i ∈ D.E₀ ∧ i = e then 1 else 0)
    (fun j a e ↦ if e ∈ D.X j then M a e else 0))

private theorem approximationByTUBlocks_aux_constraints (M : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℚ) :
    x ∈ kernel (approximationByTUBlocks_aux_equations D M) ↔
      (∀ e ∈ D.E₀, x e = 0) ∧ ∀ j, (D.X j).indicator x ∈ kernel M := by
  rw [kernel,LinearMap.mem_ker,mulVecLin_apply,funext_iff,Graphic.Grid.forall_join]
  apply and_congr
  · have eq (i : Fin n) :
        (overQ (approximationByTUBlocks_aux_equations D M) *ᵥ x) (i.castAdd (k*n)) =
          if i ∈ D.E₀ then x i else 0 := by
      by_cases hi : i ∈ D.E₀ <;>
        simp [mulVec,dotProduct,overQ,approximationByTUBlocks_aux_equations,hi]
    simp only [eq,Pi.zero_apply,ite_eq_right_iff]
  · apply forall_congr'
    intro j
    rw [kernel,LinearMap.mem_ker,mulVecLin_apply,funext_iff]
    apply forall_congr'
    intro a
    simp [mulVec,dotProduct,overQ,approximationByTUBlocks_aux_equations,
      Set.indicator_apply,ite_mul,mul_ite]

private theorem approximationByTUBlocks_aux_kernelSections (M : Matrix (Fin n) (Fin n) ℤ)
    (part : D.Partition) :
    kernel (approximationByTUBlocks_aux_equations D M) =
      approximationByTUBlocks_aux_sections D (kernel M) := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ x hx ↦ ?_)
  · intro x hx
    obtain ⟨off,mem⟩ := (approximationByTUBlocks_aux_constraints D M x).mp hx
    have eq : x = ∑ j, (D.X j).indicator x := by
      funext e
      rw [Finset.sum_apply]
      by_cases he : e ∈ ⋃ j, D.X j
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun l _ ne ↦
          Set.indicator_of_notMem (Set.disjoint_left.mp (part.1 ne.symm) hj) x)]
        exact (Set.indicator_of_mem hj x).symm
      · rw [Finset.sum_eq_zero (fun j _ ↦ Set.indicator_of_notMem
          (fun h ↦ he (Set.mem_iUnion.mpr ⟨j,h⟩)) x)]
        exact off e (by rw [part.2]; exact he)
    rw [eq]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have sub : approximationByTUBlocks_aux_pin (kernel M) (D.X j) ≤
        approximationByTUBlocks_aux_sections D (kernel M) :=
      Finset.le_sup (f := fun i ↦ approximationByTUBlocks_aux_pin (kernel M) (D.X i)) hj
    exact sub ⟨mem j,LinearMap.mem_ker.mpr (funext fun e ↦ Set.indicator_of_notMem e.property x)⟩
  · rw [approximationByTUBlocks_aux_constraints]
    constructor
    · intro e he
      rw [part.2] at he
      exact approximationByTUBlocks_aux_zeroOff _ hx e
        (fun h ↦ he (Set.mem_iUnion.mpr ⟨j,h⟩))
    · intro i
      by_cases hij : i = j
      · subst i
        have eq : (D.X j).indicator x = x := by
          funext e
          by_cases he : e ∈ D.X j
          · exact Set.indicator_of_mem he x
          exact (Set.indicator_of_notMem he x).trans
            (approximationByTUBlocks_aux_zeroOff _ hx e he).symm
        rw [eq]
        exact hx.1
      have eq : (D.X i).indicator x = 0 := by
        funext e
        by_cases he : e ∈ D.X i
        · exact (Set.indicator_of_mem he x).trans
            (approximationByTUBlocks_aux_zeroOff _ hx e (Set.disjoint_left.mp (part.1 hij) he))
        exact Set.indicator_of_notMem he x
      rw [eq]
      exact Submodule.zero_mem _

end

section

open private dualInput independent sameRows from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

variable {Ω : Type} {E : Env Ω} {n k r s : Ω → ℕ}
    {D : ∀ i, Ports (n i) (k i)} {L : ∀ i, RationalSpace (Fin (n i))}
    {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ}

/-- Write the equations for the section in each branch, using the same
matrix of equations for the ambient space throughout. -/
private theorem approximationByTUBlocks_aux_equationCode
    (data : SP E (fun i ↦ OddPivot.input (M i)))
    (mask : SP E (fun i ↦ approximationByTUBlocks_aux_branchMasks (D i))) :
    SP E (fun i ↦ OddPivot.input (approximationByTUBlocks_aux_equations (D i) (M i))) := by
  refine data.fst.both (Q := fun _ _ ↦ True) ?_
  have mat : SP E (fun i ↦ .mat (overQ (M i))) := data.snd
  refine Run.joinGrid (A := fun i ↦ Fin (n i) → ℤ) (f := fun _ ↦ Value.integerVector)
    (x := fun i a e ↦ if a ∈ (D i).E₀ ∧ a = e then 1 else 0)
    (q := fun i j a e ↦ if e ∈ (D i).X j then (M i) a e else 0)
    ?_ data.fst ?_
  · refine data.fst.vec fun _ f a ↦ (data.fst.pull f).vec fun F g e ↦ ?_
    have mem := ((mask.fst.pull f).get (i := fun i ↦ i.2) a).pull g
    exact ((mem.conj ((a.pull g).eqFin e)).ite (Run.oneQ F) (Run.zeroQ F)).congr
      fun i ↦ by simp [apply_ite Value.rat]
  · refine mask.snd.len.vec fun _ f j ↦ (data.fst.pull f).vec fun _ g a ↦
      (data.fst.pull (g.trans f)).vec fun F h e ↦ ?_
    have set := (mask.snd.pull f).get (i := fun i ↦ i.2) j
    have mem := (set.pull (h.trans g)).get (i := fun i ↦ i.2) e
    have line := (mat.pull (g.trans f)).line (i := fun i ↦ i.2) a
    exact (mem.ite ((line.pull h).entry (j := fun i ↦ i.2) e) (Run.zeroQ F)).congr
      fun i ↦ by simp [overQ,apply_ite Value.rat]

theorem approximationByTUBlocks_aux_sectionCode
    {A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (data : SP E (fun i ↦ OddPivot.input (A i)))
    (mask : SP E (fun i ↦ approximationByTUBlocks_aux_branchMasks (D i)))
    (part : ∀ i, (D i).Partition) (repr : ∀ i, row (A i) = L i) :
    ∃ (a : Ω → ℕ) (B : ∀ i, Matrix (Fin (n i)) (Fin (a i)) ℤ),
      SP E (fun i ↦ .integerMatrix (B i)) ∧
      ∀ i, IntegralBasis (B i) (approximationByTUBlocks_aux_sections (D i) (L i)) := by
  obtain ⟨M,m,hm⟩ := dualInput (H := A) data
  let H := fun i ↦ approximationByTUBlocks_aux_equations (D i) (M i)
  have input := approximationByTUBlocks_aux_equationCode (M := M) (D := D) m mask
  obtain ⟨N,t,ht⟩ := dualInput (H := H) input
  have mat : SP E (fun i ↦ .mat (overQ (N i))) := t.snd
  refine ⟨fun i ↦ (overQ (N i)).rank,fun i ↦ (independent (N i))ᵀ,
    (mat.pickRows (mat.greedyOrder mat.len.empty (fun _ ↦ rfl))).transposed t.fst,?_⟩
  intro i
  have mk : kernel (M i) = L i := by
    change LinearMap.ker ((M i).map (Int.castRingHom ℚ)).mulVecLin = _
    rw [← Cap.dual_rowSpace,hm,Binary.dual_dual]
    exact repr i
  have nk : Cap.rowSpace (N i) = kernel (H i) := (ht i).trans (Cap.dual_rowSpace _)
  rw [← mk,← approximationByTUBlocks_aux_kernelSections _ _ (part i),← nk]
  exact sameRows (N i)

end

private theorem approximationByTUBlocks_aux_exceptionalRun
    {Ω : Type} {E : Env Ω} {n k r s : Ω → ℕ}
    {D : ∀ i, Ports (n i) (k i)} {L : ∀ i, RationalSpace (Fin (n i))}
    {Φ : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ}
    {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (c₀ : ℕ) (input : Act E (fun i ↦ start (comparisonInput (Φ i) (T i))))
    (dim : Time E.N (fun i ↦ n i + r i + s i)) (basis : ∀ i, IntegralBasis (Φ i) (L i))
    (mask : Act E (fun i ↦ approximationByTUBlocks_aux_branchMasks (D i)))
    (part : ∀ i, (D i).Partition)
    (ok : ∀ i, let R := approximationByTUBlocks_aux_sections (D i) (L i)
      μ R = 1 ∧ approximationByTUBlocks_aux_tree c₀ (L i) (row₂ (T i)) R 0 0) :
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_output c₀ (L i) (row₂ (T i))) := by
  have tr := approximationByTUBlocks_aux_transpose input basis
  obtain ⟨_,src⟩ := tr.snd.pair mask
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,fun i ↦ (OddPivot.input (Φ i)ᵀ).pair
    (approximationByTUBlocks_aux_branchMasks (D i)),E.pre,src.out.1,src.out.2⟩
  obtain ⟨a,B,code,hB⟩ := approximationByTUBlocks_aux_sectionCode
    (A := fun i ↦ (Φ i)ᵀ) (L := L) (D := D)
    (Run.arg F).fst (Run.arg F).snd part (fun i ↦ (basis i).2)
  have matrix : Act E (fun i ↦ .integerMatrix (B i)) := by
    obtain ⟨_,seed⟩ := tr.fst
    obtain ⟨_,run⟩ := Seed.Integral.simulated (code.integer (fun _ ↦ rfl))
    exact ⟨_,(seed.pair src).comp run⟩
  have size : Time E.N (fun i ↦ n i + r i + a i) := by
    refine (dim.add dim).mono fun i ↦ ?_
    have p : Cap.Presents (B i)ᵀ (approximationByTUBlocks_aux_sections (D i) (L i)) := hB i
    have le := Submodule.finrank_le (approximationByTUBlocks_aux_sections (D i) (L i))
    rw [p.dim,Module.finrank_pi,Fintype.card_fin] at le
    omega
  exact approximationByTUBlocks_aux_base (Φ := B) (T := T) (L := fun i ↦
    approximationByTUBlocks_aux_sections (D i) (L i)) (U := L) (V := fun i ↦ row₂ (T i))
    c₀ (input.fst.pair (matrix.pair input.snd.snd)) size hB (fun i ↦ (ok i).1) (fun i ↦ (ok i).2)

section

variable {Ω : Type} {E : Env Ω} {n v k : Ω → ℕ} {S : ∀ i, ComparisonTree (n i) (v i)}
    {a b : ∀ i, Fin (v i)}

/-- The physical coordinates on a side are those whose owner is still
reachable from the selected endpoint after removing the tree edge. -/
theorem approximationByTUBlocks_aux_sideCode
    (tree : SP E (fun i ↦ (S i).output))
    (src : SP E (fun i ↦ .idx (a i).val)) (dst : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .vec (n i) fun x ↦ .bit (decide (x ∈ (S i).side (a i) (b i)))) := by
  let G := fun i ↦ (S i).graph.deleteEdges {s(a i,b i)}
  let arcs := fun i ↦ Finset.univ.filter fun e : Fin (v i) × Fin (v i) ↦ (G i).Adj e.1 e.2
  have edges : SP E (fun i ↦ (Stable.Numbering.fin (v i)).edges (arcs i)) := by
    refine tree.fst.len.vec fun _ f u ↦ (tree.fst.len.pull f).vec fun _ g w ↦ ?_
    have edge := (((tree.fst.pull f).get (i := fun i ↦ i.2) u).pull g).get
      (i := fun i ↦ i.2) w
    have s := src.pull (g.trans f)
    have t := dst.pull (g.trans f)
    have first := ((u.pull g).eqFin s).conj (w.eqFin t)
    have second := ((u.pull g).eqFin t).conj (w.eqFin s)
    refine (edge.conj (first.disj second).neg).congr fun i ↦ congrArg Value.bit ?_
    rw [decide_eq_decide]
    change _ ↔ (i.1.2,i.2) ∈ arcs i.1.1
    simp [arcs,G]
  refine tree.snd.len.vec fun _ f x ↦ ?_
  have owner := (tree.snd.pull f).get (i := fun i ↦ i.2) x
  have can := Stable.Numbering.canReachCode (L := fun i : Steps n ↦ Stable.Numbering.fin (v i.1))
    (D := fun i ↦ arcs i.1) (s := fun i ↦ a i.1) (t := fun i ↦ (S i.1).owner i.2)
    (edges.pull f) (src.pull f) owner
  refine can.iff fun i ↦ ?_
  have eq : (fun u w ↦ (u,w) ∈ arcs i.1) = (G i.1).Adj := by
    funext u w
    simp [arcs]
  change Stable.CanReach _ _ _ ↔ (G i.1).Reachable _ _
  rw [Stable.CanReach,eq,SimpleGraph.reachable_iff_reflTransGen]

private theorem approximationByTUBlocks_aux_masks
    {D : ∀ i, Ports (n i) (k i)} {u : ∀ i, Fin (k i) → Fin (v i)}
    (tree : SP E (fun i ↦ (S i).output)) (c : SP E (fun i ↦ .idx (b i).val))
    (nbr : SP E (fun i ↦ .vec (k i) fun j ↦ .idx (u i j).val))
    (home : ∀ i, (D i).E₀ = {x | (S i).owner x = b i})
    (sides : ∀ i j, (D i).X j = (S i).side (u i j) (b i)) :
    SP E (fun i ↦ approximationByTUBlocks_aux_branchMasks (D i)) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine tree.snd.len.vec fun _ f e ↦ ?_
    have own := (tree.snd.pull f).get (i := fun i ↦ i.2) e
    exact (own.eqFin (c.pull f)).iff fun i ↦ by rw [home]; rfl
  · refine nbr.len.vec fun _ f j ↦ ?_
    have first := (nbr.pull f).get (i := fun i ↦ i.2) j
    refine (approximationByTUBlocks_aux_sideCode (S := fun i : Steps k ↦ S i.1)
      (a := fun i ↦ u i.1 i.2) (b := fun i ↦ b i.1)
      (tree.pull f) first (c.pull f)).congr fun i ↦ ?_
    simp only [sides]

end

/-! ## Normalization after signing -/

section

variable {Y I : Type}

def approximationByTUBlocks_aux_rowSigns (A : Matrix I Y ℤ) (ε : I → ℤˣ) :
    Matrix I Y ℤ := Matrix.of fun i j ↦ (ε i : ℤ) * A i j

theorem approximationByTUBlocks_aux_tuRows {A : Matrix I Y ℤ} (h : TU A)
    (ε : I → ℤˣ) : TU (approximationByTUBlocks_aux_rowSigns A ε) := by
  intro k f g hf hg
  have eq : (approximationByTUBlocks_aux_rowSigns A ε).submatrix f g =
      Matrix.of (fun i j ↦ (ε (f i) : ℤ) * (A.submatrix f g) i j) := rfl
  rw [eq,det_mul_column,← Units.coe_prod (fun i ↦ ε (f i))]
  obtain ⟨s,e⟩ := h k f g hf hg
  rw [← e]
  rcases Int.units_eq_one_or (∏ i, ε (f i)) with u | u
  · rw [u,Units.val_one,one_mul]
    exact ⟨s,rfl⟩
  · rw [u]
    exact ⟨-s,by cases s <;> decide⟩

theorem approximationByTUBlocks_aux_tuCols {A : Matrix I Y ℤ} (h : TU A)
    (ξ : Y → ℤˣ) : TU (signColumns A ξ) := by
  have eq : signColumns A ξ = (approximationByTUBlocks_aux_rowSigns Aᵀ ξ)ᵀ := by
    ext i j
    exact mul_comm _ _
  rw [eq]
  exact (approximationByTUBlocks_aux_tuRows h.transpose ξ).transpose

theorem approximationByTUBlocks_aux_spanRows (A : Matrix I Y ℤ) (ε : I → ℤˣ) :
    row (approximationByTUBlocks_aux_rowSigns A ε) = row A := by
  have le (M : Matrix I Y ℤ) : row (approximationByTUBlocks_aux_rowSigns M ε) ≤ row M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have eq : (overQ (approximationByTUBlocks_aux_rowSigns M ε)).row i =
        ((ε i : ℤ) : ℚ) • (overQ M).row i := funext fun _ ↦ Int.cast_mul _ _
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have eq : approximationByTUBlocks_aux_rowSigns (approximationByTUBlocks_aux_rowSigns A ε) ε =
      A := by
    ext i j
    simp [approximationByTUBlocks_aux_rowSigns,← mul_assoc,Int.units_coe_mul_self]
  have rev := le (approximationByTUBlocks_aux_rowSigns A ε)
  rw [eq] at rev
  exact le_antisymm (le A) rev

private theorem approximationByTUBlocks_aux_signedRank {A : Matrix I Y ℤ}
    (h : LinearIndependent ℚ (overQ A).row) (ε : I → ℤˣ) (ξ : Y → ℤˣ) :
    LinearIndependent ℚ
      (overQ (approximationByTUBlocks_aux_rowSigns (signColumns A ξ) ε)).row := by
  let f : (Y → ℚ) →ₗ[ℚ] (Y → ℚ) :=
    { toFun := fun x i ↦ x i * (ξ i : ℤ)
      map_add' := fun _ _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ mul_assoc _ _ _ }
  let a : I → ℚˣ := fun i ↦ Units.map (Int.castRingHom ℚ).toMonoidHom (ε i)
  apply LinearIndependent.of_comp f
  have eq : f ∘ (overQ (approximationByTUBlocks_aux_rowSigns (signColumns A ξ) ε)).row =
      fun i ↦ a i • (overQ A).row i := by
    funext i j
    change (((ε i : ℤ) * (A i j * (ξ j : ℤ)) : ℤ) : ℚ) * (ξ j : ℤ) =
      ((ε i : ℤ) : ℚ) * (A i j : ℚ)
    rw [← Int.cast_mul,mul_assoc,mul_assoc,Int.units_coe_mul_self,mul_one,Int.cast_mul]
  rw [eq]
  exact h.units_smul a

abbrev approximationByTUBlocks_aux_signed (B : Block Y) (ξ : Y → ℤˣ) : Block Y :=
  { B with
    T := approximationByTUBlocks_aux_rowSigns (signColumns B.T ξ) (ξ ∘ B.I)
    A := signColumns B.A ξ }

theorem approximationByTUBlocks_aux_stackSigns (B : Block Y) (ξ : Y → ℤˣ) :
    (approximationByTUBlocks_aux_signed B ξ).stack =
      approximationByTUBlocks_aux_rowSigns (signColumns B.stack ξ)
        (Sum.elim (ξ ∘ B.I) (fun _ ↦ 1)) := by
  ext (i : Fin B.b ⊕ Fin B.r) j
  cases i <;> simp [approximationByTUBlocks_aux_signed,Block.stack,
    approximationByTUBlocks_aux_rowSigns,signColumns]

theorem approximationByTUBlocks_aux_signedGood [Fintype Y] {B : Block Y}
    (good : B.Good) (ξ : Y → ℤˣ) : (approximationByTUBlocks_aux_signed B ξ).Good := by
  obtain ⟨⟨tu,piv⟩,conn,small,zero,full,all⟩ := good
  refine ⟨⟨approximationByTUBlocks_aux_tuRows (approximationByTUBlocks_aux_tuCols tu ξ) _,
    ?_⟩,?_,small,?_,?_,?_⟩
  · ext (i : Fin B.b) (j : Fin B.b)
    have h : B.T i (B.I j) = if i = j then 1 else 0 := by
      simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) piv
    by_cases e : i = j
    · subst j
      simp [approximationByTUBlocks_aux_signed,approximationByTUBlocks_aux_rowSigns,
        signColumns,h,Int.units_coe_mul_self]
    · simp [approximationByTUBlocks_aux_signed,approximationByTUBlocks_aux_rowSigns,
        signColumns,h,e]
  · have eq : chartGraph (approximationByTUBlocks_aux_signed B ξ).T B.I = chartGraph B.T B.I := by
      unfold chartGraph
      congr 1
      funext i j
      simp [approximationByTUBlocks_aux_signed,approximationByTUBlocks_aux_rowSigns,signColumns]
    exact eq.symm ▸ conn
  · intro a i
    change B.A a (B.I i) * (ξ (B.I i) : ℤ) = 0
    rw [zero a i,zero_mul]
  · rw [approximationByTUBlocks_aux_stackSigns]
    exact approximationByTUBlocks_aux_signedRank full _ _
  · let rows : (Fin B.b ⊕ Fin B.r) → ℤˣ := Sum.elim (ξ ∘ B.I) (fun _ ↦ 1)
    let cols : (Y ⊕ Fin (portCount B.r)) → ℤˣ := Sum.elim ξ (fun _ ↦ 1)
    have eq : (approximationByTUBlocks_aux_signed B ξ).withPorts =
        approximationByTUBlocks_aux_rowSigns (signColumns B.withPorts cols) rows := by
      ext (i : Fin B.b ⊕ Fin B.r) (j : Y ⊕ Fin (portCount B.r))
      cases i <;> cases j <;>
        simp [rows,cols,approximationByTUBlocks_aux_signed,Block.withPorts,
          approximationByTUBlocks_aux_rowSigns,signColumns]
    rw [eq]
    exact approximationByTUBlocks_aux_tuRows (approximationByTUBlocks_aux_tuCols all _) _

end

/-! ## Uniform calls in the comparison tree -/

theorem approximationByTUBlocks_aux_bitCall {Ω : Type} {E : Env Ω}
    {x : Ω → Value} {P : Ω → Value → Prop} {q : Program} {d e : ℕ} {s : Ω → ℕ}
    (pre : E.pre = fun _ _ ↦ True) (h : Act E (fun i ↦ start (x i)))
    (hs : Time E.N s) (run : ∀ i, BitRun q d e (s i) (x i) (P i)) :
    ProgramBounds.ComputesProgram E P := by
  have width : Time E.N (fun i ↦ (start (x i)).width) := by
    obtain ⟨_,cost⟩ := h
    have bound := cost.out.2
    rwa [pre] at bound
  refine ProgramBounds.call (q := q) (d := d) (e := e) h (hs.add width) fun i ↦ ?_
  obtain ⟨t,y,exec,silent,time,bits,ok⟩ := run i
  exact ⟨t,y,exec,silent,time,bits.trans (Nat.pow_le_pow_left (by omega) _),ok⟩

section

variable {n k : ℕ}

def approximationByTUBlocks_aux_graphData (D : Ports n k)
    (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (W : ∀ j, BinarySpace (D.Side j)) (data : Value) : Prop :=
  ∃ (H : Graph D.Center) (b : Bool),
    D.GraphicCenter (if b then dual L else L) (if b then dual V else V) H W ∧
    data = .pair (.bit b) (.pair (.idx H.vertices)
      (D.centerData fun e ↦ .pair (.idx (H.left e).val) (.idx (H.right e).val)))

private theorem approximationByTUBlocks_aux_tag (c₀ : ℕ) (D : Ports n k)
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)} {V₀ : BinarySpace D.Center}
    {W : ∀ j, BinarySpace (D.Side j)} {center : Value}
    (bad : ¬ Exact L V) (reg : Regular V) (part : D.Partition)
    (order : ∀ j, conn V (D.X j) ≤ 2) (good : D.ExactBranches L V)
    (branches : ∀ j, Regular (W j)) (ports : D.Readings V₀ W)
    (output : D.CenterOutput V V₀ W center) :
    ∃ (b : Bool) (data : Value), center = .pair (.bit b) data ∧
      (b = true → approximationByTUBlocks_aux_graphData D L V W data) ∧
      (b ≠ true → let R := approximationByTUBlocks_aux_sections D L
        μ R = 1 ∧ approximationByTUBlocks_aux_tree c₀ L V R 0 0) := by
  rcases output with ⟨join,r10,_,_,_,_,eq⟩ | ⟨H,u,rfl,edges,join,_,eq⟩
  · exact ⟨false,_,eq,by simp,fun _ ↦
      (approximationByTUBlocks_aux_exceptional D bad part join good r10).2⟩
  · exact ⟨true,_,eq,fun _ ↦ ⟨H,u,
      approximationByTUBlocks_aux_graphic D bad reg part order good edges branches ports u join,
      rfl⟩,fun he ↦ (he rfl).elim⟩

end

def approximationByTUBlocks_aux_graphProgram (c₀ : ℕ) : Prop :=
  ∀ {Ω : Type} {F : Env Ω} {n k r s : Ω → ℕ} (D : ∀ i, Ports (n i) (k i))
    (L : ∀ i, RationalSpace (Fin (n i))) (Φ : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ)
    (T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ) (m : ∀ i, Fin (k i) → ℕ)
    (B : ∀ i j, Matrix (Fin (m i j)) ((D i).Side j) ℤ) (u : ∀ i, Fin (k i) → ℕ)
    (data : Ω → Value), F.pre = (fun _ _ ↦ True) → Time F.N (fun i ↦ n i + r i + s i) →
    (∀ i, IntegralBasis (Φ i) (L i)) → (∀ i j, TU (B i j)) →
    (∀ i, approximationByTUBlocks_aux_graphData (D i) (L i) (row₂ (T i))
      (fun j ↦ row₂ (B i j)) (data i)) →
    Act F (fun i ↦ start (comparisonInput (Φ i) (T i))) →
    Act F (fun i ↦ approximationByTUBlocks_aux_branchMasks (D i)) → Act F data →
    Act F (fun i ↦ .vec (k i) fun j ↦ (D i).branchData j (u i j) (B i j)) →
    ProgramBounds.ComputesProgram F (fun i ↦
      approximationByTUBlocks_aux_output c₀ (L i) (row₂ (T i)))

/-- Read the node at the sink using the second program of Lemma 10.5.
Branch membership comes from reachability in the comparison tree. -/
theorem approximationByTUBlocks_aux_center {c₀ : ℕ}
    (graphic : approximationByTUBlocks_aux_graphProgram c₀)
    {Ω : Type} {E : Env Ω} {n v r s : Ω → ℕ} {node : Program} {d e : ℕ}
    {S : ∀ i, ComparisonTree (n i) (v i)} {c : ∀ i, Fin (v i)}
    {L : ∀ i, RationalSpace (Fin (n i))}
    {Φ : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ}
    {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (pre : E.pre = fun _ _ ↦ True) (dim : Time E.N (fun i ↦ n i + r i + s i))
    (size : Time E.N v) (basis : ∀ i, IntegralBasis (Φ i) (L i)) (tu : ∀ i, TU (T i))
    (bad : ∀ i, ¬ Exact (L i) (row₂ (T i)))
    (order : ∀ i u w, (S i).graph.Adj u w → conn (row₂ (T i)) ((S i).side u w) ≤ 2)
    (good : ∀ i u, (S i).graph.Adj (c i) u → ¬ Bad (L i) (row₂ (T i)) ((S i).side u (c i)))
    (input : Act E (fun i ↦ start (comparisonInput (Φ i) (T i))))
    (tree : Act E (fun i ↦ (S i).output)) (chosen : Act E (fun i ↦ .idx (c i).val))
    (run : ∀ i, BitRun node d e (r i + n i + v i)
      (.pair (.pair (.idx (n i)) (.integerMatrix (T i))) (.pair (S i).output (.idx (c i).val)))
      ((S i).NodeOutput (row₂ (T i)) (c i))) :
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_output c₀ (L i) (row₂ (T i))) := by
  have arg := input.fst.pair ((input.snd.fst.len.pair input.snd.snd).pair (tree.pair chosen))
  have call := approximationByTUBlocks_aux_bitCall pre
    (x := fun i ↦ .pair (.pair (.idx (n i)) (.integerMatrix (T i)))
      (.pair (S i).output (.idx (c i).val))) arg
    ((dim.add size).mono (x := fun i ↦ r i + n i + v i) fun _ ↦ by omega) run
  refine ProgramBounds.recover (input.pair (tree.pair chosen)) call
    fun z ok F hF hP kept reply ↦ ?_
  choose k D u m B V₀ center part home sides blocks ports kind eq using ok
  have tags (i) := approximationByTUBlocks_aux_tag c₀ (D i) (bad i)
    ⟨_,T i,tu i,rfl⟩ (part i) (fun j ↦ by
      rw [sides i j]
      exact order i _ _ (u i j).property.symm)
    (approximationByTUBlocks_aux_branches (S i) (good i) (D i) (u i) (sides i))
    (fun j ↦ ⟨_,B i j,blocks i j,rfl⟩) (ports i) (kind i)
  choose flag info repr graph small using tags
  have table := (actCongr reply eq).snd
  have masks : Act F (fun i ↦ approximationByTUBlocks_aux_branchMasks (D i)) := by
    refine mapAct kept.fst.fst (kept.snd.pair table) fun G a ↦ ?_
    refine approximationByTUBlocks_aux_masks (S := S) (b := c) (D := D)
      (u := fun i j ↦ (u i j).val) a.fst.fst a.fst.snd ?_ home sides
    exact a.snd.len.vec fun _ f j ↦ ((a.snd.pull f).get (i := fun i ↦ i.2) j).fst
  have result := actCongr (actCongr reply eq).fst repr
  let C := fun i ↦ flag i = true
  have test : Act F (fun i ↦ .bit (decide (C i))) :=
    actCongr result.fst fun i ↦ by simp [C]
  have bound : Time F.N (fun i ↦ n i + r i + s i) := hF.symm ▸ dim
  apply ProgramBounds.branch (C := C) test
  · exact graphic (F := F.on C) (fun i ↦ D i.val) (fun i ↦ L i.val) (fun i ↦ Φ i.val)
      (fun i ↦ T i.val) (fun i ↦ m i.val) (fun i ↦ B i.val) (fun i j ↦ (u i.val j).val.val)
      (fun i ↦ info i.val) (by change (fun i : {i // C i} ↦ F.pre i.val) = _; rw [hP,pre])
      (bound.pull Subtype.val) (fun i ↦ basis i.val) (fun i ↦ blocks i.val)
      (fun i ↦ graph _ i.property) (actOn kept.fst C) (actOn masks C) (actOn result.snd C)
      (actOn table C)
  · let U := fun i ↦ ¬ C i
    exact approximationByTUBlocks_aux_exceptionalRun (E := F.on U) (D := fun i ↦ D i.val)
      (L := fun i ↦ L i.val) (Φ := fun i ↦ Φ i.val) (T := fun i ↦ T i.val)
      c₀ (actOn kept.fst U) (bound.pull Subtype.val) (fun i ↦ basis i.val)
      (actOn masks U) (fun i ↦ part i.val) (fun i ↦ small _ i.property)

section

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {x y : Ω → Value}

/-- Tabulate a program at each index. This includes programs with nested
calls to the exactness test and the chart routine. -/
theorem approximationByTUBlocks_aux_tabulate {P : Steps n → Value → Prop}
    (count : Act E (fun i ↦ .idx (n i))) (data : Act E x)
    (body : ∀ D : Env (Steps n), D.N = (fun i ↦ E.N i.1) →
      D.pre = (fun i ↦ E.pre i.1) →
      Act D (fun i ↦ x i.1) → Act D (fun i ↦ .idx i.2.val) →
      ProgramBounds.ComputesProgram D P) :
    ProgramBounds.ComputesProgram E (fun i a ↦
      ∃ y : Fin (n i) → Value, (∀ j, P ⟨i,j⟩ (y j)) ∧ a = .vec (n i) y) := by
  obtain ⟨p,hp⟩ := count
  have hn : Time E.N n := hp.out.1.mono fun _ ↦ Nat.le_succ _
  have hw : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps n) := ⟨fun _ ↦ silent,fun i ↦ E.N i.1,
    fun i ↦ .pair (E.src i.1) (.idx i.2.val),fun i ↦ E.pre i.1,
    ((E.words.pull Sigma.fst).add hw).add (.const 1),(E.width.pull Sigma.fst).max (.const 0)⟩
  have arg : Act D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Act.arg _ rfl
  have h : Act D (fun i ↦ x i.1) := by
    obtain ⟨_,r⟩ := arg.fst
    obtain ⟨q,b,he,ht,hb⟩ := data
    exact ⟨_,r.comp (q := q) ⟨fun i ↦ b i.1,fun i ↦ he i.1,ht.pull Sigma.fst,hb.pull Sigma.fst⟩⟩
  obtain ⟨q,b,z,exec,hc,bt,bw,eq⟩ := body D rfl rfl h arg.snd
  obtain ⟨a,ha,atime,aw⟩ := hp
  have sum := Small.sum (f := fun i j ↦ (b ⟨i,j⟩).time) bt hn
  refine ⟨.tab (.code p) q,fun i ↦ (a i).join (.many fun j ↦ b ⟨i,j⟩),
    fun i ↦ .vec (n i) fun j ↦ z ⟨i,j⟩, fun i ↦ .tab (.code (ha i)) (fun j ↦ exec ⟨i,j⟩), ?_,
    (atime.add (sum.add ((hn.add (.const 1)).pow 2))).add (.const 1),
    aw.max (Small.sup (f := fun i j ↦ (b ⟨i,j⟩).bits) bw),fun i ↦ ⟨_,fun j ↦ eq ⟨i,j⟩,rfl⟩⟩
  · intro i
    simp [Cost.join,Cost.many,(Seed.Integral.noCalls (ha i)).1,hc]

theorem approximationByTUBlocks_aux_tab {f : ∀ i, Fin (n i) → Value}
    (count : Act E (fun i ↦ .idx (n i))) (data : Act E x)
    (body : ∀ D : Env (Steps n), D.N = (fun i ↦ E.N i.1) →
      Act D (fun i ↦ x i.1) → Act D (fun i ↦ .idx i.2.val) →
      ProgramBounds.ComputesProgram D (fun i a ↦ a = f i.1 i.2)) :
    ProgramBounds.ComputesProgram E (fun i a ↦ a = .vec (n i) (f i)) := by
  obtain ⟨p,t,y,run,sil,cost,bits,h⟩ := approximationByTUBlocks_aux_tabulate
    (P := fun i a ↦ a = f i.1 i.2) count data (fun D e _ ↦ body D e)
  refine ⟨p,t,y,run,sil,cost,bits,fun i ↦ ?_⟩
  obtain ⟨z,eq,out⟩ := h i
  exact out.trans (congrArg (Value.vec _) (funext eq))

theorem approximationByTUBlocks_aux_value (h : Act E y) :
    ProgramBounds.ComputesProgram E (fun i z ↦ z = y i) := by
  obtain ⟨q,t,run,time,bits⟩ := h
  exact ⟨.code q,t,y,fun i ↦ .code (run i),fun i ↦ (Seed.Integral.noCalls (run i)).1,
    time,bits,fun _ ↦ rfl⟩

end

section

open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

variable {Ω : Type} {E : Env Ω} {n s r : Ω → ℕ} {X : ∀ i, Finset (Fin (n i))}

theorem approximationByTUBlocks_aux_minor
    {A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (p : Bool) (seed : Act E (fun _ ↦ Seed.seed true))
    (input : Act E (fun i ↦ OddPivot.input (A i))) (mask : Act E (fun i ↦ .mask (X i))) :
    ∃ (r : Ω → ℕ) (B : ∀ i, Matrix (Fin (r i)) (Fin (X i).card) ℤ),
      Act E (fun i ↦ OddPivot.input (B i)) ∧
      ∀ i, IntegralBasis (B i)ᵀ (DisplayTree.segment (row (A i)) (X i) p) := by
  obtain ⟨_,src⟩ := input.pair mask
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,fun i ↦ (OddPivot.input (A i)).pair (.mask (X i)),
    E.pre,src.out.1,src.out.2⟩
  obtain ⟨d,M,m,eq⟩ := DisplayTree.rationalSegment p (H := A) (X := X)
    (Run.arg F).fst (Run.arg F).snd
  have mat : SP F (fun i ↦ .mat (overQ (M i))) := m.snd
  have result : SP F (fun i ↦ OddPivot.input (independent (M i))) :=
    m.fst.both (mat.pickRows (mat.greedyOrder mat.len.empty (fun _ ↦ rfl)))
  obtain ⟨_,hu⟩ := seed
  obtain ⟨_,run⟩ := Seed.Integral.simulated (result.integer (fun _ ↦ rfl))
  refine ⟨_,_,⟨_,(hu.pair src).comp run⟩,fun i ↦ ?_⟩
  exact ⟨(sameRows (M i)).1,(sameRows (M i)).2.trans (eq i)⟩

theorem approximationByTUBlocks_aux_segmentTU {n r : ℕ}
    {T : Matrix (Fin r) (Fin n) ℤ} (tu : TU T) (X : Finset (Fin n)) (p : Bool) :
    μ (DisplayTree.segment (row T) X p) = 1 ∧
      bin (DisplayTree.segment (row T) X p) = DisplayTree.segment (row₂ T) X p := by
  have unit : μ (row T) = 1 :=
    le_antisymm (μ_le_iff.mpr (Binary.tu_lift tu).1) (Cap.rho_pos _)
  have eq : bin (row T) = row₂ T := (Binary.tu_lift tu).2
  have aux (S : Set (Fin n)) (g : Fin X.card → S) (surj : Function.Surjective g) :
      μ (Replication.copies (optionAt (row T) S p) g) = 1 ∧
        bin (Replication.copies (optionAt (row T) S p) g) =
          Replication.copies (optionAt (row₂ T) S p) g := by
    obtain ⟨p₁,s₁,p₂,s₂⟩ := (spacesWithMuOne.1 _).2.2.2 unit S
    rw [eq] at p₂ s₂
    cases p
    · exact approximationByTUBlocks_aux_copies g surj p₁ p₂
    · exact approximationByTUBlocks_aux_copies g surj s₁ s₂
  exact aux ↑X _ (X.orderIsoOfFin rfl).surjective

theorem approximationByTUBlocks_aux_exactIff {Y : Type} [Fintype Y]
    (L : RationalSpace Y) (V : BinarySpace Y) :
    Exact L V ↔ DisplayTree.exactSide L V := by
  refine ⟨fun h ↦ ⟨approximationByTUBlocks_aux_unit (.inl h),
    approximationByTUBlocks_aux_binary h⟩,?_⟩
  rintro ⟨u,b⟩
  change μ L = 1 at u
  change bin L = V at b
  rw [Exact,defect,u,b]
  rw [dsym,inf_idem,Nat.sub_self]
  simp

theorem approximationByTUBlocks_aux_numbered {n : ℕ}
    (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n)) (X : Finset (Fin n)) (p : Bool) :
    Exact (DisplayTree.segment L X p) (DisplayTree.segment V X p) ↔
    Exact (optionAt L (↑X) p) (optionAt V (↑X) p) := by
  rw [approximationByTUBlocks_aux_exactIff,approximationByTUBlocks_aux_exactIff]
  exact (DisplayTree.segmentScore L V X p).2

theorem approximationByTUBlocks_aux_rowsTime
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (h : Act E (fun i ↦ OddPivot.input (A i))) :
    Time E.N (fun i ↦ r i + n i) := by
  obtain ⟨_,a⟩ := h.snd.len
  obtain ⟨_,b⟩ := h.fst
  exact (a.out.1.mono (x := r) fun _ ↦ Nat.le_succ _).add (b.out.1.mono fun _ ↦ Nat.le_succ _)

end
end GroupOptimization.DeltaModularIP
end
