import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ChartsAndSmallBasesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

private theorem chartsAndSmallBases_aux_circuit (L : RationalSpace E)
    (I : Fin s → E) (X : Matrix E (Fin s) ℚ) (h : Chart L I X) (i : Fin s)
    (w : E → ℤ) (p : ℚ) (hp : p ≠ 0) (hw : ∀ j, (w j : ℚ) = p * X j i) :
    ∃ c, Circuit L c ∧ ∃ a : ℚ, X.col i = a • fun j ↦ (c j : ℚ) := by
  have iden (k) : X (I k) i = if k = i then 1 else 0 := by
    change X.submatrix I id k i = _
    rw [h.2, Matrix.one_apply]
  have hn : w ≠ 0 := by
    intro e
    have hh := hw (I i)
    simp [e, iden] at hh
    exact hp hh.symm
  obtain ⟨d, c, hd, he, hg⟩ := Circuits.primitiveFactor hn
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have rel (j) : (c j : ℚ) = (p / d) * X j i := by
    have eq := hw j
    rw [he, Int.cast_mul, Int.cast_natCast] at eq
    field_simp
    linear_combination eq
  have cn : c ≠ 0 := by
    intro e
    exact hn (funext fun j ↦ by simp [he, e])
  have hm : X.col i ∈ L := h.1.2.le (Submodule.subset_span ⟨i, rfl⟩)
  have support : Function.support c = Function.support (X.col i) := by
    ext j
    rw [Function.mem_support, Function.mem_support, ← Int.cast_ne_zero (α := ℚ), rel]
    simp [col_apply, hp, hd']
  refine ⟨c, ⟨cn, ?_, hg, ?_⟩, d / p, ?_⟩
  · change (fun j ↦ (c j : ℚ)) ∈ L
    rw [show (fun j ↦ (c j : ℚ)) = (p / d) • X.col i from funext rel]
    exact L.smul_mem _ hm
  · intro y hy hyL hs
    rw [support] at hs ⊢
    have pivot : y ∘ I = Pi.single i (y (I i)) := by
      funext k
      by_cases hk : k = i
      · simp [hk]
      · rw [Pi.single_eq_of_ne hk]
        exact not_ne_iff.mp fun hk' ↦ (hs (show I k ∈ Function.support y from hk'))
          (by simp [iden, hk])
    have eq := chartsAndSmallBases_aux_read L I X h hyL
    rw [pivot, mulVec_single] at eq
    have nz : y (I i) ≠ 0 := by
      intro hz
      simp [hz, hy.symm] at eq
    ext j
    rw [Function.mem_support, Function.mem_support]
    conv_lhs => rw [← eq]
    simp [nz]
  · ext j
    rw [Pi.smul_apply, smul_eq_mul, rel, col_apply]
    field_simp

section

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

variable {Ω : Type} {F : Env Ω} {n p : Ω → ℕ}

private theorem chartsAndSmallBases_aux_equations {D : ℕ}
    {H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ}
    (hn : SP F (fun i ↦ .idx (n i))) (data : SP F (fun i ↦ .integerMatrix (H i)))
    (bound : ∀ i, μ (kernel (H i)) ≤ D) :
    ∃ y, SP F y ∧ ∀ i, chartsAndSmallBases_aux_good D (kernel (H i)) (y i) := by
  obtain ⟨k, A, ha, ok⟩ := chartsAndSmallBases_aux_compress data
  have ker (i) : kernel (H i) = Binary.dual (row (A i)) := by
    rw [(ok i).2.1]
    exact (Cap.dual_rowSpace _).symm
  have small (i) : μ (row (A i)) ≤ D := by
    have hh := bound i
    rw [ker, μ_eq_rho, Cap.rho_dual] at hh
    exact hh
  obtain ⟨Y, Q, hy, hq, good⟩ := chartsAndSmallBases_aux_rows hn ha (fun i ↦ (ok i).1) small
  obtain ⟨m, M, hm, good'⟩ := chartsAndSmallBases_aux_compress hq
  have trY := Run.transposed (A := fun i ↦ overQ (Y i)) hy ha.len
  have trM := Run.transposed (A := fun i ↦ overQ (M i)) hm hn
  refine ⟨_, trM.both trY, fun i ↦ ?_⟩
  obtain ⟨hb, hk, ey, eq⟩ := good i
  obtain ⟨li, span, sub⟩ := good' i
  refine ⟨_, _, (M i)ᵀ, (Y i)ᵀ, rfl, ⟨li, ?_⟩, ?_, ?_, fun a b ↦ ey b a⟩
  · change row (M i) = _
    rw [span, ker, ← hk]
    change Cap.rowSpace (Q i) = Binary.dual (LinearMap.ker ((Q i).map (Int.castRingHom ℚ)).mulVecLin)
    rw [← Cap.dual_rowSpace, Binary.dual_dual]
  · rw [ker]
    exact (Cap.dual_rowSpace _).symm.trans (congrArg Binary.dual hb.2)
  · intro a b
    obtain ⟨j, hj⟩ := sub b a
    rw [transpose_apply, hj]
    exact eq j a

private theorem chartsAndSmallBases_aux_compile {x : Ω → Value} {P : Ω → Value → Prop}
    (u : Act F (fun _ ↦ Seed.seed true)) (src : Act F x)
    (body : ∀ G : Env Ω, SP G x → ∃ y, SP G y ∧ ∀ i, P i (y i)) :
    Computes F P := by
  obtain ⟨_, hx⟩ := src
  let G : Env Ω := ⟨fun _ ↦ silent, F.N, x, F.pre, hx.out.1, hx.out.2⟩
  obtain ⟨y, hy, ok⟩ := body G (Run.arg _)
  obtain ⟨_, run⟩ := Seed.Integral.simulated (hy.integer (fun _ ↦ rfl))
  obtain ⟨_, hu⟩ := u
  exact ⟨y, ⟨_, (hu.pair hx).comp run⟩, ok⟩

private structure chartsAndSmallBases_aux_instance (D : ℕ) where
  n : ℕ
  p : ℕ
  L : RationalSpace (Fin n)
  A : Presentation n p
  desc : A.Describes L
  cap : μ L ≤ D

private theorem chartsAndSmallBases_aux_words {D : ℕ} :
    Time (fun i : chartsAndSmallBases_aux_instance D ↦ i.n + i.p)
      (fun i ↦ (start (.pair (.idx i.n) i.A.input)).words) := by
  let N := fun i : chartsAndSmallBases_aux_instance D ↦ i.n + i.p
  have hn : Time N (fun i ↦ i.n) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hp : Time N (fun i ↦ i.p) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hp.add hp).add (.const 1)
  have col := (hn.add hn).add (.const 1)
  have first := ((hn.mul row).add hn).add (.const 1)
  have second := ((hp.mul col).add hp).add (.const 1)
  refine WordCost.pair (.const 4) (WordCost.pair (hn.add (.const 1)) ?_)
  refine ((Small.const 1).add (((hp.add (.const 1)).add (first.max second)).add
    (.const 1)) |>.add (.const 1)).mono ?_
  intro i
  cases i.A <;> simp only [Presentation.input, Value.words, Value.integerMatrix, Value.integerVector,
    Value.rats, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

private theorem chartsAndSmallBases_aux_dispatch (D : ℕ)
    (G : Env (chartsAndSmallBases_aux_instance D))
    (input : Act G (fun i ↦ start (.pair (.idx i.n) i.A.input))) :
    Computes G (fun i ↦ chartsAndSmallBases_aux_good D i.L) := by
  let Ω := chartsAndSmallBases_aux_instance D
  let C := fun i : Ω ↦ ∃ Φ, i.A = .basis Φ
  let data := fun i : Ω ↦ match i.A with
    | .basis Φ => Value.integerMatrix Φ
    | .equations Q => Value.integerMatrix Q
  have encoded : Act G (fun i ↦ .pair (.bit (decide (C i))) (.pair (.idx i.p) (data i))) := by
    refine actCongr input.snd.snd ?_
    intro i
    unfold C data
    cases i.A <;> simp [Presentation.input]
  have payload := input.snd.fst.pair encoded.snd
  refine branchAct encoded.fst ?_ ?_
  · choose Φ hΦ using fun i : {i // C i} ↦ i.property
    have pres (i : {i // C i}) : IntegralBasis (Φ i) i.val.L := by
      have h := i.val.desc
      rw [hΦ i] at h
      exact h
    have raw : Act (G.on C) (fun i ↦ .pair (.idx i.val.n)
        (.pair (.idx i.val.p) (.integerMatrix (Φ i)))) := by
      refine actCongr (actOn payload C) fun i ↦ ?_
      simp [data, hΦ i]
    refine chartsAndSmallBases_aux_compile (actOn input.fst C) raw fun V h ↦ ?_
    have tr := Run.transposed (A := fun i ↦ overQ (Φ i)) h.snd.snd h.snd.fst
    have eq (i) : row (Φ i)ᵀ = i.val.L := (pres i).2
    obtain ⟨Y, Q, hy, hq, ok⟩ := chartsAndSmallBases_aux_rows (H := fun i ↦ (Φ i)ᵀ)
      (D := D) h.fst tr (fun i ↦ (pres i).1) (fun i ↦ by rw [eq]; exact i.val.cap)
    refine ⟨_, hy.both hq, ?_⟩
    intro i
    have good := ok i
    rw [eq] at good
    exact ⟨_, _, Y i, Q i, rfl, good⟩
  · let C' := fun i : Ω ↦ ¬ C i
    have alt (i : {i // C' i}) : ∃ Q, i.val.A = .equations Q := by
      have hi := i.property
      unfold C' C at hi
      cases e : i.val.A with
      | basis Φ => exact (hi ⟨Φ, e⟩).elim
      | equations Q => exact ⟨Q, rfl⟩
    choose Q hQ using alt
    have eq (i) : kernel (Q i) = i.val.L := by
      have h := i.val.desc
      rw [hQ i] at h
      exact h
    have raw : Act (G.on C') (fun i ↦ .pair (.idx i.val.n)
        (.pair (.idx i.val.p) (.integerMatrix (Q i)))) := by
      refine actCongr (actOn payload C') fun i ↦ ?_
      simp [data, hQ i]
    refine chartsAndSmallBases_aux_compile (actOn input.fst C') raw fun V h ↦ ?_
    obtain ⟨y, hy, ok⟩ := chartsAndSmallBases_aux_equations (H := Q) (D := D)
      h.fst h.snd.snd (fun i ↦ by rw [eq]; exact i.val.cap)
    exact ⟨y, hy, fun i ↦ (eq i) ▸ ok i⟩

end

/-- Lemma 2.4 (Charts and small bases). Replacing row i by j in its original
position gives the signed minor ratio for a chart entry. Scaling by π(I) yields
small integral entries, and each column lies on a circuit line. At fixed D the
algorithm returns both a small basis and small equations from either presentation. -/
theorem chartsAndSmallBases :
    (∀ {E : Type} [Fintype E] {s : ℕ} (L : RationalSpace E) (Φ : Matrix E (Fin s) ℤ)
      (I : Fin s ↪ E), IntegralBasis Φ L → BasisSet L (Set.range I) →
      ∃ ΦI, Chart L I ΦI ∧
        (∀ i j, ΦI j i = (π Φ (Function.update (⇑I) i j) : ℚ) / π Φ I) ∧
        (∃ A : Matrix E (Fin s) ℤ, overQ A = (π Φ I : ℚ) • ΦI ∧ EntriesAtMost A (μ L)) ∧
        ∀ i, ∃ c, Circuit L c ∧ ∃ a : ℚ, ΦI.col i = a • fun j ↦ (c j : ℚ)) ∧
    ∀ D : ℕ, 1 ≤ D → ∃ (q : Program) (d e : ℕ),
      ∀ {n p : ℕ} (L : RationalSpace (Fin n)) (A : Presentation n p),
      A.Describes L → μ L ≤ D →
      -- A system with no equation rows still specifies the number of columns.
      StrongRun q d e (n + p) (.pair (.idx n) A.input) fun out ↦
        ∃ (k m : ℕ) (Φ : Matrix (Fin n) (Fin k) ℤ) (Q : Matrix (Fin m) (Fin n) ℤ),
          out = .pair (.integerMatrix Φ) (.integerMatrix Q) ∧
          IntegralBasis Φ L ∧ kernel Q = L ∧ EntriesAtMost Φ D ∧ EntriesAtMost Q D := by
  constructor
  · intro E _ s L Φ I hΦ hI
    have v := chartsAndSmallBases_aux_valid L Φ I hΦ hI
    have h := chartsAndSmallBases_aux_chart L Φ I hΦ v
    obtain ⟨nz, rat⟩ := chartsAndSmallBases_aux_ratio Φ I v
    obtain ⟨A, eq, small⟩ := chartsAndSmallBases_aux_small L Φ I hΦ v
    refine ⟨_, h, ?_, ⟨A, eq, small⟩, ?_⟩
    · intro i j
      rw [eq_div_iff (Int.cast_ne_zero.mpr nz), mul_comm]
      exact rat i j
    · intro i
      exact chartsAndSmallBases_aux_circuit L I _ h i (A.col i) _ (Int.cast_ne_zero.mpr nz)
        fun j ↦ congrArg (fun M ↦ M j i) eq
  · intro D _
    let Ω := chartsAndSmallBases_aux_instance D
    let N := fun i : Ω ↦ i.n + i.p
    let src := fun i : Ω ↦ start (.pair (.idx i.n) i.A.input)
    let G := GroupConstrainedIP.Certificates.make N src chartsAndSmallBases_aux_words
    obtain ⟨y, hy, ok⟩ := chartsAndSmallBases_aux_dispatch D G
      (GroupConstrainedIP.Certificates.Act.arg _ rfl)
    obtain ⟨q, d, e, run⟩ := GroupConstrainedIP.Certificates.Act.finish
      (accept := fun i : Ω ↦ chartsAndSmallBases_aux_good D i.L) hy ok
    refine ⟨.code q, d, e, ?_⟩
    intro n p L A desc cap
    exact strongRun_code.mpr (run ⟨n, p, L, A, desc, cap⟩)

end GroupOptimization.DeltaModularIP
end
