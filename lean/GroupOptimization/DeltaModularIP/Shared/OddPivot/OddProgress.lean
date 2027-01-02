import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestCutCode
import GroupOptimization.DeltaModularIP.Shared.Gain.CoreFind
import GroupOptimization.DeltaModularIP.Shared.OddPivot.OddReduce

/-! # Descent of the binary valuation under a chart pivot -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Matrix Function Cap GroupConstrainedIP

variable {r n : ℕ}

private theorem decrease_valid_iff (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :
    valid H I ↔ normalized H I ≠ 0 := by
  rw [normalized_ne_zero_iff, magnitude, Int.natAbs_ne_zero,
    ← Int.cast_ne_zero (α := ℚ), Int.cast_det]
  rfl

theorem cost_le (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) (v : valid H I) :
    cost H I ≤ Nat.log 2 (normalized H I) :=
  Nat.le_log_of_pow_le (by decide)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((decrease_valid_iff H I).mp v))
      (Nat.ordProj_dvd _ _))

private theorem valuation_drop {a b : ℕ} {q : ℚ} (ha : a ≠ 0) (hq : bad q)
    (eq : a * q.num.natAbs = b * q.den) :
    b ≠ 0 ∧ b.factorization 2 < a.factorization 2 := by
  have odd : ¬ 2 ∣ q.num.natAbs :=
    Nat.prime_two.coprime_iff_not_dvd.mp (q.reduced.of_dvd_right hq).symm
  have hn : q.num.natAbs ≠ 0 := fun h ↦ odd (h.symm ▸ dvd_zero 2)
  have hb : b ≠ 0 := left_ne_zero_of_mul (eq ▸ mul_ne_zero ha hn : b * q.den ≠ 0)
  have val := congrArg (fun x : ℕ ↦ x.factorization 2) eq
  simp only [Nat.factorization_mul ha hn, Nat.factorization_mul hb q.den_ne_zero,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd odd, add_zero] at val
  exact ⟨hb, val.symm ▸ Nat.lt_add_of_pos_right
    (Nat.prime_two.factorization_pos_of_dvd q.den_ne_zero hq)⟩

theorem decrease_of (ratio : (
    open Finset Module Binary Saturation in
    open GroupSFM GroupSFM.Machine in
    open scoped Classical in
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
      normalized H I ≠ 0 ∧ ∀ (i : Fin r) (j : Fin n),
        let q := chart H I i j
        normalized H I * q.num.natAbs = normalized H (update I i j) * q.den)) :
    open Finset Module Binary Saturation in
    open GroupSFM GroupSFM.Machine in
    open scoped Classical in
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
      ∀ i j, bad (chart H I i j) → valid H (update I i j) ∧ cost H (update I i j) < cost H I := by
  intro r n H I v i j h
  obtain ⟨nz, eq⟩ := ratio H I v
  obtain ⟨fresh, drop⟩ := valuation_drop nz h (eq i j)
  exact ⟨(decrease_valid_iff H _).mpr fresh, drop⟩

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end

/-! # Termination of the deterministic odd pivot search -/

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Matrix Finset Function Cap GroupConstrainedIP
open scoped Classical

theorem decrease :
    open Module Binary Saturation in
    open GroupSFM GroupSFM.Machine in
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
      ∀ i j, bad (chart H I i j) → valid H (update I i j) ∧ cost H (update I i j) < cost H I := decrease_of ratio

variable {r n : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}

private theorem step_cases (A : Matrix (Fin r) (Fin n) ℚ) (I : Fin r → Fin n) :
    (ready A ∧ advance A I = I) ∨
    ∃ i j, bad (A i j) ∧ advance A I = update I i j := by
  by_cases live : (rows A).Nonempty
  · let i := (rows A).min' live
    have hi : i ∈ rows A := min'_mem _ _
    have opts : (options A i).Nonempty := (mem_filter.mp hi).2
    let j := (options A i).min' opts
    have hj : j ∈ options A i := min'_mem _ _
    refine Or.inr ⟨i, j, (mem_filter.mp hj).2, ?_⟩
    funext k
    have picked : StarCode.step ∅ (rows A) = {i} := by
      rw [StarCode.step, dite_eq_left live]
      rfl
    by_cases eq : k = i
    · subst k
      simp [advance, picked, ForestCode.prefer, opts, j]
    · simp [advance, picked, eq]
  · refine Or.inl ⟨?_, ?_⟩
    · intro i j h
      exact live ⟨i, mem_filter.mpr ⟨mem_univ _, ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩⟩
    · funext k
      simp [advance, StarCode.step, live]

private theorem positive_of_unready (v : valid H I) (h : ¬ ready (chart H I)) :
    0 < cost H I := by
  obtain ⟨i, j, badij, _⟩ := (step_cases (chart H I) I).resolve_left (fun f ↦ h f.1)
  exact Nat.zero_lt_of_lt (decrease H I v i j badij).2

theorem progress :
    open Module Binary Saturation in
    open GroupSFM GroupSFM.Machine in
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
      ∀ t, let J := search H I t
      valid H J ∧ (ready (chart H J) ∨ cost H J + t ≤ cost H I ∧ 0 < cost H J) := by
  intro r n H I v t
  induction t with
  | zero =>
    refine ⟨v, or_iff_not_imp_left.mpr fun h ↦ ⟨le_rfl, positive_of_unready v h⟩⟩
  | succ t ih =>
    obtain ⟨ok, alt⟩ := ih
    rw [search]
    dsimp only
    rcases step_cases (chart H (search H I t)) (search H I t) with
      ⟨done, fixed⟩ | ⟨i, j, fail, move⟩
    · rw [fixed]
      exact ⟨ok, Or.inl done⟩
    · rw [move]
      obtain ⟨next, lt⟩ := decrease H _ ok i j fail
      have bound := (alt.resolve_left fun done ↦ done i j fail).1
      exact ⟨next, or_iff_not_imp_left.mpr fun h ↦ ⟨by omega, positive_of_unready next h⟩⟩

theorem search_ok :
    open Module Binary Saturation in
    open GroupSFM GroupSFM.Machine in
    ∀ {r n D : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
      rho (Cap.rowSpace H) ≤ D →
      let J := search H I (Nat.log 2 D)
      valid H J ∧ ready (chart H J) := by
  intro r n D H I v bound
  obtain ⟨ok, alt⟩ := progress H I v (Nat.log 2 D)
  refine ⟨ok, alt.resolve_right ?_⟩
  have pres : Presents H (Cap.rowSpace H) := ⟨full_of_valid v, rfl⟩
  have limit := pres.atMost_iff.mp (rho_le_iff.mp bound) I
  have le : cost H I ≤ Nat.log 2 D := (cost_le H I v).trans (Nat.log_mono_right limit)
  omega

end GroupOptimization.DeltaModularIP.Shared.OddPivot

/-! # Advancing the first row with an even denominator -/

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open GroupSFM GroupSFM.Machine
open scoped Classical

theorem advanceCode_of (table : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} (S : Finset ℚ) {x : Ω → ℚ}, SP E (fun i ↦ .rat (x i)) →
      (∀ i, x i ∈ S) → ∀ f : ℚ → ℚ, SP E (fun i ↦ .rat (f (x i))))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ} (D : ℕ),
      SP E (fun i ↦ indices (I i)) → SP E (fun i ↦ matrix (A i)) →
      (∀ i j k, A i j k ∈ values D) → SP E (fun i ↦ indices (advance (A i) (I i))) := by
  intro Ω E r n I A D keys data bounded
  have masks : SP E (fun i ↦ Value.vec (r i) fun j ↦ .mask (options (A i) j)) := by
    refine data.len.vec fun _ l j ↦ ?_
    have row := (data.pull l).get (i := fun i ↦ i.2) j
    refine row.len.mask fun F k t ↦ ?_
    have flag := table (values D) ((row.pull k).entry t)
      (fun i ↦ bounded i.1.1 i.1.2 i.2) (fun q ↦ if bad q then 1 else 0)
    exact (flag.eqQ (Run.oneQ F)).iff fun _ ↦ by simp [options]
  have active : SP E (fun i ↦ .mask (rows (A i))) := by
    refine masks.len.mask fun _ l j ↦ ?_
    have mask := (masks.pull l).get (i := fun i ↦ i.2) j
    have hit := mask.len.any (R := fun (i : Steps r) t ↦ t ∈ options (A i.1) i.2)
      fun _ k t ↦ (mask.pull k).mem t
    exact hit.iff fun _ ↦ by
      rw [rows,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
      rfl
  have first := StarCode.stepCode active.len.empty active
  refine keys.len.vec fun _ l j ↦ ?_
  have old := (keys.pull l).get (i := fun i ↦ i.2) j
  have mask := (masks.pull l).get (i := fun i ↦ i.2) j
  refine (((first.pull l).mem j).ite (ForestCode.preferCode old mask) old).congr fun _ ↦ ?_
  unfold advance
  split <;> rfl

end GroupOptimization.DeltaModularIP.Shared.OddPivot

/-! # Compiling odd pivot selection on independent integer rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Matrix Cap GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program
open scoped Classical

private structure Task (D : ℕ) where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  full : LinearIndependent ℚ (overQ H).row
  cap : rho (Cap.rowSpace H) ≤ D

variable {D : ℕ}

private def Task.size (i : Task D) := i.r + i.n
private def Task.src (i : Task D) := input i.H
private def Task.accept (i : Task D) := correct i.H

private theorem Task.words :
    Time (@Task.size D) (fun i ↦ i.src.words) := by
  have r : Time (@Task.size D) Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have n : Time (@Task.size D) Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  simp only [Task.src, input, Value.integerMatrix, Value.words, Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ((n.add (.const 1)).add mat).add (.const 1)

private theorem empty_result {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (zero : r = 0) :
    correct H (.pair (.integerMatrix H) (.pair (.integerMatrix H) (.integerMatrix H))) := by
  subst r
  let I : Fin 0 → Fin n := Fin.elim0
  have v : valid H I := by simp [valid, det_fin_zero]
  have h : ready (chart H I) := fun i ↦ Fin.elim0 i
  obtain ⟨unit, binary, span, full, odd⟩ := reduce_ok H I v h
  refine ⟨I, ⟨v, odd, h, unit, binary, span, full⟩, ?_⟩
  apply congrArg₂ Value.pair
  · exact congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)
  apply congrArg₂ Value.pair
  · exact congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)
  exact congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)

theorem program_of (machine : (
    open Finset Module Binary Function Saturation in
    ∀ (D : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}, SP E (fun i ↦ input (H i)) →
      (∀ i, LinearIndependent ℚ (overQ (H i)).row) →
      (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
      ∃ I : ∀ i, Fin (r i) → Fin (n i),
        SP E (fun i ↦ result (H i) (I i)) ∧ ∀ i, Certified (H i) (I i))) :
    open Finset Module Binary Function Saturation in
    ∀ D : ℕ, ∃ (q : ICode) (d e : ℕ),
      ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
        LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ D →
        Runs q d e (r + n) (input H) (correct H) := by
  intro D
  let E := make (@Task.size D) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  let C := fun i : Task D ↦ i.r = 0
  have proc : Computes E Task.accept := by
    have mat := arg.snd
    refine branchAct (C := C) mat.len.empty ?_ ?_
    · exact ⟨_, actOn (mat.pair (mat.pair mat)) C, fun i ↦ empty_result i.val.H i.property⟩
    have src := actOn arg (fun i ↦ ¬ C i)
    have seed := Actual.eqSeed src.snd (fun i ↦ i.val.full)
      (fun i ↦ Nat.pos_of_ne_zero i.property)
    refine Gain.Reading.Core.chooseAct seed src fun F data ↦ ?_
    obtain ⟨I, out, cert⟩ := machine D data (fun i ↦ i.val.full) (fun i ↦ i.val.cap)
    exact ⟨_, out, fun i ↦ ⟨I i, cert i, rfl⟩⟩
  obtain ⟨_, data, ok⟩ := proc
  obtain ⟨q, d, e, run⟩ := Act.finish (N := @Task.size D) (src := Task.src)
    (h := Task.words) (accept := Task.accept) data ok
  exact ⟨q, d, e, fun {_ _} H full cap ↦ run ⟨_, _, H, full, cap⟩⟩

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end

/-! # Using rational arithmetic for fixed finite tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem constant {Ω : Type} (E : Env Ω) (q : ℚ) : SP E (fun _ ↦ .rat q) := by
  have h : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  exact ((Run.literalInt E q.num).divQ (Run.const E q.den).castQ
    (fun _ ↦ h)).congr fun _ ↦ congrArg Value.rat (Rat.num_div_den _)

theorem lookUp :
    ∀ {Ω : Type} {E : Env Ω} (S : Finset ℚ) {x : Ω → ℚ}, SP E (fun i ↦ .rat (x i)) →
      (∀ i, x i ∈ S) → ∀ f : ℚ → ℚ, SP E (fun i ↦ .rat (f (x i))) := by
  intro Ω E S x data hx f
  let key : Ω → S := fun i ↦ ⟨x i,hx i⟩
  refine Run.finiteBranch (key := key) (body := fun a _ ↦ .rat (f a))
    (fun a ↦ ?_) (fun a ↦ constant E (f a))
  exact (data.eqQ (constant E a)).iff (fun _ ↦ ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩)

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end

/-! # Computing the current rational chart and updating its pivot -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}

theorem advanceCode :
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ} (D : ℕ),
      SP E (fun i ↦ indices (I i)) → SP E (fun i ↦ matrix (A i)) →
      (∀ i j k, A i j k ∈ values D) → SP E (fun i ↦ indices (advance (A i) (I i))) := advanceCode_of lookUp

theorem chartCode (keys : SP E (fun i ↦ indices (I i)))
    (size : SP E (fun i ↦ .idx (n i))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (v : ∀ i, valid (H i) (I i)) :
    SP E (fun i ↦ matrix (chart (H i) (I i))) := by
  have source : SP E (fun i ↦ .mat (overQ (H i))) := data
  have pivot : SP E (fun i ↦ .mat ((overQ (H i)).submatrix id (I i))) :=
    source.pickColumns keys
  exact (pivot.invertQ v).matrixMul source size

theorem searchCode :
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} (D t : ℕ),
      SP E (fun i ↦ indices (I i)) → SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ .integerMatrix (H i)) →
      (∀ i, valid (H i) (I i)) → (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
      SP E (fun i ↦ indices (search (H i) (I i) t)) := by
  intro Ω E r n I H D t index size data v cap
  induction t with
  | zero => exact index
  | succ t ih =>
    have ok (i) := (progress (H i) (I i) (v i) t).1
    exact advanceCode D ih (chartCode ih size data ok) (fun i ↦ values_ok _ _ (ok i) (cap i))

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end

/-! # Saturated binary reduction on the deterministic machine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}

theorem reduceCode (D : ℕ) (data : SP E (fun i ↦ matrix (chart (H i) (I i))))
    (v : ∀ i, valid (H i) (I i)) (cap : ∀ i, rho (Cap.rowSpace (H i)) ≤ D) :
    SP E (fun i ↦ .integerMatrix (reduce (chart (H i) (I i)))) := by
  refine data.len.vec fun _ l j ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vector fun _ k s ↦ ?_
  exact lookUp (values D) ((row.pull k).entry s)
    (fun i ↦ values_ok _ _ (v i.1.1) (cap i.1.1) i.1.2 i.2) (fun q ↦ (bit q : ℚ))

theorem compute :
    ∀ (D : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}, SP E (fun i ↦ input (H i)) →
      (∀ i, LinearIndependent ℚ (overQ (H i)).row) →
      (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
      ∃ I : ∀ i, Fin (r i) → Fin (n i),
        SP E (fun i ↦ result (H i) (I i)) ∧ ∀ i, Certified (H i) (I i) := by
  intro D Ω E r n H data full cap
  have src : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  let J := fun i ↦ Normal.cols (full i)
  have v (i) : valid (H i) (J i) := (Normal.unit (full i)).ne_zero
  have tr := src.transposed data.fst
  have order : SP E (fun i ↦ indices (J i)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  let I := fun i ↦ search (H i) (J i) (Nat.log 2 D)
  have ok (i) := search_ok _ _ (v i) (cap i)
  have pivot := searchCode D (Nat.log 2 D) order data.fst data.snd v cap
  have q := chartCode pivot data.fst data.snd (fun i ↦ (ok i).1)
  have b := reduceCode D q (fun i ↦ (ok i).1) cap
  refine ⟨I,pivot.both (q.both b),fun i ↦ ?_⟩
  obtain ⟨validI,readyI⟩ := ok i
  obtain ⟨identity,identity2,span,ind,odd⟩ := reduce_ok (H i) (I i) validI readyI
  exact ⟨validI,odd,readyI,identity,identity2,span,ind⟩

theorem program :
    ∀ D : ℕ, ∃ (q : ICode) (d e : ℕ),
      ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
        LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ D →
        Runs q d e (r + n) (input H) (correct H) := program_of compute

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end
