import GroupOptimization.Statements.RationalSolve
import GroupOptimization.Computation.ArithmeticProgram
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Fixed rational programs for determinant and consistent solve

The determinant program materializes the signed Bird recurrence one matrix per stage.
A proof-only common denominator bounds normalized entry sizes across stages. The sum
rule bounds all temporary accumulators within each stage.

For the rectangular solve, start with a unit penalty on every diagonal entry of AᵀA.
Try deleting the penalties in column order, retaining each deletion that preserves a
nonzero determinant. A singular trial provides a kernel vector with which a consistent
witness can be adjusted to vanish at that coordinate. Cramer determinants of the final
matrix give the solution in column order.

`Machine` proves the RationalTape traces for bounded loops and indexed tape transfers. `Uniform`
composes these operations into finite programs for scalar expressions, matrix tabulation
and iteration. Its work and rational-size budgets are evaluated on separate arguments.
The top-level programs read the unary dimension tapes and handle empty dimensions.
-/

namespace GroupOptimization.RationalSolve

open RationalTape Matrix

/-- Common denominator for the size proof. -/
private def denom (xs : List ℚ) := (xs.map Rat.den).prod

private theorem denom_pos (xs : List ℚ) : 0 < denom xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos x.pos ih

private theorem den_dvd_denom {q : ℚ} {xs : List ℚ} (hq : q ∈ xs) : q.den ∣ denom xs := by
  induction xs with
  | nil => simp at hq
  | cons x xs ih =>
    change q.den ∣ x.den * denom xs
    rcases List.mem_cons.mp hq with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private theorem denom_size (xs : List ℚ) : (denom xs).size ≤ entriesSize xs + 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    apply (Nat.size_mul_le x.den (denom xs)).trans
    simp only [entriesSize, List.length_cons, List.map_cons, List.sum_cons, ratSize] at ih ⊢
    omega

theorem ratSize_le_entriesSize_of_mem {q : ℚ} {xs : List ℚ} (hq : q ∈ xs) :
    ratSize q ≤ entriesSize xs := by
  exact (List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)).trans (Nat.le_add_left _ _)

private def cleared (D : ℕ) (q : ℚ) : ℤ := q.num * (D / q.den : ℕ)

private theorem cleared_cast {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (cleared D q : ℚ) = D * q := by
  have hm : ((D / q.den : ℕ) : ℚ) * q.den = D := by exact_mod_cast Nat.div_mul_cancel h
  unfold cleared
  simp only [Int.cast_mul, Int.cast_natCast]
  calc _ = (q.num / q.den : ℚ) * (((D / q.den : ℕ) : ℚ) * q.den) := by
             field_simp [q.den_nz]
       _ = _ := by rw [q.num_div_den, hm, mul_comm]

private theorem cleared_bound {q : ℚ} {xs : List ℚ} (hq : q ∈ xs) :
    (cleared (denom xs) q).natAbs ≤ 2 ^ (2 * (entriesSize xs + 1)) := by
  have hs := ratSize_le_entriesSize_of_mem hq
  have hd := denom_size xs
  have hqsize := Nat.size_le_size (Nat.div_le_self (denom xs) q.den)
  have hm := Nat.size_mul_le q.num.natAbs (denom xs / q.den)
  simp only [cleared, Int.natAbs_mul, Int.natAbs_natCast]
  apply Nat.le_of_lt
  apply Nat.size_le.mp
  unfold ratSize at hs
  omega

private theorem ratSize_fraction (z : ℤ) {d : ℕ} (hd : d ≠ 0) :
    ratSize ((z : ℚ) / d) ≤ z.natAbs.size + d.size + 4 := by
  have h := ratSize_div (z : ℚ) (d : ℚ) (by exact_mod_cast hd)
  simpa [ratSize, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Size of a selected square determinant. The list may contain the full original
rectangular input with its right-hand side. The order and multiplicity of the selected
entries are unrestricted. In particular adjoining a pivot row and column is allowed. -/
theorem selectedDet_ratSize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List ℚ) (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j ∈ xs)
    (hk : Fintype.card ι ≤ entriesSize xs + 1) :
    ratSize A.det ≤ 16 * (entriesSize xs + 1) ^ 2 := by
  let k := Fintype.card ι
  let L := entriesSize xs
  let D := denom xs
  let H := 2 ^ (2 * (L + 1))
  let Z : Matrix ι ι ℤ := A.map (cleared D)
  have hz (i j : ι) : |Z i j| ≤ (H : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast cleared_bound (hA i j)
  have hzDet : Z.det.natAbs ≤ k.factorial * H ^ k := by
    have he := Matrix.det_le (abv := AbsoluteValue.abs) hz
    change |Z.det| ≤ k.factorial • (H : ℤ) ^ k at he
    rw [nsmul_eq_mul, ← Int.natCast_natAbs] at he
    exact_mod_cast he
  have heq : Z.map (fun z => (z : ℚ)) = (D : ℚ) • A := by
    ext i j
    exact cleared_cast (den_dvd_denom (hA i j))
  have hd : 0 < D := denom_pos xs
  have hdet : A.det = (Z.det : ℚ) / (D ^ k : ℕ) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [Int.cast_det, heq, det_smul, Nat.cast_pow, mul_comm]
  rw [hdet]
  apply (ratSize_fraction _ (pow_ne_zero _ hd.ne')).trans
  have hnum := (Nat.size_le_size hzDet).trans (Nat.size_mul_le _ _)
  have hf := Nat.size_factorial_le k
  have hpow := Nat.size_pow_le H k
  have hden := Nat.size_pow_le D k
  have hD : D.size ≤ L + 1 := denom_size xs
  have hH : H.size = 2 * (L + 1) + 1 := Nat.size_pow ..
  have hks : k.size ≤ L + 1 := (Nat.size_le_self k).trans hk
  change k ≤ L + 1 at hk
  change _ ≤ 16 * (L + 1) ^ 2
  rw [hH] at hpow
  have h1 := Nat.mul_le_mul hk hks
  have h2 := Nat.mul_le_mul_right (2 * (L + 1) + 1) hk
  have h3 := Nat.mul_le_mul hk hD
  nlinarith

theorem rowMajor_eq_ofFn {m n} (A : Matrix (Fin m) (Fin n) ℚ) :
    rowMajor A = List.ofFn (fun t : Fin (m*n) => A t.divNat t.modNat) := by
  rw [List.ofFn_mul]
  unfold rowMajor
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have e (h) : (⟨i.val*n+j.val,h⟩ : Fin (m*n)) = Fin.mkDivMod i j :=
    Fin.ext (by simp [Fin.mkDivMod,Nat.mul_comm])
  simp only [e,Fin.divNat_mkDivMod,Fin.modNat_mkDivMod]

@[simp] theorem length_rowMajor {m n} (A : Matrix (Fin m) (Fin n) ℚ) :
    (rowMajor A).length = m*n := by rw [rowMajor_eq_ofFn,List.length_ofFn]

theorem rowMajor_at {m n} (A : Matrix (Fin m) (Fin n) ℚ) (i j) :
    ((rowMajor A)[i.val*n+j.val]?).getD 0 = A i j := by
  rw [rowMajor_eq_ofFn]
  have e : n*i.val+j.val = i.val*n+j.val := by rw [Nat.mul_comm]
  have h := (Fin.mkDivMod i j).isLt
  change n*i.val+j.val < m*n at h
  simp only [← e,List.getElem?_eq_getElem (by simpa using h : n*i.val+j.val <
    (List.ofFn fun t : Fin (m*n) => A t.divNat t.modNat).length),Option.getD_some,List.getElem_ofFn]
  exact congrArg₂ A (Fin.divNat_mkDivMod i j) (Fin.modNat_mkDivMod i j)

namespace Machine

/-- A successful, oracle-independent run with bounds on all rational writes and steps. -/
def Run (B T : ℕ) (p : Program) (s z : Store) : Prop :=
  ∀ f : Word → Bool, ∃ t, Executes f p s t z ∧ t.length ≤ T ∧ queries t = [] ∧ WritesFit t B

private def TraceOK (B T : ℕ) (t : Trace) : Prop :=
  t.length ≤ T ∧ queries t = [] ∧ WritesFit t B

private theorem TraceOK.join {B n m t u} (h : TraceOK B n t) (g : TraceOK B m u) :
    TraceOK B (1+n+m) (.tick :: t++u) := by
  obtain ⟨hl,hq,hw⟩ := h
  obtain ⟨gl,gq,gw⟩ := g
  refine ⟨by simp; omega, by change queries (t++u) = []; unfold queries at *; rw [List.filterMap_append,hq,gq]; rfl, ?_⟩
  intro v hv
  simp only [List.filterMap_cons, Event.rational, List.filterMap_append, List.mem_append] at hv
  exact hv.elim (hw v) (gw v)

theorem Run.mono {B n m p s z} (h : Run B n p s z) (hn : n ≤ m) : Run B m p s z := by
  intro f
  obtain ⟨t,r,l,q,w⟩ := h f
  exact ⟨t,r,l.trans hn,q,w⟩

theorem Run.seq {B n m a b s u z} (h : Run B n a s u) (g : Run B m b u z) :
    Run B (1+n+m) (.seq a b) s z := by
  intro f
  obtain ⟨t,r,ok⟩ := h f
  obtain ⟨v,r',ok'⟩ := g f
  exact ⟨_, .next rfl (reach_trans (reach_suffix r [some b]) r'), TraceOK.join ok ok'⟩

private theorem TraceOK.tick {B n t} (h : TraceOK B n t) : TraceOK B (1+n) (.tick :: t) := by
  obtain ⟨l,q,w⟩ := h
  exact ⟨by simp; omega, q, w⟩

theorem Run.branch {B n a b s z} (h : Run B n (if s.flag then a else b) s z) :
    Run B (1+n) (.branch a b) s z := by
  intro f
  obtain ⟨t,r,ok⟩ := h f
  exact ⟨_, .next rfl r, TraceOK.tick ok⟩

theorem Run.stop {B p s} (hf : s.flag = false) : Run B 1 (.loop p) s s := by
  intro f
  exact ⟨[.tick], .next (by simp [step,hf]) (.refl _ _), le_rfl, rfl, by simp [WritesFit, Event.rational]⟩

theorem Run.iter {B n m p s u z} (hf : s.flag = true)
    (h : Run B n p s u) (g : Run B m (.loop p) u z) : Run B (1+n+m) (.loop p) s z := by
  intro f
  obtain ⟨t,r,ok⟩ := h f
  obtain ⟨v,r',ok'⟩ := g f
  exact ⟨_, .next (by simp [step,hf]) (reach_trans (reach_suffix r [some (.loop p)]) r'),
    TraceOK.join ok ok'⟩

private theorem one {B i s z e}
    (run : ∀ f, primitive i (.live f) s ([] : Stack Empty) = .next e z [] (.live f))
    (hq : e.query = none) (hw : ∀ q, e.rational = some q → ratSize q ≤ B) :
    Run B 1 (.op i) s z := by
  intro f
  refine ⟨[e], .next (run f) (.refl _ _), le_rfl, by simp [queries,hq], ?_⟩
  intro q h
  apply hw q
  simpa [List.mem_filterMap] using h

theorem Run.skip (B s) : Run B 1 .skip s s := by
  intro f
  exact ⟨[.tick], .next rfl (.refl _ _), le_rfl,rfl,by simp [WritesFit, Event.rational]⟩

def read (s : Store) (j : ℕ) := (s.rat j).read

def move (s : Store) (j : ℕ) (d : Dir) : Store :=
  {s with rat := Function.update s.rat j ((s.rat j).move d)}

def bmove (s : Store) (j : ℕ) (d : Dir) : Store :=
  {s with bit := Function.update s.bit j ((s.bit j).move d)}

theorem run_lit {B v} (s : Store) (j : ℕ) (h : ratSize (Literal.value v) ≤ B) :
    Run B 1 (.op (.literal j v)) s (s.putRat j v.value) :=
  one (fun _ => rfl) rfl (by simpa [Event.rational, read] using h)

theorem run_copy {B} (s : Store) (j k : ℕ) (h : ratSize (read s k) ≤ B) :
    Run B 1 (.op (.copy j k)) s (s.putRat j (read s k)) :=
  one (fun _ => rfl) rfl (by simpa [Event.rational, read] using h)

theorem run_field {B} (s : Store) (j k l : ℕ) (op : FieldOp)
    (hnz : op = .div → read s l ≠ 0) (h : ratSize (op.value (read s k) (read s l)) ≤ B) :
    Run B 1 (.op (.field op j k l)) s (s.putRat j (op.value (read s k) (read s l))) :=
  one (fun _ => by simp [primitive, read] at *; aesop) rfl
    (by simpa [Event.rational, read] using h)

theorem run_test {B} (s : Store) (k l : ℕ) (op : Test) :
    Run B 1 (.op (.compare op k l)) s {s with flag := op.value (read s k) (read s l)} :=
  one (fun _ => rfl) rfl (by simp [Event.rational])

theorem run_move {B} (s : Store) (j : ℕ) (d : Dir) :
    Run B 1 (.op (.ratMove j d)) s (move s j d) :=
  one (fun _ => rfl) rfl (by simp [Event.rational])

theorem run_bmove {B} (s : Store) (j : ℕ) (d : Dir) :
    Run B 1 (.op (.bitMove j d)) s (bmove s j d) :=
  one (fun _ => rfl) rfl (by simp [Event.rational])

theorem run_bread {B} (s : Store) (j : ℕ) :
    Run B 1 (.op (.bitRead j)) s {s with flag := (s.bit j).read} :=
  one (fun _ => rfl) rfl (by simp [Event.rational])

private theorem store_ext {s z : Store} (hr : ∀ i, s.rat i = z.rat i)
    (hb : s.bit = z.bit) (hf : s.flag = z.flag) (hq : s.queryRev = z.queryRev)
    (ht : s.tagRev = z.tagRev) (ho : s.outputRev = z.outputRev) : s = z := by
  cases s; cases z
  simp_all
  exact funext hr

def flag (s : Store) (v : Bool) : Store := {s with flag := v}

def pos (s : Store) (t p : ℕ) : Store :=
  {s with rat := Function.update s.rat t {s.rat t with pos := p}}

def shift (d : Dir) (p k : ℕ) : ℕ := match d with
  | .left => p-k
  | .right => p+k

@[simp] private theorem put_put (s : Store) (j : ℕ) (q r : ℚ) :
    (s.putRat j q).putRat j r = s.putRat j r := by
  refine store_ext ?_ rfl rfl rfl rfl rfl
  intro t
  by_cases ht : t = j <;> simp [ht, Store.putRat,Tape.write]

@[simp] private theorem pos_pos (s : Store) (j p q : ℕ) :
    pos (pos s j p) j q = pos s j q := by
  refine store_ext ?_ rfl rfl rfl rfl rfl
  intro t
  by_cases ht : t = j <;> simp [pos,ht]

@[simp] private theorem pos_here (s : Store) (j : ℕ) : pos s j (s.rat j).pos = s := by
  refine store_ext ?_ rfl rfl rfl rfl rfl
  intro t
  by_cases ht : t = j <;> simp [pos,ht]

@[simp] private theorem pos_flag (s : Store) (j p : ℕ) (v : Bool) :
    pos (flag s v) j p = flag (pos s j p) v := rfl

@[simp] private theorem put_flag (s : Store) (j : ℕ) (v : Bool) (q : ℚ) :
    (flag s v).putRat j q = flag (s.putRat j q) v := rfl

@[simp] private theorem flag_flag (s : Store) (v w : Bool) :
    flag (flag s v) w = flag s w := rfl

@[simp] private theorem read_write (s : Store) (j : ℕ) (q : ℚ) :
    read (s.putRat j q) j = q := by simp [read,Store.putRat,Tape.read,Tape.write]

@[simp] private theorem read_write_other (s : Store) {i j : ℕ} (h : i ≠ j) (q : ℚ) :
    read (s.putRat j q) i = read s i := by simp [read, Store.putRat,h]

@[simp] private theorem read_pos_other (s : Store) {i j : ℕ} (h : i ≠ j) (p : ℕ) :
    read (pos s j p) i = read s i := by simp [read,pos,h]

@[simp] private theorem read_flag (s : Store) (v : Bool) (j : ℕ) :
    read (flag s v) j = read s j := rfl

@[simp] private theorem pos_readpos (s : Store) (j p : ℕ) : ((pos s j p).rat j).pos = p := by
  simp [pos]

theorem Run.widen {B C T p s z} (h : Run B T p s z) (le : B ≤ C) : Run C T p s z := by
  intro f
  obtain ⟨t,r,n,q,w⟩ := h f
  exact ⟨t,r,n,q,fun v hv => (w v hv).trans le⟩

@[simp] theorem free_skip : OracleFree .skip := trivial
@[simp] theorem free_seq {a b} : OracleFree (.seq a b) ↔ OracleFree a ∧ OracleFree b := Iff.rfl

end Machine

namespace Uniform

open Machine

/-- Polynomial budgets constructed from constants, the input argument, addition and multiplication. -/
inductive Rate
  | arg | const (c : ℕ) | plus (a b : Rate) | times (a b : Rate)

instance : Add Rate := ⟨.plus⟩
instance : Mul Rate := ⟨.times⟩
instance (n : ℕ) : OfNat Rate n := ⟨.const n⟩

@[simp] def Rate.eval : Rate → ℕ → ℕ
  | .arg,u => u
  | .const c,_ => c
  | .plus a b,u => a.eval u + b.eval u
  | .times a b,u => a.eval u * b.eval u

@[simp] theorem Rate.eval_num (n u : ℕ) : (OfNat.ofNat n : Rate).eval u = n := rfl
@[simp] theorem Rate.eval_add (a b : Rate) (u) : (a+b).eval u = a.eval u+b.eval u := rfl
@[simp] theorem Rate.eval_mul (a b : Rate) (u) : (a*b).eval u = a.eval u*b.eval u := rfl

theorem Rate.mono (p : Rate) : Monotone p.eval := by
  induction p with
  | arg => exact monotone_id
  | const => exact monotone_const
  | plus a b ha hb => exact fun _ _ h => Nat.add_le_add (ha h) (hb h)
  | times a b ha hb => exact fun _ _ h => Nat.mul_le_mul (ha h) (hb h)

theorem Rate.majorant (p : Rate) : ∃ c d : ℕ, ∀ u : ℕ, p.eval u ≤ c * (u+1)^d := by
  induction p with
  | arg => exact ⟨1,1,fun u => by simp⟩
  | const c => exact ⟨c,0,fun _ => by simp⟩
  | plus a b ha hb =>
    obtain ⟨c,d,h⟩ := ha
    obtain ⟨e,f,g⟩ := hb
    refine ⟨c+e,d+f,fun u => ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add ((h u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
      ((g u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
  | times a b ha hb =>
    obtain ⟨c,d,h⟩ := ha
    obtain ⟨e,f,g⟩ := hb
    exact ⟨c*e,d+f,fun u => by simpa only [Rate.eval,Nat.pow_add,mul_mul_mul_comm] using
      (Nat.mul_le_mul (h u) (g u))⟩

end Uniform

end GroupOptimization.RationalSolve
