import GroupOptimization.Computation.IntArithProgram
import GroupOptimization.LinearAlgebra.ArithmeticAlgorithms

namespace GroupOptimization.TapeData

open RationalTape
open RationalSolve (OracleFree)
open RationalSolve.Machine (Run flag pos move bmove shift run_lit run_field run_copy run_test
  run_move run_bread run_bmove)

/-! Indexed tape access and counted loops follow RationalSolve's finite programs. The first five tapes
are graph-visible, and every indexing counter uses its binary width in the size bound. -/

private theorem shift_iter (d : Dir) (p k : ℕ) : shift d (shift d p 1) k = shift d p (k+1) := by
  cases d <;> simp [shift] <;> omega

private theorem store_ext {s z : Store} (hr : ∀ i, s.rat i = z.rat i)
    (hb : s.bit = z.bit) (hf : s.flag = z.flag) (hq : s.queryRev = z.queryRev)
    (ht : s.tagRev = z.tagRev) (ho : s.outputRev = z.outputRev) : s = z := by
  cases s; cases z
  simp_all
  exact funext hr

private theorem pos_put_swap (s : Store) {i j : ℕ} (h : i ≠ j) (p : ℕ) (q : ℚ) :
    pos (s.putRat j q) i p = (pos s i p).putRat j q := by
  refine store_ext ?_ rfl rfl rfl rfl rfl
  intro t
  by_cases ht : t = i <;> by_cases ht' : t = j <;>
    simp_all [pos, Store.putRat, Function.update_apply]

@[simp] private theorem put_put (s : Store) (j : ℕ) (q r : ℚ) :
    (s.putRat j q).putRat j r = s.putRat j r := by
  refine store_ext ?_ rfl rfl rfl rfl rfl
  intro t
  by_cases ht : t = j <;> simp [ht, Store.putRat,Tape.write]

@[simp] private theorem pos_flag (s : Store) (j p : ℕ) (v : Bool) :
    pos (flag s v) j p = flag (pos s j p) v := rfl

@[simp] private theorem put_flag (s : Store) (j : ℕ) (v : Bool) (q : ℚ) :
    (flag s v).putRat j q = flag (s.putRat j q) v := rfl

@[simp] private theorem flag_flag (s : Store) (v w : Bool) :
    flag (flag s v) w = flag s w := rfl

@[simp] private theorem read_flag (s : Store) (v : Bool) (j : ℕ) :
    RationalSolve.Machine.read (flag s v) j = RationalSolve.Machine.read s j := rfl

private theorem move_eq (s : Store) (j : ℕ) (d : Dir) :
    move s j d = pos s j (shift d (s.rat j).pos 1) := by cases d <;> rfl

theorem natSize (k : ℕ) : ratSize (k : ℚ) = k.size + 2 := by
  simp [ratSize, Nat.add_comm, Nat.add_left_comm]

private abbrev zeroReg : ℕ := 5
private abbrev oneReg : ℕ := 6
private abbrev countReg : ℕ := 7

private def testCount : Program := .op (.compare .lt zeroReg countReg)

private def walkBody (t : ℕ) (d : Dir) : Program :=
  .seq (.op (.ratMove t d)) (.seq (.op (.field .sub countReg countReg oneReg)) testCount)

private def walk (t : ℕ) (d : Dir) (addr : ℕ) : Program :=
  .seq (.op (.copy countReg addr)) (.seq testCount (.loop (walkBody t d)))

private def walkEnd (s : Store) (t : ℕ) (d : Dir) (k : ℕ) :=
  flag ((pos s t (shift d (s.rat t).pos k)).putRat countReg 0) false

private theorem loopWalk {B t} (ht : 7 < t ∨ t < 5) (d : Dir) (s : Store) (k : ℕ)
    (hz : RationalSolve.Machine.read s zeroReg = 0) (ho : RationalSolve.Machine.read s oneReg = 1) (hB : k.size + 2 ≤ B) :
    let start := flag (s.putRat countReg (k : ℚ)) (decide (0<k))
    Run B (6*k+1) (.loop (walkBody t d)) start (walkEnd s t d k) := by
  have ht4 : t ≠ countReg := by unfold countReg; omega
  have ht2 : zeroReg ≠ t := by unfold zeroReg; omega
  have ht3 : oneReg ≠ t := by unfold oneReg; omega
  induction k generalizing s with
  | zero =>
    have h := Run.stop (B := B) (p := walkBody t d)
      (s := flag (s.putRat countReg 0) false) rfl
    cases d <;> simpa [walkEnd, shift] using h
  | succ k ih =>
    let start := flag (s.putRat countReg ((k+1 : ℕ) : ℚ)) true
    let s' := pos s t (shift d (s.rat t).pos 1)
    let moved := move start t d
    have hm : moved = flag (s'.putRat countReg ((k+1 : ℕ) : ℚ)) true := by
      have hp : (start.rat t).pos = (s.rat t).pos := by simp [start,flag,Store.putRat,ht4]
      simp only [moved,move_eq,hp,start,pos_flag,pos_put_swap _ ht4,s']
    have hc : FieldOp.sub.value (RationalSolve.Machine.read moved countReg) (RationalSolve.Machine.read moved oneReg) = (k : ℚ) := by
      simp [hm, FieldOp.value, show oneReg ≠ countReg by decide, s', ht3, ho]
    have hf := run_field (B := B) moved countReg countReg oneReg .sub (by simp)
      (hc ▸ (natSize k).le.trans (by have := show k.size ≤ (k+1).size from Nat.size_le_size (Nat.le_succ k); omega))
    rw [hc] at hf
    have hcmp : Test.lt.value (RationalSolve.Machine.read (moved.putRat countReg k) zeroReg)
        (RationalSolve.Machine.read (moved.putRat countReg k) countReg) = decide (0 < k) := by
      simp [hm, Test.value, show zeroReg ≠ countReg by decide, s', ht2,hz]
    have htest := run_test (B := B) (moved.putRat countReg k) zeroReg countReg .lt
    rw [hcmp] at htest
    have hbody := (run_move (B := B) start t d).seq (hf.seq htest)
    change Run B 5 (walkBody t d) start (flag (moved.putRat countReg k) (decide (0<k))) at hbody
    rw [hm] at hbody
    simp only [put_flag, put_put, flag_flag] at hbody
    have hr := ih s' (by simpa [s',ht2] using hz) (by simpa [s',ht3] using ho) (by have := show k.size ≤ (k+1).size from Nat.size_le_size (Nat.le_succ k); omega)
    have he : walkEnd s' t d k = walkEnd s t d (k+1) := by
      simp [walkEnd,s',shift_iter]
    rw [he] at hr
    exact (Run.iter (s := start) rfl hbody hr).mono (by omega)

private theorem run_walk {B t a} (ht : 7 < t ∨ t < 5) (d : Dir) (s : Store) (k : ℕ)
    (ha : RationalSolve.Machine.read s a = (k : ℚ)) (hz : RationalSolve.Machine.read s zeroReg = 0) (ho : RationalSolve.Machine.read s oneReg = 1)
    (hB : k.size + 2 ≤ B) : Run B (6*k+5) (walk t d a) s (walkEnd s t d k) := by
  have h1 := run_copy (B := B) s countReg a (ha ▸ (natSize k).le.trans hB)
  rw [ha] at h1
  have h2 := run_test (B := B) (s.putRat countReg k) zeroReg countReg .lt
  have htst : Test.lt.value (RationalSolve.Machine.read (s.putRat countReg k) zeroReg) (RationalSolve.Machine.read (s.putRat countReg k) countReg)
      = decide (0 < k) := by simp [Test.value, show zeroReg ≠ countReg by decide, hz]
  rw [htst] at h2
  exact (h1.seq (h2.seq (loopWalk ht d s k hz ho hB))).mono (by omega)

/-- Tapes zero through four retain the original graph data and visible flow. -/
def bank (j : ℕ) := if j < 5 then j else j + 3

private theorem bank_inj : Function.Injective bank := by
  intro i j he
  simp only [bank] at he
  split at he <;> split at he <;> omega

private theorem bank_range (j) : 7 < bank j ∨ bank j < 5 := by
  unfold bank; split <;> omega

@[simp] private theorem bank_eq {i j} : bank i = bank j ↔ i=j := bank_inj.eq_iff

private theorem bank_ne_count (j) : bank j ≠ countReg := by have := bank_range j; unfold countReg; omega
private theorem bank_ne_zero (j) : bank j ≠ zeroReg := by have := bank_range j; unfold zeroReg; omega
private theorem bank_ne_one (j) : bank j ≠ oneReg := by have := bank_range j; unfold oneReg; omega

/-- The abstract tape model used between operations. All data heads are at the origin. -/
structure Data where
  mem : ℕ → ℕ → ℚ
  out : List ℚ
  tags : Word

def Data.write (v : Data) (j p : ℕ) (q : ℚ) : Data :=
  {v with mem := Function.update v.mem j (Function.update (v.mem j) p q)}

structure Represents (v : Data) (s : Store) : Prop where
  tape (j) : s.rat (bank j) = ⟨0, v.mem j⟩
  zero : RationalSolve.Machine.read s zeroReg = 0
  one : RationalSolve.Machine.read s oneReg = 1
  output : s.outputRev = v.out
  tag : s.tagRev = v.tags

private theorem Represents.read {v s} (h : Represents v s) (j) : RationalSolve.Machine.read s (bank j) = v.mem j 0 := by
  simp [RationalSolve.Machine.read,h.tape,Tape.read]

private theorem Represents.write {v s} (h : Represents v s) (j q) :
    Represents (v.write j 0 q) (s.putRat (bank j) q) := by
  constructor
  · intro i
    by_cases e : i = j
    · subst i; simp [Store.putRat,h.tape,Tape.write,Data.write]
    · simp [Store.putRat,Data.write,e,h.tape]
  · simpa [(bank_ne_zero j).symm] using h.zero
  · simpa [(bank_ne_one j).symm] using h.one
  · exact h.output
  · exact h.tag

private theorem Represents.flag {v s} (h : Represents v s) (b) : Represents v (flag s b) :=
  ⟨h.tape,h.zero,h.one,h.output,h.tag⟩

/-- Up to an administrative flag, the program implements the transition from v to w. -/
def Realizes (B T : ℕ) (p : Program) (v w : Data) :=
  ∀ s : Store, Represents v s → ∃ z, Run B T p s z ∧ Represents w z

theorem Realizes.mono {B n m p v w} (h : Realizes B n p v w) (hle : n ≤ m) :
    Realizes B m p v w := by
  intro s hs
  obtain ⟨z,r,hz⟩ := h s hs
  exact ⟨z,r.mono hle,hz⟩

theorem Realizes.seq {B n m p q v u w} (h : Realizes B n p v u) (g : Realizes B m q u w) :
    Realizes B (1+n+m) (.seq p q) v w := by
  intro s hs
  obtain ⟨a,r,ha⟩ := h s hs
  obtain ⟨z,r',hz⟩ := g a ha
  exact ⟨z,r.seq r',hz⟩

def lit (j : ℕ) (v : Literal) : Program := .op (.literal (bank j) v)
def cp (j k : ℕ) : Program := .op (.copy (bank j) (bank k))
def arith (op : FieldOp) (j k l : ℕ) : Program := .op (.field op (bank j) (bank k) (bank l))
def iteCode (op : Test) (j k : ℕ) (p q : Program) : Program :=
  .seq (.op (.compare op (bank j) (bank k))) (.branch p q)

theorem realizes_lit {B} (v : Data) (j) (a : Literal) (hb : ratSize a.value ≤ B) :
    Realizes B 1 (lit j a) v (v.write j 0 a.value) := fun s h =>
  ⟨_, run_lit s _ hb, h.write _ _⟩

theorem realizes_cp {B} (v : Data) (j k) (hb : ratSize (v.mem k 0) ≤ B) :
    Realizes B 1 (cp j k) v (v.write j 0 (v.mem k 0)) := by
  intro s h
  have run := run_copy (B := B) s (bank j) (bank k) (h.read k ▸ hb)
  rw [h.read] at run
  exact ⟨_,run,h.write _ _⟩

theorem realizes_arith {B} (v : Data) (op : FieldOp) (j k l : ℕ)
    (hnz : op = .div → v.mem l 0 ≠ 0) (hb : ratSize (op.value (v.mem k 0) (v.mem l 0)) ≤ B) :
    Realizes B 1 (arith op j k l) v (v.write j 0 (op.value (v.mem k 0) (v.mem l 0))) := by
  intro s h
  have run := run_field (B := B) s (bank j) (bank k) (bank l) op
    (by simpa only [h.read] using hnz) (by simpa only [h.read] using hb)
  simp only [h.read] at run
  exact ⟨_,run,h.write _ _⟩

theorem realizes_if {B n v w op j k p q}
    (r : Realizes B n (if op.value (v.mem j 0) (v.mem k 0) then p else q) v w) :
    Realizes B (n+3) (iteCode op j k p q) v w := by
  intro s h
  let b := op.value (v.mem j 0) (v.mem k 0)
  have r1 := run_test (B := B) s (bank j) (bank k) op
  rw [h.read,h.read] at r1
  obtain ⟨z,r2,hz⟩ := r (flag s b) (h.flag b)
  exact ⟨z,(r1.seq (Run.branch (s := flag s b) r2)).mono (by omega),hz⟩

/-- Indexed transfer. The address and the scalar source or destination are in distinct
registers from the array. Both walks restore the array head after the transfer. -/
def transfer (load : Bool) (array address scalar : ℕ) : Program :=
  .seq (walk (bank array) .right (bank address))
    (.seq (if load then cp scalar array else cp array scalar)
      (walk (bank array) .left (bank address)))

theorem realizes_transfer {B} (v : Data) (load : Bool) (a addr reg k : ℕ)
    (ha : a ≠ addr) (hr : a ≠ reg) (hdr : addr ≠ reg)
    (hk : v.mem addr 0 = (k : ℚ)) (hkB : k.size + 2 ≤ B)
    (hB : ratSize (if load then v.mem a k else v.mem reg 0) ≤ B) :
    Realizes B (12*k+13) (transfer load a addr reg) v
      (if load then v.write reg 0 (v.mem a k) else v.write a k (v.mem reg 0)) := by
  intro s h
  let z := walkEnd s (bank a) .right k
  have h1 := run_walk (bank_range a) .right s k ((h.read addr).trans hk) h.zero h.one hkB
  have tapeA : z.rat (bank a) = ⟨k,v.mem a⟩ := by
    simp [z,walkEnd,flag,Store.putRat,bank_ne_count,pos,h.tape,shift]
  have tapeO (j : ℕ) (hj : j ≠ a) : z.rat (bank j) = ⟨0,v.mem j⟩ := by
    simp [z,walkEnd,flag,Store.putRat,bank_ne_count,pos,hj,h.tape]
  have hz : RationalSolve.Machine.read z zeroReg = 0 := by
    simpa [z,walkEnd,(bank_ne_zero a).symm,show zeroReg ≠ countReg by decide] using h.zero
  have ho : RationalSolve.Machine.read z oneReg = 1 := by
    simpa [z,walkEnd,(bank_ne_one a).symm,show oneReg ≠ countReg by decide] using h.one
  have haddr : RationalSolve.Machine.read z (bank addr) = (k : ℚ) := by simp [RationalSolve.Machine.read,tapeO addr ha.symm,Tape.read,hk]
  have rA : RationalSolve.Machine.read z (bank a) = v.mem a k := by simp [RationalSolve.Machine.read,tapeA,Tape.read]
  have rR : RationalSolve.Machine.read z (bank reg) = v.mem reg 0 := by simp [RationalSolve.Machine.read,tapeO reg hr.symm,Tape.read]
  cases load <;> simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
  case false =>
    let u := z.putRat (bank a) (v.mem reg 0)
    have r2 := run_copy (B := B) z (bank a) (bank reg) (rR ▸ hB)
    rw [rR] at r2
    have r3 := run_walk (a := bank addr) (bank_range a) .left u k (by simpa [u,ha.symm] using haddr)
      (by simpa [u,(bank_ne_zero a).symm] using hz) (by simpa [u,(bank_ne_one a).symm] using ho) hkB
    refine ⟨_,(h1.seq (r2.seq r3)).mono (m := 12*k+13) (by omega),?_⟩
    constructor
    · intro j
      by_cases e : j=a
      · subst j
        simp [walkEnd,shift,u,flag,Store.putRat,bank_ne_count,pos,tapeA,Tape.write,Data.write]
      · simp [walkEnd,flag,Store.putRat,bank_ne_count,pos,u,e,tapeO j e,Data.write]
    · simpa [walkEnd,u,(bank_ne_zero a).symm,show zeroReg ≠ countReg by decide] using hz
    · simpa [walkEnd,u,(bank_ne_one a).symm,show oneReg ≠ countReg by decide] using ho
    · exact h.output
    · exact h.tag
  case true =>
    let u := z.putRat (bank reg) (v.mem a k)
    have r2 := run_copy (B := B) z (bank reg) (bank a) (rA ▸ hB)
    rw [rA] at r2
    have r3 := run_walk (a := bank addr) (bank_range a) .left u k (by simpa [u,hdr] using haddr)
      (by simpa [u,(bank_ne_zero reg).symm] using hz) (by simpa [u,(bank_ne_one reg).symm] using ho) hkB
    refine ⟨_,(h1.seq (r2.seq r3)).mono (m := 12*k+13) (by omega),?_⟩
    constructor
    · intro j
      by_cases e : j=a
      · subst j
        simp [walkEnd,shift,u,flag,Store.putRat,bank_ne_count,pos,tapeA,hr,Data.write]
      · by_cases eq : j=reg
        · subst j
          simp [walkEnd,u,flag,Store.putRat,bank_ne_count,pos,tapeO reg hr.symm,hr.symm,
            Tape.write,Data.write]
        · simp [walkEnd,u,flag,Store.putRat,bank_ne_count,pos,tapeO j e,e,eq,Data.write]
    · simpa [walkEnd,u,(bank_ne_zero a).symm,(bank_ne_zero reg).symm,
        show zeroReg ≠ countReg by decide] using hz
    · simpa [walkEnd,u,(bank_ne_one a).symm,(bank_ne_one reg).symm,
        show oneReg ≠ countReg by decide] using ho
    · exact h.output
    · exact h.tag

@[simp] theorem Data.write_self (v : Data) (j p q) : (v.write j p q).mem j p = q := by
  simp [Data.write]
@[simp] theorem Data.write_other (v : Data) {j l} (h : l ≠ j) (p q) :
    (v.write j p q).mem l = v.mem l := by simp [Data.write,h]
@[simp] theorem Data.write_at_other (v : Data) (j) {p t} (h : t ≠ p) (q) :
    (v.write j p q).mem j t = v.mem j t := by simp [Data.write,h]
@[simp] theorem Data.write_tags (v : Data) (j p q) : (v.write j p q).tags = v.tags := rfl
@[simp] theorem Data.write_out (v : Data) (j p q) : (v.write j p q).out = v.out := rfl

private def guard (j n : ℕ) : Program := .op (.compare .lt (bank j) (bank n))

private def inc (j : ℕ) : Program := .op (.field .add (bank j) (bank j) oneReg)

private def forBody (j n : ℕ) (p : Program) := Code.seq p (.seq (inc j) (guard j n))

def forCode (j n : ℕ) (p : Program) : Program :=
  .seq (lit j .zero) (.seq (guard j n) (.loop (forBody j n p)))

private theorem inc_spec {B : ℕ} (v : Data) (j i : ℕ) (hi : v.mem j 0 = (i : ℚ))
    (hB : (i+1).size + 2 ≤ B) : Realizes B 1 (inc j) v (v.write j 0 ((i+1 : ℕ) : ℚ)) := by
  intro s h
  have eq : FieldOp.add.value (RationalSolve.Machine.read s (bank j)) (RationalSolve.Machine.read s oneReg) = ((i+1 : ℕ) : ℚ) := by
    simp [FieldOp.value,h.read,h.one,hi]
  have r := run_field (B := B) s (bank j) (bank j) oneReg .add (by simp)
    (eq ▸ (natSize (i+1)).le.trans hB)
  rw [eq] at r
  exact ⟨_,r,h.write _ _⟩

private theorem guard_spec {B v s} (h : Represents v s) (j n i k : ℕ)
    (hi : v.mem j 0 = (i : ℚ)) (hn : v.mem n 0 = (k : ℚ)) :
    Run B 1 (guard j n) s (flag s (decide (i < k))) := by
  have eq : Test.lt.value (RationalSolve.Machine.read s (bank j)) (RationalSolve.Machine.read s (bank n)) = decide (i<k) := by
    simp [Test.value,h.read,hi,hn]
  simpa only [eq,guard,flag] using run_test (B := B) s (bank j) (bank n) .lt

/-- A counted dimension loop, including its counter initialization, tests, additions,
and loop transitions. The invariant can describe every incomplete array. -/
theorem realizes_for {B T j n k : ℕ} {p : Program} {v : Data} (I : ℕ → Data → Prop)
    (hjn : j ≠ n) (hn : v.mem n 0 = (k : ℚ)) (hB : k.size + 2 ≤ B)
    (hi : I 0 (v.write j 0 0))
    (body : ∀ i < k, ∀ u, I i u → u.mem j 0 = (i : ℚ) → u.mem n 0 = (k : ℚ) →
      ∃ w, Realizes B T p u w ∧ w.mem j 0 = (i : ℚ) ∧ w.mem n 0 = (k : ℚ) ∧
        I (i+1) (w.write j 0 ((i+1 : ℕ) : ℚ))) :
    ∃ w, Realizes B (5+(T+6)*k) (forCode j n p) v w ∧ I k w := by
  have aux (r i : ℕ) (hr : i+r=k) (u : Data) (hu : I i u)
      (hu1 : u.mem j 0 = (i : ℚ)) (hu2 : u.mem n 0 = (k : ℚ)) :
      ∃ w, I k w ∧ ∀ s, Represents u s → s.flag = decide (i<k) →
        ∃ z, Run B (1+(T+6)*r) (.loop (forBody j n p)) s z ∧ Represents w z := by
    induction r generalizing i u with
    | zero =>
      have e : i=k := by omega
      subst i
      exact ⟨u,hu,fun s h hf => ⟨s,by simpa using (Run.stop (B := B)
        (p := forBody j n p) (by simpa using hf)),h⟩⟩
    | succ r ih =>
      have hik : i<k := by omega
      obtain ⟨w,rw',wj,wn,hI⟩ := body i hik u hu hu1 hu2
      let u' := w.write j 0 ((i+1 : ℕ) : ℚ)
      have un : u'.mem n 0 = (k : ℚ) := by simpa [u',hjn.symm] using wn
      obtain ⟨w',hw',cont⟩ := ih (i+1) (by omega) u' hI (by simp [u']) un
      refine ⟨w',hw',fun s hs hf => ?_⟩
      obtain ⟨z₁,r₁,h₁⟩ := rw' s hs
      obtain ⟨z₂,r₂,h₂⟩ := inc_spec w j i wj (by have := show (i+1).size ≤ k.size from Nat.size_le_size hik; omega : (i+1).size + 2 ≤ B) z₁ h₁
      have test := guard_spec (B := B) h₂ j n (i+1) k (by simp) un
      obtain ⟨z₃,r₃,h₃⟩ := cont _ (h₂.flag _) rfl
      refine ⟨z₃,(Run.iter (by simpa [hik] using hf) (r₁.seq (r₂.seq test)) r₃).mono ?_,h₃⟩
      rw [Nat.mul_succ]
      omega
  let u := v.write j 0 0
  have un : u.mem n 0 = (k : ℚ) := by simpa [u,hjn.symm] using hn
  obtain ⟨w,hw,cont⟩ := aux k 0 (by simp) u hi (by simp [u]) un
  refine ⟨w,fun s hs => ?_,hw⟩
  obtain ⟨z₁,r₁,h₁⟩ := realizes_lit (B := B) v j .zero (by simpa [Literal.value] using
    (show 2 ≤ B by omega)) s hs
  have test := guard_spec (B := B) h₁ j n 0 k (by simp [Literal.value]) un
  obtain ⟨z₂,r₂,h₂⟩ := cont _ (h₁.flag _) rfl
  exact ⟨z₂,(r₁.seq (test.seq r₂)).mono (by omega),h₂⟩

theorem Realizes.weaken {B B' T T' p v w} (h : Realizes B T p v w)
    (hs : B ≤ B') (ht : T ≤ T') : Realizes B' T' p v w := by
  intro s hvs
  obtain ⟨z,r,hz⟩ := h s hvs
  exact ⟨z,(r.widen hs).mono ht,hz⟩

theorem realizes_skip {B} (v : Data) : Realizes B 1 .skip v v :=
  fun s h => ⟨s,Run.skip _ _,h⟩

@[simp] theorem free_seq {a b} : OracleFree (.seq a b) ↔ OracleFree a ∧ OracleFree b := Iff.rfl
@[simp] theorem free_lit (j v) : OracleFree (lit j v) := rfl
@[simp] theorem free_cp (j k) : OracleFree (cp j k) := rfl
@[simp] theorem free_arith (op j k l) : OracleFree (arith op j k l) := rfl
@[simp] theorem free_if (op j k p q) : OracleFree (iteCode op j k p q) ↔ OracleFree p ∧ OracleFree q :=
  ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
@[simp] theorem free_transfer (load a addr reg) : OracleFree (transfer load a addr reg) := by
  cases load <;> repeat constructor
@[simp] theorem free_for (j n p) : OracleFree (forCode j n p) ↔ OracleFree p :=
  ⟨fun h => h.2.2.1, fun h => ⟨rfl,rfl,h,rfl,rfl⟩⟩

private theorem Data.double_write (v : Data) (r i q q') :
    (v.write r i q).write r i q' = v.write r i q' := by
  cases v; simp [Data.write]

private theorem Data.same_write (v : Data) (j i) : v.write j i (v.mem j i) = v := by
  cases v; simp [Data.write]

private def readDimBody (j bt : ℕ) : Program :=
  .seq (inc j) (.seq (.op (.bitMove bt .right)) (.op (.bitRead bt)))

def readDim (j bt : ℕ) : Program :=
  .seq (lit j .zero) (.seq (.op (.bitRead bt)) (.loop (readDimBody j bt)))

private theorem dimLoop {B} (j bt : ℕ) (i k : ℕ) (v : Data) (s : Store)
    (hs : Represents v s) (hi : v.mem j 0 = (i : ℚ)) (hf : s.flag = decide (0<k))
    (ht : ∀ a, (s.bit bt).cell ((s.bit bt).pos+a) = decide (a<k)) (hb : (i+k).size+2 ≤ B) :
    ∃ z, Run B (6*k+1) (.loop (readDimBody j bt)) s z ∧
      Represents (v.write j 0 ((i+k : ℕ) : ℚ)) z ∧ ∀ l ≠ bt, z.bit l = s.bit l := by
  induction k generalizing i v s with
  | zero =>
    refine ⟨s,by simpa using Run.stop (p := readDimBody j bt) (B := B) (by simpa using hf),?_,fun _ _ => rfl⟩
    simpa only [Nat.add_zero,← hi,Data.same_write] using hs
  | succ k ih =>
    have e : FieldOp.add.value (RationalSolve.Machine.read s (bank j)) (RationalSolve.Machine.read s oneReg) = ((i+1 : ℕ) : ℚ) := by
      simp [FieldOp.value,hs.read,hs.one,hi]
    have r1 := run_field (B := B) s (bank j) (bank j) oneReg .add (by simp)
      (e ▸ (natSize _).le.trans (by
        have hle : (i+1).size ≤ (i+(k+1)).size := Nat.size_le_size (by omega)
        omega))
    rw [e] at r1
    let s' := s.putRat (bank j) ((i+1 : ℕ) : ℚ)
    let u := bmove s' bt .right
    let a := flag u (u.bit bt).read
    let v' := v.write j 0 ((i+1 : ℕ) : ℚ)
    have ha : Represents v' a := by
      have h := hs.write j ((i+1 : ℕ) : ℚ)
      exact ⟨h.tape,h.zero,h.one,h.output,h.tag⟩
    have ht' (t) : (a.bit bt).cell ((a.bit bt).pos+t) = decide (t<k) := by
      have h := ht (t+1)
      simpa [a,u,s',bmove,flag,Store.putRat,Tape.move,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    have hf' : a.flag = decide (0<k) := by simpa [a,flag,Tape.read] using ht' 0
    obtain ⟨z,rz,hz,bz⟩ := ih (i+1) v' a ha (by simp [v']) hf' ht' (by simpa only [Nat.add_right_comm i 1 k, Nat.add_assoc] using hb)
    have body := r1.seq ((run_bmove (B := B) s' bt .right).seq (run_bread (B := B) u bt))
    refine ⟨z,(Run.iter (by simpa using hf) body rz).mono (by omega),?_,?_⟩
    · simpa [v',Data.double_write,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz
    · intro l hl
      simpa [a,u,s',flag,bmove,hl,Store.putRat] using bz l hl

theorem readDim_spec {B} (j bt k : ℕ) (v : Data) (s : Store) (hs : Represents v s)
    (ht : ∀ a, (s.bit bt).cell ((s.bit bt).pos+a) = decide (a<k)) (hb : k.size+2 ≤ B) :
    ∃ z, Run B (6*k+5) (readDim j bt) s z ∧ Represents (v.write j 0 (k : ℚ)) z ∧
      ∀ l ≠ bt, z.bit l = s.bit l := by
  let u := s.putRat (bank j) 0
  let a := flag u (u.bit bt).read
  have r1 := run_lit (v := .zero) (B := B) s (bank j) (by change ratSize 0 ≤ B; rw [ratSize_zero]; omega)
  obtain ⟨z,r,h,hbits⟩ := dimLoop (B := B) j bt 0 k (v.write j 0 0) a ((hs.write _ _).flag _)
    (by simp) (by simpa [a,u,flag,Tape.read,Store.putRat] using ht 0) ht (by simpa using hb)
  refine ⟨z,(r1.seq ((run_bread u bt).seq r)).mono (by omega),?_,hbits⟩
  simpa only [Nat.zero_add,Data.double_write] using h

namespace Uniform

open RationalSolve.Uniform (Rate)

inductive Axis | row | col | unit | fields deriving DecidableEq

/-- Evaluation for cell sizes. Multiplication of two work bounds contributes only a
linear function of the input width, with coefficients fixed by the program. -/
@[simp] def width : Rate → ℕ → ℕ
  | .arg, w => w
  | .const c, _ => c
  | .plus a b, w => width a w + width b w
  | .times a b, w => a.eval 1 * width b w + b.eval 1 * width a w

@[simp] theorem width_num (n w : ℕ) : width (OfNat.ofNat n) w = n := rfl
@[simp] theorem width_add (a b : Rate) (w) : width (a+b) w = width a w + width b w := rfl
@[simp] theorem width_mul (a b : Rate) (w) : width (a*b) w =
    a.eval 1 * width b w + b.eval 1 * width a w := rfl

theorem width_bound (r : Rate) : ∃ c : ℕ, ∀ w, width r w ≤ c*(w+1) := by
  induction r with
  | arg => exact ⟨1, fun w => by simp⟩
  | const c => exact ⟨c, fun w => by simp [Nat.mul_add]⟩
  | plus a b ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    exact ⟨c+d, fun w => by simpa [Nat.add_mul] using Nat.add_le_add (hc w) (hd w)⟩
  | times a b ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    exact ⟨a.eval 1*d+b.eval 1*c, fun w => by
      simpa only [width, Nat.add_mul, Nat.mul_assoc] using
        Nat.add_le_add (Nat.mul_le_mul_left _ (hd w)) (Nat.mul_le_mul_left _ (hc w))⟩

structure Params where
  rows : ℕ
  cols : ℕ
  bits : ℕ

abbrev Params.dim (d : Params) : Axis → ℕ
  | .row => d.rows
  | .col => d.cols
  | .unit => 1
  | .fields => 4

def Params.time (d : Params) := d.rows+d.cols+4
def Params.space (d : Params) := d.bits+(d.rows+d.cols+2).size+1

theorem Params.dim_time (d : Params) (a) : d.dim a ≤ d.time := by
  cases a <;> simp [Params.dim,Params.time] <;> omega

theorem Params.time_size (d : Params) : d.time.size ≤ d.space := by
  have h := Nat.size_add_le_max (d.rows+d.cols+2) 2
  have hh : (2 : ℕ).size ≤ (d.rows+d.cols+2).size := Nat.size_le_size (by omega)
  change (d.rows+d.cols+2+2).size ≤ d.bits+(d.rows+d.cols+2).size+1
  omega
theorem Params.dim_size (d : Params) (a : Axis) : (d.dim a).size ≤ d.space :=
  (Nat.size_le_size (d.dim_time a)).trans d.time_size

private theorem address_width (p : Params) {k : ℕ} (h : k ≤ p.time*p.time+p.time) :
    k.size ≤ 2*p.space+1 := by
  have h₁ := Nat.size_le_size h
  have h₂ := Nat.size_add_le_max (p.time*p.time) p.time
  have h₃ := Nat.size_mul_le p.time p.time
  have h₄ := p.time_size
  omega

/-- The three fixed logical registers containing row count, column count and one. -/
def dimReg : Axis → ℕ | .row => 5 | .col => 6 | .unit => 7 | .fields => 8

structure Frame (k : ℕ) (v w : Data) : Prop where
  mem : ∀ j < k, w.mem j = v.mem j
  out : (w.out, w.tags) = (v.out, v.tags)

theorem Frame.refl (k) (v) : Frame k v v := ⟨fun _ _ => rfl,rfl⟩
theorem Frame.trans {k v w z} (h : Frame k v w) (g : Frame k w z) : Frame k v z :=
  ⟨fun j hj => (g.mem j hj).trans (h.mem j hj),g.out.trans h.out⟩
theorem Frame.mono {k j v w} (h : Frame k v w) (hj : j ≤ k) : Frame j v w :=
  ⟨fun a ha => h.mem a (ha.trans_le hj),h.out⟩
theorem Frame.write (v : Data) {k j} (hj : k ≤ j) (p q) : Frame k v (v.write j p q) :=
  ⟨fun a ha => Data.write_other _ (by omega) _ _,rfl⟩

/-- An input context depends only on the registers below its limit. -/
structure Context (α : Type) where
  par : α → Params
  lim : ℕ
  know : α → Data → Prop
  keep : ∀ {x v w}, Frame lim v w → know x v → know x w
  dims : ∀ {x v}, know x v → ∀ a, v.mem (dimReg a) 0 = ((par x).dim a : ℚ)
  reserved : 9 ≤ lim

def Context.pull {α β} (G : Context α) (f : β → α) : Context β :=
  ⟨G.par ∘ f,G.lim,fun x => G.know (f x),G.keep,G.dims,G.reserved⟩

def Context.localize {α} (G : Context α) (r : ℕ) (P : α → (ℕ → ℚ) → Prop) : Context α where
  par := G.par
  lim := max G.lim (r+1)
  know x v := G.know x v ∧ P x (v.mem r)
  keep := fun h ⟨hg,hp⟩ => ⟨G.keep (h.mono (le_max_left ..)) hg,by
    rwa [h.mem r (by omega)]⟩
  dims := fun h => G.dims h.1
  reserved := G.reserved.trans (le_max_left ..)

abbrev Grid (p : Params) (a b : Axis) := Matrix (Fin (p.dim a)) (Fin (p.dim b)) ℚ
def scalar (q : ℚ) : Matrix (Fin 1) (Fin 1) ℚ := .of fun _ _ => q

def Stored {p a b} (f : Grid p a b) (mem : ℕ → ℚ) : Prop :=
  ∀ i j, mem (i.val * p.dim b + j.val) = f i j

/-- A fixed oracle-free computation can be placed above any protected prefix. Bounds
on work depend on dimensions. Bounds on writes and on individual result cells depend
on the dimensions and supplied entry-size parameter. -/
structure Evaluation {α : Type} (G : Context α) {a b : Axis}
    (f : (x : α) → Grid (G.par x) a b) (lo r : ℕ) (p : Program) (bound : Rate) : Prop where
  free : OracleFree p
  run : ∀ x v, G.know x v → ∃ w, Realizes (width bound (G.par x).space)
    (bound.eval (G.par x).time) p v w ∧ Frame lo v w ∧ Stored (f x) (w.mem r)

def Sized {α : Type} (G : Context α) {a b : Axis} (f : (x : α) → Grid (G.par x) a b) :=
  ∃ q : Rate, ∀ x i j, ratSize (f x i j) ≤ width q (G.par x).space

def Computes {α : Type} (G : Context α) {a b : Axis} (f : (x : α) → Grid (G.par x) a b) : Prop :=
  Sized G f ∧ ∀ lo ≥ G.lim, ∃ r p q, Evaluation G f lo r p q

theorem computes_read {α : Type} {G : Context α} {a b : Axis}
    {f : (x : α) → Grid (G.par x) a b} (size : Sized G f) (r : ℕ)
    (h : ∀ x v, G.know x v → Stored (f x) (v.mem r)) : Computes G f :=
  ⟨size,fun _lo _ => ⟨r,.skip,1,⟨trivial,fun x v hv => ⟨v,realizes_skip v,.refl ..,h x v hv⟩⟩⟩⟩

/-- Input substitution can add indices or previously computed read-only buffers. -/
theorem Computes.pull {α β} {G : Context α} {H : Context β} {a b : Axis}
    {f : (x : α) → Grid (G.par x) a b} (h : Computes G f) (g : β → α)
    (hp : H.par = G.par ∘ g) (hl : G.lim ≤ H.lim)
    (hk : ∀ x v, H.know x v → G.know (g x) v) :
    Computes H (fun x => (congrArg (fun p => Grid p a b) (congrFun hp x)).symm ▸ f (g x)) := by
  cases H with
  | mk par lim know keep dims reserved =>
    change par = G.par ∘ g at hp
    subst par
    obtain ⟨⟨q,hq⟩,comp⟩ := h
    refine ⟨⟨q,fun x => hq (g x)⟩,fun lo hlo => ?_⟩
    obtain ⟨r,p,bnd,free,run⟩ := comp lo (hl.trans hlo)
    exact ⟨r,p,bnd,free,fun x v hv => run (g x) v (hk x v hv)⟩

abbrev Scalar {α} (G : Context α) (f : α → ℚ) :=
  Computes (a := .unit) (b := .unit) G (fun x => scalar (f x))

@[simp] theorem stored_scalar {p : Params} (v : ℕ → ℚ) (q : ℚ) :
    Stored (p := p) (a := .unit) (b := .unit) (scalar q) v ↔ v 0 = q :=
  ⟨fun h => h 0 0,fun h i j => by fin_cases i; fin_cases j; exact h⟩

def Context.bind {α} (G : Context α) {a b} (f : (x : α) → Grid (G.par x) a b) (r : ℕ) :=
  G.localize r fun x mem => Stored (f x) mem

theorem Computes.in_bind {α} {G : Context α} {a b a' b'} {f : (x : α) → Grid (G.par x) a b}
    (h : Computes G f) (g : (x : α) → Grid (G.par x) a' b') (r : ℕ) : Computes (G.bind g r) f :=
  h.pull (H := G.bind g r) id rfl (le_max_left ..) (fun _ _ h => h.1)

theorem bind_computes {α} {G : Context α} {a b a' b'} {f : (x : α) → Grid (G.par x) a b}
    {g : (x : α) → Grid (G.par x) a' b'} (h : Computes G f)
    (body : ∀ r, Computes (G.bind f r) g) : Computes G g := by
  refine ⟨(body 0).1,fun lo hlo => ?_⟩
  obtain ⟨r,p,q,free,run⟩ := h.2 lo hlo
  let hi := max lo (r+1)
  obtain ⟨r',p',q',free',run'⟩ := (body r).2 hi (max_le_max_right _ hlo)
  refine ⟨r',.seq p p',1+q+q',free_seq.mpr ⟨free,free'⟩,fun x v hv => ?_⟩
  obtain ⟨w,rw',fr,st⟩ := run x v hv
  obtain ⟨z,rz,fz,sz⟩ := run' x w ⟨G.keep (fr.mono hlo) hv,st⟩
  let B := width (1+q+q') (G.par x).space
  have r₁ := rw'.weaken (B' := B) (by dsimp [B]; omega) le_rfl
  have r₂ := rz.weaken (B' := B) (by change width q' (G.par x).space ≤ B; dsimp [B]; omega) le_rfl
  exact ⟨z,r₁.seq r₂,fr.trans (fz.mono (le_max_left ..)),sz⟩

theorem scalar_const {α} (G : Context α) (a : Literal) : Scalar G (fun _ => a.value) := by
  have h (x : α) : ratSize a.value ≤ width (Rate.const (ratSize a.value+1)) (G.par x).space := by simp
  refine ⟨⟨_,fun x _ _ => h x⟩,fun lo _ => ⟨lo,lit lo a,.const (ratSize a.value+1),
    free_lit ..,fun x v _ => ?_⟩⟩
  exact ⟨_,(realizes_lit v lo a (h x)).mono (by simp),Frame.write _ le_rfl ..,
    (stored_scalar ..).mpr (by simp)⟩

private theorem ratSize_neg (a : ℚ) : ratSize (-a) = ratSize a := by simp [ratSize]

private theorem ratSize_sum₂ (a b : ℚ) : ratSize (a+b) ≤ 2*(ratSize a+ratSize b+6) := by
  let terms : List (ℚ × ℚ) := [(a,1),(b,1)]
  have h := RationalTape.sizeBounds.2.2 terms terms (List.Sublist.refl _)
  simp [terms,sumProducts] at h
  omega

theorem scalar_op {α} {G : Context α} (op : FieldOp) {f g : α → ℚ} (hf : Scalar G f)
    (hg : Scalar G g) (hn : ∀ x, op = .div → g x ≠ 0) : Scalar G (fun x => op.value (f x) (g x)) := by
  obtain ⟨p,hp⟩ := hf.1
  obtain ⟨q,hq⟩ := hg.1
  let bnd : Rate := 2*(p+q+6)+1
  have hsize (x : α) : ratSize (op.value (f x) (g x)) ≤ width bnd (G.par x).space := by
    have h₁ : ratSize (f x) ≤ width p (G.par x).space := hp x 0 0
    have h₂ : ratSize (g x) ≤ width q (G.par x).space := hq x 0 0
    cases op with
    | add => have := ratSize_sum₂ (f x) (g x); change ratSize (f x+g x) ≤ _; simp [bnd]; omega
    | sub =>
      have := ratSize_sum₂ (f x) (-g x)
      rw [ratSize_neg, ← sub_eq_add_neg] at this
      change ratSize (f x-g x) ≤ _; simp [bnd]; omega
    | mul => have := ratSize_mul (f x) (g x); change ratSize (f x*g x) ≤ _; simp [bnd]; omega
    | div =>
      have := ratSize_div (f x) (g x) (hn x rfl)
      change ratSize (f x/g x) ≤ _; simp [bnd]; omega
  apply bind_computes hf
  intro r
  apply bind_computes (hg.in_bind _ r)
  intro t
  refine ⟨⟨bnd,fun x _ _ => hsize x⟩,fun lo _ => ⟨lo,arith op lo r t,bnd,free_arith ..,fun x v hv => ?_⟩⟩
  have eqf := (stored_scalar ..).mp hv.1.2
  have eqg := (stored_scalar ..).mp hv.2
  have he := realizes_arith (B := width bnd (G.par x).space) v op lo r t
    (by simpa [eqg] using hn x) (by simpa [eqf,eqg] using hsize x)
  refine ⟨_,he.mono (by change 1 ≤ bnd.eval (G.par x).time; simp [bnd]),Frame.write _ le_rfl ..,
    (stored_scalar ..).mpr ?_⟩
  simp [eqf,eqg]

private def offset (r i j n : ℕ) : Program := .seq (arith .mul r i n) (arith .add r r j)

private theorem double_write (v : Data) (r i q q') :
    (v.write r i q).write r i q' = v.write r i q' := by
  cases v
  simp [Data.write]

/-- Construct a row-major address by two charged field operations. -/
private theorem offset_spec {B} (v : Data) (r i j n u w d : ℕ)
    (hr : j ≠ r) (hi : v.mem i 0 = (u : ℚ)) (hj : v.mem j 0 = (w : ℚ))
    (hn : v.mem n 0 = (d : ℚ)) (hb : (u*d+w).size+2 ≤ B) :
    Realizes B 3 (offset r i j n) v (v.write r 0 ((u*d+w : ℕ) : ℚ)) := by
  have e : FieldOp.mul.value (v.mem i 0) (v.mem n 0) = ((u*d : ℕ) : ℚ) := by simp [FieldOp.value,hi,hn]
  have m := realizes_arith (B := B) v .mul r i n (by simp)
    (e ▸ (natSize _).le.trans (by have := Nat.size_le_size (Nat.le_add_right (u*d) w); omega))
  rw [e] at m
  let v' := v.write r 0 ((u*d : ℕ) : ℚ)
  have g : FieldOp.add.value (v'.mem r 0) (v'.mem j 0) = ((u*d+w : ℕ) : ℚ) := by
    simp [v',FieldOp.value,hj,hr]
  have s := realizes_arith (B := B) v' .add r r j (by simp)
    (g ▸ (natSize _).le.trans hb)
  rw [g] at s
  simpa only [v',double_write,offset] using m.seq s

private theorem address_le {p : Params} {a b} (i : Fin (p.dim a)) (j : Fin (p.dim b)) :
    i.val*p.dim b+j.val ≤ p.time*p.time+p.time :=
  Nat.add_le_add (Nat.mul_le_mul (i.isLt.le.trans (p.dim_time a)) (p.dim_time b))
    (j.isLt.le.trans (p.dim_time b))

private def access (load : Bool) (arr r i j n addr : ℕ) : Program :=
  .seq (offset addr i j n) (transfer load arr addr r)

private theorem access_free (load arr r i j n addr) : OracleFree (access load arr r i j n addr) := by
  simp [access,offset]

private theorem access_spec {B} (v : Data) (load : Bool) (arr r i j n addr u w d : ℕ)
    (hja : j ≠ addr) (haa : arr ≠ addr) (har : arr ≠ r) (hra : r ≠ addr)
    (hi : v.mem i 0 = (u : ℚ)) (hj : v.mem j 0 = (w : ℚ)) (hn : v.mem n 0 = (d : ℚ))
    (hb : (u*d+w).size+2 ≤ B) (hs : ratSize (if load then v.mem arr (u*d+w) else v.mem r 0) ≤ B) :
    let v' := v.write addr 0 ((u*d+w : ℕ) : ℚ)
    Realizes B (17+12*(u*d+w)) (access load arr r i j n addr) v
      (if load then v'.write r 0 (v.mem arr (u*d+w)) else v'.write arr (u*d+w) (v.mem r 0)) := by
  let v' := v.write addr 0 ((u*d+w : ℕ) : ℚ)
  have h1 := offset_spec v addr i j n u w d hja hi hj hn hb
  have h2 := realizes_transfer (B := B) v' load arr addr r (u*d+w) haa har hra.symm
    (by simp [v']) hb (by simpa [v',haa,hra] using hs)
  simpa only [access,v',Data.write_other _ haa,Data.write_other _ hra] using
    (h1.seq h2).mono (m := 17+12*(u*d+w)) (by omega)

theorem computes_entry {α} {G : Context α} {a b} {F : (x : α) → Grid (G.par x) a b}
    {i : (x : α) → Fin ((G.par x).dim a)} {j : (x : α) → Fin ((G.par x).dim b)}
    (hF : Computes G F) (hi : Scalar G fun x => ((i x).val : ℚ))
    (hj : Scalar G fun x => ((j x).val : ℚ)) : Scalar G (fun x => F x (i x) (j x)) := by
  obtain ⟨q,hq⟩ := hF.1
  apply bind_computes hF
  intro arr
  apply bind_computes (hi.in_bind _ arr)
  intro ri
  apply bind_computes ((hj.in_bind _ arr).in_bind _ ri)
  intro rj
  let K : Rate := 20+12*(.arg*.arg+Rate.arg)+q
  refine ⟨⟨q,fun x _ _ => hq x (i x) (j x)⟩,fun lo hlo =>
    ⟨lo,access true arr lo ri rj (dimReg b) (lo+1),K,access_free ..,fun x v hv => ?_⟩⟩
  change max (max (max G.lim (arr+1)) (ri+1)) (rj+1) ≤ lo at hlo
  have ix := (stored_scalar ..).mp hv.1.2
  have jx := (stored_scalar ..).mp hv.2
  have st := hv.1.1.2 (i x) (j x)
  let p := G.par x
  let k := (i x).val*p.dim b+(j x).val
  change v.mem arr k = F x (i x) (j x) at st
  have hk : k ≤ p.time*p.time+p.time := address_le (i x) (j x)
  have hsp := address_width p hk
  have he := access_spec (B := width K p.space) v true arr lo ri rj (dimReg b) (lo+1)
    (i x).val (j x).val (p.dim b) (by omega) (by omega) (by omega) (by omega)
    ix jx (G.dims hv.1.1.1 b) (by change k.size+2 ≤ width K p.space; simp [K]; omega)
    (by change ratSize (v.mem arr k) ≤ _; rw [st]; exact (hq x _ _).trans (Nat.le_add_left ..))
  refine ⟨_,he.mono ?_,(Frame.write v (k := lo) (by omega : lo ≤ lo+1) ..).trans
    (Frame.write _ le_rfl ..),(stored_scalar ..).mpr (by simpa using st)⟩
  change 17+12*k ≤ K.eval p.time
  simp [K]; omega

theorem Frame.same_write {k v w} (h : Frame k v w) (r p q) :
    Frame k (v.write r p q) (w.write r p q) := by
  refine ⟨fun j hj => ?_,h.out⟩
  by_cases e : j=r
  · subst j
    simp [Data.write,h.mem r hj]
  · simp [Data.write,e,h.mem j hj]

structure Point {α} (G : Context α) (a b : Axis) where
  x : α
  i : Fin ((G.par x).dim a)
  j : Fin ((G.par x).dim b)

def pointed {α} (G : Context α) (a b : Axis) (ri rj : ℕ) : Context (Point G a b) :=
  ((G.pull Point.x).localize ri (fun t m => m 0 = (t.i.val : ℚ))).localize rj
    (fun t m => m 0 = (t.j.val : ℚ))

theorem Computes.point {α} {G : Context α} {a b} {f : (x : α) → Grid (G.par x) a b}
    (h : Computes G f) (c d : Axis) (ri rj : ℕ) :
    Computes (pointed G c d ri rj) (fun t => f t.x) :=
  h.pull (H := pointed G c d ri rj) Point.x rfl
    ((le_max_left ..).trans (le_max_left ..)) (fun _ _ h => h.1.1)

theorem point_i {α} (G : Context α) (a b : Axis) (ri rj : ℕ) :
    Scalar (pointed G a b ri rj) fun t => (t.i.val : ℚ) := by
  apply computes_read (r := ri)
  · refine ⟨Rate.arg+2,fun t _ _ => (natSize t.i.val).le.trans ?_⟩
    exact Nat.add_le_add_right ((Nat.size_le_size t.i.isLt.le).trans ((G.par t.x).dim_size a)) _
  · exact fun _ _ h => (stored_scalar ..).mpr h.1.2

theorem point_j {α} (G : Context α) (a b : Axis) (ri rj : ℕ) :
    Scalar (pointed G a b ri rj) fun t => (t.j.val : ℚ) := by
  apply computes_read (r := rj)
  · refine ⟨Rate.arg+2,fun t _ _ => (natSize t.j.val).le.trans ?_⟩
    exact Nat.add_le_add_right ((Nat.size_le_size t.j.isLt.le).trans ((G.par t.x).dim_size b)) _
  · exact fun _ _ h => (stored_scalar ..).mpr h.2

private def Prefix {p a b} (F : Grid p a b) (k : ℕ) (mem : ℕ → ℚ) :=
  ∀ i j, i.val*p.dim b+j.val < k → mem (i.val*p.dim b+j.val) = F i j

private theorem prefix_step {p a b} {F : Grid p a b} {mem : ℕ → ℚ} (i : Fin (p.dim a))
    (j : Fin (p.dim b)) (h : Prefix F (i.val*p.dim b+j.val) mem) :
    let k := i.val*p.dim b+j.val
    Prefix F (k+1) (Function.update mem k (F i j)) := by
  intro k r c hrc
  by_cases e : r.val*p.dim b+c.val = k
  · change (r.val*p.dim b+c.val) = (i.val*p.dim b+j.val) at e
    have he : Fin.mkDivMod r c = Fin.mkDivMod i j := Fin.ext (by simpa [Fin.mkDivMod,Nat.mul_comm] using e)
    have hr : r = i := by simpa using congrArg Fin.divNat he
    subst r
    have hc : c = j := Fin.ext (by omega)
    subst c
    exact Function.update_self ..
  · rw [Function.update_of_ne e]
    exact h r c (by omega)

private theorem fill_loops {p : Params} {a b : Axis} (F : Grid p a b) (v : Data) (lo : ℕ)
    (hlo : 9 ≤ lo) (hd : ∀ d, v.mem (dimReg d) 0 = (p.dim d : ℚ))
    {B T : ℕ} (hb : p.time.size+2 ≤ B) (cell : Program)
    (step : ∀ (i : Fin (p.dim a)) (j : Fin (p.dim b)) (u : Data), Frame lo v u →
      u.mem (lo+1) 0 = (i.val : ℚ) → u.mem (lo+2) 0 = (j.val : ℚ) →
      ∃ w, Realizes B T cell u w ∧
        Frame (lo+3) (u.write lo (i.val*p.dim b+j.val) (F i j)) w) :
    ∃ w, Realizes B (5+(5+(T+6)*p.dim b+6)*p.dim a)
      (forCode (lo+1) (dimReg a) (forCode (lo+2) (dimReg b) cell)) v w ∧
      Frame lo v w ∧ Stored F (w.mem lo) := by
  let I := fun (t : ℕ) (w : Data) => Frame lo v w ∧ Prefix F (t*p.dim b) (w.mem lo)
  have hdlo (d) : dimReg d < lo := by cases d <;> simp only [dimReg] <;> omega
  have sz (d) := Nat.add_le_add_right (Nat.size_le_size (p.dim_time d)) 2 |>.trans hb
  have oinit : I 0 (v.write (lo+1) 0 0) :=
    ⟨Frame.write _ (by omega) ..,fun _ _ h => by simp at h⟩
  apply Exists.elim (realizes_for (j := lo+1) (n := dimReg a) I (by have := hdlo a; omega)
    (hd a) (sz a) oinit ?_)
  · rintro w ⟨hw,hf,hp⟩
    refine ⟨w,hw,hf,fun i j => hp i j ?_⟩
    calc i.val*p.dim b+j.val < (i.val+1)*p.dim b := by rw [Nat.add_mul,one_mul]; omega
         _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
  · intro t ht u hu ri _
    let i : Fin (p.dim a) := ⟨t,ht⟩
    let J := fun (z : ℕ) (w : Data) => Frame lo v w ∧ w.mem (lo+1) 0 = (t : ℚ) ∧
      Prefix F (t*p.dim b+z) (w.mem lo)
    have jd : u.mem (dimReg b) 0 = (p.dim b : ℚ) := by rw [hu.1.mem _ (hdlo _)]; exact hd b
    have jinit : J 0 (u.write (lo+2) 0 0) :=
      ⟨hu.1.trans (Frame.write _ (by omega) ..),by simpa using ri,by simpa using hu.2⟩
    obtain ⟨w,run,fr,endI,endP⟩ := realizes_for (j := lo+2) (n := dimReg b) J
      (by have := hdlo b; omega) jd (sz b) jinit (p := cell) (T := T) (by
        intro c hc s hs cj _
        let j : Fin (p.dim b) := ⟨c,hc⟩
        obtain ⟨z,rz,fz⟩ := step i j s hs.1 hs.2.1 cj
        let k := t*p.dim b+c
        have hz (r) (h₁ : r < lo+3) (h₂ : r ≠ lo) : z.mem r = s.mem r := by
          rw [fz.mem _ h₁,Data.write_other _ h₂]
        have pre : z.mem lo = Function.update (s.mem lo) k (F i j) := by
          rw [fz.mem lo (by omega)]; simp [Data.write,i,j,k]
        refine ⟨z,rz,by rw [hz (lo+2) (by omega) (by omega)]; exact cj,
          by rw [hz (dimReg b) (by have := hdlo b; omega) (by have := hdlo b; omega),
                 hs.1.mem _ (hdlo _)]; exact hd b,?_,?_,?_⟩
        · exact hs.1.trans (((Frame.write s le_rfl ..).trans (fz.mono (by omega))).trans
            (Frame.write _ (by omega) ..))
        · rw [Data.write_other _ (by omega : lo+1 ≠ lo+2),hz (lo+1) (by omega) (by omega)]
          exact hs.2.1
        · rw [Data.write_other _ (by omega : lo ≠ lo+2),pre]
          exact prefix_step i j hs.2.2)
    refine ⟨w,run,endI,by rw [fr.mem _ (hdlo _)]; exact hd a,fr.trans (Frame.write _ (by omega) ..),?_⟩
    rw [Data.write_other _ (by omega : lo ≠ lo+1),Nat.add_mul,one_mul]
    exact endP

theorem computes_grid {α} {G : Context α} {a b} {F : (x : α) → Grid (G.par x) a b}
    (h : ∀ ri rj, Scalar (pointed G a b ri rj) fun t => F t.x t.i t.j) : Computes G F := by
  obtain ⟨qb,hb⟩ := (h 0 0).1
  have size (x : α) (i j) : ratSize (F x i j) ≤ width qb (G.par x).space := hb ⟨x,i,j⟩ 0 0
  refine ⟨⟨qb,size⟩,fun lo hlo => ?_⟩
  let hi := lo+3
  obtain ⟨rr,prog,q,free,run⟩ := (h (lo+1) (lo+2)).2 hi (by
    change max (max G.lim (lo+1+1)) (lo+2+1) ≤ lo+3; omega)
  let tmp := max hi (rr+1)
  let addr := tmp+1
  let cell := Code.seq prog (.seq (cp tmp rr) (access false lo tmp (lo+1) (lo+2) (dimReg b) addr))
  let budget : Rate := 30+q+qb+12*(Rate.arg*Rate.arg+Rate.arg)
  let total : Rate := budget+5+(5+(budget+6)*Rate.arg+6)*Rate.arg
  refine ⟨lo,forCode (lo+1) (dimReg a) (forCode (lo+2) (dimReg b) cell),total,?_,fun x v hv => ?_⟩
  · simp [cell,free,access_free]
  let p := G.par x
  let B := width budget p.space
  let T := budget.eval p.time
  have work (i : Fin (p.dim a)) (j : Fin (p.dim b)) (u : Data) (hu : Frame lo v u)
      (ix : u.mem (lo+1) 0 = (i.val : ℚ)) (jx : u.mem (lo+2) 0 = (j.val : ℚ)) :
      ∃ w, Realizes B T cell u w ∧ Frame hi (u.write lo (i.val*p.dim b+j.val) (F x i j)) w := by
    let t : Point G a b := ⟨x,i,j⟩
    obtain ⟨w,rw',fw,st⟩ := run t u ⟨⟨G.keep (hu.mono hlo) hv,ix⟩,jx⟩
    have val : w.mem rr 0 = F x i j := (stored_scalar ..).mp st
    have hsize := size x i j
    let k := i.val*p.dim b+j.val
    have hkt : k ≤ p.time*p.time+p.time := address_le i j
    have hks := address_width p hkt
    have ht : hi ≤ tmp := le_max_left .. 
    have ha : hi ≤ addr := ht.trans (Nat.le_succ _)
    let w' := w.write tmp 0 (F x i j)
    have f' : Frame hi u w' := fw.trans (Frame.write _ ht ..)
    have qB : ratSize (F x i j) ≤ B := by dsimp [B,budget,p]; omega
    have r2 := realizes_cp (B := B) w tmp rr (val ▸ qB)
    rw [val] at r2
    have dlt : dimReg b < lo := by have := G.reserved; cases b <;> simp only [dimReg] <;> omega
    have r3 := access_spec (B := B) w' false lo tmp (lo+1) (lo+2) (dimReg b) addr
      i.val j.val (p.dim b) (by dsimp [hi,addr,tmp] at *; omega)
      (by dsimp [hi,addr,tmp] at *; omega) (by dsimp [hi,tmp] at *; omega) (by dsimp [addr]; omega)
      (by rw [f'.mem _ (by dsimp [hi]; omega)]; exact ix)
      (by rw [f'.mem _ (by dsimp [hi]; omega)]; exact jx)
      (by rw [f'.mem _ (by dsimp [hi]; omega),hu.mem _ dlt]; exact G.dims hv b)
      (by change k.size+2 ≤ B; dsimp [B,budget]; omega)
      (by simpa only [Bool.false_eq_true,↓reduceIte,w',Data.write_self] using qB)
    have r1 := rw'.weaken (B' := B) (by change width q p.space ≤ B; dsimp [B,budget]; omega) le_rfl
    refine ⟨_,(r1.seq (r2.seq r3)).mono ?_,?_⟩
    · change 1+q.eval p.time+(1+1+(17+12*k)) ≤ T
      dsimp [T,budget]; omega
    · change Frame hi _ ((w'.write addr 0 _).write lo k (w'.mem tmp 0))
      rw [show w'.mem tmp 0 = F x i j by simp [w']]
      exact (f'.trans (Frame.write _ ha ..)).same_write ..
  obtain ⟨w,rrun,fr,st⟩ := fill_loops (F x) v lo (G.reserved.trans hlo)
    (G.dims hv) (B := B) (T := T) (by change p.time.size+2 ≤ B; have := p.time_size; dsimp [B,budget]; omega) cell work
  refine ⟨w,rrun.weaken ?_ ?_,fr,st⟩
  · change B ≤ width total p.space; dsimp [total,B]; omega
  · change 5+(5+(T+6)*p.dim b+6)*p.dim a ≤ total.eval p.time
    have h₁ := Nat.mul_le_mul_left (T+6) (p.dim_time b)
    have h₂ := Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left h₁ 5) 6) (p.dim_time a)
    dsimp [total,T] at *; omega

/-- Frame allowing one named destination below the protected prefix. -/
structure Apart (k dst : ℕ) (v w : Data) : Prop where
  mem : ∀ j < k, j ≠ dst → w.mem j = v.mem j
  out : (w.out, w.tags) = (v.out, v.tags)

private theorem Frame.apart {k v w} (h : Frame k v w) (r) : Apart k r v w :=
  ⟨fun j hj _ => h.mem j hj,h.out⟩

private theorem Apart.trans {k r v w z} (h : Apart k r v w) (g : Apart k r w z) : Apart k r v z :=
  ⟨fun j hj ne => (g.mem j hj ne).trans (h.mem j hj ne),g.out.trans h.out⟩

private theorem Apart.below {k r v w} (h : Apart k r v w) {lo} (hl : lo ≤ k) (hr : lo ≤ r) :
    Frame lo v w := ⟨fun j hj => h.mem _ (hj.trans_le hl) (by omega),h.out⟩

private theorem Apart.write (v : Data) (k r i q) : Apart k r v (v.write r i q) :=
  ⟨fun _ _ ne => Data.write_other _ ne ..,rfl⟩

private theorem addr_in_range {p : Params} {a b : Axis} (i : Fin (p.dim a)) (j : Fin (p.dim b)) :
    i.val*p.dim b+j.val < p.dim a*p.dim b := by
  calc i.val*p.dim b+j.val < (i.val+1)*p.dim b := by rw [Nat.add_mul,one_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right _ i.isLt

private theorem stored_size {p a b} {F : Grid p a b} {mem : ℕ → ℚ} (h : Stored F mem)
    {B : ℕ} (s : ∀ i j, ratSize (F i j) ≤ B) {k : ℕ} (hk : k < p.dim a*p.dim b) :
    ratSize (mem k) ≤ B := by
  let t : Fin (p.dim a*p.dim b) := ⟨k,hk⟩
  have he : t.divNat.val*p.dim b+t.modNat.val = k := by
    simpa [Fin.mkDivMod,Nat.mul_comm,t] using congrArg Fin.val (Fin.divNat_mkDivMod_modNat t)
  exact he ▸ (h t.divNat t.modNat ▸ s t.divNat t.modNat)

private def clone (a b : Axis) (dst src hi : ℕ) : Program :=
  if src=dst then .skip else
    .seq (arith .mul hi (dimReg a) (dimReg b))
      (forCode (hi+1) hi (.seq (transfer true src (hi+1) (hi+2))
        (transfer false dst (hi+1) (hi+2))))

private theorem clone_free (a b dst src hi) : OracleFree (clone a b dst src hi) := by
  unfold clone
  split <;> simp

private theorem clone_spec {p : Params} {a b : Axis} (F : Grid p a b) (v : Data) (dst src hi : ℕ)
    (hd : dst < hi) (hs : src < hi) (dims : ∀ a, v.mem (dimReg a) 0 = (p.dim a : ℚ))
    (val : Stored F (v.mem src)) {B} (size : ∀ i j, ratSize (F i j) ≤ B)
    (room : (p.dim a*p.dim b).size+2 ≤ B) :
    let N := p.dim a*p.dim b
    ∃ w, Realizes B (10+(35+24*N)*N) (clone a b dst src hi) v w ∧ Apart hi dst v w ∧ Stored F (w.mem dst) := by
  let N := p.dim a*p.dim b
  by_cases eq : src=dst
  · subst src
    exact ⟨v,by simpa [clone] using (realizes_skip (B := B) v).mono (m := 10+(35+24*N)*N) (by omega),
      (Frame.refl ..).apart _,val⟩
  have e : FieldOp.mul.value (v.mem (dimReg a) 0) (v.mem (dimReg b) 0) = (N : ℚ) := by
    simp [FieldOp.value,dims,N]
  have h1 := realizes_arith (B := B) v .mul hi (dimReg a) (dimReg b) (by simp)
    (e ▸ (natSize N).le.trans room)
  rw [e] at h1
  let v' := v.write hi 0 (N : ℚ)
  let I := fun k w => Apart hi dst v w ∧ ∀ t < k, w.mem dst t = v.mem src t
  obtain ⟨w,run,fr,copied⟩ := realizes_for (B := B) (T := 29+24*N) (k := N) (v := v')
    (j := hi+1) (n := hi) (p := .seq (transfer true src (hi+1) (hi+2))
      (transfer false dst (hi+1) (hi+2))) I (by omega) (by simp [v']) room
    ⟨((Frame.write v le_rfl ..).trans (Frame.write _ (by omega) ..)).apart _,by simp⟩ (by
      intro k hk u hu uk un
      have orig : u.mem src = v.mem src := hu.1.mem src hs eq
      have sk : ratSize (u.mem src k) ≤ B := by rw [orig]; exact stored_size val size hk
      have hr := realizes_transfer (B := B) u true src (hi+1) (hi+2) k (by omega) (by omega)
        (by omega) uk (by have := Nat.size_le_size hk.le; change N.size+2 ≤ B at room; omega) sk
      let u' := u.write (hi+2) 0 (u.mem src k)
      have hw := realizes_transfer (B := B) u' false dst (hi+1) (hi+2) k (by omega) (by omega)
        (by omega) (by simpa [u'] using uk) (by have := Nat.size_le_size hk.le; change N.size+2 ≤ B at room; omega) (by simpa [u'] using sk)
      let z := u'.write dst k (u.mem src k)
      have hrun : Realizes B (29+24*N) (.seq (transfer true src (hi+1) (hi+2)) (transfer false dst (hi+1) (hi+2))) u z := by
        simpa only [u',z,Data.write_self,Bool.false_eq_true,↓reduceIte] using (hr.seq hw).mono (m := 29+24*N) (by omega)
      have post : Apart hi dst v z := hu.1.trans (((Frame.write _ (by omega : hi ≤ hi+2) ..).apart _).trans
        (Apart.write ..))
      refine ⟨z,hrun,by simpa [z,u',show hi+1 ≠ dst by omega] using uk,
        by simpa [z,u',show hi ≠ dst by omega] using un,
        post.trans ((Frame.write _ (by omega) ..).apart _),?_⟩
      intro t ht
      rw [Data.write_other _ (by omega : dst ≠ hi+1)]
      by_cases et : t=k
      · subst t; simp [z,orig]
      · simpa [z,u',et,show dst ≠ hi+2 by omega] using hu.2 t (by omega))
  exact ⟨w,by simpa only [clone,ite_eq_right_iff.mpr (fun h => (eq h).elim)] using (h1.seq run).mono (m := 10+(35+24*N)*N) (by rw [show 29+24*N+6 = 35+24*N by omega]; omega),
    fr,fun i j => (copied _ (addr_in_range i j)).trans (val i j)⟩

structure Cursor {α} (G : Context α) (d : Axis) where
  x : α
  i : Fin ((G.par x).dim d)

def stageCtx {α} (G : Context α) (d : Axis) {a b : Axis}
    (S : (x : α) → ℕ → Grid (G.par x) a b) (acc idx : ℕ) : Context (Cursor G d) :=
  ((G.pull Cursor.x).localize acc (fun t mem => Stored (S t.x t.i.val) mem)).localize idx
    (fun t mem => mem 0 = (t.i.val : ℚ))

theorem Computes.stage {α} {G : Context α} {a b a' b'} {F : (x : α) → Grid (G.par x) a b}
    (h : Computes G F) (d : Axis) (S : (x : α) → ℕ → Grid (G.par x) a' b') (acc idx) :
    Computes (stageCtx G d S acc idx) (fun t => F t.x) :=
  h.pull (H := stageCtx G d S acc idx) Cursor.x rfl ((le_max_left ..).trans (le_max_left ..))
    (fun _ _ h => h.1.1)

theorem stage_index {α} (G : Context α) (d : Axis) {a b} (S : (x : α) → ℕ → Grid (G.par x) a b)
    (acc idx) : Scalar (stageCtx G d S acc idx) (fun t => (t.i.val : ℚ)) := by
  apply computes_read (r := idx)
  · refine ⟨Rate.arg+2,fun t _ _ => (natSize _).le.trans ?_⟩
    exact Nat.add_le_add_right ((Nat.size_le_size t.i.isLt.le).trans ((G.par t.x).dim_size d)) _
  · exact fun _ _ h => (stored_scalar ..).mpr h.2

theorem stage_value {α} (G : Context α) (d : Axis) {a b} (S : (x : α) → ℕ → Grid (G.par x) a b)
    (acc idx) (s : Sized (stageCtx G d S acc idx) (fun t => S t.x t.i.val)) :
    Computes (stageCtx G d S acc idx) (fun t => S t.x t.i.val) :=
  computes_read s acc (fun _ _ h => h.1.2)

private def copyCost : Rate := 10 + (35+24*(Rate.arg*Rate.arg))*(Rate.arg*Rate.arg)

private theorem copyCost_le (p : Params) (a b : Axis) :
    let n := p.dim a*p.dim b
    10 + (35+24*n)*n ≤ copyCost.eval p.time := by
  have h := Nat.mul_le_mul (p.dim_time a) (p.dim_time b)
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 24 h) 35) h) 10

theorem computes_iterate {α} {G : Context α} (d : Axis) {a b : Axis}
    (S : (x : α) → ℕ → Grid (G.par x) a b)
    (hs : ∃ sz : Rate, ∀ x t, t ≤ (G.par x).dim d → ∀ i j,
      ratSize (S x t i j) ≤ width sz (G.par x).space)
    (init : Computes G (fun x => S x 0))
    (step : ∀ acc idx, Computes (stageCtx G d S acc idx) (fun t => S t.x (t.i.val+1))) :
    Computes G (fun x => S x ((G.par x).dim d)) := by
  obtain ⟨sz,hsize⟩ := hs
  refine ⟨⟨sz,fun x => hsize x _ le_rfl⟩,fun lo hlo => ?_⟩
  let hi := lo+2
  obtain ⟨r₀,p₀,q₀,fr₀,run₀⟩ := init.2 hi (by dsimp [hi]; omega)
  obtain ⟨r₁,p₁,q₁,fr₁,run₁⟩ := (step lo (lo+1)).2 hi (by
    change max (max G.lim (lo+1)) (lo+1+1) ≤ lo+2; omega)
  let a₀ := max hi (r₀+1)
  let a₁ := max hi (r₁+1)
  let K := 5+q₀+q₁+sz+Rate.arg*Rate.arg+Rate.arg+copyCost
  let body := Code.seq p₁ (clone a b lo r₁ a₁)
  let total := 10+(1+K+copyCost)+(1+K+copyCost+6)*Rate.arg+K
  refine ⟨lo,.seq (.seq p₀ (clone a b lo r₀ a₀)) (forCode (lo+1) (dimReg d) body),total,?_,fun x v hv => ?_⟩
  · simp [body,fr₀,fr₁,clone_free]
  let p := G.par x
  let B := width K p.space
  let T := K.eval p.time
  let N := p.dim a*p.dim b
  have hsN : N.size+2 ≤ B := by
    have h := Nat.size_mul_le (p.dim a) (p.dim b)
    have ha := p.dim_size a
    have hb := p.dim_size b
    change (p.dim a*p.dim b).size+2 ≤ width K p.space
    dsimp [K]; omega
  have hroom : (p.dim d).size+2 ≤ B := by
    have h := p.dim_size d
    dsimp [B,K]; omega
  have hsz (t) (ht : t ≤ p.dim d) (i j) : ratSize (S x t i j) ≤ B := by
    apply (hsize x t ht i j).trans
    change width sz p.space ≤ width K p.space
    dsimp [K]; omega
  have dlt (e : Axis) : dimReg e < lo := by have := G.reserved; cases e <;> simp [dimReg] <;> omega
  obtain ⟨w,rw',fw,st⟩ := run₀ x v hv
  obtain ⟨w₀,rc₀,fc₀,sc₀⟩ := clone_spec (S x 0) w lo r₀ a₀ (by dsimp [a₀,hi]; omega)
    (by dsimp [a₀]; omega) (fun e => by rw [fw.mem _ (by have := dlt e; dsimp [hi]; omega)]; exact G.dims hv e)
    st (hsz _ (Nat.zero_le _)) hsN
  have r₀' := rw'.weaken (B' := B) (T' := T) (by dsimp [B,K,p]; omega) (by dsimp [T,K,p]; omega)
  have iRun := r₀'.seq (rc₀.mono (copyCost_le p a b))
  have f₀ : Frame lo v w₀ := (fw.mono (by dsimp [hi]; omega)).trans (fc₀.below (by dsimp [a₀,hi]; omega) le_rfl)
  let I := fun (t : ℕ) (u : Data) => Frame lo v u ∧ Stored (S x t) (u.mem lo)
  have hn₀ : w₀.mem (dimReg d) 0 = (p.dim d : ℚ) := by rw [f₀.mem _ (dlt d)]; exact G.dims hv d
  obtain ⟨z,rr,ff,ss⟩ := realizes_for (p := body) (T := 1+T+copyCost.eval p.time)
    (B := B) (v := w₀) (j := lo+1) (n := dimReg d) I (by have := dlt d; omega) hn₀ hroom
    ⟨f₀.trans (Frame.write _ (by omega) ..),by simpa using sc₀⟩ (by
      intro t ht u hu ui _
      let c : Cursor G d := ⟨x,⟨t,ht⟩⟩
      obtain ⟨u₁,r₁',f₁',s₁'⟩ := run₁ c u ⟨⟨G.keep (hu.1.mono hlo) hv,hu.2⟩,ui⟩
      have fpre : Frame lo v u₁ := hu.1.trans (f₁'.mono (by dsimp [hi]; omega))
      obtain ⟨u₂,rc,fc,sc⟩ := clone_spec (S x (t+1)) u₁ lo r₁ a₁
        (by dsimp [a₁,hi]; omega) (by dsimp [a₁]; omega)
        (fun e => by rw [fpre.mem _ (dlt e)]; exact G.dims hv e) s₁' (hsz _ ht) hsN
      have fpost := fpre.trans (fc.below (by dsimp [a₁,hi]; omega) le_rfl)
      have rpp := r₁'.weaken (B' := B) (T' := T) (by change width q₁ p.space ≤ B; dsimp [B,K]; omega)
        (by change q₁.eval p.time ≤ T; dsimp [T,K]; omega)
      refine ⟨u₂,rpp.seq (rc.mono (copyCost_le p a b)),?_,?_,fpost.trans (Frame.write _ (by omega) ..),?_⟩
      · rw [fc.mem _ (by dsimp [a₁,hi]; omega) (by omega), f₁'.mem _ (by dsimp [hi]; omega)]
        exact ui
      · rw [fpost.mem _ (dlt d)]; exact G.dims hv d
      · simpa using sc)
  refine ⟨z,(iRun.seq rr).weaken ?_ ?_,ff,ss⟩
  · change B ≤ width total p.space; exact Nat.le_add_left .. 
  · have h := Nat.mul_le_mul_left (1+T+copyCost.eval p.time+6) (p.dim_time d)
    change 1+(1+T+copyCost.eval p.time)+(5+(1+T+copyCost.eval p.time+6)*p.dim d) ≤ total.eval p.time
    dsimp [total,T] at *; omega

theorem scalar_add {α G} {f g : α → ℚ} (hf : Scalar G f) (hg : Scalar G g) :
    Scalar G fun x => f x+g x := scalar_op .add hf hg (by simp)
theorem scalar_sub {α G} {f g : α → ℚ} (hf : Scalar G f) (hg : Scalar G g) :
    Scalar G fun x => f x-g x := scalar_op .sub hf hg (by simp)
theorem scalar_mul {α G} {f g : α → ℚ} (hf : Scalar G f) (hg : Scalar G g) :
    Scalar G fun x => f x*g x := scalar_op .mul hf hg (by simp)

theorem scalar_test {α G} {f g : α → ℚ} (op : Test) (hf : Scalar G f) (hg : Scalar G g) :
    Scalar G (fun x => if op.value (f x) (g x) then (1 : ℚ) else 0) := by
  apply bind_computes hf
  intro a
  apply bind_computes (hg.in_bind _ a)
  intro b
  have hs (x : α) : ratSize (if op.value (f x) (g x) then 1 else 0) ≤ 3 := by split <;> simp
  refine ⟨⟨3,fun x _ _ => hs x⟩,fun lo _ =>
    ⟨lo,iteCode op a b (lit lo .one) (lit lo .zero),4,by simp,fun x v hv => ?_⟩⟩
  have e := (stored_scalar ..).mp hv.1.2
  have e' := (stored_scalar ..).mp hv.2
  let q : ℚ := if op.value (f x) (g x) then 1 else 0
  refine ⟨v.write lo 0 q,?_,Frame.write _ le_rfl ..,(stored_scalar ..).mpr (by simp [q])⟩
  apply realizes_if (n := 1)
  rw [e,e']
  dsimp [q]
  split
  · exact realizes_lit (B := 4) v lo .one (by decide)
  · exact realizes_lit (B := 4) v lo .zero (by decide)

theorem scalar_if {α G} {f g p q : α → ℚ} (op : Test) (hf : Scalar G f) (hg : Scalar G g)
    (hp : Scalar G p) (hq : Scalar G q) :
    Scalar G (fun x => if op.value (f x) (g x) then p x else q x) := by
  have h := scalar_add hq (scalar_mul (scalar_test op hf hg) (scalar_sub hp hq))
  have eq : (fun x => q x + (if op.value (f x) (g x) then (1 : ℚ) else 0) * (p x - q x)) =
      (fun x => if op.value (f x) (g x) then p x else q x) := by
    funext x; split <;> simp_all
  rwa [eq] at h

def indexed {α} (G : Context α) (d : Axis) (idx : ℕ) : Context (Cursor G d) :=
  (G.pull Cursor.x).localize idx (fun t mem => mem 0 = (t.i.val : ℚ))

theorem Computes.indexed {α G a b} {F : (x : α) → Grid (Context.par G x) a b}
    (h : Computes G F) (d : Axis) (idx : ℕ) :
    Computes (Uniform.indexed G d idx) (fun t => F t.x) :=
  h.pull (H := Uniform.indexed G d idx) Cursor.x rfl (le_max_left ..) (fun _ _ h => h.1)

theorem index_scalar {α} (G : Context α) (d : Axis) (idx : ℕ) :
    Scalar (indexed G d idx) (fun t => (t.i.val : ℚ)) := by
  apply computes_read (r := idx)
  · refine ⟨Rate.arg+2,fun t _ _ => (natSize _).le.trans ?_⟩
    exact Nat.add_le_add_right ((Nat.size_le_size t.i.isLt.le).trans ((G.par t.x).dim_size d)) _
  · exact fun _ _ h => (stored_scalar ..).mpr h.2

theorem Computes.congr {α G a b} {f g : (x : α) → Grid (Context.par G x) a b}
    (h : Computes G f) (e : ∀ x, f x = g x) : Computes G g := funext e ▸ h

theorem scalar_congr {α G} {f g : α → ℚ} (h : Scalar G f) (e : ∀ x, f x = g x) :
    Scalar G g := funext e ▸ h

noncomputable def indicator (p : Prop) : ℚ := by classical exact if p then 1 else 0

abbrev Tests {α} (G : Context α) (P : α → Prop) := Scalar G (fun x => indicator (P x))

theorem tests_eq {α G} {f g : α → ℚ} (hf : Scalar G f) (hg : Scalar G g) :
    Tests G (fun x => f x = g x) := by
  apply scalar_congr (scalar_test .eq hf hg)
  intro x; simp [indicator, Test.value]

theorem tests_lt {α G} {f g : α → ℚ} (hf : Scalar G f) (hg : Scalar G g) :
    Tests G (fun x => f x < g x) := by
  apply scalar_congr (scalar_test .lt hf hg)
  intro x; simp [indicator, Test.value]

theorem tests_and {α G} {P Q : α → Prop} (hp : Tests G P) (hq : Tests G Q) :
    Tests G (fun x => P x ∧ Q x) := by
  apply scalar_congr (scalar_mul hp hq)
  intro x; classical
  by_cases p : P x <;> by_cases q : Q x <;> simp [indicator, p, q]

theorem tests_not {α G} {P : α → Prop} (hp : Tests G P) : Tests G (fun x => ¬ P x) := by
  apply scalar_congr (scalar_sub (scalar_const G .one) hp)
  intro x; classical
  by_cases p : P x <;> simp [indicator,p,Literal.value]

theorem tests_or {α G} {P Q : α → Prop} (hp : Tests G P) (hq : Tests G Q) :
    Tests G (fun x => P x ∨ Q x) := by
  apply scalar_congr (tests_not (tests_and (tests_not hp) (tests_not hq)))
  intro x; classical
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

private noncomputable def countBefore {k} (P : Fin k → Prop) (t : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (fun i => i.val < t ∧ P i)).card

private theorem countBefore_le {k} (P : Fin k → Prop) (t) : countBefore P t ≤ k := by
  classical
  simpa [countBefore] using (Finset.univ.filter (fun i : Fin k => i.val < t ∧ P i)).card_le_univ

private theorem countBefore_succ {k} (P : Fin k → Prop) (i : Fin k) :
    (countBefore P (i.val+1) : ℚ) = countBefore P i.val + indicator (P i) := by
  classical
  unfold countBefore indicator
  by_cases h : P i
  · have he : (Finset.univ.filter (fun j : Fin k => j.val < i.val+1 ∧ P j)) =
        insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ P j)) := by
      ext j; simp; constructor
      · rintro ⟨hj,hp⟩
        by_cases hi : j = i
        · exact .inl hi
        · exact .inr ⟨by omega, hp⟩
      · rintro (rfl | ⟨hj,hp⟩)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, hp⟩
    rw [he, Finset.card_insert_of_notMem (by simp)]
    simp [h]
  · have he : (Finset.univ.filter (fun j : Fin k => j.val < i.val+1 ∧ P j)) =
        Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ P j) := by
      ext j; simp
      intro hj
      by_cases he : j = i
      · subst j; contradiction
      · omega
    rw [he]; simp [h]

noncomputable def count {k} (P : Fin k → Prop) : ℕ := by
  classical exact (Finset.univ.filter P).card

theorem computes_count {α} {G : Context α} (d : Axis)
    (P : (x : α) → Fin ((G.par x).dim d) → Prop)
    (h : ∀ idx, Tests (indexed G d idx) (fun t => P t.x t.i)) :
    Scalar G (fun x => (count (P x) : ℚ)) := by
  classical
  let S : (x : α) → ℕ → Grid (G.par x) .unit .unit := fun x k => scalar (countBefore (P x) k)
  let sz := Rate.arg + 2
  have bound (x : α) (k : ℕ) : ratSize (countBefore (P x) k : ℚ) ≤ width sz (G.par x).space := by
    rw [natSize]
    exact Nat.add_le_add_right ((Nat.size_le_size (countBefore_le ..)).trans ((G.par x).dim_size d)) 2
  have c : Scalar G (fun x => (countBefore (P x) ((G.par x).dim d) : ℚ)) :=
    computes_iterate (a := .unit) (b := .unit) (G := G) d S
      ⟨sz,fun x t _ _ _ => bound x t⟩ (by
        simpa [S,countBefore,Literal.value] using scalar_const G .zero) (by
      intro acc idx
      have hv := stage_value (a := .unit) (b := .unit) G d S acc idx
        ⟨sz,fun t _ _ => bound t.x t.i.val⟩
      have hs : Tests (stageCtx G d S acc idx) (fun t => P t.x t.i) :=
        (h idx).pull (H := stageCtx G d S acc idx) id rfl
          (max_le_max_right _ (le_max_left ..)) (fun _ _ h => ⟨h.1.1,h.2⟩)
      apply scalar_congr (scalar_add (G := stageCtx G d S acc idx)
        (f := fun t => (countBefore (P t.x) t.i.val : ℚ)) hv hs)
      intro t; exact (countBefore_succ _ _).symm)
  apply scalar_congr c
  intro x
  simp [countBefore, count]

theorem tests_exists {α} {G : Context α} (d : Axis)
    (P : (x : α) → Fin ((G.par x).dim d) → Prop)
    (h : ∀ idx, Tests (indexed G d idx) (fun t => P t.x t.i)) :
    Tests G (fun x => ∃ i, P x i) := by
  classical
  apply scalar_congr (tests_lt (scalar_const G .zero) (computes_count d P h))
  intro x
  simp [Literal.value, count, Finset.card_pos, Finset.Nonempty]

theorem scalar_dim {α} (G : Context α) (d : Axis) : Scalar G (fun x => ((G.par x).dim d : ℚ)) := by
  refine computes_read (r := dimReg d) ⟨Rate.arg+2, fun x _ _ => ?_⟩ ?_
  · exact (natSize _).le.trans (Nat.add_le_add_right ((G.par x).dim_size d) 2)
  · exact fun _ _ h => (stored_scalar ..).mpr (G.dims h d)

end Uniform

end GroupOptimization.TapeData
