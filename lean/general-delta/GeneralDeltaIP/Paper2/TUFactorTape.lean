import GeneralDeltaChallenges.Paper2TUFactors
import GroupOptimization.TU.LaminarTreeAlg

/-! # Costed ternary input and output for the two signed factorizations

The read and emission code is adapted from the earlier SignedFactorization
implementation. Paper I supplies the packet format, both factor algorithms,
their certified executions on bits, and the bit-program compiler. The
numerical events pay for encoding the input. All bit work, including the
factor algorithm and the explicit output, is charged to the total step bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.FactorTape

open Matrix IntegerTape SignedSums
open Turing.MultiTapeTM
open Tape (Run op)
open SignedSums.IO (Packet packet)

open private prefixWord prefix_zero prefix_succ maskBit dataBits rowWord
  tableWord prefix_length from GroupOptimization.TU.SignedFactorization

variable {r m s : ℕ}

theorem small_ternary (q : ℚ) (hq : RationalTape.ratSize q ≤ 3) : q.den = 1 ∧ Polyhedra.Ternary q.num := by
  by_cases hz : q.num = 0
  · have h : q = 0 := Rat.num_eq_zero.mp hz
    subst q
    simp [Polyhedra.Ternary]
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr hz
  have hd := q.den_pos
  have h₀ : 1 ≤ q.num.natAbs.size := by simpa using (Nat.size_le_size (show 1 ≤ q.num.natAbs from hp))
  have h₁ : 1 ≤ q.den.size := by simpa using (Nat.size_le_size (show 1 ≤ q.den from hd))
  unfold RationalTape.ratSize at hq
  have hn : q.num.natAbs < 2 := by
    have h := Nat.lt_size_self q.num.natAbs
    have he : q.num.natAbs.size = 1 := by omega
    simpa [he] using h
  have hd' : q.den < 2 := by
    have h := Nat.lt_size_self q.den
    have he : q.den.size = 1 := by omega
    simpa [he] using h
  refine ⟨by omega, ?_⟩
  unfold Polyhedra.Ternary
  cases h : q.num <;> simp [h] at hn ⊢ <;> omega

theorem prefix_ternary {p : Program} {s : Store} {t : Trace} (hs : Fits s 3)
    (ht : WritesFit t 3) : TernaryMatrixTape p s t := by
  intro n _ k u hrun tape j
  apply small_ternary
  exact (IntegerTape.prefixSizes none _ _ _ _ _ _ hrun hs
    (fun e he q hq ↦ ht e ((List.take_sublist n t).subset he) q hq)).1 tape j

private theorem compile {α β : Type} {ei : α ↪ Word} {eo : β ↪ Word} {f : α → β}
    (hf : ComputableInPolyTime f ei eo) :
    ∃ (p : Program) (c d : ℕ), OracleFree p ∧ ∀ (s : Store) (x : α),
      RationalTape.Fresh 4 s → s.queryRev = ei x → ∃ z,
        Tape.Run p s z (c * ((ei x).length + 1)^d) 0 ∧ z.rat = s.rat ∧
        z.tagRev = s.tagRev ∧ z.outputRev = s.outputRev ∧ z.queryRev = (eo (f x)).reverse := by
  obtain ⟨p,b,hp,run⟩ := LaminarTrees.Controller.compile 4 hf
  obtain ⟨c,d,h⟩ := b.majorant
  exact ⟨p,c,d,hp,fun s x fresh e ↦
    ⟨_,(run s x fresh e).mono (h _) le_rfl,rfl,rfl,rfl,rfl⟩⟩

private def flag (s : Store) (b : Bool) : Store := {s with flag := b}
private def lane (b : Bool) : ℕ := b.toNat

/-- The first two bit tapes retain the unary dimensions. The next two mark
their origins, allowing a counted scan to rewind and be used in another scan. -/
private def view (dim pos : Bool → ℕ) (s : Store) : Store :=
  {s with bit := fun
    | 0 => ⟨pos false,fun i ↦ decide (i < dim false)⟩
    | 1 => ⟨pos true,fun i ↦ decide (i < dim true)⟩
    | 2 => ⟨pos false,fun i ↦ decide (i = 0)⟩
    | 3 => ⟨pos true,fun i ↦ decide (i = 0)⟩
    | j+4 => s.bit (j+4) }

private def index (pos : Bool → ℕ) (b : Bool) (i : ℕ) := Function.update pos b i

private def moveBit (s : Store) (j : ℕ) (d : RationalTape.Dir) : Store :=
  {s with bit := Function.update s.bit j ((s.bit j).move d)}

private theorem bit_tick {p : Program} {s z : Store}
    (h : IntegerTape.step none s [some p] = .next (.base .tick) z []) : Run p s z 1 0 :=
  Tape.one h 0 (by decide) (by simp [Event.rationals,RationalTape.Event.rational])

private def shiftBoth (b : Bool) (d : RationalTape.Dir) : Program :=
  .seq (op (.bitMove (lane b) d)) (op (.bitMove (lane b+2) d))

private def nextPos (d : RationalTape.Dir) (i : ℕ) := match d with | .left => i-1 | .right => i+1

private theorem shift_spec (dim pos : Bool → ℕ) (b : Bool) (s : Store) (d : RationalTape.Dir) :
    Run (shiftBoth b d) (view dim pos s)
      (view dim (index pos b (nextPos d (pos b))) s) 3 0 := by
  let x := view dim pos s
  let y := moveBit x (lane b) d
  have r₁ : Run (op (.bitMove (lane b) d)) x y 1 0 := bit_tick rfl
  have r₂ : Run (op (.bitMove (lane b+2) d)) y (moveBit y (lane b+2) d) 1 0 := bit_tick rfl
  have he : moveBit y (lane b+2) d =
      view dim (index pos b (nextPos d (pos b))) s := by
    unfold moveBit y moveBit x view
    congr 1
    funext j
    rcases j with _ | _ | _ | _ | j <;> cases b <;> cases d <;>
      simp [lane,index,Function.update,RationalTape.Tape.move,nextPos]
  rw [← he]
  exact Tape.seq r₁ r₂

private theorem readHeader (dim pos : Bool → ℕ) (s : Store) (b : Bool) :
    Run (op (.bitRead (lane b))) (view dim pos s) (view dim pos (flag s (decide (pos b < dim b)))) 1 0 := by
  cases b <;> exact bit_tick rfl

private def flipFlag : Program := .branch (op (.setFlag false)) (op (.setFlag true))

private theorem flip_spec (s : Store) : Run flipFlag s (flag s (!s.flag)) 2 0 := by
  apply Tape.branch (n := 1)
  cases h : s.flag <;> simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.not_true] <;> exact bit_tick rfl

private def notAtOrigin (b : Bool) : Program := .seq (op (.bitRead (lane b+2))) flipFlag

private theorem test_origin (dim pos : Bool → ℕ) (s : Store) (b : Bool) :
    Run (notAtOrigin b) (view dim pos s) (view dim pos (flag s (decide (pos b ≠ 0)))) 4 0 := by
  have r₁ : Run (op (.bitRead (lane b+2))) (view dim pos s)
      (view dim pos (flag s (decide (pos b=0)))) 1 0 := by cases b <;> exact bit_tick rfl
  have r₂ := flip_spec (view dim pos (flag s (decide (pos b=0))))
  convert Tape.seq r₁ r₂ using 1
  · rfl
  · simp [flag,view]

private def forward (b : Bool) := (shiftBoth b .right).seq (op (.bitRead (lane b)))
private def backward (b : Bool) := (shiftBoth b .left).seq (notAtOrigin b)

private theorem go_right (dim pos : Bool → ℕ) (b : Bool) (i : ℕ) (s : Store) :
    Run (forward b) (view dim (index pos b i) s)
      (view dim (index pos b (i+1)) (flag s (decide (i+1 < dim b)))) 5 0 := by
  have h := shift_spec dim (index pos b i) b s .right
  simp [index,Function.update_idem,nextPos] at h
  simpa [forward,index] using Tape.seq h (readHeader dim (index pos b (i+1)) s b)

private theorem go_left (dim pos : Bool → ℕ) (b : Bool) (i : ℕ) (s : Store) :
    Run (backward b) (view dim (index pos b (i+1)) s)
      (view dim (index pos b i) (flag s (decide (i ≠ 0)))) 8 0 := by
  have h := shift_spec dim (index pos b (i+1)) b s .left
  simp [index,Function.update_idem,nextPos] at h
  simpa [backward,index] using Tape.seq h (test_origin dim (index pos b i) s b)

private theorem back_loop (dim pos : Bool → ℕ) (b : Bool) (s : Store) (i : ℕ) :
    Run (.loop (backward b)) (view dim (index pos b i) (flag s (decide (i ≠ 0))))
      (view dim (index pos b 0) (flag s false)) (9*i+1) 0 := by
  induction i with
  | zero => simpa using Tape.stop (backward b) (view dim (index pos b 0) (flag s false)) rfl
  | succ i ih =>
    have r := go_left dim pos b i (flag s true)
    simpa [Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,flag] using Tape.iter (by rfl) r ih

private def forHeader (b : Bool) (body : Program) : Program :=
  .seq (op (.bitRead (lane b))) (.seq (.loop (.seq body (forward b)))
    (.seq (notAtOrigin b) (.loop (backward b))))

/-- Read-only dimension scans compose even when the two dimensions are nested. -/
private def Carries (dim pos : Bool → ℕ) (p : Program) (s z : Store) (n a : ℕ) :=
  ∀ f, ∃ g, Run p (view dim pos (flag s f)) (view dim pos (flag z g)) n a

private theorem carries_seq {dim pos p q s u z n a m b} (h : Carries dim pos p s u n a)
    (g : Carries dim pos q u z m b) : Carries dim pos (.seq p q) s z (1+n+m) (a+b) := by
  intro f
  obtain ⟨v,r⟩ := h f
  obtain ⟨w,t⟩ := g v
  exact ⟨w,Tape.seq r t⟩

private theorem header_loop {dim pos : Bool → ℕ} {b : Bool} {p : Program} {state : ℕ → Store}
    {n a : ℕ} (h : ∀ i < dim b, Carries dim (index pos b i) p (state i) (state (i+1)) n a)
    (i k : ℕ) (hfin : i+k=dim b) :
    Run (.loop (.seq p (forward b)))
      (view dim (index pos b i) (flag (state i) (decide (i < dim b))))
      (view dim (index pos b (dim b)) (flag (state (dim b)) false)) ((n+7)*k+1) (a*k) := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero] at hfin
    subst i
    simpa using Tape.stop (.seq p (forward b)) (view dim (index pos b (dim b)) (flag (state (dim b)) false)) rfl
  | succ k ih =>
    have hi : i < dim b := by omega
    obtain ⟨v,rv⟩ := h i hi true
    have rt := go_right dim pos b i (flag (state (i+1)) v)
    have rs := Tape.seq rv rt
    have rr := ih (i+1) (by omega)
    have re := Tape.iter (by rfl) rs rr
    simpa [hi,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,flag] using re

private theorem for_spec {dim pos : Bool → ℕ} (b : Bool) (hstart : pos b = 0)
    {p : Program} {state : ℕ → Store} {n a : ℕ}
    (h : ∀ i < dim b, Carries dim (index pos b i) p (state i) (state (i+1)) n a) :
    Carries dim pos (forHeader b p) (state 0) (state (dim b)) ((n+16)*dim b+11) (a*dim b) := by
  intro f
  have he : index pos b 0 = pos := by simp [index,← hstart]
  have r₁ := readHeader dim pos (flag (state 0) f) b
  have r₂ := header_loop h 0 (dim b) (by omega)
  rw [he] at r₂
  have r₃ := test_origin dim (index pos b (dim b)) (flag (state (dim b)) false) b
  have r₄ := back_loop dim pos b (state (dim b)) (dim b)
  rw [he] at r₄
  simp only [index,Function.update_self] at r₃
  simp only [hstart] at r₁
  have rr := Tape.seq r₁ (Tape.seq r₂ (Tape.seq r₃ r₄))
  refine ⟨false, rr.mono ?_ (by omega)⟩
  nlinarith

private def stage (root : Store) (p q : ℕ) (w : Word) : Store :=
  {root with
    rat := fun
     | 0 => {root.rat 0 with pos := p}
     | 1 => {root.rat 1 with pos := q}
     | j+2 => root.rat (j+2)
    queryRev := w.reverse}

private def markOrigins : Program :=
  .seq (op (.setFlag true)) (.seq (op (.bitWrite 2)) (op (.bitWrite 3)))

private def sizes (r m : ℕ) : Bool → ℕ := fun b ↦ if b then m else r

private theorem mark_spec (s : Store) (dim : Bool → ℕ)
    (hs : s.bit = fun | 0 => ⟨0,fun i ↦ decide (i < dim false)⟩
                      | 1 => ⟨0,fun i ↦ decide (i < dim true)⟩
                      | _ => ⟨0,fun _ ↦ false⟩) (h₀ : (s.rat 0).pos = 0)
    (h₁ : (s.rat 1).pos = 0) (hw : s.queryRev = []) :
    Run markOrigins s (view dim 0 (flag (stage s 0 0 []) true)) 5 0 := by
  let a := flag s true
  let b : Store := {a with bit := Function.update a.bit 2 ((a.bit 2).write true)}
  let c : Store := {b with bit := Function.update b.bit 3 ((b.bit 3).write true)}
  have r₁ : Run (op (.setFlag true)) s a 1 0 := bit_tick rfl
  have r₂ : Run (op (.bitWrite 2)) a b 1 0 := bit_tick rfl
  have r₃ : Run (op (.bitWrite 3)) b c 1 0 := bit_tick rfl
  have he : c = view dim 0 (flag (stage s 0 0 []) true) := by
    simp only [c,b,a,view,flag,stage,RationalTape.Store.mk.injEq, List.reverse_nil,hw,and_self,and_true]
    constructor
    · funext j
      rcases j with _ | _ | j
      · cases h : s.rat 0
        simp_all
      · cases h : s.rat 1
        simp_all
      · rfl
    · funext j
      rcases j with _ | _ | _ | _ | j <;> simp [hs,RationalTape.Tape.write,Function.update]
      all_goals funext i; by_cases h : i = 0 <;> simp [h]
  rw [← he]
  exact Tape.seq r₁ (Tape.seq r₂ r₃)

private def pushConst (b : Bool) : Program := .seq (op (.setFlag b)) (op .push)

private theorem push_bit (s : Store) : Run (op .push) s {s with queryRev := s.flag :: s.queryRev} 1 0 :=
  Tape.one (e := .base (.writeBit s.flag)) rfl 0 (by simp [isArithmetic]) (by simp [Event.rationals,RationalTape.Event.rational])

private theorem const_spec (dim pos : Bool → ℕ) (s : Store) (p q : ℕ) (w : Word) (b : Bool) :
    Carries dim pos (pushConst b) (stage s p q w) (stage s p q (w++[b])) 3 0 := by
  intro f
  let x := view dim pos (flag (stage s p q w) f)
  have r : Run (op (.setFlag b)) x (flag x b) 1 0 := bit_tick rfl
  refine ⟨b,?_⟩
  simpa [stage,flag,view,x,pushConst] using Tape.seq r (push_bit (flag x b))

private def dimWord : ℕ → Word := prefixWord (fun _ ↦ [true,true])

private theorem dimWord_frame (n : ℕ) : dimWord n ++ [false] = frame (encUnary n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : dimWord (n+1) = [true,true] ++ dimWord n := by
      simp [dimWord,prefixWord,List.range_succ_eq_map,List.flatMap_map]
    rw [h,List.append_assoc,ih]
    rfl

private def pushDim (b : Bool) : Program :=
  .seq (forHeader b (.seq (pushConst true) (pushConst true))) (pushConst false)

private theorem dim_spec (dim pos : Bool → ℕ) (s : Store) (b : Bool) (hb : pos b = 0)
    (p q : ℕ) (w : Word) :
    Carries dim pos (pushDim b) (stage s p q w) (stage s p q (w++frame (encUnary (dim b))))
      (23*dim b+15) 0 := by
  let state (i : ℕ) := stage s p q (w ++ dimWord i)
  have h := for_spec b hb (state := state) (n := 7) (a := 0) (fun i _ ↦ by
    have r₁ := const_spec dim (index pos b i) s p q (w ++ dimWord i) true
    have r₂ := const_spec dim (index pos b i) s p q ((w ++ dimWord i) ++ [true]) true
    simpa [state,dimWord,List.append_assoc] using carries_seq r₁ r₂)
  have g := const_spec dim pos s p q (w ++ dimWord (dim b)) false
  have hz := carries_seq h g
  have he : dimWord 0 = [] := rfl
  simpa +arith [state,he,dimWord_frame,List.append_assoc,pushDim] using hz

private def pushTest (a b : ℕ) : Program := .seq (op (.compare .lt a b)) (op .push)

private theorem test_spec (dim pos : Bool → ℕ) (s : Store) (p q : ℕ) (w : Word) (a b : ℕ) :
    let x := stage s p q w
    let v := decide ((x.rat a).read < (x.rat b).read)
    Carries dim pos (pushTest a b) x (stage s p q (w++[v])) 3 1 := by
  intro x v f
  let y := view dim pos (flag x f)
  have r : Run (op (.compare .lt a b)) y (flag y v) 1 1 :=
    Tape.one (e := .base (.comparison v)) rfl 1 (by simp [isArithmetic]) (by simp [Event.rationals,RationalTape.Event.rational])
  refine ⟨v,?_⟩
  simpa [x,y,stage,flag,view,pushTest] using Tape.seq r (push_bit (flag y v))

private theorem rat_move_spec (dim pos : Bool → ℕ) (s : Store) (p q : ℕ) (w : Word)
    (t : Bool) (d : RationalTape.Dir) :
    Carries dim pos (op (.ratMove (lane t) d)) (stage s p q w)
      (stage s (if t then p else nextPos d p) (if t then nextPos d q else q) w) 1 0 := by
  intro f
  refine ⟨f,bit_tick ?_⟩
  cases t <;> cases d <;>
    simp only [IntegerTape.step,IntegerTape.primitive,RationalTape.primitive,view,stage,flag,lane,Bool.toNat,
      RationalTape.Tape.move,nextPos,↓reduceIte,Option.getD_none,RationalTape.Store.mk.injEq,IntegerTape.Step.next.injEq,and_self,and_true,true_and,Bool.false_eq_true]
  all_goals funext j; rcases j with _ | _ | j <;> rfl

private def maskCell : Program :=
  .seq (pushConst true) (.seq (pushTest 2 1) (op (.ratMove 1 .right)))

private def matrixCell : Program :=
  .seq (pushTest 0 2) (.seq (pushTest 2 0) (op (.ratMove 0 .right)))

private theorem mask_cell (dim pos : Bool → ℕ) (s : Store) (p j : ℕ) (w : Word) :
    Carries dim pos maskCell (stage s p j w) (stage s p (j+1) (w++[true,maskBit s j])) 9 1 := by
  have h := test_spec dim pos s p j (w++[true]) 2 1
  have g := rat_move_spec dim pos s p j ((w++[true])++[maskBit s j]) true .right
  have r := carries_seq (const_spec dim pos s p j w true) (carries_seq h g)
  simpa [List.append_assoc,maskCell,lane,nextPos,maskBit,stage,RationalTape.Tape.read] using r

private theorem data_cell (dim pos : Bool → ℕ) (s : Store) (p j : ℕ) (w : Word) :
    Carries dim pos matrixCell (stage s p j w) (stage s (p+1) j (w++dataBits s p)) 9 2 := by
  have h := test_spec dim pos s p j w 0 2
  let v := decide ((s.rat 0).cell p < (s.rat 2).read)
  have g := test_spec dim pos s p j (w ++ [v]) 2 0
  have r := carries_seq h (carries_seq g (rat_move_spec dim pos s p j _ false .right))
  convert r using 1 <;> simp [List.append_assoc,dataBits,v,stage,RationalTape.Tape.read,matrixCell,lane,nextPos]
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h ↦ decide_eq_true (of_decide_eq_true h), fun h ↦ decide_eq_true (of_decide_eq_true h)⟩

private def maskPrefix (s : Store) := prefixWord (fun j ↦ [true,maskBit s j])
private def packetWord (s : Store) (r m : ℕ) :=
  frame (encUnary r) ++ frame (encUnary m) ++ maskPrefix s m ++ [false] ++ tableWord s r m

private def maskCode : Program := .seq (forHeader true maskCell) (pushConst false)
private def matrixCode : Program := forHeader false (forHeader true matrixCell)
private def rewindMatrix : Program := forHeader false (forHeader true (op (.ratMove 0 .left)))
private def readCode : Program := .seq markOrigins ((pushDim false).seq ((pushDim true).seq
  (maskCode.seq (matrixCode.seq rewindMatrix))))

private theorem mask_spec (dim : Bool → ℕ) (s : Store) (w : Word) :
    Carries dim 0 maskCode (stage s 0 0 w) (stage s 0 (dim true) (w ++ maskPrefix s (dim true) ++ [false]))
      (25*dim true+15) (dim true) := by
  let state i := stage s 0 i (w ++ maskPrefix s i)
  have h := for_spec (dim := dim) (pos := 0) true rfl (state := state) (n := 9) (a := 1) (fun i _ ↦ by
    simpa [state,maskPrefix,List.append_assoc] using mask_cell dim (index 0 true i) s 0 i (w++maskPrefix s i))
  have he : maskPrefix s 0 = [] := rfl
  simpa +arith [state,he,maskCode] using
    carries_seq h (const_spec dim 0 s 0 (dim true) (w++maskPrefix s (dim true)) false)

private theorem matrix_spec (dim : Bool → ℕ) (s : Store) (w : Word) :
    let r := dim false
    let m := dim true
    Carries dim 0 matrixCode (stage s 0 m w) (stage s (r*m) m (w++tableWord s r m))
      ((25*m+27)*r+11) ((2*m)*r) := by
  intro r m
  let state i := stage s (i*m) m (w ++ tableWord s i m)
  have h := for_spec (dim := dim) (pos := 0) false rfl (state := state) (n := 25*m+11) (a := 2*m) (fun i _ ↦ by
    let pos := index 0 false i
    let word := w ++ tableWord s i m
    let inner j := stage s (i*m+j) m (word ++ prefixWord (fun z ↦ dataBits s (i*m+z)) j)
    have g := for_spec (dim := dim) (pos := pos) true (by simp [pos,index]) (state := inner) (n := 9) (a := 2)
      (fun j _ ↦ by
        simpa [inner,List.append_assoc,Nat.add_assoc] using
          data_cell dim (index pos true j) s (i*m+j) m (word ++ prefixWord (fun z ↦ dataBits s (i*m+z)) j))
    simpa [state,inner,word,pos,tableWord,rowWord,Nat.add_mul,List.append_assoc,m] using g)
  simpa [state,tableWord,r,m,matrixCode] using h

private theorem rewind_spec (dim : Bool → ℕ) (s : Store) (w : Word) :
    let r := dim false
    let m := dim true
    Carries dim 0 rewindMatrix (stage s (r*m) m w) (stage s 0 m w)
      ((17*m+27)*r+11) 0 := by
  intro r m
  let state i := stage s (r*m-i*m) m w
  have h := for_spec (dim := dim) (pos := 0) false rfl (state := state) (n := 17*m+11) (a := 0) (fun i _ ↦ by
    let pos := index 0 false i
    let inner j := stage s (r*m-(i*m+j)) m w
    have g := for_spec (dim := dim) (pos := pos) true (by simp [pos,index]) (state := inner) (n := 1) (a := 0)
      (fun j _ ↦ by simpa [inner,nextPos,Nat.sub_sub,Nat.add_assoc] using
        rat_move_spec dim (index pos true j) s (r*m-(i*m+j)) m w false .left)
    simpa [state,pos,inner,Nat.add_mul,m] using g)
  simpa [state,r,m,rewindMatrix,lane] using h

private theorem read_free : OracleFree readCode := by
  repeat' constructor

private theorem read_spec (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) :
    let s := input A X
    ∃ z, Run readCode s z (250*(r+1)*(m+1)) (m+2*m*r) ∧
      z.queryRev = (packetWord s r m).reverse ∧ RationalTape.Fresh 4 z ∧
      (z.rat 0).pos = 0 ∧ z.tagRev = [] ∧ z.outputRev = [] := by
  intro s
  let dim := sizes r m
  have h₀ := mark_spec s dim (by
    funext j
    rcases j with _ | _ | j <;> rfl) rfl rfl rfl
  have h₁ := dim_spec dim 0 s false rfl 0 0 []
  have h₂ := dim_spec dim 0 s true rfl 0 0 (frame (encUnary r))
  let w := frame (encUnary r) ++ frame (encUnary m)
  have h₃ := mask_spec dim s w
  let v := w ++ maskPrefix s m ++ [false]
  have h₄ := matrix_spec dim s v
  have h₅ := rewind_spec dim s (v ++ tableWord s r m)
  have h := (carries_seq h₁ (carries_seq h₂ (carries_seq h₃ (carries_seq h₄ h₅)))) true
  obtain ⟨f,hf⟩ := h
  refine ⟨_,(Tape.seq h₀ hf).mono ?_ (by dsimp [dim,sizes]; omega),rfl,?_,rfl,rfl,rfl⟩
  · dsimp [dim,sizes]
    nlinarith
  · intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm]
    exact ⟨rfl, fun i ↦ rfl⟩

/-- Commands share a single head-first bit buffer. -/
private abbrev Cmd := Bool ⊕ RationalTape.Literal

private def cmdWord : Cmd → Word
  | .inl b => [true,b]
  | .inr .zero => [false,false,false]
  | .inr .one => [false,false,true]
  | .inr .negOne => [false,true,false]

private def cmdTags (cmds : List Cmd) := cmds.filterMap (fun c ↦ c.elim some (fun _ ↦ none))
private def cmdEntries (cmds : List Cmd) := cmds.filterMap (fun c ↦ c.elim (fun _ ↦ none) (fun v ↦ some v.value))

private def loadLiteral : Program := .seq (op .pop) (.branch
  (.seq (op .pop) (op (.literal 0 .negOne)))
  (.seq (op .pop) (.branch (op (.literal 0 .one)) (op (.literal 0 .zero)))))

private def outputOne : Program := .seq (op .pop) (.branch (.seq (op .pop) (op .emitTag))
  (.seq loadLiteral (.seq (op (.emitRat 0)) (op (.ratMove 0 .right)))))

private def writeCode : Program := .seq (op .pending) (.loop (.seq outputOne (op .pending)))

private theorem write_free : OracleFree writeCode := by repeat' constructor

private def painted (root : Store) (tags : Word) (entries : List ℚ) (buf : Word) (f : Bool) : Store :=
  {root with
    flag := f, queryRev := buf, tagRev := tags.reverse ++ root.tagRev,
    outputRev := entries.reverse ++ root.outputRev,
    rat := Function.update root.rat 0 ⟨entries.length, fun i ↦ entries[i]?.getD ((root.rat 0).cell i)⟩}

private theorem pop_run (s : Store) :
    Run (op .pop) s {s with flag := s.queryRev.headD false, queryRev := s.queryRev.tail} 1 0 :=
  bit_tick rfl

private theorem lit_run (s : Store) (v : RationalTape.Literal) :
    Run (op (.literal 0 v)) s (s.putRat 0 v.value) 1 0 :=
  Tape.one (e := .base (.store v.value)) rfl 0 (by simp [isArithmetic])
    (by intro q h; simp [Event.rationals,RationalTape.Event.rational] at h; subst q; cases v <;> decide)

private theorem tag_run (s : Store) : Run (op .emitTag) s {s with tagRev := s.flag :: s.tagRev} 1 0 :=
  bit_tick rfl

private def popped (s : Store) : Store := {s with flag := s.queryRev.headD false,queryRev := s.queryRev.tail}

private theorem load_run (root : Store) (tags : Word) (entries : List ℚ) (v : RationalTape.Literal) (buf : Word) :
    let s := painted root tags entries ((cmdWord (.inr v)).tail ++ buf) false
    let z := painted root tags entries buf (decide (v.value = 1))
    Run loadLiteral s (z.putRat 0 v.value) 7 0 := by
  intro s z
  have r₁ := pop_run s
  have r₂ := pop_run (popped s)
  have r₃ := lit_run (popped (popped s)) v
  unfold loadLiteral
  cases v with
  | negOne =>
    apply Tape.Run.mono (n := 6) (a := 0) _ (by decide) le_rfl
    apply Tape.seq (m := 4) (b := 0) r₁
    apply Tape.branch (n := 3)
    exact Tape.seq r₂ r₃
  | zero | one =>
    apply Tape.seq (m := 5) (b := 0) r₁
    apply Tape.branch (n := 4)
    apply Tape.seq (m := 2) (b := 0) r₂
    apply Tape.branch (n := 1)
    exact r₃

private theorem finish_literal (root : Store) (tags : Word) (entries : List ℚ) (buf : Word) (f : Bool)
    (v : RationalTape.Literal) :
    let s := (painted root tags entries buf f).putRat 0 v.value
    Run (.seq (op (.emitRat 0)) (op (.ratMove 0 .right))) s
      (painted root tags (entries++[v.value]) buf f) 3 0 := by
  intro s
  let u := {s with outputRev := v.value :: s.outputRev}
  have hr : (s.rat 0).read = v.value := by simp [s,RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write]
  have h : Run (op (.emitRat 0)) s u 1 0 :=
    Tape.one (e := .base (.store v.value)) (by simp [u,IntegerTape.step,IntegerTape.primitive,RationalTape.primitive,hr])
      0 (by simp [isArithmetic]) (by intro q hq; simp [Event.rationals,RationalTape.Event.rational] at hq
                                     subst q; cases v <;> decide)
  apply Tape.seq h (m := 1) (b := 0)
  apply bit_tick
  simp only [IntegerTape.step,IntegerTape.primitive,RationalTape.primitive,Option.getD_none,IntegerTape.Step.next.injEq,
    u,s,painted,RationalTape.Store.putRat,RationalTape.Tape.move,RationalTape.Tape.write,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    RationalTape.Store.mk.injEq,and_self,and_true,true_and,Function.update_self,Function.update_idem,
    List.length_append,List.length_singleton]
  congr 2
  funext i
  rcases lt_trichotomy i entries.length with hl | he | hg
  · simp [Function.update_of_ne hl.ne,List.getElem?_append_left hl]
  · subst i
    simp
  · simp [Function.update_of_ne hg.ne',List.getElem?_eq_none (by omega : entries.length ≤ i),
      List.getElem?_eq_none (by simp; omega : (entries ++ [v.value]).length ≤ i)]

private theorem one_run (root : Store) (tags : Word) (entries : List ℚ) (buf : Word) (c : Cmd) (f : Bool) :
    ∃ g, Run outputOne (painted root tags entries (cmdWord c ++ buf) f)
      (painted root (tags ++ cmdTags [c]) (entries ++ cmdEntries [c]) buf g) 16 0 := by
  cases c with
  | inl b =>
    let s := painted root tags entries ([true,b]++buf) f
    have h := Tape.seq (pop_run (popped s)) (tag_run (popped (popped s)))
    have t := Tape.branch (s := popped s) (p := .seq (op .pop) (op .emitTag))
      (q := .seq loadLiteral (.seq (op (.emitRat 0)) (op (.ratMove 0 .right)))) (n := 3) (a := 0) (by exact h)
    refine ⟨b,?_⟩
    simpa [outputOne,s,cmdTags,cmdEntries,cmdWord,popped,painted,List.filterMap_cons] using
      (Tape.seq (pop_run s) t).mono (m := 16) (by decide) le_rfl
  | inr v =>
    let s := painted root tags entries (cmdWord (.inr v) ++ buf) f
    have hr := load_run root tags entries v buf
    have hw := finish_literal root tags entries buf (decide (v.value = 1)) v
    have h := Tape.seq hr hw
    have t := Tape.branch (s := popped s) (p := .seq (op .pop) (op .emitTag))
      (q := .seq loadLiteral (.seq (op (.emitRat 0)) (op (.ratMove 0 .right)))) (n := 11) (a := 0) (z := painted root tags (entries++[v.value]) buf (decide (v.value = 1)))
      (by cases v <;> exact h)
    refine ⟨decide (v.value = 1),?_⟩
    simpa [outputOne,s,cmdTags,cmdEntries,cmdWord,List.filterMap_cons] using
      (Tape.seq (pop_run s) t).mono (m := 16) (by decide) le_rfl

private theorem pending_run (root : Store) (tags : Word) (entries : List ℚ) (buf : Word) (f : Bool) :
    Run (op .pending) (painted root tags entries buf f) (painted root tags entries buf (!buf.isEmpty)) 1 0 :=
  bit_tick rfl

private theorem write_loop (root : Store) (tags : Word) (entries : List ℚ) (cmds : List Cmd) :
    let w := cmds.flatMap cmdWord
    Run (.loop (.seq outputOne (op .pending))) (painted root tags entries w (!w.isEmpty))
      (painted root (tags ++ cmdTags cmds) (entries ++ cmdEntries cmds) [] false) (19*cmds.length+1) 0 := by
  induction cmds generalizing tags entries with
  | nil =>
    simpa [cmdTags,cmdEntries] using Tape.stop (.seq outputOne (op .pending)) (painted root tags entries [] false) rfl
  | cons c cs ih =>
    let w := cs.flatMap cmdWord
    obtain ⟨g,h⟩ := one_run root tags entries w c true
    have t := Tape.seq h (pending_run root _ _ w g)
    have hv := Tape.iter rfl t (ih _ _)
    have hne : (cmdWord c ++ w).isEmpty = false := by rcases c with b | v; rfl; cases v <;> rfl
    simpa [cmdTags,cmdEntries,List.flatMap_cons,w,← List.filterMap_append,List.append_assoc,
      Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,hne] using hv

private theorem write_spec (s : Store) (cmds : List Cmd) (hw : s.queryRev = cmds.flatMap cmdWord)
    (hpos : (s.rat 0).pos = 0) (ht : s.tagRev = []) (he : s.outputRev = []) :
    ∃ z, Run writeCode s z (19*cmds.length+3) 0 ∧ z.result = (cmdTags cmds,cmdEntries cmds) ∧
      ∀ i : Fin (cmdEntries cmds).length, (z.rat 0).cell i.val = (cmdEntries cmds)[i] := by
  have hinit : painted s [] [] (cmds.flatMap cmdWord) s.flag = s := by
    simp only [painted,← hw,List.reverse_nil,List.nil_append,List.length_nil,List.getElem?_nil,Option.getD_none]
    have hh : (⟨0,(s.rat 0).cell⟩ : RationalTape.Tape ℚ) = s.rat 0 := by
      exact congrArg (fun n ↦ (⟨n,(s.rat 0).cell⟩ : RationalTape.Tape ℚ)) hpos.symm
    rw [hh,Function.update_eq_self]
  have h := Tape.seq (pending_run s [] [] (cmds.flatMap cmdWord) s.flag) (write_loop s [] [] cmds)
  rw [hinit] at h
  refine ⟨_,h.mono (by omega) le_rfl,?_,?_⟩
  · simp [painted,RationalTape.Store.result,ht,he]
  · intro i
    simp [painted,i.isLt]
abbrev packetEnc := encPair encUnary (encPair encUnary (encPair encBits encBits))
private theorem packet_eq (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) :
    packetEnc (packet A X) = packetWord (input A X) r m := by
  simp [encPair,packet,encBits,packetWord,frame,maskPrefix,prefixWord,List.flatMap_map,List.append_assoc]

private theorem packet_size (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) :
    (packetEnc (packet A X)).length + 1 ≤ 10 * (r+m+1)^2 := by
  let s := input A X
  have hm : (maskPrefix s m).length = m*2 := prefix_length _ _ _ (fun _ _ ↦ rfl)
  have hd : (tableWord s r m).length = r*(m*2) :=
    prefix_length _ _ _ (fun _ _ ↦ prefix_length _ _ _ (fun _ _ ↦ rfl))
  rw [packet_eq]
  change (packetWord s r m).length + 1 ≤ _
  simp [packetWord,hm,hd]
  nlinarith

private theorem input_fits (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) (hA : FullRowRankTU A) :
    Fits (input A X) 3 := by
  have hget (xs : List ℚ) (hs : ∀ x ∈ xs, RationalTape.ratSize x ≤ 3) (j : ℕ) :
      RationalTape.ratSize (xs[j]?.getD 0) ≤ 3 := by
    by_cases h : j < xs.length
    · rw [List.getElem?_eq_getElem h]
      exact hs _ (List.getElem_mem ..)
    · rw [List.getElem?_eq_none (by omega)]
      decide
  refine ⟨?_,by simp [input,IntegerTape.initial,RationalTape.initial]⟩
  intro t j
  rcases t with _ | _ | t
  · apply hget
    intro q hq
    obtain ⟨_,hi,hj⟩ := List.mem_flatten.mp hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
    obtain ⟨u,hu⟩ := hA.1.apply i j
    change RationalTape.ratSize (A i j : ℚ) ≤ 3
    rw [← hu]
    cases u <;> decide
  · apply hget
    rintro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    split <;> decide
  · change RationalTape.ratSize 0 ≤ 3
    decide

private def revEnc {α : Type} (e : α ↪ Word) : α ↪ Word :=
  ⟨fun a ↦ (e a).reverse,fun _ _ h ↦ e.injective (List.reverse_inj.mp h)⟩

private theorem reverse_input {α β : Type} {e : α ↪ Word} {g : β ↪ Word} {f : α → β}
    (hf : ComputableTidilyInPolyTime f e g) : ComputableTidilyInPolyTime f (revEnc e) g := by
  have h := ComputableTidilyInPolyTime.bitsReverse.comp (ComputableTidilyInPolyTime.encode (revEnc e))
  have hh : ComputableTidilyInPolyTime id (revEnc e) e :=
    h.of_enc_eq (fun a ↦ (List.reverse_reverse (e a)).symm)
  exact hf.comp hh

/-- Costed and prefix-safe implementation of a raw polynomial bit algorithm.
The numerical comparisons occur only while reading the input. -/
private theorem factors_program (f : Packet → Word) (hf : ComputableTidilyInPolyTime f packetEnc encBits) :
    ∃ (prog : Program) (C d : ℕ), OracleFree prog ∧ ∀ {r m} (A : Matrix (Fin r) (Fin m) ℤ)
      (X : Finset (Fin m)) (s : ℕ) (post : Factor X s → Factor Xᶜ s → Prop),
      FullRowRankTU A → 0 < r → ∀ (cs : List Cmd) (L : Factor X s) (R : Factor Xᶜ s),
      f (packet A X) = cs.flatMap cmdWord →
      cmdTags cs = List.replicate L.rows true ++ [false] ++ List.replicate R.rows true →
      cmdEntries cs = factorEntries L ++ factorEntries R →
      FullRowRankTU L.matrix → FullRowRankTU R.matrix → post L R →
      ComputesFactors prog C d A X post := by
  have h := (ComputableTidilyInPolyTime.bitsReverse.comp (reverse_input hf)).computableInPolyTime
  obtain ⟨p,c,d,hp,run⟩ := compile h
  obtain ⟨b,e,hb⟩ := hf.polyBounded_length.exists_le
  let D := max 2 (2 * max d e)
  let C := 260 + (c+19*b)*10^(max d e)
  refine ⟨readCode.seq (p.seq writeCode),C,D,⟨read_free,hp,write_free⟩,?_⟩
  intro r m A X k post hA hpos cs L R out tags entries hL hR hpost
  let x := packet A X
  let N := r+m+1
  obtain ⟨u,hu,hw,fresh,orig,ht,he⟩ := read_spec A X
  obtain ⟨v,hv,vr,vt,ve,vw⟩ := run u x fresh (by change u.queryRev = (packetEnc (packet A X)).reverse; rwa [packet_eq])
  change v.queryRev = (f x).reverse.reverse at vw
  rw [List.reverse_reverse,out] at vw
  obtain ⟨z,hz,zout,zcells⟩ := write_spec v cs vw (by rw [vr]; exact orig) (vt.trans ht) (ve.trans he)
  obtain ⟨t,exec,steps,arith,writes⟩ := Tape.seq hu (Tape.seq hv hz)
  have hlen : cs.length ≤ (cs.flatMap cmdWord).length := by
    clear * - cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hlen : 1 ≤ (cmdWord c).length := by rcases c with b | v; exact Nat.le_succ _; cases v <;> decide
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hN : 0 < N := by dsimp [N]; omega
  have hsize := packet_size A X
  change (packetEnc x).length+1 ≤ 10*N^2 at hsize
  have bound (j : ℕ) (hj : j ≤ max d e) :
      ((packetEnc x).length+1)^j ≤ 10^(max d e)*N^D := calc
    _ ≤ (10*N^2)^j := Nat.pow_le_pow_left hsize _
    _ = 10^j * N^(2*j) := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj)
      (Nat.pow_le_pow_right hN (le_max_of_le_right (by omega)))
  have ho : cs.length ≤ b * (10^max d e * N^D) := hlen.trans ((out ▸ hb x).trans
    (Nat.mul_le_mul_left b (bound e (le_max_right ..))))
  have hi := Nat.mul_le_mul_left c (bound d (le_max_left ..))
  have hQ : N^2 ≤ N^D := Nat.pow_le_pow_right hN (le_max_left ..)
  have hsum : (r+1)*(m+1) ≤ N^2 := by dsimp [N]; nlinarith
  have hone : 1 ≤ N^D := Nat.one_le_pow _ _ hN
  have htime : t.length ≤ C*N^D := by
    change t.length ≤ 1+250*(r+1)*(m+1)+(1+c*((packetEnc x).reverse.length+1)^d+(19*cs.length+3)) at steps
    rw [List.length_reverse] at steps
    dsimp only [C]
    nlinarith only [steps,ho,hi,hsum,hQ,hone]
  have hsmall : 3 ≤ C*N^D := (show 3 ≤ C by dsimp [C]; omega).trans
    (by simpa using Nat.mul_le_mul_left C hone)
  have fits := input_fits A X hA
  refine ⟨t,z,L,R,exec,⟨htime,⟨fun j i ↦ (fits.1 j i).trans hsmall,fun q hq ↦ (fits.2 q hq).trans hsmall⟩,
    fun a ha q hq ↦ (writes a ha q hq).trans hsmall⟩,?_,prefix_ternary fits writes,?_,?_,hL,hR,hpost⟩
  · have hl : 3 ≤ C := by dsimp [C]; omega
    simp only [Nat.add_zero] at arith
    cases m with
    | zero => simpa using arith
    | succ m =>
      have hr : 1 ≤ r := hpos
      have hc := Nat.mul_le_mul_right (r*(m+1)^2) hl
      nlinarith [Nat.mul_le_mul_right (m+1) hr,Nat.mul_le_mul_left r (show m+1 ≤ (m+1)^2 by nlinarith)]
  · simpa [tags,entries] using zout
  · let P (xs : List ℚ) := ∀ i : Fin xs.length, (z.rat 0).cell i.val = xs[i]
    exact Eq.mp (congrArg P entries) zcells

end GroupOptimization.GeneralDeltaIP.Paper.S2.FactorTape
