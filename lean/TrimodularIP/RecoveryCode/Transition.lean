import TrimodularIP.RecoveryCode.TrialCode
import TrimodularIP.Adaptive.TokenCode

/-! # An adaptive transition for every legal trial parameter -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

structure Search where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  a : ℤ
  b : ℤ
  k : ℕ
  valid : X.Admissible
  win : Window X w a b k

def Search.input (J : Search) : Value :=
  .pair (Seed.seed true) (.pair (J.X.encoded J.w) (.pair (.integerPair J.a J.b) (.idx J.k)))

abbrev Param := {T : ℕ // 2 ≤ T}

def ticket (p : Search × Param) : Value := .pair p.1.input (token p.1.m p.2.val)

structure Driver where
  stop : Search × Param → Bool
  answer : Search × Param → Value
  correct : ∀ p, Outcome p.1.X p.1.w p.2.val (stop p) (answer p)
  code : Binary ticket (fun p ↦ .pair (.bit (stop p)) (answer p))
  test : Tester
  access : Access test
  agrees : ∀ p, MatchesPlan test p.1.X p.1.w p.2.val p.1.a p.1.b (stop p) (answer p)

theorem driver (tests : PaddedTests) : Nonempty Driver := by
  obtain ⟨q,hq⟩ := getAccess tests
  have d : Binary ticket ticket := Act.arg _ rfl
  obtain ⟨_,ho,ok⟩ := trialCode (Ω := Search × Param)
    (X := fun p ↦ p.1.X) (w := fun p ↦ p.1.w) (T := fun p ↦ p.2.val)
    (a := fun p ↦ p.1.a) (b := fun p ↦ p.1.b) (k := fun p ↦ p.1.k)
    hq (fun p ↦ p.1.valid) (fun p ↦ p.2.property)
    d.fst.fst d.fst.snd.fst d.snd d.fst.snd.snd.fst d.fst.snd.snd.snd (fun p ↦ p.1.win)
  choose stop y he hy agree using ok
  exact ⟨stop,y,hy,actCongr ho he,q,hq,agree⟩

structure Phase where
  trial : Param
  halted : Bool
  data : Value

def Phase.pack (s : Phase) (m : ℕ) : Value :=
  .pair (.bit s.halted) (if s.halted then s.data else token m s.trial.val)

def initial : Phase := ⟨⟨2,le_rfl⟩,false,.bit false⟩

namespace Driver

variable (D : Driver)

def active (p : Search × Param) : Phase :=
  if D.stop p then ⟨p.2,true,D.answer p⟩
  else ⟨⟨p.2.val+p.2.val,p.2.property.trans (Nat.le_add_right ..)⟩,false,.bit false⟩

def step (J : Search) (s : Phase) := if s.halted then s else D.active (J,s.trial)

def history (J : Search) : ℕ → Phase
  | 0 => initial
  | i+1 => D.step J (history J i)

/-- Sequence the combined trial exactly once, then branch on the shared result. -/
theorem activeCode : Binary ticket (fun p ↦ (D.active p).pack p.1.m) := by
  have a : Binary ticket ticket := Act.arg _ rfl
  refine (a.pair D.code).seq ?_
  have d := Binary.arg ticket (fun p ↦ .pair (.bit (D.stop p)) (D.answer p))
  refine Binary.split (C := fun p ↦ D.stop p = true)
    (d.snd.fst.congr fun _ ↦ by simp) ?_ ?_
  · exact (d.snd.pull Subtype.val).congr fun i ↦ by simp [active,Phase.pack,i.property]
  let π := Subtype.val (p := fun p ↦ ¬ D.stop p = true)
  have b := d.pull π
  have dbl := Binary.map b.fst.fst.fst b.fst.snd fun _ h ↦
    tokenDouble (m := fun i ↦ (π i).1.m) (T := fun i ↦ (π i).2.val) h
  exact (b.snd.fst.pair dbl).congr fun i ↦ by
    simp [π,active,Phase.pack,Bool.eq_false_iff.mpr i.property]

def args (p : Search × Phase) : Value := .pair p.1.input (p.2.pack p.1.m)

theorem transition : Binary args (fun p ↦ (D.step p.1 p.2).pack p.1.m) := by
  have a : Binary args args := Act.arg _ rfl
  refine Binary.split (C := fun p : Search × Phase ↦ p.2.halted = true)
    (a.snd.fst.congr fun _ ↦ by simp) ?_ ?_
  · exact (a.snd.pull Subtype.val).congr fun i ↦ by simp [step,i.property]
  let π := Subtype.val (p := fun p : Search × Phase ↦ ¬ p.2.halted = true)
  let f := fun i ↦ ((π i).1,(π i).2.trial)
  have b := a.pull π
  have ht : Binary (fun i ↦ args (π i)) (fun i ↦ ticket (f i)) :=
    (b.fst.pair b.snd.snd).congr fun i ↦ by simp [ticket,f,π,i.property]
  exact (ht.seq (D.activeCode.pull f)).congr fun i ↦ by simp [step,f,π,i.property]

end Driver

end GroupOptimization.TrimodularIP.UnitBox.Recovery
