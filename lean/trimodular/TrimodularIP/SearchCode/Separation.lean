import TrimodularIP.SearchCode.Problem
import GroupOptimization.RAM.Optimization
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Feasible

/-!
# Timed fixed-margin separation

The initial test handles empty systems before the dimension-zero branch.
For positive dimensions the distance call is made once per active body
and only a near reply is passed on to the given procedure.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin.Problem

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates Code
variable {Ω : Type} {F : Ω → Problem} {a : Oracle F} {s : LPSolver}

def near {k : ℕ} : Projection k → Bool
  | .near _ => true
  | .far _ => false

def row {k : ℕ} : Projection k → Query k
  | .near u => u
  | .far b => b

theorem queryCode (ha : Implements F a) (y : ∀ i, Query (F i).k)
    (p : ∀ i, Projection (F i).k)
    (hp : ∀ i, Projection.ValidFor (F i).P.points (y i) (p i)) :
    Binary (fun i ↦ .pair (.pair (Seed.seed true) (F i).data) (p i).encode)
      (fun i ↦ encode (ask (fun _ ↦ p i) (a i) (y i))) := by
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (p i).encode)
  have r := arg.snd.congr (z := fun i ↦ .pair (.bit (decide (near (p i) = true)))
    (.rats (row (p i)))) (fun i ↦ by cases p i <;> rfl)
  apply Binary.split r.fst
  · let π := Subtype.val (p := fun i ↦ near (p i) = true)
    have h (i) : liftQ (row (p (π i))) ∈ (F (π i)).P.points := by
      have he : near (p (π i)) = true := i.2
      have hv := hp (π i)
      cases e : p (π i) with
      | far b => simp [e,near] at he
      | near u => rw [e] at hv; exact hv.1
    have call := (ha.pull π).call _ h
    refine (((arg.fst.pair r.snd).pull π).seq call).congr fun i ↦ ?_
    have he : near (p (π i)) = true := i.2
    unfold ask
    dsimp only [π] at he ⊢
    cases e : p i.1 <;> simp [e,near,row] at *
  refine (arg.snd.pull Subtype.val).congr fun i ↦ ?_
  have he := i.2
  unfold ask
  cases e : p i.1 <;> simp [e,near,Projection.encode,encode] at *

theorem oneCode (ha : Implements F a) (ok : LPCorrect s) (prog : LPProgram.{0} s)
    (pos : ∀ i, 0 < (F i).k) (hne : ∀ i, (F i).P.points.Nonempty)
    (y : ∀ i, Query (F i).k) :
    Binary (fun i ↦ .pair (F i).source (.rats (y i)))
      (fun i ↦ encode (ask ((F i).P.project s) (a i) (y i))) := by
  have arg := Binary.arg (fun i ↦ (F i).source) (fun i ↦ .rats (y i))
  have p := Binary.map arg.fst.fst.fst (arg.fst.snd.pair arg.snd)
    (fun _ h ↦ projectCode (P := fun i ↦ (F i).P) prog h.fst h.snd pos)
  have q := queryCode ha y (fun i ↦ (F i).P.project s (y i))
    (fun i ↦ (F i).P.project_valid ok (pos i) (hne i) (y i))
  exact (arg.fst.fst.pair p).seq q

theorem positiveCode (ha : Implements F a) (ok : LPCorrect s) (prog : LPProgram.{0} s)
    (pos : ∀ i, 0 < (F i).k) (hne : ∀ i, (F i).P.points.Nonempty) :
    Binary (fun i ↦ (F i).source)
      (fun i ↦ output (walk (ask ((F i).P.project s) (a i)) (32 * (F i).k ^ 4 + 1) 0)) := by
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (F i).P.encode)
  have hk := Binary.map arg.fst.fst arg.snd (fun _ h ↦ h.snd.snd.snd.len)
  let π := fun i : Grid (fun i ↦ (F i).k) ↦ i.1
  exact walkCode (f := fun i ↦ ask ((F i).P.project s) (a i))
    (oneCode (ha.pull π) ok prog (fun i ↦ pos i.1) (fun i ↦ hne i.1) (fun i ↦ i.2.1))
    arg.fst.fst hk pos

theorem nonemptyCode (ha : Implements F a) (ok : LPCorrect s) (prog : LPProgram.{0} s)
    (hn : ∀ i, ((F i).P.test s).tag ≠ 0) :
    Binary (fun i ↦ (F i).source) (fun i ↦ output ((F i).run s (a i))) := by
  have ne := fun i ↦ ((F i).P.test_iff ok).mp (hn i)
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (F i).P.encode)
  have hk := Binary.map arg.fst.fst arg.snd (fun _ h ↦ h.snd.snd.snd.len)
  apply Binary.split (Binary.map arg.fst.fst hk fun D g ↦ g.eq (.zero D))
  · let π := Subtype.val (p := fun i ↦ (F i).k = 0)
    have hz := Binary.map arg.fst.fst hk fun _ g ↦ zeroVector g
    have call := (ha.pull π).call (fun _ ↦ 0)
      (fun i ↦ (F (π i)).zero_mem (ne (π i)) i.2)
    have h := ((arg.fst.pair hz).pull π).seq call
    exact (outputCode (arg.fst.fst.pull π) h).congr fun i ↦ by simp [run,hn,i.2,π]
  let π := Subtype.val (p := fun i ↦ ¬(F i).k = 0)
  have out := positiveCode (ha.pull π) ok prog (fun i ↦ Nat.pos_of_ne_zero i.2)
    (fun i ↦ ne (π i))
  exact out.congr fun i ↦ by simp [run,hn,i.2,π]

theorem runCode (ha : Implements F a) (ok : LPCorrect s) (prog : LPProgram.{0} s) :
    Binary (fun i ↦ (F i).source) (fun i ↦ output ((F i).run s (a i))) := by
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (F i).P.encode)
  have test := Binary.map arg.fst.fst arg.snd (fun _ h ↦ testCode (P := fun i ↦ (F i).P) prog h)
  apply Binary.split test
  · have no := Binary.map arg.fst.fst arg.snd fun D _ ↦ (Run.no D).both (.no D)
    exact (no.pull Subtype.val).congr fun i ↦ by simp [run,i.2,output,noResult]
  exact nonemptyCode (ha.pull Subtype.val) ok prog (fun i ↦ i.2)

/-- Lemma 3.1. One uniform program and two uniform degree bounds.
No access to S, and no dependence on a width bound for S. -/
theorem separation (h : TimedOracle F) :
    Procedure (fun i ↦ (F i).source) (fun i ↦ (F i).result) := by
  obtain ⟨s,ok,prog⟩ := lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  obtain ⟨a,ha,good⟩ := select_oracle h
  exact Procedure.iff_binary.mpr ⟨_,runCode ha ok prog,fun i ↦ (F i).run_valid ok (good i)⟩

end GroupOptimization.TrimodularIP.Margin.Problem
