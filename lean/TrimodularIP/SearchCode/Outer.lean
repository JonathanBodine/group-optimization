import TrimodularIP.Adaptive.Token
import TrimodularIP.SearchCode.Separation
import TrimodularIP.SearchCode.BoxCode
import TrimodularIP.Algorithm.OuterSearch

/-!
# Timed outer call of Lemma 3.5

The input can carry fixed auxiliary data for the query procedure, such as
the initial chart. The projected search matrix is built from the unit box
and threshold. No hidden set or threshold answer is required as input.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open GroupSFM.Machine GroupConstrainedIP Margin
open scoped Classical

structure OuterJob where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Fin n → ℤ
  t : ℤ
  T : ℕ
  aux : Value

namespace OuterJob
variable (I : OuterJob)

def data : Value :=
  .pair (I.X.encoded I.w) (.pair (.rat I.t) (.pair (token I.m I.T) I.aux))

def src := Value.pair (Seed.seed true) I.data

def accept (v : Value) := ∃ b, v = .bit b ∧ I.X.TrialAnswer I.w I.t I.T b

def problem : Problem where
  k := I.m
  P := I.X.boxLP I.w I.t
  data := I.data
  S := I.X.hidden I.w I.t
  accept := I.accept
  box := by
    rw [boxLP_points]
    rintro _ ⟨u,hu,rfl⟩ i
    exact hu.1.1 i
  sub := by
    rw [boxLP_points]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨hx.1,hx.real⟩,rfl⟩

def answer (u : Query I.m) (v : Value) :=
  ∃ r : Reply I.m Bool, v = Code.encode (r.map Value.bit id) ∧
    Sound (I.X.hidden I.w I.t) (I.X.TrialAnswer I.w I.t I.T) u r

theorem answers {u : Query I.m} {v : Value} (h : I.answer u v) :
    I.problem.answers u v := by
  obtain ⟨r,he,hr⟩ := h
  refine ⟨r.map Value.bit id,he,?_⟩
  cases r with
  | inl b => exact ⟨b,rfl,hr⟩
  | inr c => exact ⟨hr.1,hr.2⟩

def decode : Value → Value
  | .pair (.bit true) v => v
  | _ => .bit false

theorem decode_valid {v : Value} (h : I.problem.result v) : I.accept (decode v) := by
  rcases h with ⟨a,rfl,ha⟩ | ⟨rfl,h⟩
  · exact ha
  refine ⟨false,rfl,trial_no ?_⟩
  rintro ⟨x,hx⟩
  have hm : I.X.slack (Circuits.realVec x) ∈ I.problem.S := ⟨x,hx,rfl⟩
  rw [h] at hm
  exact hm

variable {Ω : Type} {F : Ω → OuterJob}

def Timed (F : Ω → OuterJob) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i u, toReal u ∈ (F i).X.Relaxed (F i).w (F i).t →
    Runs q d e (size (.pair (F i).src (.rats u))) (.pair (F i).src (.rats u))
      ((F i).answer u)

theorem Timed.oracle (h : Timed F) : Problem.TimedOracle (fun i ↦ (F i).problem) := by
  obtain ⟨q,d,e,h⟩ := h
  refine ⟨q,d,e,fun i u hu ↦ ?_⟩
  change liftQ u ∈ ((F i).X.boxLP (F i).w (F i).t).points at hu
  rw [boxLP_points] at hu
  obtain ⟨t,v,he,hs,ht,hb,hv⟩ := h i u hu
  exact ⟨t,v,he,hs,ht,hb,(F i).answers hv⟩

theorem prepare (F : Ω → OuterJob) :
    Binary (fun i ↦ (F i).src) (fun i ↦ (F i).problem.source) := by
  have arg := Binary.arg (fun _ : Ω ↦ Seed.seed true) (fun i ↦ (F i).data)
  exact arg.pair (Binary.map arg.fst arg.snd fun _ h ↦
    boxCode (X := fun i ↦ (F i).X) (w := fun i ↦ (F i).w) (t := fun i ↦ (F i).t)
      h.fst h.snd.fst)

theorem decodeCode {x v : Ω → Value} (seed : Binary x (fun _ ↦ Seed.seed true))
    (hv : Binary x v) (h : ∀ i, (F i).problem.result (v i)) :
    Binary x (fun i ↦ decode (v i)) := by
  have shape (i) : ∃ (b : Bool) (a : Value), v i = .pair (.bit b) a := by
    rcases h i with ⟨a,ha,_⟩ | ⟨ha,_⟩
    · exact ⟨true,a,ha⟩
    exact ⟨false,.bit false,ha⟩
  choose b a e using shape
  refine Binary.map seed (hv.congr e) fun D g ↦ ?_
  refine (g.fst.holds.ite g.snd (.no D)).congr fun i ↦ ?_
  rw [e]
  cases b i <;> rfl

/-- The complete outer search under the query procedure hypothesis. -/
theorem threshold_of_query (h : Timed F) :
    Procedure (fun i ↦ (F i).src) (fun i ↦ (F i).accept) := by
  obtain ⟨v,hv,ok⟩ := Procedure.iff_binary.mp (Problem.separation h.oracle)
  have seed := (Binary.arg (fun _ : Ω ↦ Seed.seed true) (fun i ↦ (F i).data)).fst
  have out := decodeCode (F := F) seed ((prepare F).seq hv) ok
  exact Procedure.iff_binary.mpr ⟨_,out,fun i ↦ (F i).decode_valid (ok i)⟩

end OuterJob
end GroupOptimization.TrimodularIP.UnitBox
