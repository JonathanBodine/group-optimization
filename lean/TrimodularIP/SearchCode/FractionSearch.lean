import TrimodularIP.SearchCode.Detail
import TrimodularIP.SearchCode.Separation

/-!
# Specialization for integral displays in the two nested searches

The near branch passes explicit numerators and positive denominators
to the supplied procedure. This matters for the TU solver's cost input.
The case used here has a nonempty region and positive dimension.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin.Problem

open Matrix GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates IP Code
open scoped Classical

variable {Ω : Type} {F : Ω → Problem} {s : LPSolver}

def fractionQuery (I : Problem) (x : Fractions I.k) :=
  Value.pair (.pair (Seed.seed true) I.data) (.fractions x)

def FractionOracle (F : Ω → Problem) :=
  ∃ (q : ICode) (d e : ℕ), ∀ i (x : Fractions (F i).k),
    liftQ x.val ∈ (F i).P.points →
    Runs q d e (size ((F i).fractionQuery x)) ((F i).fractionQuery x) ((F i).answers x.val)

theorem FractionOracle.pull {Ξ : Type} (h : FractionOracle F) (π : Ξ → Ω) :
    FractionOracle (fun i ↦ F (π i)) := by
  obtain ⟨q,d,e,h⟩ := h
  exact ⟨q,d,e,fun i ↦ h (π i)⟩

def stepAnswer (I : Problem) (y : Query I.k) (out : Value) :=
  ∃ r, out = encode r ∧ Valid I.S I.accept y (eps I.k) r

theorem use_near (I : Problem) (hk : 0 < I.k) (y : Query I.k)
    (r : I.P.Detail) (hr : r.valid y) (hc : r.close)
    {out : Value} (ho : I.answers r.point.val out) : I.stepAnswer y out := by
  obtain ⟨a,he,ha⟩ := ho
  refine ⟨a,he,?_⟩
  cases a with
  | inl b => exact ha
  | inr c => exact ⟨ha.1,fun w hw ↦ shift_near hk ha.1 (r.near hr hc).2 (ha.2 w hw)⟩

theorem use_far (I : Problem) (y : Query I.k)
    (r : I.P.Detail) (hr : r.valid y) (hc : ¬r.close) :
    I.stepAnswer y (.pair (.bit false) (.rats r.cut)) := by
  have h := r.far hr hc
  exact ⟨.inr r.cut,rfl,h.1,fun w hw ↦ (h.2 w (I.sub hw)).le⟩

theorem consult (h : FractionOracle F) (hk : ∀ i, 0 < (F i).k)
    (y : ∀ i, Query (F i).k) (r : ∀ i, (F i).P.Detail) (hr : ∀ i, (r i).valid (y i)) :
    Procedure (fun i ↦ .pair (.pair (Seed.seed true) (F i).data) (r i).encode)
      (fun i ↦ (F i).stepAnswer (y i)) := by
  let src := fun i ↦ Value.pair (.pair (Seed.seed true) (F i).data) (r i).encode
  let E := binaryEnv src
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (r i).encode)
  let C := fun i ↦ (r i).x.val 0 ≤ eps (F i).k
  suffices out : Program.Computes E (fun i ↦ (F i).stepAnswer (y i)) from
    Procedure.iff_binary.mpr out
  refine Program.branchAct (C := C) arg.snd.fst ?_ ?_
  · let π := Subtype.val (p := C)
    obtain ⟨q,d,e,hq⟩ := h
    have hv (i) := hq (π i) (r (π i)).point ((r (π i)).near (hr (π i)) i.2).1
    have sub : Procedure (fun i ↦ (F (π i)).fractionQuery (r (π i)).point)
        (fun i ↦ (F (π i)).answers (r (π i)).point.val) := ⟨q,d,e,hv⟩
    obtain ⟨v,hv,ok⟩ := Procedure.iff_binary.mp sub
    have prep := (arg.fst.pair arg.snd.snd.fst).pull π
    exact ⟨v,prep.seq hv,fun i ↦ (F (π i)).use_near (hk (π i)) (y (π i))
      (r (π i)) (hr (π i)) i.2 (ok i)⟩
  have no := Binary.map arg.fst.fst arg.snd.snd.snd fun D g ↦ (Run.no D).both g
  exact ⟨_,Program.actOn no (fun i ↦ ¬C i),
    fun i ↦ (F i.1).use_far (y i.1) (r i.1) (hr i.1) i.2⟩

theorem fractionStep (h : FractionOracle F) (ok : LPCorrect s) (prog : LPProgram.{0} s)
    (hint : ∀ i, (F i).P.Integral) (hk : ∀ i, 0 < (F i).k)
    (hne : ∀ i, (F i).P.points.Nonempty)
    (y : ∀ i, Query (F i).k) (hg : ∀ i, OnGrid (y i)) :
    Procedure (fun i ↦ .pair (F i).source (.rats (y i)))
      (fun i ↦ (F i).stepAnswer (y i)) := by
  let src := fun i ↦ Value.pair (F i).source (.rats (y i))
  have arg := Binary.arg (fun i ↦ (F i).source) (fun i ↦ .rats (y i))
  have raw : SP (binaryEnv src) src := Run.arg _
  obtain ⟨r,hr,v⟩ := detailProgram (P := fun i ↦ (F i).P) (y := y) ok prog
    raw.fst.snd raw.snd hint hk hne hg
  have p := Binary.arith arg arg.fst.fst.fst hr
  obtain ⟨v,hv,ho⟩ := Procedure.iff_binary.mp (consult h hk y r v)
  exact Procedure.iff_binary.mpr ⟨v,(arg.fst.fst.pair p).seq hv,ho⟩

theorem stepFamily (h : FractionOracle F) (hint : ∀ i, (F i).P.Integral)
    (hk : ∀ i, 0 < (F i).k) (hne : ∀ i, (F i).P.points.Nonempty) :
    ∃ f : Oracle F, TimedStep (fun i ↦ (F i).source) f ∧
      ∀ i y, OnGrid y → Valid (F i).S (F i).accept y (eps (F i).k) (f i y) := by
  obtain ⟨s,ok,prog⟩ := lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  let π := fun i : Grid (fun i ↦ (F i).k) ↦ i.1
  have step := fractionStep (h.pull π) ok prog (fun i ↦ hint i.1) (fun i ↦ hk i.1)
    (fun i ↦ hne i.1) (fun i ↦ i.2.val) (fun i ↦ i.2.2)
  obtain ⟨v,hv,ho⟩ := Procedure.iff_binary.mp step
  choose a he ha using ho
  let f : Oracle F := fun i y ↦ if hy : OnGrid y then a ⟨i,y,hy⟩ else .inr 0
  refine ⟨f,hv.congr (fun i ↦ ?_),fun i y hy ↦ ?_⟩
  · rw [he]
    simp [f,i.2.2]
    rfl
  simp only [f,dite_eq_left hy]
  exact ha ⟨i,y,hy⟩

theorem fractionSearch (h : FractionOracle F) (hint : ∀ i, (F i).P.Integral)
    (hk : ∀ i, 0 < (F i).k) (hne : ∀ i, (F i).P.points.Nonempty) :
    Procedure (fun i ↦ (F i).source) (fun i ↦ (F i).result) := by
  obtain ⟨f,hf,hv⟩ := stepFamily h hint hk hne
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (F i).P.encode)
  have dim := Binary.map arg.fst.fst arg.snd (fun _ g ↦ g.snd.snd.snd.len)
  refine Procedure.iff_binary.mpr ⟨_,walkCode hf arg.fst.fst dim hk,fun i ↦ ?_⟩
  have v := fixedMarginSearch (hk i) (fun w hw ↦ (F i).box w ((F i).sub hw)) (hv i)
  cases e : walk (f i) (32 * (F i).k ^ 4 + 1) 0 with
  | none => rw [e] at v; exact .inr ⟨rfl,v⟩
  | some a => rw [e] at v; exact .inl ⟨a,rfl,v⟩

end GroupOptimization.TrimodularIP.Margin.Problem
