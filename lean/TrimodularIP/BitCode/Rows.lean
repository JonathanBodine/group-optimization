import TrimodularIP.BitCode.TreeCode

/-!
# Lemma 3.3(a). The timed search on the original rows
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Job

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable (I : Job)

def start : Node := ⟨I,∅⟩

def cut := Value.pair (.bit false) (.integerVector (I.X.cutRow I.u I.J))

theorem cut_correct (h : I.start.reply I.K miss) : I.ok I.cut :=
  .inr ⟨_,rfl,I.separated h⟩

theorem done {b : Bool} {z : Value}
    (hy : b = true → I.found (.pair (.bit b) z))
    (hn : b = false → I.start.reply I.K miss) :
    I.ok (if b = true then .pair (.bit b) z else I.cut) := by
  cases b
  · exact I.cut_correct (hn rfl)
  exact .inl (hy rfl)

theorem arg : Binary src src := Certificates.Act.arg _ rfl

theorem seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst

theorem startCode : Binary src (fun j ↦ j.start.source) :=
  Binary.map seed arg fun _ h ↦ h.both h.snd.snd.fst.len.empty

theorem produceCut : Binary src cut :=
  Binary.map seed arg fun D h ↦ (Run.no D).both (cutCode h)

theorem finish {Ω : Type} {x : Ω → Value} {A : Ω → Job}
    (hx : Binary x (fun i ↦ (A i).src))
    (h : Procedure x (fun i ↦ (A i).start.reply (A i).K)) :
    Procedure x (fun i ↦ (A i).ok) := by
  obtain ⟨v,hv,hr⟩ := Procedure.iff_binary.mp h
  choose b z e hy hn using fun i ↦ Node.shape (hr i)
  let out := fun i ↦ if b i = true then Value.pair (.bit (b i)) (z i) else (A i).cut
  have ho : Binary x out :=
    Binary.map hx.fst ((hv.congr e).pair (hx.seq (produceCut.pull A)))
      fun _ r ↦ r.fst.fst.holds.ite r.fst r.snd
  refine ho.result fun i ↦ (A i).done (fun hb ↦ ?_) (hn i)
  rw [← e i]
  exact hy i hb

/-- The fixed-depth variant, uniform over all input data at this depth. -/
theorem fromRows (K : ℕ) :
    Procedure (fun j : {I : Job // I.K = K} ↦ j.1.src) (fun j ↦ j.1.ok) := by
  let A := fun j : {I : Job // I.K = K} ↦ j.val
  have h := (Node.tree K (fun i ↦ (A i).start)).pre (startCode.pull A)
  exact finish (arg.pull A) (h.mono fun i _ hv ↦ by rw [show (A i).K = K from i.2]; exact hv)

end GroupOptimization.TrimodularIP.Nearby.Job
