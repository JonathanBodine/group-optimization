import GeneralDeltaIP.Paper6.ArityPhase

/-! # Direct lookup of the three directed ports and a singleton anchor orientation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

open Draw

theorem portCode {k : Ω → ℕ} {a : ∀ i, End (k i) (v i)} {j : ∀ i, Fin (k i)}
    (arg : SP E (fun i ↦ points (a i))) (pos : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ points (port (a i) (j i))) := by
  refine Run.fixedVector fun t ↦ ?_
  apply arg.get (i := fun i ↦ (Shore.ports (k i)).symm (.inl (j i,t)))
  exact (Run.const E t.val).add ((Run.const E 3).mul pos)

theorem mouthCode {s t : Ω → ℤ} {u w : ∀ i, Fin 3 → Fin (v i+1)}
    (a : SP E (fun i ↦ .rat (s i))) (b : SP E (fun i ↦ .rat (t i)))
    (f : SP E (fun i ↦ points (u i))) (g : SP E (fun i ↦ points (w i))) :
    SP E (fun i ↦ .idx (Plan.mouth (s i) (t i) (u i) (w i)).val) := by
  have u0 := f.get (i := fun _ ↦ 0) (Run.zero E)
  have w0 := g.get (i := fun _ ↦ 0) (Run.zero E)
  have u1 := f.get (i := fun _ ↦ 1) (Run.one E)
  have w1 := g.get (i := fun _ ↦ 1) (Run.one E)
  have z := (b.eqQ (Run.oneQ E)).ite u1 w1
  have y := (a.eqQ (Run.oneQ E).negQ).ite w0 z
  refine ((a.eqQ (Run.oneQ E)).ite u0 y).congr fun i ↦ ?_
  by_cases one : s i = 1
  · simp [one,Plan.mouth]
  by_cases neg : s i = -1
  · norm_num [neg,Plan.mouth]
  have neg' : (s i : ℚ) ≠ -1 := by exact_mod_cast neg
  by_cases t1 : t i = 1
  · simp [Plan.mouth,one,neg,neg',t1]
  simp [Plan.mouth,one,neg,neg',t1]

theorem endCode {R : ∀ i, Profile (B i) (v i)} {b : ∀ i, Link (m i)}
    {u w : ∀ i, End (Number.count (m i) (n i)) (v i)}
    (arg : SP E (fun i ↦ profile (R i)))
    (x : SP E (fun i ↦ points (u i))) (y : SP E (fun i ↦ points (w i)))
    (pos : SP E (fun i ↦ .idx (names (m i) (n i) (Input.anchor (n i) (b i))).val)) :
    SP E (fun i ↦ .idx ((R i).endpt (u i) (w i) (b i)).val) := by
  let j := fun i ↦ names (m i) (n i) (Input.anchor (n i) (b i))
  have r := (arg.snd.fst.get (i := j) pos).fst.snd
  have a := r.fst.get (i := fun i ↦ (R i).first (b i)) (Run.zero E)
  have b' := r.snd.get (i := fun i ↦ (R i).first (b i)) (Run.zero E)
  exact mouthCode a b' (portCode (a := u) (j := j) x pos) (portCode (a := w) (j := j) y pos)

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
