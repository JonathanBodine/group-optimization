import TrimodularIP.Adaptive.TokenCode
import TrimodularIP.TestCode.Budget

/-!
# Lemma 3.5 from its fractional branch
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin Certificates
open scoped Classical

/-- Uniform reduction from all padded trial inputs to the fractional branch. -/
theorem paddedTests_of_fractional (h : FractionalTrials) : PaddedTests := by
  obtain ⟨q,d,e,r⟩ := Test.first h
  exact ⟨q,d,e,fun {m n} X w t T lo hr hm ↦ r ⟨m,n,X,w,t,T,lo,hr,hm⟩⟩

namespace Test.Bounded

theorem prepare (B : ℕ) : Binary (@src B) (fun i ↦ i.toTest.src) := by
  have a : Binary (@src B) (@src B) := Act.arg _ rfl
  refine Binary.map a.fst a fun _ g ↦ ?_
  have t := tokenBounded B (fun i : Bounded B ↦ i.upper) g.snd.fst.snd.fst.len g.snd.snd.snd
  exact g.fst.both (g.snd.fst.both (g.snd.snd.fst.both t))

theorem run (h : PaddedTests) (B : ℕ) : Procedure (@src B) (@ok B) := by
  obtain ⟨q,d,e,r⟩ := h
  refine Procedure.pre (y := fun i : Bounded B ↦ i.toTest.src) ?_ (prepare B)
  exact ⟨q,d,e,fun i ↦ r i.X i.w i.t i.T i.lower i.rank i.minors⟩

end Test.Bounded

/-- The original fixed bound version follows by computing its own padding. -/
theorem timedTests_of_paddedTests (h : PaddedTests) : TimedTests := by
  intro B
  obtain ⟨y,hy,ho⟩ := Procedure.iff_binary.mp (Test.Bounded.run h B)
  have hwords : Time (@Test.Bounded.budget B) (fun j ↦ j.src.words) :=
    Test.Bounded.sized.mono fun _ ↦ Nat.le_add_right ..
  let E := make Test.Bounded.budget Test.Bounded.src hwords
  have act : Act E y := hy.rescale (P := E.pre) Test.Bounded.sized
  obtain ⟨q,d,e,r⟩ := Act.finish (N := Test.Bounded.budget) (src := Test.Bounded.src)
    (h := hwords) (accept := Test.Bounded.ok) act ho
  exact ⟨q,d,e,fun {m n} X w t T lo hi hr hm ↦ r ⟨⟨m,n,X,w,t,T,lo,hr,hm⟩,hi⟩⟩

theorem timedTests_of_fractional (h : FractionalTrials) : TimedTests :=
  timedTests_of_paddedTests (paddedTests_of_fractional h)

end GroupOptimization.TrimodularIP.UnitBox
