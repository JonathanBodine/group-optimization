import GroupOptimization.Minimization.Functional
import GroupOptimization.Minimization.Instances

/-!
# The reduction to ordinary full-cube minimization

The positive-set theorem, pin enumeration, witness recovery, implication processing
and oracle extension are all discharged here. The two explicit remaining inputs to
this reduction are correctness and the execution certificate of the same cube routine.
-/

namespace GroupOptimization.GroupSFM

open Machine

universe w

variable {solve : ∀ n, Cube (Fin n) ℚ}

namespace Problem

def result (solve : ∀ n, Cube (Fin n) ℚ) (I : Problem) : I.G → Reply (Fin I.n) ℚ :=
  optimize (List.finRange I.n) I.d I.f (solve I.n) I.depth I.g

theorem result_correct (hs : ∀ n, SolvesCube (solve n)) (I : Problem) (r : I.G) :
    OptimalReply (fiber I.d.family I.g r) I.f (I.result solve r) :=
  by
    have all : ∀ v, v ∈ List.finRange I.n := by simp
    have hc := explicit_calls all I.submodular (hs _) I.depth
    refine Covers.allLabels (xs := candidates (List.finRange I.n) I.depth
      (explicit (List.finRange I.n) I.d I.f (solve I.n))) ⟨?_,?_⟩ r
    · exact fun _ _ ha ↦ candidates_sound all I.d.ring I.submodular hc ha
    intro r S hS
    obtain ⟨P,Q,_,_,hp,hq,hmin⟩ := I.isolate hS
    exact candidates_complete all I.d.ring I.submodular hc hp hq hmin

/-- The computed table of candidate sets is shared across all m outputs. -/
theorem program (hs : CubeProgram.{w+1} solve) :
    SP env (fun I : Problem.{w} ↦ I.output (I.result solve)) := by
  have hin : SP env (fun I : Problem.{w} ↦ I.input) := Run.arg env
  have ht : SP env (fun I : Problem.{w} ↦ .group I.e) := hin.snd.fst
  have hg : SP env (fun I : Problem.{w} ↦ .labels I.e I.g) := hin.snd.snd
  have hd : SP env (fun I : Problem.{w} ↦ .presentation I.d) := hin.fst
  have hm := ht.snd.len
  have hh : SP env (fun I : Problem.{w} ↦ .idx I.depth) :=
    (Run.const env 12).mul (hm.sub (.one env))
  have slots := Run.makeSlots hs submodular (fun _ ↦ rfl) hd hh choices_size
  refine slots.share fun D l hx _ ↦ (hm.pull l).vec fun F r hi ↦ ?_
  have ha : SP F (fun i ↦ .element i.1.e (i.1.e i.2)) := hi.congr fun i ↦ by
    simp [Value.element]
  have h := (ht.pull (r.trans l)).winner (hg.pull (r.trans l)) ha (hx.pull r)
  exact h.congr fun i ↦ by
    simp only [result, optimize, candidates, List.filterMap_map, Function.comp_apply, id_eq]

end Problem

end GroupOptimization.GroupSFM
