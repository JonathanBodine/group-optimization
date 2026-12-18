import GroupOptimization.Minimization.Seed.AllLabels
import GroupOptimization.Minimization.Seed.GroupInput
import GroupOptimization.Minimization.Seed.Counter
import GroupOptimization.Minimization.Seed.Simulation

namespace GroupOptimization.GroupSFM.Machine.Seed.Labels

open Problem
attribute [local instance] Problem.add

/-- A single program suffices for all enumerations. Its cost is first bounded
by a polynomial in the padded enumeration size, then in the original dimensions. -/
theorem uniform :
    ∃ (p : Code) (c b : ℕ), ∀ I : Problem.{0}, I.d.empty = false →
      ∃ t, Exec I.oracle p (source I) t (output I (result I)) ∧
        t.time ≤ I.base^(c*I.m) ∧ t.bits ≤ (I.base+t.seen)^(b*I.m) := by
  obtain ⟨p,t,h,fit,_⟩ := program.pull load
  have hu : Time domain.N (fun u ↦ unitCost (t u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  have bound : Time domain.N (fun u ↦
      (t u).time * factor (t u).time + (6*(t u).time+53) * unitCost (t u).time) :=
    (fit.time.mul ((Small.const 64).mul hu)).add
      ((((Small.const 6).mul fit.time).add (.const 53)).mul hu)
  obtain ⟨c,hc⟩ := bound.bound
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  refine ⟨.comp prepare p, 13*c, 13*b, fun I hem ↦ ?_⟩
  let u : {I : Problem.{0} // I.d.empty = false} := ⟨I,hem⟩
  have hi : Trace I.oracle false p (source I) (t u) (output I (result I)) := h u
  obtain ⟨r,hr,rt,rb,rs⟩ := hi.simulate (le_max_right (t u).bits 3) le_rfl (le_max_left _ _)
  have prep : Short I.oracle (t u).time (max (t u).bits 3) (source I) prepare
      (.pair (seed false) (source I)) (6*(t u).time+52) :=
    prepare_short (x := desc I) (z := .labels I.e I.g)
      (v := fun i ↦ .vec I.m fun j ↦ .element I.e (I.e i + I.e j)) I.positive hi.sized.2.1
      (hi.sized.2.2.1.trans (le_max_left _ 3))
  obtain ⟨q,hq,qt,qb,qs⟩ := prep
  refine ⟨_,.comp hq hr, le_trans ?_ (le_trans (hc u) ?_), ?_⟩
  · have := positiveCost (t u).time
    rw [Nat.add_mul] at qt
    simp only [Cost.join,Nat.add_mul]
    omega
  · simpa only [domain,startEnv,Env.on,u,add_zero] using I.exponent 0 c
  · simp only [Cost.join,qs,rs,Nat.zero_max]
    exact ((max_le qb rb).trans (hb u _ ⟨trivial,le_rfl⟩)).trans (I.exponent _ _)

end GroupOptimization.GroupSFM.Machine.Seed.Labels
