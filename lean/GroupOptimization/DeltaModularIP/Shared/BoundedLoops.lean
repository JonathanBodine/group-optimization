import Challenges.DeltaModularIP.Algorithms
import GroupOptimization.Minimization.Bounds

namespace GroupOptimization.DeltaModularIP.ProgramBounds

open GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type*}

/-- One program runs without oracle calls, with polynomial time in N and register
width polynomial in W. The same charged execution witnesses both bounds. -/
def Runs (N W : Ω → ℕ) (a b : Ω → Value) :=
  ∃ (p : Program) (t : Ω → Cost), (∀ i, p.Exec (a i) (t i) (b i)) ∧
    (∀ i, (t i).calls = 0) ∧ Time N (fun i ↦ (t i).time) ∧ Time W (fun i ↦ (t i).bits)

variable {N W : Ω → ℕ} {a b c : Ω → Value}

/-- Sequential composition charges the two executions and their join. -/
theorem Runs.comp (p : Runs N W a b) (q : Runs N W b c) : Runs N W a c := by
  obtain ⟨p,t,e,z,h,k⟩ := p
  obtain ⟨q,u,f,w,l,m⟩ := q
  exact ⟨.comp p q,fun i ↦ (t i).join (u i),fun i ↦ .comp (e i) (f i),
    fun i ↦ by simp [Cost.join,z i,w i],(h.add l).add (.const 1),k.max m⟩

/-- A bounded while loop executes both programs at each successful test, then
charges the final false test at the last state. The width bound is independent
of the bound on the number of iterations. -/
theorem Runs.loop {m : Ω → ℕ} {f : Ω → ℕ → Value} (hm : Time N m)
    (test : Runs (fun i : Steps (fun j ↦ m j + 1) ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ f i.1 i.2.val) (fun i ↦ .bit (decide (i.2.val < m i.1))))
    (step : Runs (fun i : Steps (fun j ↦ m j + 1) ↦ N i.1) (fun i ↦ W i.1)
      (fun i ↦ f i.1 i.2.val) (fun i ↦ f i.1 (i.2.val + 1))) :
    Runs N W (fun i ↦ f i 0) (fun i ↦ f i (m i)) := by
  obtain ⟨p,a,ep,np,tp,bp⟩ := test
  obtain ⟨q,b,eq,nq,tq,bq⟩ := step
  let lift (i : Steps m) : Steps (fun u ↦ m u + 1) := ⟨i.1,i.2.castSucc⟩
  let last (i) : Steps (fun u ↦ m u + 1) := ⟨i,Fin.last _⟩
  let c (i : Steps m) := (a (lift i)).join (b (lift i))
  refine ⟨.whileLoop p q,fun i ↦ .join (.many fun j ↦ c ⟨i,j⟩) (a (last i)),?_,?_,?_,?_⟩
  · intro i
    refine Program.Exec.whileLoop (n := m i) (y := f i)
      (a := fun j ↦ a (lift ⟨i,j⟩)) (b := fun j ↦ b (lift ⟨i,j⟩)) ?_
      (fun j ↦ eq (lift ⟨i,j⟩)) ?_
    · intro j
      simpa [lift,j.isLt] using ep (lift ⟨i,j⟩)
    · simpa [last] using ep (last i)
  · intro i
    simp [Cost.join,Cost.many,c,np,nq]
  · have h := Small.sum (f := fun i j ↦ (c ⟨i,j⟩).time)
      (((tp.pull lift).add (tq.pull lift)).add (.const 1)) hm
    exact ((h.add ((hm.add (.const 1)).pow 2)).add (tp.pull last)).add (.const 1)
  · exact (Small.sup (f := fun i j ↦ (c ⟨i,j⟩).bits)
      ((bp.max bq).pull lift)).max (bp.pull last)

end GroupOptimization.DeltaModularIP.ProgramBounds
