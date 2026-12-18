import GroupOptimization.Minimization.HeightOracle
import GroupOptimization.Minimization.HeightOutput
import GroupOptimization.Minimization.Resources
import GroupOptimization.Minimization.Restrictions

/-!
# Paper I, Proposition 5.3 on integer potentials without a box

The machine receives only the group data, anchor and implication list.
Its oracle may be queried only on closed sets of the original ground set.
An improving ray and a bounded-range feasible potential are both returned
in the unbounded case.
-/

namespace GroupOptimization.GroupSFM.Height

open Machine

universe w

structure Instance where
  n : ℕ
  o : Fin n
  A : List (Fin n × Fin n)
  L : IndexedLabels.{w} n
  f : Finset (Fin n) → ℚ
  submodular : SubmodularOn (domain A).family f
  normalized : f ∅ = 0

namespace Instance

def dim (I : Instance) := I.n + I.A.length + (I.L.m - 1) * I.n

def input (I : Instance) : Value :=
  .pair I.L.input (.pair (.idx I.o.val) (.list Value.arc I.A))

def oracle (I : Instance) : Oracle := ⟨I.n, fun X ↦ X ∈ (domain I.A).family, I.f⟩

def scale (I : Instance) := workSize I.dim I.L.m

@[simp]
theorem width (I : Instance) : I.input.width = 0 := by
  simp [input, Value.width, Value.list, Value.arc]

def env : Env Instance.{w} := by
  have hs : Time scale.{w} dim := work_dim fun I ↦ I.L.positive
  have hm : Time scale.{w} (fun I ↦ I.L.m) := work_group
  have hn : Time scale.{w} n := hs.mono fun I ↦ by unfold dim; omega
  have ha : Time scale.{w} (fun I ↦ I.A.length) := hs.mono fun I ↦ by unfold dim; omega
  have ho : Time scale.{w} (fun I ↦ (Value.idx I.o.val).words) := hn.mono fun I ↦ I.o.isLt
  have hw : Time scale.{w} (fun I ↦ (Value.list Value.arc I.A).words) := by
    refine (hn.presentation (d := fun I : Instance.{w} ↦ domain I.A) ha).mono fun I ↦ ?_
    simp only [Value.presentation, domain, Value.words]
    omega
  refine ⟨oracle, scale, input, fun _ _ ↦ True, ?_, ?_⟩
  · exact ((hn.labelling (L := L) hm).add ((ho.add hw).add (.const 1))).add (.const 1)
  · simp only [width]
    exact .const 0

theorem access : Access env.{w} (fun I ↦ (domain I.A).family) f := fun _ ↦ rfl

end Instance

end GroupOptimization.GroupSFM.Height
