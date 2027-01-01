import GeneralDeltaIP.AstraDisk.Midpoints

/-! # Suppress a private subdivision point on every edge, including loops -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {m : E → Plane} {J : E × Bool → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E × Bool → Set Plane}

def halfWord (u : E → ZMod 2) (i : E × Bool) : ZMod 2 := if i.2 then 0 else u i.1

lemma PrivateEnds.lift (p : PrivateEnds a b m) (u : E → ZMod 2) :
    Gradient a b u ↔ Gradient (firstEnd a b) (m ∘ Prod.fst) (halfWord u) := by
  constructor
  · rintro ⟨h,grad⟩
    let k : Plane → ZMod 2 := fun z ↦ if hz : z ∈ range m then h (b hz.choose) else h z
    have mid : ∀ e, k (m e) = h (b e) := by
      intro e
      have mem : m e ∈ range m := mem_range_self _
      simp only [k,dite_eq_left mem]
      rw [p.inj mem.choose_spec]
    have off : ∀ i, k (firstEnd a b i) = h (firstEnd a b i) := fun i ↦ dite_eq_right (p.off i)
    refine ⟨k,?_⟩
    rintro ⟨e,i⟩
    rw [off,comp_apply,mid]
    cases i <;> simp [firstEnd,halfWord,grad,doubleZero]
  rintro ⟨k,grad⟩
  refine ⟨k,?_⟩
  intro e
  have H := congrArg₂ (· + ·) (grad (e,false)) (grad (e,true))
  simp only [halfWord,firstEnd,Bool.false_eq_true,ite_false,ite_true,comp_apply,add_zero] at H
  rw [H,add_add_add_comm,doubleZero,add_zero]

lemma halfWord.equations [Fintype E] (L R : E × Bool → Set Plane) (u : E → ZMod 2) :
    FaceEquations L R (halfWord u) ↔
    FaceEquations (fun e ↦ L (e,false)) (fun e ↦ R (e,false)) u := by
  simp [FaceEquations,Fintype.sum_prod_type,halfWord]

theorem planeGradients : PlaneGradients := by
  intro E _ a b m J W inj fresh g
  have p : PrivateEnds a b m := ⟨inj,fresh⟩
  obtain ⟨faces,duality⟩ := planeDuality g
  obtain ⟨L,R,s⟩ := faces
  refine ⟨fun e ↦ L (e,false),fun e ↦ R (e,false),fun _ _ hx ↦ Bisected.full g p s hx,?_⟩
  intro u
  rw [p.lift,duality L R s,halfWord.equations]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
