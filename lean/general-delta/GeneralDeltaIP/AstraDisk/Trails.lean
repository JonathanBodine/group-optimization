import GeneralDeltaIP.AstraDisk.CycleFaces

/-! # Building simple trails of edges carrying the prescribed reading -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

variable {s : Finset E} {e : E} {u : E → ZMod 2} {h : Plane → ZMod 2}

def Link (a b : E → Plane) (e : E) (x y : Plane) :=
  (a e = x ∧ b e = y) ∨ (b e = x ∧ a e = y)

lemma Link.sum (l : Link a b e x y) (h : Plane → ZMod 2) :
    h (a e) + h (b e) = h x + h y := by
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact add_comm _ _

lemma Link.arc (l : Link a b e x y) (g : Drawing a b J W) : Arm x y (J e) := by
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (g.edge e).2
  exact (g.edge e).2.reverse

lemma Link.ends (l : Link a b e x y) (g : Drawing a b J W) :
    W ∩ J e = {x,y} := by
  rw [g.vertices]
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact pair_comm _ _

inductive Trail (J : E → Set Plane) (a b : E → Plane) (u : E → ZMod 2)
    (h : Plane → ZMod 2) (x : Plane) : Plane → Finset E → Prop
  | single {e : E} {y : Plane} : Link a b e x y → u e = h x + h y → Trail J a b u h x y {e}
  | step {s : Finset E} {y z : Plane} {e : E} : Trail J a b u h x y s → Link a b e y z →
      u e = h y + h z → z ∉ arcSet J s → Trail J a b u h x z (insert e s)

def Walkable (J : E → Set Plane) (a b : E → Plane) (u : E → ZMod 2)
    (h : Plane → ZMod 2) (x y : Plane) := x = y ∨ ∃ s, Trail J a b u h x y s

lemma Trail.walk (p : Trail J a b u h x y s) : Walkable J a b u h x y := .inr ⟨_,p⟩

lemma Trail.visited (p : Trail J a b u h x y s) (g : Drawing a b J W)
    (m : z ∈ arcSet J s) (mem : z ∈ W) : Walkable J a b u h x z := by
  induction p with
  | @single e y l eq =>
    have hz : z ∈ J e := by simpa [arcSet] using m
    rcases (l.ends g).le ⟨mem,hz⟩ with e|e
    · exact .inl e.symm
    rw [mem_singleton_iff.mp e]
    exact Trail.walk (.single l eq)
  | @step s y w e p l eq off ih =>
    rw [arcSet.insert] at m
    rcases m with m|m
    · rcases (l.ends g).le ⟨mem,m⟩ with e|e
      · rw [e]; exact p.walk
      rw [mem_singleton_iff.mp e]
      exact Trail.walk (p.step l eq off)
    exact ih m

lemma Walkable.follow (p : Walkable J a b u h x y) (g : Drawing a b J W)
    (l : Link a b e y z) (eq : u e = h (a e) + h (b e)) : Walkable J a b u h x z := by
  rw [l.sum] at eq
  rcases p with rfl|⟨s,p⟩
  · exact Trail.walk (.single l eq)
  by_cases mem : z ∈ arcSet J s
  · exact p.visited g mem ((l.ends g).ge (by simp)).1
  exact Trail.walk (p.step l eq mem)

lemma Trail.realize (p : Trail J a b u h x y s) (g : Drawing a b J W) :
    Arm x y (arcSet J s) ∧ (∑ e ∈ s, u e) = h x + h y ∧
      ∀ e ∈ s, u e = h (a e) + h (b e) := by
  induction p with
  | @single e y l eq =>
    simp only [arcSet,Finset.coe_singleton,biUnion_singleton,Finset.sum_singleton,
      Finset.mem_singleton,forall_eq]
    exact ⟨l.arc g,eq,eq.trans (l.sum h).symm⟩
  | @step s y z e p l eq off ih =>
    obtain ⟨arc,sum,good⟩ := ih
    have ne : e ∉ s := fun m ↦ off (arcSet.mem m (Arm.right (l.arc g)))
    have tr := g.arcSetPoly s
    have t := PolySet.union tr (g.edge e).1
    rw [PolySet,image_union] at t
    refine ⟨?_,?_,?_⟩
    · have hit : ∀ v ∈ OnePoint.some '' arcSet J s, v ∈ OnePoint.some '' J e → v = (y : Sphere) := by
        rintro _ ⟨v,hv,rfl⟩ he
        have ve := OnePoint.coe_injective.mem_set_image.mp he
        rcases (l.ends g).le ⟨g.outside ne ⟨ve,hv⟩,ve⟩ with e|e
        · exact congrArg OnePoint.some e
        exact (off ((mem_singleton_iff.mp e) ▸ hv)).elim
      rw [Arm,arcSet.insert,union_comm,image_union]
      exact arc.concatenate (l.arc g) hit t.omit
    · rw [Finset.sum_insert ne,eq,sum]
      calc
        _ = h x + h z + (h y + h y) := by ac_rfl
        _ = _ := by rw [doubleZero,add_zero]
    simp only [Finset.forall_mem_insert]
    exact ⟨eq.trans (l.sum h).symm,good⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
