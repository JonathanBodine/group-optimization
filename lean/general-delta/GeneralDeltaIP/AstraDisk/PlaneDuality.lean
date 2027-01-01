import GeneralDeltaIP.AstraDisk.Trails

/-! # Recovering potentials simultaneously on all components -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

variable [Fintype E] {u : E → ZMod 2} {h : Plane → ZMod 2}

def goodEdges (a b : E → Plane) (u : E → ZMod 2) (h : Plane → ZMod 2) :=
  Finset.univ.filter fun e ↦ u e = h (a e) + h (b e)

lemma bestPotential (a b : E → Plane) (u : E → ZMod 2) :
    ∃ h, ∀ k, goodEdges a b u h ⊆ goodEdges a b u k →
      goodEdges a b u k ⊆ goodEdges a b u h := by
  have fin : (range (goodEdges a b u)).Finite := finite_univ.subset (subset_univ _)
  obtain ⟨_,⟨h,rfl⟩,max⟩ := fin.exists_maximal (range_nonempty _)
  exact ⟨h,fun k sub ↦ max (mem_range_self k) sub⟩

lemma Drawing.walk (g : Drawing a b J W)
    (best : ∀ k, goodEdges a b u h ⊆ goodEdges a b u k →
      goodEdges a b u k ⊆ goodEdges a b u h) (e : E) : Walkable J a b u h (a e) (b e) := by
  let P := Walkable J a b u h (a e)
  have root : P (a e) := .inl rfl
  by_contra off
  let δ := u e + (h (a e) + h (b e))
  let k := fun x ↦ h x + if P x then δ else 0
  have inc : goodEdges a b u h ⊆ goodEdges a b u k := by
    intro f hf
    simp only [goodEdges,Finset.mem_filter,Finset.mem_univ,true_and] at hf ⊢
    have iff' : P (a f) ↔ P (b f) :=
      ⟨fun p ↦ p.follow g (.inl ⟨rfl,rfl⟩) hf,fun p ↦ p.follow g (.inr ⟨rfl,rfl⟩) hf⟩
    unfold k
    rw [iff',add_add_add_comm,doubleZero,add_zero]
    exact hf
  have eq : u e = k (a e) + k (b e) := by
    simp only [k,ite_eq_left root,ite_eq_right (show ¬ P (b e) from off),add_zero,δ]
    calc
      _ = u e + ((h (a e) + h (b e)) + (h (a e) + h (b e))) := by rw [doubleZero,add_zero]
      _ = _ := by ac_rfl
  have good := best k inc (show e ∈ goodEdges a b u k by simp [goodEdges,eq])
  exact off (Walkable.follow root g (.inl ⟨rfl,rfl⟩) (Finset.mem_filter.mp good).2)

omit [Fintype E] in
lemma Drawing.close (g : Drawing a b J W) {e : E} {s : Finset E}
    (arc : Arm (a e) (b e) (arcSet J s)) (off : e ∉ s) :
    Jordan (OnePoint.some '' arcSet J (insert e s)) := by
  have eq : J e ∩ arcSet J s = {a e,b e} := by
    refine Subset.antisymm (fun _ m ↦ (g.vertices e).le ⟨g.outside off m,m.1⟩) ?_
    exact insert_subset ⟨Arm.left (g.edge e).2,Arm.left arc⟩
      (singleton_subset_iff.mpr ⟨Arm.right (g.edge e).2,Arm.right arc⟩)
  have poly := g.arcSetPoly (insert e s)
  rw [PolySet,arcSet.insert,image_union] at poly
  rw [arcSet.insert,image_union]
  exact (g.edge e).2.join arc (by rw [← image_inter OnePoint.coe_injective,eq,image_pair]) poly.omit

lemma Drawing.recover (g : Drawing a b J W) (s : TwoFaces J W L R) (test : Tests L R u) :
    Gradient a b u := by
  obtain ⟨h,best⟩ := bestPotential a b u
  refine ⟨h,?_⟩
  intro e
  rcases g.walk best e with eq|⟨T,p⟩
  · exact (Arm.ne (g.edge e).2 eq).elim
  obtain ⟨arc,sum,good⟩ := p.realize g
  by_cases mem : e ∈ T
  · exact good e mem
  have zero := g.cycleZero s test (g.close arc mem)
  rw [Finset.sum_insert mem,sum] at zero
  exact add_right_cancel (zero.trans (doubleZero _).symm)

theorem planeDuality : PlaneDuality := by
  intro E _ a b J W g
  exact ⟨g.faces,fun _ _ s _ ↦ ⟨fun h ↦ (g.annihilate s h).faces,
    fun f ↦ g.recover s f.tests⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
