import GeneralDeltaIP.Paper3.KpGainPack

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


abbrev Coord (k : ℕ) := Word k →ₗ[ZMod 2] ZMod 2

def scalar (T : C → Set M) (h : C → M → Word k) (p : M ⊕ C → Word k) (φ : Coord k) :=
  fixed T (fun i x ↦ φ (h i x + p (.inr i) + p (.inl x)))

theorem scalar_sub (φ : Coord k) : (net T h p 0).Sub (scalar T h p φ) := by
  rintro (x|i) (y|j) a e
  · exact False.elim e
  · exact ⟨e.1,e.2.1.trans (by simp only [e.2.2,map_zero])⟩
  · exact ⟨e.1,e.2.1.trans (by simp only [e.2.2,map_zero])⟩
  · exact False.elim e

theorem extract {x y : M ⊕ C} {a : ZMod 2} {φ : Coord k}
    (e : (scalar T h p φ).adj x y a) :
    ∃ g, φ g = a ∧ (net T h p g).adj x y 0 := by
  cases x <;> cases y
  · exact False.elim e
  · exact ⟨_,e.2.symm,e.1,rfl,rfl⟩
  · exact ⟨_,e.2.symm,e.1,rfl,rfl⟩
  · exact False.elim e

theorem moved {x y : M ⊕ C} {g : Word k} {a : ZMod 2}
    (e : (net T h p g).adj x y a) (q : M ⊕ C → Word k) :
    (net T h (p + q) (g + q x + q y)).adj x y a := by
  cases x <;> cases y
  · exact False.elim e
  · refine ⟨e.1,e.2.1,?_⟩
    rw [← e.2.2,Pi.add_apply,Pi.add_apply]
    ac_rfl
  · refine ⟨e.1,e.2.1,?_⟩
    rw [← e.2.2,Pi.add_apply,Pi.add_apply]
    ac_rfl
  · exact False.elim e

theorem twice (a : Word k) : a + a = 0 := by
  funext i
  exact (by decide : ∀ u : ZMod 2, u + u = 0) (a i)

theorem fiber {π : M ⊕ C → M ⊕ C} {x : M ⊕ C}
    (conn : Signed.Connected (net T h p 0).clean (π ⁻¹' {x})) (q : M ⊕ C → Word k) :
    Signed.Connected (net T h (p + q ∘ π) 0).clean (π ⁻¹' {x}) := by
  intro y hy z hz
  obtain ⟨a,S,sub,path⟩ := conn _ hy _ hz
  refine ⟨a,S,sub,path.transfer ?_⟩
  intro u hu v hv b e
  have eq := moved e.1 (q ∘ π)
  rw [comp_apply,comp_apply,show π u = x from sub hu,show π v = x from sub hv,zero_add,
    twice] at eq
  exact ⟨eq,e.2⟩

/-- Transport an arbitrary vector along a contracted simple path.
The switch on its support is independent of other paths. -/
theorem lift {π : M ⊕ C → M ⊕ C} {x y : M ⊕ C} {a : ZMod 2} {φ : Coord k}
    {S : Set (M ⊕ C)} {d : ℕ}
    (conn : ∀ v, Signed.Connected (net T h p 0).clean (π ⁻¹' {v}))
    (path : Trip ((scalar T h p φ).image π) 0 x y a S d) (z : Word k) :
    x ∈ S ∧ y ∈ S ∧ ∃ f : M ⊕ C → Word k, f x = z ∧ φ (f y) = φ z + a ∧
      ∀ q, Set.EqOn q f S →
        Signed.Connected (net T h (p + q ∘ π) 0).clean (π ⁻¹' S) := by
  induction path generalizing z with
  | nil x =>
    exact ⟨rfl,rfl,fun _ ↦ z,rfl,(add_zero _).symm,fun q _ ↦ fiber (conn x) q⟩
  | @step x v y a b S d edge away tail ih =>
    obtain ⟨_,u,w,hu,hw,e⟩ := edge
    obtain ⟨g,hg,orig⟩ := extract e
    obtain ⟨vs,ys,f,fv,fy,join⟩ := ih (z + g)
    let F := fun t ↦ if t = x then z else f t
    have same : Set.EqOn F f S := fun t ht ↦ ite_eq_right (fun (eq : t = x) ↦ away (eq ▸ ht))
    refine ⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ ys,F,ite_eq_left rfl,?_,?_⟩
    · rw [same ys,fy,map_add,hg,add_assoc]
    intro q eq
    have qx : q x = z := (eq (Set.mem_insert _ _)).trans (ite_eq_left rfl)
    have rest : Set.EqOn q f S := (eq.mono (Set.subset_insert _ _)).trans same
    have movedEdge := moved orig (q ∘ π)
    rw [comp_apply,comp_apply,hu,hw,qx,rest vs,fv,add_comm g z,twice] at movedEdge
    rw [Set.insert_eq,Set.preimage_union]
    exact (fiber (conn x) q).join (join q rest) ⟨u,hu,w,show π w ∈ S by rw [hw]; exact vs,
      movedEdge,rfl⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
