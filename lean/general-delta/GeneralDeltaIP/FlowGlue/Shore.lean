import GeneralDeltaIP.FlowGlue.Routes

/-! # Projecting unbalanced shores by extending a signing on each table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

def project (S : Finset (V n D)) := univ.filter fun v ↦ pub D v ∈ S

@[simp] theorem mem_project {S : Finset (V n D)} {v} :
    v ∈ project S ↔ pub D v ∈ S := by simp [project]

@[simp] theorem project_compl (S : Finset (V n D)) : project Sᶜ = (project S)ᶜ := by
  ext; simp

variable {S : Finset (V n D)}

private theorem signs (b : balance A (project S)) :
    ∃ (c : Fin n → Bool) (t : Fin s → Bool), ∀ i k v a, A i k = some (v,a) →
      pub D v ∈ S → (c v == a) = t i := by
  obtain ⟨c,h⟩ := b
  have one (i) : ∃ z : Bool, ∀ k v a, A i k = some (v,a) → pub D v ∈ S → (c v == a) = z := by
    by_cases ex : ∃ k v a, A i k = some (v,a) ∧ pub D v ∈ S
    · obtain ⟨k,v,a,e,m⟩ := ex
      exact ⟨c v == a,fun l w b g u ↦ h i l k w b v a g e (mem_project.mpr u) (mem_project.mpr m)⟩
    exact ⟨true,fun k v a e m ↦ (ex ⟨k,v,a,e,m⟩).elim⟩
  choose t ht using one
  exact ⟨c,t,ht⟩

theorem project_balanced (p : Setup A D) (u : E D → ℤ) (b : balance A (project S)) :
    balanced (Moves.orient p.graph u) S := by
  obtain ⟨c,t,h⟩ := signs b
  let η (v : V n D) := sgn (Sum.elim c (fun i : Index (sizes D) ↦ t i.1) ((full n (sizes D)).e v))
  have sign (i) (j : Fin (3+(D i).n)) (inS : (slot A D i j).1 ∈ S) :
      η ⬝ᵥ atom (slot A D i j) = sgn (t i) := by
    rw [dot_atom]
    induction j using Fin.addCases with
    | left k =>
      simp only [first,place] at inS ⊢
      cases he : A i k with
      | none => simp [η,priv,sgn]
      | some z =>
        obtain ⟨v,a⟩ := z
        have mem : pub D v ∈ S := by simpa [he] using inS
        rw [← h i k v a he mem]
        simp only [η,pub,Equiv.apply_symm_apply,Sum.elim_inl]
        cases a <;> cases c v <;> decide
    | right k => simp [η,priv,sgn]
  refine ⟨η,fun _ ↦ sgn_abs _,?_⟩
  intro e inside
  obtain ⟨⟨i,j⟩,rfl⟩ := (blocks (widths D)).e.symm.surjective e
  change Fin (D i).m at j
  change Cone.inside S (Moves.orient p.graph u (addr D i j)) at inside
  change η ⬝ᵥ (Moves.orient p.graph u (addr D i j)).val = 0
  by_cases h : u (addr D i j) = 0 <;>
    simp only [Cone.inside,Moves.orient,h,ite_true,ite_false,Setup.graph_at,
      Moves.reverse,Setup.localArc,Dart.val,dotProduct_sub] at inside ⊢ <;>
    rw [sign _ _ inside.1,sign _ _ inside.2,sub_self]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
