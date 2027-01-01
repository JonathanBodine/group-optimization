import GeneralDeltaIP.Paper3.SparseRows

/-!
# Contracting connected cells with signs on the surviving edges
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

theorem contract [Fintype V] [Fintype W] (A : I → V → K)
    (a z : E → V) (l r : F → W) (q : V → W) (model : Switch.Model a z l r q) :
    sMinor (system a z A) (system l r (collect A q)) := by
  have edges (i) : ∃ e, (q (a e) = l i ∧ q (z e) = r i) ∨
      (q (a e) = r i ∧ q (z e) = l i) := model.edges i
  choose g ends using edges
  have inj : Injective g := by
    intro i j eq
    apply model.simple.2
    have h := ends i
    rw [eq] at h
    rcases h with ⟨s,t⟩|⟨s,t⟩ <;> rcases ends j with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨t.symm.trans v,s.symm.trans u⟩
    exact .inl ⟨t.symm.trans v,s.symm.trans u⟩
  let P : Set (E ⊕ I) := Sum.inl '' {e | q (a e) = q (z e)}
  let f : F ⊕ I → E ⊕ I := Sum.map g id
  have off (k) : f k ∉ P := by
    rintro ⟨e,he,eq⟩
    cases k with
    | inr i => exact Sum.inl_ne_inr eq
    | inl j =>
      have same : e = g j := Sum.inl.inj eq
      subst e
      change q (a (g j)) = q (z (g j)) at he
      apply model.simple.1 j
      rcases ends j with ⟨h,k⟩|⟨h,k⟩
      · exact h.symm.trans (he.trans k)
      exact k.symm.trans (he.symm.trans h)
  let sign : F ⊕ I → Bool := Sum.elim (fun i ↦ decide (q (a (g i)) ≠ l i)) (fun _ ↦ false)
  have evaluate (u : Word K W) :
      Sum.elim (Subdivision.diff K a z (u ∘ q)) (readings A (u ∘ q)) ∘ f =
      orient K sign (Sum.elim (Subdivision.diff K l r u) (readings (collect A q) u)) := by
    funext k
    cases k with
    | inl i =>
      change u (q (z (g i))) - u (q (a (g i))) = if sign (.inl i) then -(u (r i) - u (l i)) else u (r i) - u (l i)
      rcases ends i with ⟨h,k⟩|⟨h,k⟩
      · simp [sign,h,k]
      simp [sign,h,k,Ne.symm (model.simple.1 i)]
    | inr i => exact congrFun ((collectRows A q).1 u).symm i
  refine ⟨sign,(Grid.readMinor _ _).mpr ⟨P,f,inj.sumMap injective_id,off,?_⟩⟩
  ext w
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,pin,rfl⟩
    choose v back using model.onto
    let u := x ∘ v
    have eq : x = u ∘ q := by
      funext b
      refine connected (model.cells (q b)) x ?_ b rfl _ (back _)
      intro e ha hz
      have same : q (a e) = q (z e) := (show q (a e) = q b from ha).trans
        (show q (z e) = q b from hz).symm
      exact (sub_eq_zero.mp (show x (z e) - x (a e) = 0 from pin _ ⟨e,same,rfl⟩)).symm
    refine ⟨_,⟨u,rfl⟩,?_⟩
    rw [eq]
    exact (evaluate u).symm
  rintro ⟨_,⟨u,rfl⟩,rfl⟩
  refine ⟨_,⟨u ∘ q,rfl⟩,?_,evaluate u⟩
  rintro _ ⟨e,he,rfl⟩
  change u (q (z e)) - u (q (a e)) = 0
  exact sub_eq_zero.mpr (congrArg u (Eq.symm he))

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
