import GeneralDeltaChallenges.InteriorStars
import GeneralDeltaIP.MosaicProjection.Labels

/-! # Incident edges and the values of vertex potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d b : ℕ}
    {v w : Vertex n} {a z : Edge n → V} {i j : Fin n} {e : Edge n}

theorem ends_ne (e : Edge n) : left e ≠ right e := by
  cases e <;> simp [left,right,Fin.castSucc_lt_succ.ne]

theorem value (u : Bits (Vertex n)) (e : Edge n) :
    difference n u e = u (left e) + u (right e) := by
  have eq : ∀ x y : ZMod 2, x - y = x + y := by decide
  cases e <;> exact eq _ _

theorem single_value (v : Vertex n) (e : Edge n) :
    difference n (Pi.single v 1) e ≠ 0 ↔ hits v e := by
  rw [value,hits]
  have ne := ends_ne e
  by_cases l : left e = v
  · subst v
    simp [ne.symm]
  by_cases r : right e = v <;> simp [l,r]

theorem touch (h : deep v) : ∃ e, hits v e := by
  obtain ⟨_,b,_,_⟩ := h
  exact ⟨.inl (⟨v.1.val,by omega⟩,v.2),.inl rfl⟩

theorem miss (h : deep v) : ∃ e, ¬ hits v e := by
  obtain ⟨a,b,_,_⟩ := h
  refine ⟨.inl (⟨0,by omega⟩,0),?_⟩
  rintro (l|r)
  · have : 0 = v.1.val := congrArg (fun u : Vertex n ↦ u.1.val) l
    omega
  have : 1 = v.1.val := congrArg (fun u : Vertex n ↦ u.1.val) r
  omega

theorem ends_unique (h : deep v) (same : ∀ e, hits v e → hits w e) : v = w := by
  obtain ⟨_,b,_,d⟩ := h
  have fst : v.1 = w.1 := by
    rcases same (.inr (v.1,⟨v.2.val,by omega⟩)) (.inl rfl) with h|h <;> (have hh := congrArg Prod.fst h; exact hh)
  have snd : v.2 = w.2 := by
    rcases same (.inl (⟨v.1.val,by omega⟩,v.2)) (.inl rfl) with h|h <;> (have hh := congrArg Prod.snd h; exact hh)
  exact Prod.ext fst snd

theorem no_loops (eq : LinearMap.range (Clique.cuts a z) = gradient n) (e : Edge n) :
    a e ≠ z e := by
  intro loop
  have live := Mosaic.live_gradient n
  rw [← eq] at live
  obtain ⟨_,⟨u,rfl⟩,nz⟩ := live e
  apply nz
  change u (a e) + u (z e) = 0
  rw [loop,CharTwo.add_self_eq_zero]

end GroupOptimization.GeneralDeltaIP.Interior
