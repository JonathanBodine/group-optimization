import GeneralDeltaIP.CarvePart.Results

/-! # Recover face values from the parity equations on either side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

private theorem constant_rim (inj : Injective y) (s : Bits (Fin (n+1)))
    (vanish : ∀ x : Bits V, rim y x s = 0) : ∃ w, ∀ i, s i = w := by
  refine ⟨s 0,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    let x : Bits V := Pi.single (y i.succ) 1
    have eq := vanish x
    simp only [rim,add_mul,Finset.sum_add_distrib] at eq
    have same (j) : finRotate (n+1) j = i.succ ↔ j = i.castSucc := by
      rw [← (finRotate (n+1)).injective.eq_iff (a := j) (b := i.castSucc)]
      simp
    simp only [x,Pi.single_apply,inj.eq_iff,ite_mul,same] at eq
    simp at eq
    exact (add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)).trans ih

private theorem inactive [Fintype E] (wit : Witness a b H p c d q) (row : Loop a b H y e)
    (col : Color c d H q e t) (f : Bits F) (blank : flag t u f ∘ q = 0)
    (flat : ∀ i ∈ side c d H t u, Clique.cuts c d f i = 0) :
    ∃ w, ∀ i, f (lip c d t e u i) = w := by
  apply constant_rim row.points (f ∘ lip c d t e u)
  intro x
  have h := part wit row col u f x
  have empty : Surface.word a b (side c d H t u) x ⬝ᵥ Clique.cuts c d f = 0 := by
    rw [sum_word]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [flat i (Set.mem_toFinset.mp hi),mul_zero]
  rw [empty,blank] at h
  simpa [rim] using h

theorem complement {e : Fin (n+1) → E} {t : Bits F} {c d : E → F}
    (u : ZMod 2) (f : Bits F) (i : Fin (n+1)) :
    f (lip c d t e u i) + f (lip c d t e (u+1) i) = f (c (e i)) + f (d (e i)) := by
  by_cases h : t (c (e i)) = u
  · simp [lip,h]
  have eq := (by decide : ∀ x u : ZMod 2, x ≠ u → x = u+1) _ _ h
  rw [lip,lip,ite_eq_right h,ite_eq_left eq, add_comm]

theorem extend : Extend := by
  intro E V F _ m n a b H p c d q y e t wit row col u z s r eq hq
  let K := side c d H t u
  let w : Bits E := fun j ↦ if j ∈ Set.range e then r (invFun e j)
    else if j ∈ K then z j else 0
  have keep (j) (hj : j ∈ K) : w j = z j := by
    simp only [w,ite_eq_right (Set.disjoint_left.mp (away col u) hj),ite_eq_left hj]
  have drop (j) (_ : j ∈ H) (he : j ∉ Set.range e) (hk : j ∉ K) : w j = 0 := by
    simp only [w,ite_eq_right he,ite_eq_right hk]
  have le : w ∘ e = r := by
    funext i
    simp only [w,Function.comp_apply,ite_eq_left (Set.mem_range_self i),leftInverse_invFun row.labels i]
  have h : Faces.cycle a b H p w s := by
    intro x
    rw [cover_word row col u w z keep drop,le,add_assoc,add_comm (rim y _ _)]
    exact eq x
  obtain ⟨f,grad,base⟩ := (wit.law _ _).mp h
  have blank : flag t (u+1) f ∘ q = 0 := by
    funext i
    have hi : t (q i) = 0 := congrFun col.base i
    by_cases hu : u = 0
    · simp [flag,hi,hu]
    have hz : f (q i) = 0 := congrFun (base.trans (hq hu)) i
    simp [flag,hz]
  have flat (i) (hi : i ∈ side c d H t (u+1)) : Clique.cuts c d f i = 0 := by
    have diff : i ∉ K := fun h ↦ (by decide : ∀ u : ZMod 2, u+1 ≠ u) u (hi.2.1.symm.trans h.2.1)
    exact (grad i hi.1).trans (drop i hi.1 (Set.disjoint_left.mp (away col _) hi) diff)
  obtain ⟨v,hv⟩ := inactive wit row col f blank flat
  refine ⟨f,v,fun i hi ↦ (grad i hi.1).trans (keep i hi),base,?_⟩
  intro i
  rw [← hv i,complement,grad _ (row.sub (Set.mem_range_self i))]
  exact congrFun le i

end GroupOptimization.GeneralDeltaIP.Carve
