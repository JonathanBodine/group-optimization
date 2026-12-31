import GeneralDeltaChallenges.CarveRim
import GeneralDeltaIP.CarveFinish.Results
import GeneralDeltaIP.CarveOutside.Results

/-! # Restoring the rim edges with a separate new face for each gap -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Relations Faces Angular Function
open scoped Classical

private theorem removeRim {E V : Type} [Fintype E] {n : ℕ} {a b : E → V} {K H : Set E}
    {y : Fin (n+1) → V} {e : Fin (n+1) → E} (loop : Loop a b H y e)
    (dis : Disjoint K (Set.range e)) {z : Bits E} {s : Bits (Fin (n+1))}
    (bal : Faces.cycle a b (K ∪ Set.range e) y z s) :
    Faces.cycle a b K y z (z ∘ e + s) := by
  intro x
  have sum : Surface.word a b (K ∪ Set.range e) x =
      Surface.word a b K x + Surface.word a b (Set.range e) x := by
    funext i
    change (K ∪ Set.range e).indicator (Clique.cuts a b x) i =
      K.indicator (Clique.cuts a b x) i + (Set.range e).indicator (Clique.cuts a b x) i
    by_cases hi : i ∈ K
    · simp [hi,Set.disjoint_left.mp dis hi]
    simp [Set.indicator,hi]
  have eq := bal x
  rw [sum,add_dotProduct,labelSum loop,add_assoc] at eq
  simpa only [rim,Pi.add_apply,mul_add,Finset.sum_add_distrib] using eq

theorem addRim : AddRim := by
  intro E V F _ n a b K H c d q y e loop weak dis
  let l : E → F ⊕ Fin (n+1) := fun j ↦
    if j ∈ K then .inl (c j) else .inl (q (invFun e j))
  let r : E → F ⊕ Fin (n+1) := fun j ↦
    if j ∈ K then .inl (d j) else .inr (invFun e j)
  have fresh (i) : l (e i) = .inl (q i) ∧ r (e i) = .inr i := by
    have off := Set.disjoint_right.mp dis (Set.mem_range_self i)
    simp [l,r,off,leftInverse_invFun loop.labels i]
  refine ⟨l,r,?_,?_⟩
  · intro z s bal
    obtain ⟨f,edges,slots⟩ := weak.law _ _ (removeRim loop dis bal)
    refine ⟨Sum.elim f s,?_,rfl⟩
    rintro j (hj | ⟨i,rfl⟩)
    · simpa [l,r,hj] using edges j hj
    rw [(fresh i).1,(fresh i).2]
    change f (q i) + s i = z (e i)
    have h : f (q i) = z (e i) + s i := congrFun slots i
    rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  intro v f flat
  have old (j) (hj : j ∈ K) (hit : incident a b v j) : f (.inl (c j)) = f (.inl (d j)) := by
    simpa only [l,r,ite_eq_left hj] using flat j (Or.inl hj) hit
  obtain ⟨w,edges,slots⟩ := weak.around v (f ∘ Sum.inl) old
  have touch (i) : incident a b v (e i) ↔ y i = v ∨ y (finRotate _ i) = v := by
    rcases loop.join i with ⟨u,h⟩ | ⟨u,h⟩ <;> simp only [incident,u,h,or_comm]
  have both (i) (hit : incident a b v (e i)) : f (l (e i)) = w ∧ f (r (e i)) = w := by
    have eq : f (l (e i)) = w := by
      rw [(fresh i).1]
      exact slots i ((touch i).mp hit)
    exact ⟨eq,(flat _ (Or.inr (Set.mem_range_self i)) hit).symm.trans eq⟩
  refine ⟨w,?_,?_⟩
  · rintro j (hj | ⟨i,rfl⟩) hit
    · simpa only [l,r,ite_eq_left hj,comp_apply] using edges j hj hit
    exact both i hit
  intro i hit
  rw [← (fresh i).2]
  exact (both i ((touch i).mpr hit)).2

theorem order : Order := by
  intro E V F _ m n a b H p c d q y e t wit loop col dis u
  obtain ⟨one,zero,_⟩ := cut wit loop col dis
  have weak : Weak a b (side c d H t u) y c d (lip c d t e u) := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u with rfl | rfl
    · exact zero
    exact ⟨fun z s ↦ (one.law z s).mp,one.around⟩
  obtain ⟨l,r,full⟩ := addRim loop weak (away col u)
  constructor
  · intro i
    rw [rotate]
    exact ⟨e i,Or.inr (Set.mem_range_self i),loop.join i⟩
  intro A B
  exact avoid full A (Set.subset_univ _) B (Set.subset_univ _)

end GroupOptimization.GeneralDeltaIP.Carve
