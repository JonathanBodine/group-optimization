import GeneralDeltaChallenges.CarvePart

/-! # Incident faces on either side of a separating loop -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Relations Angular Faces
open scoped Classical

variable {E V F : Type} {m n : ℕ} {a b : E → V} {H K : Set E}
    {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F}

private theorem prev (inj : Function.Injective y) (i : Fin (n+1)) (r : Bits (Fin (n+1)))
    (zero : rim y (Pi.single (y i) 1) r = 0) :
    r i = r ((finRotate (n+1)).symm i) := by
  have reindex (x : Bits V) :
      rim y x r = (∑ j, x (y j) * r j) + ∑ j, x (y j) * r ((finRotate _).symm j) := by
    simp only [rim,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [← Equiv.sum_comp (finRotate (n+1)) (fun j ↦ x (y j) * r ((finRotate _).symm j))]
    simp only [Equiv.symm_apply_apply]
  rw [reindex] at zero
  simp [Pi.single_apply,inj.eq_iff,ite_mul] at zero ⊢
  exact add_right_cancel (zero.trans (CharTwo.add_self_eq_zero _).symm)

private theorem lipValue [Fintype E] (inj : Function.Injective y)
    (dis : Disjoint (Set.range p) (Set.range y))
    (s : Bits (Fin m)) (r : Bits (Fin (n+1))) (f : Bits F)
    (law : test a b K p y (Clique.cuts c d f) s r) (v : V)
    (flat : ∀ i ∈ K, incident a b v i → f (c i) = f (d i)) :
    ∃ w, ∀ j, y j = v ∨ y (finRotate _ j) = v → r j = w := by
  by_cases onLoop : v ∈ Set.range y
  · obtain ⟨i,rfl⟩ := onLoop
    let x : Bits V := Pi.single (y i) 1
    have val (z) (ne : z ≠ y i) : x z = 0 := by simp [x,ne]
    have dot : Surface.word a b K x ⬝ᵥ Clique.cuts c d f = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      change K.indicator (Clique.cuts a b x) j * (f (c j) + f (d j)) = 0
      by_cases hj : j ∈ K
      · by_cases hit : incident a b (y i) j
        · rw [flat j hj hit,CharTwo.add_self_eq_zero,mul_zero]
        rw [Set.indicator_of_mem hj]
        change (x (a j) + x (b j)) * _ = 0
        rw [val _ (fun eq ↦ hit (.inl eq)),val _ (fun eq ↦ hit (.inr eq)),zero_add,zero_mul]
      rw [Set.indicator_of_notMem hj,zero_mul]
    have away (j) : x (p j) = 0 := val _ fun eq ↦
      Set.disjoint_left.mp dis (Set.mem_range_self j) ⟨i,eq.symm⟩
    have old : rim p x s = 0 := by simp [rim,away]
    have eq := law x
    rw [dot,old,zero_add,zero_add] at eq
    refine ⟨r i,?_⟩
    rintro j (h | h)
    · exact congrArg r (inj h)
    rw [← (finRotate _).symm_apply_eq.mpr (inj h).symm]
    exact (prev inj i r eq).symm
  refine ⟨0,?_⟩
  rintro j (h | h) <;> exact (onLoop ⟨_,h⟩).elim

theorem local_of_part : Part → Local := by
  intro part E V F _ m n a b H p c d q y e t data loop color dis
  have localValues (u : ZMod 2) (v : V) (f : Bits F)
      (flat : ∀ i ∈ side c d H t u, incident a b v i → f (c i) = f (d i)) :
      ∃ z, (∀ i ∈ side c d H t u, incident a b v i → f (c i) = z ∧ f (d i) = z) ∧
        (∀ j, y j = v ∨ y (finRotate _ j) = v → f (lip c d t e u j) = z) ∧
        (u = 0 → ∀ i, p i = v → f (q i) = z) := by
    obtain ⟨w,read⟩ := lipValue loop.points dis _ _ f (part data loop color u f) v flat
    let g : Bits F := fun j ↦ if t j = u then f j else w
    have touch (j) : incident a b v (e j) ↔ y j = v ∨ y (finRotate _ j) = v := by
      rcases loop.join j with ⟨l,r⟩ | ⟨l,r⟩ <;> simp only [incident,l,r,or_comm]
    have crossing (j) (hit : incident a b v (e j)) :
        g (c (e j)) = w ∧ g (d (e j)) = w := by
      have ne := (color.cross _ (loop.sub (Set.mem_range_self j))).mpr (Set.mem_range_self j)
      have val : f (lip c d t e u j) = w := read j ((touch j).mp hit)
      by_cases h : t (c (e j)) = u
      · have other : t (d (e j)) ≠ u := fun eq ↦ ne (h.trans eq.symm)
        simp [lip,h] at val
        simp [g,h,other,val]
      simp [lip,h] at val
      simp [g,h,val]
    have same (i) (hi : i ∈ H) (hit : incident a b v i) : g (c i) = g (d i) := by
      by_cases eq : t (c i) = t (d i)
      · by_cases h : t (d i) = u
        · simp [g,eq,h,flat i ⟨hi,eq.trans h,h⟩ hit]
        simp [g,eq,h]
      obtain ⟨j,rfl⟩ := (color.cross i hi).mp eq
      exact (crossing j hit).1.trans (crossing j hit).2.symm
    obtain ⟨z,edges,root⟩ := data.around v g same
    refine ⟨z,?_,?_,?_⟩
    · intro i hi hit
      simpa only [g,hi.2.1,hi.2.2,ite_true] using edges i hi.1 hit
    · intro j hj
      have hit := (touch j).mpr hj
      exact (read j hj).trans ((crossing j hit).1.symm.trans
        (edges _ (loop.sub (Set.mem_range_self j)) hit).1)
    rintro rfl i hi
    have h : t (q i) = 0 := congrFun color.base i
    simpa only [g,h,ite_true] using root i (.inl hi)
  constructor
  · intro u v f flat
    obtain ⟨z,edges,loopEq,_⟩ := localValues u v f flat
    exact ⟨z,edges,loopEq⟩
  intro v f flat
  obtain ⟨z,edges,_,root⟩ := localValues 0 v f flat
  exact ⟨z,edges,root rfl⟩

end GroupOptimization.GeneralDeltaIP.Carve
