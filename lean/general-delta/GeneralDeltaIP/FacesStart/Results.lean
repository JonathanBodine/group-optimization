import GeneralDeltaChallenges.Faces

/-! # The empty disk and changes of the starting rim vertex -/

namespace GroupOptimization.GeneralDeltaIP.Faces

open Relations Rural

variable {V : Type} {n : ℕ}

private theorem rim_reindex (p : Fin n → V) (x : Bits V) (s : Bits (Fin n)) :
    rim p x s = (∑ i, x (p i) * s i) + ∑ i, x (p i) * s ((finRotate n).symm i) := by
  simp only [rim,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (finRotate n) (fun i ↦ x (p i) * s ((finRotate n).symm i))]
  simp only [Equiv.symm_apply_apply]

private theorem all_equal (p : Fin n → V) (inj : Function.Injective p) (s : Bits (Fin n))
    (vanish : ∀ x : Bits V, rim p x s = 0) : ∃ z, ∀ i, s i = z := by
  classical
  have prev (i : Fin n) : s i = s ((finRotate n).symm i) := by
    have eq := vanish (Pi.single (p i) 1)
    rw [rim_reindex] at eq
    simp [Pi.single_apply,inj.eq_iff,ite_mul] at eq ⊢
    exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)
  cases n with
  | zero => exact ⟨0,fun i ↦ Fin.elim0 i⟩
  | succ n =>
    refine ⟨s 0,?_⟩
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have eq : (finRotate (n+1)).symm i.succ = i.castSucc := by
        apply (finRotate (n+1)).symm_apply_eq.mpr
        simp
      rw [prev i.succ,eq,ih]

theorem blank : Blank := by
  intro E V _ n a b p inj
  refine ⟨Unit,inferInstance,inferInstance,fun _ ↦ (),fun _ ↦ (),fun _ ↦ (),?_,?_⟩
  · intro z s
    have zero (x : Bits V) : Surface.word a b ∅ x = 0 := by
      change (∅ : Set E).indicator (Clique.cuts a b x) = 0
      ext
      simp
    simp only [cycle,zero,zero_dotProduct,zero_add]
    constructor
    · intro vanish
      obtain ⟨t,eq⟩ := all_equal p inj s vanish
      exact ⟨fun _ ↦ t,by simp,funext fun i ↦ (eq i).symm⟩
    rintro ⟨f,_,rfl⟩ x
    rw [rim_reindex]
    exact CharTwo.add_self_eq_zero _
  exact fun _ f _ ↦ ⟨f (),by simp,fun _ _ ↦ rfl⟩

theorem turn : Turn := by
  rintro E V _ n a b p H i ⟨F,fin,live,c,d,q,map⟩
  let r := Equiv.addRight i
  have comm (j) : r (finRotate (n+1) j) = finRotate (n+1) (r j) := by
    simp [r,add_right_comm]
  refine ⟨F,fin,live,c,d,q ∘ r.symm,?_,?_⟩
  · intro z s
    have eq (x : Bits V) : rim (rot p i) x (s ∘ r) = rim p x s := by
      rw [rim,rim,← Equiv.sum_comp r (fun j ↦ (x (p j) + x (p (finRotate (n+1) j))) * s j)]
      apply Finset.sum_congr rfl
      intro j _
      change (x (p (r j)) + x (p (r (finRotate (n+1) j)))) * s (r j) = _
      rw [comm]
    have law := map.law z (s ∘ r)
    simp only [cycle,eq] at law
    rw [cycle,law]
    constructor
    · rintro ⟨f,edges,slots⟩
      refine ⟨f,edges,?_⟩
      funext j
      simpa using congrFun slots (r.symm j)
    rintro ⟨f,edges,slots⟩
    refine ⟨f,edges,?_⟩
    funext j
    simpa using congrFun slots (r j)
  intro v f flat
  obtain ⟨z,edges,slots⟩ := map.around v f flat
  refine ⟨z,edges,?_⟩
  intro j hit
  apply slots (r.symm j)
  change p (r (r.symm j)) = v ∨ p (r (finRotate (n+1) (r.symm j))) = v
  rwa [comm,r.apply_symm_apply]

end GroupOptimization.GeneralDeltaIP.Faces
