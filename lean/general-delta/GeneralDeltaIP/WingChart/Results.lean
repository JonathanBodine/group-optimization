import GeneralDeltaIP.WingChart.Basis

/-! # Pivoting a private chart inside a wing

On the retained slots the pivot row vanishes. Adding it to each row
that meets the new coordinate therefore restores the identity chart.
The same operation on cleared words is inverted by clearing the old
coordinate, as in 0cd950cacba72db5.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Function Binary Block Exchange
open scoped Classical

private theorem row_unique {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Set ι} {Q : Chart U D} {j : ι} (hj : j ∈ Q.slots)
    {x : ι → ZMod 2} (hx : x ∈ U) (sub : support x ⊆ D)
    (entry : ∀ k ∈ Q.slots, x k = if j = k then 1 else 0) : Q.row j = x :=
  (Q.basis x).unique ⟨Q.mem j hj,Q.supp j hj,
    fun k hk ↦ (Q.entry j hj k hk.2).trans (entry k hk.2).symm⟩
    ⟨hx,sub,fun _ _ ↦ rfl⟩

private theorem twice (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem exchange : Exchange := by
  intro ι B S P i e hi he fresh hit
  have inside : insert e (P.slots \ {i}) ⊆ S :=
    Set.insert_subset he (Set.sdiff_subset.trans P.inside)
  obtain ⟨Q,slots⟩ := Chart.of_private inside (basis hi he hit)
  have new : e ∈ Q.slots := by rw [slots]; exact Or.inl rfl
  have old (k) (hk : k ∈ P.slots \ {i}) : k ∈ Q.slots := by
    rw [slots]
    exact Or.inr hk
  refine ⟨Q,slots,?_,?_,?_,?_⟩
  · apply row_unique new (P.mem i hi) (P.supp i hi)
    intro k hk
    rw [slots] at hk
    rcases hk with rfl | hk
    · simp [hit]
    have ne : e ≠ k := fun eq ↦ fresh (eq.symm ▸ hk.1)
    simp [ne,away hi hk]
  · intro j hj ne
    apply row_unique (old j ⟨hj,ne⟩) (B.add_mem (P.mem j hj) (B.smul_mem _ (P.mem i hi)))
      (add_support (P.supp j hj) (P.supp i hi) _)
    intro k hk
    rw [slots] at hk
    rcases hk with rfl | hk
    · have je : j ≠ k := fun eq ↦ fresh (eq ▸ hj)
      simp [hit,je,twice]
    simp [away hi hk,P.entry j hj k hk.1]
  · intro x hx
    refine ⟨B.add_mem hx.1 (B.smul_mem _ (P.mem i hi)),LinearMap.mem_ker.mpr ?_⟩
    funext k
    have hk := slots.le k.property
    change x k + x e * P.row i k = 0
    rcases hk with eq | ok
    · rw [show k.val = e from eq,hit,mul_one,twice]
    have zero : x k = 0 := congrFun (LinearMap.mem_ker.mp hx.2) ⟨k,ok.1⟩
    rw [away hi ok,zero,mul_zero,add_zero]
  intro y hy
  have zero (k) (hk : k ∈ Q.slots) : y k = 0 := congrFun (LinearMap.mem_ker.mp hy.2) ⟨k,hk⟩
  refine ⟨y + y i • P.row i,⟨B.add_mem hy.1 (B.smul_mem _ (P.mem i hi)),
    LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext k
    change y k + y i * P.row i k = 0
    by_cases eq : k.val = i
    · simp [eq,P.entry i hi i hi,twice]
    have ok : k.val ∈ P.slots \ {i} := ⟨k.property,eq⟩
    rw [zero _ (old _ ok),away hi ok,mul_zero,add_zero]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero e new,hit,mul_one,zero_add,
    add_assoc,twice,add_zero]

end GroupOptimization.GeneralDeltaIP.Wing
