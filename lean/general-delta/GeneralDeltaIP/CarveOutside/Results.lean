import GeneralDeltaChallenges.CarvePart
import GeneralDeltaIP.AngularSend.Results

/-! # A weak disk witness forbids alternating disjoint connected sets -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Relations WallGraph Angular Faces
open scoped Classical

variable {E V F : Type} {m : ℕ} {a b : E → V} {H : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {S T : Set V}

private theorem interval (p : Fin m → V) (x : Bits V) (i k : Fin m) (le : i ≤ k) :
    rim p x (fun r ↦ if i ≤ r ∧ r < k then 1 else 0) = x (p i) + x (p k) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction k using Fin.induction with
    | zero =>
      rw [le_antisymm le (Fin.zero_le _)]
      simp [Faces.rim,CharTwo.add_self_eq_zero]
    | succ k ih =>
      by_cases eq : i = k.succ
      · subst i
        have off (r) : ¬ (k.succ ≤ r ∧ r < k.succ) := fun h ↦ h.2.not_ge h.1
        simp [Faces.rim,off,CharTwo.add_self_eq_zero]
      have one : k.succ.val = k.castSucc.val + 1 := rfl
      have lt : i ≤ k.castSucc := by omega
      have step : (fun r ↦ if i ≤ r ∧ r < k.succ then 1 else 0 : Bits (Fin (n+1))) =
          (fun r ↦ if i ≤ r ∧ r < k.castSucc then 1 else 0 : Bits (Fin (n+1))) +
            Pi.single k.castSucc 1 := by
        funext r
        rw [Pi.add_apply]
        by_cases h : r = k.castSucc
        · subst r
          simp [lt]
        simp only [Pi.single_eq_of_ne h,add_zero,show r < k.succ ↔ r < k.castSucc by omega]
      let g : Bits (Fin (n+1)) := fun r ↦ x (p r) + x (p (finRotate _ r))
      rw [step]
      change g ⬝ᵥ (_ + _) = _
      rw [dotProduct_add,dotProduct_single,mul_one]
      have prev : g ⬝ᵥ (fun r ↦ if i ≤ r ∧ r < k.castSucc then 1 else 0) =
          x (p i) + x (p k.castSucc) := ih lt
      rw [prev]
      simp only [g,show finRotate _ k.castSucc = k.succ by simp,add_assoc]
      rw [← add_assoc (x (p k.castSucc)),CharTwo.add_self_eq_zero,zero_add]

private theorem path [Fintype E] (tied : Tied a b H S) (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
    ∃ z, (∀ x : Bits V, Surface.word a b H x ⬝ᵥ z = x u + x v) ∧ Inside a b z S := by
  let l : H → V := fun e ↦ a e
  let r : H → V := fun e ↦ b e
  have whole : Tied l r Set.univ S := by
    intro w flat
    apply tied w
    rintro i hi j hj ⟨e,he,join⟩
    exact flat i hi j hj ⟨⟨e,he⟩,trivial,join⟩
  obtain ⟨y,charge,inside⟩ := send l r S whole u hu v hv
  let z : Bits E := fun e ↦ if h : e ∈ H then y ⟨e,h⟩ else 0
  refine ⟨z,?_,?_⟩
  · intro x
    rw [← charge x]
    symm
    change Clique.cuts l r x ⬝ᵥ y = H.indicator (Clique.cuts a b x) ⬝ᵥ z
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro e out
      rw [Set.indicator_of_notMem (show e ∉ H from fun h ↦ out ⟨⟨e,h⟩,rfl⟩),zero_mul]
    intro e
    rw [Set.indicator_of_mem e.property]
    simp only [z,dite_eq_left e.property]
    rfl
  intro e hit
  by_cases h : e ∈ H
  · exact inside ⟨e,h⟩ (by simpa only [z,dite_eq_left h] using hit)
  simp [z,h] at hit

private theorem same (around : adjacent a b H p c d q) (tied : Tied a b H T)
    (f : Bits F) (flat : ∀ v ∈ T, ∀ e ∈ H, incident a b v e → f (c e) = f (d e))
    (j l : Fin m) (hj : p j ∈ T) (hl : p l ∈ T) : f (q j) = f (q l) := by
  choose! w edges gaps using fun v hv ↦ around v f (flat v hv)
  have line : ∀ u ∈ T, ∀ v ∈ T, Adj a b H u v → w u = w v := by
    rintro u hu v hv ⟨e,he,⟨a1,b1⟩|⟨a1,b1⟩⟩
    · exact (edges u hu e he (.inl a1)).1.symm.trans (edges v hv e he (.inr b1)).1
    exact (edges u hu e he (.inr b1)).1.symm.trans (edges v hv e he (.inl a1)).1
  exact (gaps _ hj j (.inl rfl)).trans ((tied w line _ hj _ hl).trans (gaps _ hl l (.inl rfl)).symm)

theorem avoid : Avoid := by
  intro E V F _ m a b H p c d q witness S _ T _ hs ht dis i j k l ij jk kl hi hj hk hl
  obtain ⟨z,charge,inside⟩ := path hs _ _ hi hk
  let s : Bits (Fin m) := fun r ↦ if i ≤ r ∧ r < k then 1 else 0
  have bal : Faces.cycle a b H p z s := by
    intro x
    rw [charge,interval p x i k (ij.trans jk).le,CharTwo.add_self_eq_zero]
  obtain ⟨f,edges,gaps⟩ := witness.law z s bal
  have flat : ∀ v ∈ T, ∀ e ∈ H, incident a b v e → f (c e) = f (d e) := by
    intro v hv e he touch
    have zero : z e = 0 := by
      by_contra hit
      apply Set.disjoint_left.mp dis _ hv
      rcases touch with rfl|rfl
      · exact (inside e hit).1
      exact (inside e hit).2
    exact add_right_cancel (((edges e he).trans zero).trans (CharTwo.add_self_eq_zero _).symm)
  have eq : s j = s l := by
    rw [← gaps]
    exact same witness.around ht f flat j l hj hl
  simp [s,ij.le,jk,not_lt.mpr kl.le] at eq

theorem outside : Outside := by
  intro E V F _ m a b H p c d q witness
  exact avoid (c := c) (d := d) (q := q) ⟨fun z s ↦ (witness.law z s).mp,witness.around⟩

end GroupOptimization.GeneralDeltaIP.Carve
