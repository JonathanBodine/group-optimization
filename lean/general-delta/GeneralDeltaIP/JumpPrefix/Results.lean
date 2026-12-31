import GeneralDeltaChallenges.JumpPath

/-! # Shortest incidence chains and their repeated prefixes -/

namespace GroupOptimization.GeneralDeltaIP.Jump

open Function Border Track

theorem geodesic : Geodesic := by
  rintro I J d w p q f adj ⟨rank,bound⟩
  have dist (i j : Fin (d+1)) (c : J) (hi : w (p i) c) (hj : w (p j) c) :
      i.val ≤ j.val + 1 := by
    simpa only [rank] using bound (p i) (p j) ⟨c,hi,hj⟩
  have near (i : Fin (d+1)) (j : Fin d) (h : w (p i) (q j)) :
      j.val ≤ i.val ∧ i.val ≤ j.val+1 := by
    have l := dist j.succ i (q j) (adj j).2 h
    have r := dist i j.castSucc (q j) h (adj j).1
    simp only [Fin.val_succ,Fin.val_castSucc] at l r
    omega
  refine ⟨?_,?_,?_⟩
  · intro i j eq
    exact Fin.ext ((rank i).symm.trans ((congrArg f eq).trans (rank j)))
  · intro i j eq
    have a := (near i.castSucc j (eq ▸ (adj i).1)).1
    have b := (near j.castSucc i (eq.symm ▸ (adj j).1)).1
    exact Fin.ext (Nat.le_antisymm b a)
  intro i j
  constructor
  · intro hit
    have h := near i j hit
    simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  rintro (rfl | rfl)
  · exact (adj j).1
  exact (adj j).2

theorem reach : Reach := by
  intro I J d w p q adj
  suffices ∀ i, Relation.ReflTransGen (touch w) (p 0) (p i) from this _
  intro i
  induction i using Fin.induction with
  | zero => exact .refl
  | succ i ih => exact ih.tail ⟨q i,adj i⟩

private theorem cast_inj {d l : ℕ} (h : d ≤ l) : Injective (Fin.castLE h) :=
  fun _ _ eq ↦ Fin.ext (congrArg (@Fin.val l) eq)

theorem pathPrefix : Prefix := by
  rintro R C S T I J k d t l A B p q ip iq rep u v ⟨iu,iv,adj⟩ dl tk
  let a := u ∘ Fin.castLE (Nat.succ_le_succ dl)
  let b := v ∘ Fin.castLE dl
  let P := fun i : Fin t ↦ p (Fin.castLE tk i) ∘ a
  let Q := fun i : Fin t ↦ q (Fin.castLE tk i) ∘ b
  refine ⟨P,Q,narrow B a b,?_,?_,?_,?_⟩
  · exact ip.comp ((cast_inj tk).prodMap (iu.comp (cast_inj (Nat.succ_le_succ dl))))
  · exact iq.comp ((cast_inj tk).prodMap (iv.comp (cast_inj dl)))
  · have eq : tile (narrow B a b) t =
        pick (tile B k) (Prod.map (Fin.castLE tk) a) (Prod.map (Fin.castLE tk) b) := by
      simp [tile, narrow, pick, Function.comp_def]
    unfold recurring
    rw [eq, ← rep]
    rfl
  intro i j
  change arc B (u (Fin.castLE (Nat.succ_le_succ dl) i)) (v (Fin.castLE dl j)) ↔ _
  rw [adj]
  simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,Fin.val_castLE]

end GroupOptimization.GeneralDeltaIP.Jump
