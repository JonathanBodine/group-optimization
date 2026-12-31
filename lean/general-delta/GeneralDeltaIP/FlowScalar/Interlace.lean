import GeneralDeltaIP.FlowScalar.Minimum

/-! # Interlacing boundary selections by paired rounding of corner heights -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m a b c d : ℕ} {X S T U : Finset ℕ} {V W : Finset ℕ → ℤ}

private theorem rim_insert (p k : ℕ) (h : a ∉ S) : rim p (insert a S) k =
    rim p S k - if a < k then 1 else 0 := by
  by_cases g : a < k
  · have e : insert a S ∩ range k = insert a (S ∩ range k) := by
      ext i
      by_cases ne : i = a <;> simp [ne,g]
    simp [rim,rank,e,h,g]
    omega
  have e : insert a S ∩ range k = S ∩ range k := by
    ext i
    by_cases ne : i = a <;> simp [ne,g]
  simp [rim,rank,e,g]

private theorem rim_pair (p k : ℕ) (lt : a < b) (na : a ∉ S) (nb : b ∉ S) :
    rim p (addPair S a b) k =
      rim p S k - (if a < k then 1 else 0) - (if b < k then 1 else 0) := by
  rw [addPair,rim_insert _ _ (by simp [lt.ne,na]),rim_insert _ _ nb]
  ring

private theorem merge {H K : Height} {j : ℤ} (hj : j = 0 ∨ j = 1)
    (h : Admissible p m S H) (g : Admissible p m T K)
    (edge : ∀ k, rim p U k = (rim p S k + rim p T k + j) / 2) :
    Admissible p m U (fun r a ↦ (H r a + K r a + j) / 2) := by
  refine ⟨fun r a e ↦ ?_,fun r a ↦ ?_,fun r hr ↦ ?_,fun a ha ↦ ?_⟩
  · simp only [h.1 _ _ e,g.1 _ _ e]; omega
  · have u := h.2.1 r a
    have v := g.2.1 r a
    simp only [Bit] at u v ⊢
    omega
  · simp only [h.2.2.1 r hr,g.2.2.1 r hr,edge]
  simp only [h.2.2.2 a ha,g.2.2.2 a ha,edge]

private theorem interlace (hw : Minima p m V W) (q : Quad p m X a b c d)
    (s : Slots p m S) (t : Slots p m T)
    (eq : ∀ k, rim p S k + rim p T k = rim p (addPair X a c) k + rim p (addPair X b d) k) :
    W (addPair X a c) + W (addPair X b d) ≤ W S + W T := by
  have gap (k) : rim p (addPair X a c) k ≤ rim p (addPair X b d) k ∧
      rim p (addPair X b d) k ≤ rim p (addPair X a c) k + 1 := by
    have ab := q.ab
    have bc := q.bc
    have cd := q.cd
    rw [rim_pair _ _ (ab.trans bc) q.na q.nc,rim_pair _ _ (bc.trans cd) q.nb q.nd]
    split_ifs <;> omega
  obtain ⟨H,h,eh⟩ := hw.attains s
  obtain ⟨K,g,eg⟩ := hw.attains t
  have low := hw.below q.ac (merge (Or.inl rfl) h g fun k ↦ by rw [eq]; have := gap k; omega)
  have high := hw.below q.bd (merge (Or.inr rfl) h g fun k ↦ by rw [eq]; have := gap k; omega)
  rw [← eh,← eg]
  exact (add_le_add low high).trans_eq (price_pair _ _ _ fun r a ↦ by omega)

theorem interlaced (hw : Minima p m V W) (q : Quad p m X a b c d) :
    W (addPair X a c) + W (addPair X b d) ≤
      min (W (addPair X a b) + W (addPair X c d)) (W (addPair X a d) + W (addPair X b c)) := by
  refine le_min (interlace hw q q.left q.right ?_) (interlace hw q q.ad q.mid ?_)
  · intro k
    rw [rim_pair _ _ q.ab q.na q.nb,rim_pair _ _ q.cd q.nc q.nd,
      rim_pair _ _ (q.ab.trans q.bc) q.na q.nc,rim_pair _ _ (q.bc.trans q.cd) q.nb q.nd]
    ring
  intro k
  rw [rim_pair _ _ (q.ab.trans (q.bc.trans q.cd)) q.na q.nd,rim_pair _ _ q.bc q.nb q.nc,
    rim_pair _ _ (q.ab.trans q.bc) q.na q.nc,rim_pair _ _ (q.bc.trans q.cd) q.nb q.nd]
  ring

end GroupOptimization.GeneralDeltaIP.FlowScalar
