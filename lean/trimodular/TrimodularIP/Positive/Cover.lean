import TrimodularIP.Positive.Local

/-!
# If any marked triple survives, six hit sets cover the sites
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}


theorem Lift.sum {i : ι} (h : Lift D S I i q) (hi : i ∈ I) :
    sumAt D I (realVec q) = 1 := by
  rw [sumAt,sum_eq_single_of_mem i hi,h.2.2 i hi,ite_eq_left rfl]
  intro k hk hne
  rw [h.2.2 k hk,ite_eq_right hne]

theorem Triple.cert (hc : Local D F γ j S I) (h : Triple D F j S m) :
    SumCert D F S I m := by
  refine ⟨h.nonneg,h.count,fun y hy hp he ↦ ?_⟩
  have hd := h.dominates y hy hp
  rwa [hc.eq y hy,he] at hd

theorem Triple.pos (hc : Local D F γ j S I) (h : Triple D F j S m) {i : ι}
    (hi : i ∈ I) : PositiveAt D F S I m i := by
  intro r hr
  have hd := h.dominates _ hr.2.1 hr.1.nonneg
  rwa [hc.eq _ hr.2.1,hr.sum hi] at hd

omit [Fintype κ] in
theorem Local.ray_card (hc : Local D F γ j S I) (hq : PositionRay D q) :
    sumAt D I (realVec q) ≤ (I.card:ℝ) := by
  unfold sumAt
  rw [← realVec_mulVec]
  have h := Finset.sum_le_card_nsmul I (realVec (D *ᵥ q)) 1 (by
    intro i _
    rcases hq.binary hc.rows.tu i with he|he <;> simp [he])
  simpa only [nsmul_eq_mul,mul_one] using h

theorem SiteFacts.cover (hs : SiteFacts) (hc : Local D F γ j S I)
    (h₂ : NoTwo D S I) (h : Triple D F j S m)
    (hq : PositionRay D q) (ho : On D S (realVec q))
    (h₃ : gain F j (realVec q) = 3) :
    ∃ U : Fin 6 → Finset ι, (∀ a, Hit D F S I (U a)) ∧ ∀ i ∈ I, ∃ a, i ∈ U a := by
  rw [hc.eq _ ho] at h₃
  have hn : 2 ≤ I.card := by
    exact_mod_cast (show (2:ℝ) ≤ I.card by linarith [hc.ray_card hq])
  apply hs.six hc h₂ hn
  by_contra! he
  obtain ⟨a,ha,b,hb,hab,hmiss⟩ := he
  have hm := hs.masks hc h₂ (h.cert hc)
    ⟨a,ha,b,hb,hab,h.pos hc ha,h.pos hc hb,hmiss⟩
  have hu (i) (hi : i ∈ I) : PositiveAt D F S I m i ∧
      ∃ r, Lift D S I i r ∧ phi F m (realVec r) = 1 := by
    refine ⟨h.pos hc hi,?_⟩
    by_cases hi' : i = a
    · subst i; exact hm a ha b hb hab (h.pos hc ha) (h.pos hc hb)
    exact hm i hi a ha hi' (h.pos hc hi) (h.pos hc ha)
  obtain ⟨r,hr,hr',hh,hg⟩ := hs.gap hc h₂ (h.cert hc) hu q hq ho h₃
  have hd := h.dominates _ hr' hr.nonneg
  rw [hc.eq _ hr',hh] at hd
  linarith

omit [Fintype κ] in
theorem Hit.no_three {U : Finset ι} (hc : Local D F γ j S I)
    (h : Hit D F S I U) (hq : PositionRay D q) (ho : On D S (realVec q))
    (hz : ∀ i ∈ I, i ∉ U → (realMat D *ᵥ realVec q) i = 0) :
    gain F j (realVec q) ≠ 3 := by
  obtain ⟨hs,a,ha⟩ := h
  have he : sumAt D U (realVec q) = sumAt D I (realVec q) :=
    sum_subset hs hz
  intro hg
  rw [hc.eq _ ho] at hg
  linarith [ha _ ho hq.nonneg,abs_le.mp (hc.rows.loose_le hq a)]

omit [Fintype κ] in
theorem Local.good (hc : Local D F γ j S I) (h₂ : NoTwo D S I)
    (hq : PositionRay D q) (ho : On D S (realVec q))
    (h₃ : gain F j (realVec q) ≠ 3) :
    gain F j (realVec q) = 0 ∨ gain F j (realVec q) = 1 := by
  obtain ⟨t,ht⟩ := hc.rows.gain_eq q j
  have hb : gain F j (realVec q) ≤ 3 := by
    unfold gain; linarith [abs_le.mp (hc.rows.loose_le hq j)]
  have hp : 0 ≤ gain F j (realVec q) := by
    rw [hc.eq _ ho]; exact sum_nonneg fun i _ ↦ hq.nonneg i
  have hn : gain F j (realVec q) ≠ 2 := by rw [hc.eq _ ho]; exact h₂ q hq ho
  rw [ht] at hb hp hn h₃ ⊢
  norm_cast at hb hp hn h₃ ⊢
  omega

end GroupOptimization.TrimodularIP.Positive
