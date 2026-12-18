module

public import GroupOptimization.Minimization.Shorten

/-!
# Negative layers yield improving integral rays

Inserting several copies of a layer bounds the extension along the whole
ray. Multiplication by the group order preserves the prescribed label.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Height

variable {V G : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G]
variable {A : List (V × V)} {o : V} {f : Finset V → ℚ} {z d : V → ℤ}
variable {g : V → G} {r : G} {X : Finset V}

/-- A certificate with a strictly improving linear upper bound. -/
def Ray (A : List (V × V)) (o : V) (g : V → G) (r : G) (f : Finset V → ℚ)
    (z d : V → ℤ) : Prop :=
  ∃ δ : ℚ, δ < 0 ∧ ∀ k : ℕ, Feasible A o g r (z + k • d) ∧
    extension f (z + k • d) ≤ extension f z + k • δ

def Unbounded (A : List (V × V)) (o : V) (g : V → G) (r : G) (f : Finset V → ℚ) : Prop :=
  ∀ q : ℚ, ∃ w, Feasible A o g r w ∧ extension f w < q

omit [DecidableEq V] in
theorem Ray.unbounded (h : Ray A o g r f z d) : Unbounded A o g r f := by
  obtain ⟨δ, hd, hr⟩ := h
  intro q
  obtain ⟨k, hk⟩ := exists_nat_gt ((extension f z - q) / -δ)
  have he := (div_lt_iff₀ (neg_pos.mpr hd)).mp hk
  refine ⟨_, (hr k).1, (hr k).2.trans_lt ?_⟩
  rw [nsmul_eq_mul]
  linarith

theorem insert_many (hf : SubmodularOn (domain A).family f) (h0 : f ∅ = 0)
    (hz : Respects A z) (hx : X ∈ (domain A).family) (o : V) (k : ℕ) :
    Respects A (z + k • layer o X) ∧
    cost o f (z + k • layer o X) ≤ cost o f z + k • charge o f X := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
    exact ⟨ih.1.add (layer_respects o hx), (cost_add_layer hf h0 ih.1 hx o).trans
      (add_le_add_left ih.2 _)⟩

variable [Fintype G]

theorem Feasible.ray (hz : Feasible A o g r z)
    (hf : SubmodularOn (domain A).family f) (h0 : f ∅ = 0)
    (hx : X ∈ (domain A).family) (hneg : charge o f X < 0) :
    Ray A o g r f z (Fintype.card G • layer o X) := by
  refine ⟨Fintype.card G • charge o f X, ?_, fun k ↦ ?_⟩
  · rw [nsmul_eq_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast Fintype.card_pos) hneg
  have ha : (z + k • (Fintype.card G • layer o X)) o = 0 := by simp [hz.anchor]
  have hg : total g (z + k • (Fintype.card G • layer o X)) = r := by
    rw [map_add, map_nsmul, map_nsmul, card_nsmul_eq_zero, smul_zero, add_zero, hz.label]
  have hr := insert_many hf h0 hz.respects hx o (k * Fintype.card G)
  rw [mul_smul, mul_smul, cost_eq ha, cost_eq hz.anchor] at hr
  exact ⟨⟨hr.1, ha, hg⟩, hr.2⟩

end GroupOptimization.GroupSFM.Height
