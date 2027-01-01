import GeneralDeltaIP.AstraPlanar.Flatten

/-! # Minima after restoring the full corner mesh -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
variable (D : Data)

def core (x : Link D → ℤ) : D.Edge → ℤ := x ∘ Sum.inl

theorem corner_cost (x : Link D → ℤ) : cornerCost D x = D.cost (core D x) := by
  rw [cornerCost,Fintype.sum_sum_type]
  simp [costs,Data.cost,core]

theorem tension_iff (q : Triple) (z : Link D → ℤ) :
    tension D q z ↔ D.potential q (core D z) ∧ ∀ j, z (.inr j) = 0 := by
  constructor
  · rintro ⟨⟨a,b⟩,y,eq,h⟩
    have r (j) : z (.inr j) = 0 := le_antisymm (b _) (a _)
    refine ⟨⟨⟨fun j ↦ a (.inl j),fun j ↦ b (.inl j)⟩,
      fun w ↦ -y (pick D w),?_,?_⟩,r⟩
    · funext j
      have g := rails D y (fun j ↦ (congrFun eq (.inr j)).trans (r j))
      rw [← swap_image]
      simp only [neg_neg,g,eq,core,Function.comp_apply]
    · intro i
      change -y (leaf D (i+1)) - -y (leaf D i) = q i
      rw [neg_sub_neg,h]
  · rintro ⟨⟨⟨a,b⟩,y,eq,h⟩,r⟩
    refine ⟨⟨?_,?_⟩,fun w ↦ -y (shrink D w),?_,?_⟩
    · rintro (j|j)
      · exact a j
      · exact (r j).symm.le
    · rintro (j|j)
      · exact b j
      · exact (r j).le
    · funext j
      rcases j with j|j
      · exact (swap_image D y j).trans (congrFun eq j)
      · exact (swap_rails D y j).trans (r j).symm
    · intro i
      change -y (.inr i) - -y (.inr (i+1)) = q i
      rw [neg_sub_neg,h]

theorem tension_cost {Ω : Finset Triple} {f : Triple → ℤ} {l u : Triple}
    (hΩ : ∀ q, q ∈ Ω ↔ Box l u q) (h : D.realizes l u f D.potential) :
    minimum D Ω f 0 (cornerCost D) (tension D) := by
  unfold minimum
  simp only [zero_add,hΩ]
  constructor
  · intro q z hz
    rw [corner_cost]
    exact h.1 _ _ ((tension_iff D _ _).mp hz).1
  · intro q hq
    obtain ⟨x,hx,eq⟩ := h.2 q hq
    refine ⟨Sum.elim x (fun _ ↦ 0),(tension_iff D _ _).mpr ⟨hx,fun _ ↦ rfl⟩,?_⟩
    rw [corner_cost]
    exact eq

theorem bounded (e) : 0 ≤ upper D e - lower D e ∧ upper D e - lower D e ≤ 1 := by
  rcases e with j|j
  · exact D.width_one _ j
  · simp [upper,lower]

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
