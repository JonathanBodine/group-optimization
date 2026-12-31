import GeneralDeltaChallenges.StarAnchor

/-! # The first label of a class of equal or opposite readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {E V : Type} {N m r D k : ℕ} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {a z : E → V} {S : Set E} {T B : Finset V}

variable {e f g : E}

theorem related_self (L : Submodule ℚ (E → ℚ)) (e : E) : related L e e :=
  Or.inl fun _ _ ↦ rfl

theorem related.symm (h : related L e f) : related L f e := by
  rcases h with h|h
  · exact Or.inl fun x hx ↦ (h x hx).symm
  exact Or.inr fun x hx ↦ by rw [h x hx, neg_neg]

theorem related.trans (h : related L e f) (k : related L f g) : related L e g := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl fun x hx ↦ (h x hx).trans (k x hx)
  · exact Or.inr fun x hx ↦ (h x hx).trans (k x hx)
  · exact Or.inr fun x hx ↦ by rw [h x hx,k x hx]
  exact Or.inl fun x hx ↦ by rw [h x hx,k x hx,neg_neg]

variable [LinearOrder E]

theorem first.unique (h : first L e f) (k : first L e g) : f = g :=
  le_antisymm (h.2 _ k.1) (k.2 _ h.1)

theorem first.self (h : first L e f) : first L f f :=
  ⟨related_self _ _,fun j hj ↦ h.2 j (h.1.trans hj)⟩

theorem first.extend (h : first L f f) (k : related L e f) : first L e f :=
  ⟨k,fun j hj ↦ h.2 j (k.symm.trans hj)⟩

theorem first.exists [Fintype E] (L : Submodule ℚ (E → ℚ)) (e : E) :
    ∃ f, first L e f := by
  let S := Finset.univ.filter (related L e)
  have ne : S.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,related_self _ _⟩⟩
  exact ⟨S.min' ne,(mem_filter.mp (S.min'_mem ne)).2,fun j hj ↦
    S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem first.value (h : first L e f) (x : E → ℚ) (hx : x ∈ L)
    (unit : x f = 1 ∨ x f = -1) : x f * x e = sign L e := by
  unfold sign
  split_ifs with test
  · obtain ⟨g,hg,eq⟩ := test
    rw [← h.unique hg] at eq
    rw [eq x hx]
    rcases unit with h|h <;> rw [h] <;> norm_num
  have op := h.1.resolve_left fun eq ↦ test ⟨f,h,eq⟩
  rw [op x hx]
  rcases unit with h|h <;> rw [h] <;> norm_num

end GroupOptimization.GeneralDeltaIP.StarCode
