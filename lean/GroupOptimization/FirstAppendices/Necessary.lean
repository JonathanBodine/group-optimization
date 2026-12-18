module

public import GroupOptimization.FirstAppendices.Obstruction

/-!
# Necessary conditions on monomial lift degrees and on matchings

Paper I, Appendix E. Degree counts include r=0 and omitted constants.
-/

@[expose] public section

namespace GroupOptimization.Monomial

open Finset

/-- Degree-r monomials on d variables, keeping the unit iff e. -/
def coordinates (d r : ℕ) (e : Bool) : Finset (Finset (Fin d)) :=
  univ.filter fun S ↦ S.card ≤ r ∧ (e = true ∨ S.Nonempty)

def AdmittedDegrees (d r : ℕ) : Prop :=
  r ≤ 1 ∨ (r = 2 ∧ d ≤ 4) ∨ d = 3 ∧ r = 3

variable {d r : ℕ} {e : Bool}

@[simp]
theorem mem_family {S : Finset (Fin d)} :
    S ∈ coordinates d r e ↔ S.card ≤ r ∧ (e = true ∨ S.Nonempty) := by
  simp [coordinates]

theorem singles (hr : 1 ≤ r) (i : Fin d) : {i} ∈ coordinates d r e :=
  mem_family.mpr ⟨by simpa,Or.inr (singleton_nonempty _)⟩

private def color (i : Fin d) := i.val + 1

private theorem pattern {k l : ℕ} (hd : k ≤ d) (hr : l ≤ r) (e : Bool)
    {T : Finset ℕ} (hT : T ⊆ Icc 1 k ∧ T.card ≤ l ∧ T.Nonempty) :
    HasColor (coordinates d r e) color T := by
  let S := (univ : Finset (Fin d)).filter fun i ↦ color i ∈ T
  have him : S.image color = T := by
    ext x
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hT.1 hx)
      have h : color (⟨x-1,by omega⟩ : Fin d) = x := Nat.sub_add_cancel h₁
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h.symm ▸ hx⟩,h⟩
  have hc : S.card = T.card := by
    conv => rhs; rw [← him]
    exact (card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h))).symm
  refine ⟨S,mem_family.mpr ⟨by omega,Or.inr ?_⟩,him⟩
  rw [← card_pos,hc]
  exact card_pos.mpr hT.2.2

theorem necessary (hr : r ≤ d) (h : Realizable (coordinates d r e)) : AdmittedDegrees d r := by
  have h₁ (hd : 5 ≤ d) (hl : 2 ≤ r) : False := by
    apply pair_pattern color (singles (by omega)) _ _ _ _ h
    all_goals exact pattern hd hl e (by decide +kernel)
  have h₂ (hd : 4 ≤ d) (hl : 3 ≤ r) : False := by
    apply triple_pattern color (singles (by omega)) _ _ _ _ h
    all_goals exact pattern hd hl e (by decide +kernel)
  have : ¬(5 ≤ d ∧ 2 ≤ r) := fun h ↦ h₁ h.1 h.2
  have : ¬(4 ≤ d ∧ 3 ≤ r) := fun h ↦ h₂ h.1 h.2
  unfold AdmittedDegrees
  omega

variable {V : Type*} [DecidableEq V] [Fintype V] {E : Finset (Finset V)}

end GroupOptimization.Monomial
