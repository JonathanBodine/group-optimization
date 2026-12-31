import GeneralDeltaIP.FlowCone.Parts

/-! # Gluing shore solutions that agree on the cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable [Fintype V] {y : I → ℤ}

def joint (f : I → Dart V) (S : Finset V) (x y : I → ℤ) :=
  fun i ↦ if active S (f i) then x i else y i

def owner (f : I → Dart V) (S : Finset V) (c : I → ℤ) :=
  fun i ↦ if active S (f i) then c i else 0

omit [Fintype V] in
theorem joint_cost (f : I → Dart V) (S : Finset V) (x y c : I → ℤ) :
    c ⬝ᵥ joint f S x y = owner f S c ⬝ᵥ x + (c - owner f S c) ⬝ᵥ y := by
  unfold dotProduct
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases h : active S (f i) <;> simp [joint,owner,h]

omit [Fintype I] in
theorem used_both (d : Dart V) : active S d ∧ active Sᶜ d ↔ crosses S d := by
  simp [active,crosses]
  tauto

omit [Fintype I] in
theorem active_either (d : Dart V) : active S d ∨ active Sᶜ d := by
  simp [active]
  tauto

omit [Fintype I] in
theorem joint_slice (f : I → Dart V) (S : Finset V) (z : I → ℤ) :
    joint f S (slice f S z) (slice f Sᶜ z) = z := by
  funext i
  by_cases h : active S (f i)
  · simp [joint,slice,h]
  simp [joint,slice,h,(active_either _).resolve_left h]

omit [Fintype V] in
theorem flux_agree {v : V} (hv : v ∈ S)
    (eq : ∀ i, active S (f i) → x i = y i) : flux f x v = flux f y v := by
  rw [flux_apply,flux_apply]
  apply sum_congr rfl
  intro i _
  by_cases a : active S (f i)
  · rw [eq i a]
  have h : v ≠ (f i).tail.1 := fun h ↦ a (.inl (h ▸ hv))
  have g : v ≠ (f i).head.1 := fun h ↦ a (.inr (h ▸ hv))
  simp [Values,Dart.val,atom,h,g]

theorem joint_nonneg (hx : Part f S e z x) (hy : Part f Sᶜ e z y)
    (same : ∀ i, crosses S (f i) → x i = y i) (loc : localPrice f z c) :
    0 ≤ owner f S c ⬝ᵥ x + (c - owner f S c) ⬝ᵥ y := by
  rw [← joint_cost]
  apply loc
  · intro i hi
    simp [joint,hx.sub i (by simp [slice,hi]),hy.sub i (by simp [slice,hi])]
  · intro i
    unfold joint
    split
    · exact hx.bit _
    exact hy.bit _
  funext v
  by_cases hv : v ∈ S
  · refine (flux_agree (f := f) hv ?_).trans (hx.valid v hv)
    intro i hi
    simp [joint,hi]
  have hh := mem_compl.mpr hv
  refine (flux_agree (f := f) hh ?_).trans (hy.valid v hh)
  intro i hi
  exact ite_eq_right_iff.mpr fun h ↦ same i ((used_both _).mp ⟨h,hi⟩)

omit [Fintype V] in
theorem blank (f : I → Dart V) (S : Finset V) (e : I) (z : I → ℤ) : Part f S e z 0 :=
  ⟨fun _ _ ↦ rfl,fun _ ↦ Or.inl rfl,fun _ _ ↦ by simp [flux],by simp [load]⟩

end GroupOptimization.GeneralDeltaIP.Flow.Cone
