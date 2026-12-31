import GeneralDeltaChallenges.PortAtoms

/-! # Splicing rational atoms at a cut of order one -/

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Function Module
open scoped Classical

variable {ι : Type} {K H : Submodule ℚ (ι → ℚ)} {X : Set ι} {x y z : ι → ℚ}

theorem cross (h : atom K x) (n : x ∉ inactive K X) :
    (∃ i ∈ X, x i ≠ 0) ∧ ∃ j ∉ X, x j ≠ 0 := by
  constructor
  · by_contra! zero
    have eq : X.indicator x = 0 := by
      funext i
      by_cases hi : i ∈ X
      · simp [hi,zero i hi]
      simp [hi]
    exact n ⟨h.1,eq.symm ▸ K.zero_mem⟩
  by_contra! zero
  have eq : X.indicator x = x := by
    funext i
    by_cases hi : i ∈ X
    · simp [hi]
    simp [hi,zero i hi]
  exact n ⟨h.1,by rw [eq]; exact h.1⟩

theorem normalize [Fintype ι] (h : H ≤ K) (d : finrank ℚ K = finrank ℚ H + 1)
    (m : x ∈ K) (n : x ∉ H) {z : ι → ℚ} (hz : z ∈ K) : ∃ a : ℚ, z - a • x ∈ H := by
  let P := H ⊔ Submodule.span ℚ {x}
  have inc : P ≤ K := sup_le h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m))
  have hit : x ∈ P := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have full : P = K := by
    apply Submodule.eq_of_le_of_finrank_le inc
    rw [d]
    by_contra! small
    have eq : H = P := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    exact n (eq.symm ▸ hit)
  rw [← full] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨a,by rw [add_sub_cancel_right]; exact hu⟩

private theorem on_shore {a : ℚ} (atomX : atom K x) (outside : ∃ i ∉ X, x i ≠ 0)
    (mem : X.indicator (z - a • x) ∈ K) (sub : ∀ i ∈ X, z i ≠ 0 → x i ≠ 0) :
    ∀ i ∈ X, z i = a * x i := by
  have subset : support (X.indicator (z - a • x)) ⊆ support x := by
    intro i hi
    change X.indicator (z - a • x) i ≠ 0 at hi
    by_cases h : i ∈ X
    · intro zero
      have zero' : z i = 0 := not_not.mp fun ne ↦ sub i h ne zero
      exact hi (by simp [h,zero,zero'])
    exact (hi (by simp [h])).elim
  obtain ⟨b,eq⟩ := atomX.2.2 _ mem subset
  obtain ⟨j,hj,nz⟩ := outside
  have van : b * x j = 0 := by simpa [hj] using (congrFun eq j).symm
  have zero := (mul_eq_zero.mp van).resolve_right nz
  intro i hi
  exact sub_eq_zero.mp (by simpa [hi,zero] using congrFun eq i)

theorem splice : Splice := by
  intro ι _ K X d x y hx hy active agree
  have other : y ∉ inactive K X := by
    intro h
    exact active (by simpa using (inactive K X).add_mem agree h)
  obtain ⟨⟨i,hi,nz⟩,away⟩ := cross hx active
  have outside : ∃ i ∉ Xᶜ, y i ≠ 0 := by
    obtain ⟨j,hj,ne⟩ := (cross hy other).1
    exact ⟨j,by simpa using hj,ne⟩
  refine ⟨?_,?_,?_⟩
  · have eq : X.indicator x + Xᶜ.indicator y = X.indicator (x-y) + y := by
      funext j
      by_cases hj : j ∈ X <;> simp [hj]
    rw [eq]
    exact K.add_mem agree.2 hy.1
  · intro zero
    exact nz (by simpa [hi] using congrFun zero i)
  intro z hz sub
  obtain ⟨a,mem⟩ := normalize (K := K) (H := inactive K X) (fun _ h ↦ h.1) d hx.1 active hz
  have mem' : z - a • y ∈ inactive K X := by
    have sum := (inactive K X).add_mem mem ((inactive K X).smul_mem a agree)
    rwa [smul_sub,← add_sub_assoc,sub_add_cancel] at sum
  have right : Xᶜ.indicator (z - a • y) ∈ K := by
    have eq : Xᶜ.indicator (z - a • y) = (z - a • y) - X.indicator (z - a • y) := by
      funext j
      by_cases hj : j ∈ X <;> simp [hj]
    rw [eq]
    exact K.sub_mem mem'.1 mem'.2
  have left_eq := on_shore hx away mem.2 (fun j hj h ↦ by
    simpa [Function.mem_support,hj] using sub (show j ∈ support z from h))
  have right_eq := on_shore hy outside right (fun j hj h ↦ by
    simpa [Function.mem_support,show j ∉ X from hj] using sub (show j ∈ support z from h))
  refine ⟨a,?_⟩
  funext j
  by_cases hj : j ∈ X
  · simpa [hj] using left_eq j hj
  simpa [hj] using right_eq j hj

end GroupOptimization.GeneralDeltaIP.PortSign
