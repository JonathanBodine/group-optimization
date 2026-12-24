import TrimodularIP.Linkage.Tests

/-! # A descending edge without a polyhedral graph oracle

Choose an improving direction meeting as few active constraints as possible.
Any independent motion on these coordinates can be made cost neutral.
The first zero hit by such a motion contradicts minimality. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {V : Submodule ℝ (Fin n → ℝ)}
  {R : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ)}

theorem neutral_step (hd : d ∈ V) (hc : 0 < c d) (hr : R d ≤ 0)
    (hmin : ∀ z ∈ V, 0 < c z → R z ≤ 0 → (support (R d)).ncard ≤ (support (R z)).ncard)
    (hy : y ∈ V) (hz : c y = 0) (hs : support (R y) ⊆ support (R d)) :
    0 ≤ R y := by
  intro i
  by_contra! hi
  have hn : R d i < 0 := lt_of_le_of_ne (hr i) (hs hi.ne)
  obtain ⟨a,j,_,hj,he,hconf⟩ := boundary hs ⟨i,mul_pos_of_neg_of_neg hn hi⟩
  have hlt : support (R d - a • R y) ⊂ support (R d) := by
    refine ⟨hconf.subset,fun h ↦ ?_⟩
    have hm : j ∈ support (R d - a • R y) := h (hs hj)
    exact hm (sub_eq_zero.mpr he)
  have hn' : R (d - a • y) ≤ 0 := by
    rw [map_sub,map_smul]
    intro l
    rcases (hr l).eq_or_lt with h|h
    · exact ((hconf l).1 h).le
    exact nonpos_of_mul_nonneg_left (hconf l).2 h
  have hlo := hmin _ (V.sub_mem hd (V.smul_mem a hy)) (by simpa [hz] using hc) hn'
  rw [map_sub,map_smul] at hlo
  exact (Set.ncard_lt_ncard hlt).not_ge hlo

theorem descending (hinj : ∀ z ∈ V, R z = 0 → z = 0)
    (hex : ∃ y ∈ V, 0 < c y ∧ R y ≤ 0) :
    ∃ d ∈ V, 0 < c d ∧ R d ≤ 0 ∧ (∃ i, R d i = -1) ∧
      ∀ y ∈ V, support (R y) ⊆ support (R d) → ∃ t : ℝ, y = t • d := by
  let P (n : ℕ) := ∃ z ∈ V, 0 < c z ∧ R z ≤ 0 ∧ (support (R z)).ncard = n
  obtain ⟨y,hy,hc,hr⟩ := hex
  have ex : ∃ k, P k := ⟨_,y,hy,hc,hr,rfl⟩
  obtain ⟨d,hd,hc,hr,hn⟩ := Nat.find_spec ex
  have hmin (z) (hz : z ∈ V) (h : 0 < c z) (hl : R z ≤ 0) :
      (support (R d)).ncard ≤ (support (R z)).ncard := by
    rw [hn]
    exact Nat.find_min' ex ⟨z,hz,h,hl,rfl⟩
  have hne : R d ≠ 0 := by intro he; simp [hinj d hd he] at hc
  obtain ⟨i,hi⟩ := exists_coord hne
  let a := -(R d i)⁻¹
  have ha : 0 < a := neg_pos.mpr (inv_lt_zero.mpr (lt_of_le_of_ne (hr i) hi))
  refine ⟨a • d,V.smul_mem _ hd,by rw [map_smul]; exact mul_pos ha hc,?_,⟨i,?_⟩,?_⟩
  · rw [map_smul]
    exact fun j ↦ mul_nonpos_of_nonneg_of_nonpos ha.le (hr j)
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    simp [a,hi]
  · intro z hz hs
    let t := c z / c d
    let v := z - t • d
    have hv := V.sub_mem hz (V.smul_mem t hd)
    have hz' : c v = 0 := by simp [v,t,div_mul_cancel₀ _ hc.ne']
    have hsub : support (R v) ⊆ support (R d) := by
      intro j hj hj'
      have he : R z j = 0 := by
        by_contra he
        exact hs he (by rw [map_smul,Pi.smul_apply,hj',smul_zero])
      exact hj (by simp [v,he,show R d j = 0 from hj'])
    have hpos := neutral_step hd hc hr hmin hv hz' hsub
    have hneg := neutral_step hd hc hr hmin (V.neg_mem hv) (by rw [map_neg,hz',neg_zero])
      (by rw [map_neg]; intro j hj; exact hsub (neg_ne_zero.mp hj))
    rw [map_neg,neg_nonneg] at hneg
    have heq := hinj v hv (le_antisymm hneg hpos)
    refine ⟨t / a,?_⟩
    rw [smul_smul,div_mul_cancel₀ _ ha.ne']
    exact sub_eq_zero.mp heq

end GroupOptimization.TrimodularIP.Linkage
