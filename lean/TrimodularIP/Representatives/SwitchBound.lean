import TrimodularIP.Representatives.RankSwitch
import TrimodularIP.Sites.Minimum

/-! # A price majorant on the symmetric box, Proposition 4.7(b)

Apply the two cone inequalities to x + z and x - z. This proves the
bound simultaneously for all box points, including an optimizer.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {G : Fin p → ι → ℤ} {d : Fin p} {S : Set ι}
  {h : ι → ℤ} {b₀ : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}

def majorant (S : Set ι) (b₀ : (ι → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) :=
  (3 : ℝ) • row (marks (Sᶜ : Set ι).toFinset) + (3/δ) • b₀

theorem majorant_eval (S : Set ι) (b₀ : (ι → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (x : ι → ℝ) :
    majorant S b₀ δ x = 3 * (∑ i ∈ (Sᶜ : Set ι).toFinset, x i) + (3/δ) * b₀ x := by
  change 3 * (marks (Sᶜ : Set ι).toFinset ⬝ᵥ x) + (3/δ) * b₀ x = _
  rw [marks_dot]

theorem box_of_majorant (hv : UnitSpace V) (M g : (ι → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ q, Circuit V q → 0 ≤ q → |g (realVec q)| ≤ M (realVec q))
    {x z : ι → ℝ} (hx : x ∈ V) (hz : z ∈ V) (hl : -x ≤ z) (hu : z ≤ x) :
    g z ≤ M x := by
  have h1 := cone_nonneg hv.stable (M - g) (fun q hq hn ↦
    sub_nonneg.mpr (abs_le.mp (h q hq hn)).2) _ (V.add_mem hx hz)
    (by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hl)
  have h2 := cone_nonneg hv.stable (M + g) (fun q hq hn ↦
    (by change 0 ≤ M (realVec q) + g (realVec q); rw [add_comm]; exact neg_le_iff_add_nonneg.mp (abs_le.mp (h q hq hn)).1)) _ (V.sub_mem hx hz)
    (sub_nonneg.mpr hu)
  simp only [LinearMap.sub_apply,LinearMap.add_apply,map_add,map_sub] at h1 h2
  linarith

theorem ColoringProblem.majorizes (P : ColoringProblem V I p r h S b₀ δ β)
    (hb : ∀ x ∈ project V I, 0 ≤ x → 0 ≤ b₀ x)
    (hc : Valid V I c) (hg : ColorForms V I r c G)
    (hz : ∀ q, Cheap (inside (project V I) S) b₀ δ q → FixedColors G q)
    (a : Fin p) (q) (hq : Circuit (project V I) q) (hn : 0 ≤ q) :
    |row (realVec (G a)) (realVec q)| ≤ majorant S b₀ δ (realVec q) := by
  have hnn : 0 ≤ realVec q := fun i ↦ by simpa using hn i
  have hp := P.prices.pos
  have h0 : 0 ≤ 3/δ := by positivity
  have hcost := mul_nonneg h0 (hb _ hq.elementary.mem hnn)
  have hsum : 0 ≤ ∑ i ∈ (Sᶜ : Set ι).toFinset, realVec q i := sum_nonneg fun i _ ↦ hnn i
  have hbound : |realVec (G a) ⬝ᵥ realVec q| ≤ 3 := by
    rw [realVec_dot]
    exact_mod_cast P.color_bound hc (hg a) hq
  rw [majorant_eval]
  change |realVec (G a) ⬝ᵥ realVec q| ≤ _
  by_cases hs : support q ⊆ S
  · by_cases low : b₀ (realVec q) < δ
    · rw [realVec_dot, hz q ⟨circuit_restrict hq hs,hn,low⟩ a, Int.cast_zero, abs_zero]
      linarith
    have hle := mul_le_mul_of_nonneg_left (not_lt.mp low) h0
    rw [div_mul_cancel₀ _ hp.ne'] at hle
    linarith
  obtain ⟨i,hi,hnot⟩ := Set.not_subset.mp hs
  have one : (1 : ℝ) ≤ realVec q i := by
    have : 0 ≤ q i := hn i
    change q i ≠ 0 at hi
    rw [realVec_apply]
    exact_mod_cast (show (1 : ℤ) ≤ q i by omega)
  have hi' : i ∈ (Sᶜ : Set ι).toFinset := by simpa using hnot
  have hle := one.trans (single_le_sum (f := realVec q) (fun j _ ↦ hnn j) hi')
  linarith

/-- The symmetric box conclusion for every color of the resulting coloring. -/
theorem ColoringProblem.box (P : ColoringProblem V I p r h S b₀ δ β)
    (hb : ∀ x ∈ project V I, 0 ≤ x → 0 ≤ b₀ x) :
    ∃ c : ι → Fin p, ∃ G, Valid V I c ∧ ColorForms V I r c G ∧
      ∀ a, ∀ x ∈ project V I, ∀ z ∈ project V I, -x ≤ z → z ≤ x →
        realVec (G a) ⬝ᵥ z ≤ 3 * (∑ i ∈ (Sᶜ : Set ι).toFinset, x i) + (3/δ) * b₀ x := by
  obtain ⟨c,G,hc,hg,hz⟩ := P.switches
  refine ⟨c,G,hc,hg,fun a x hx z hm hl hu ↦ ?_⟩
  rw [← majorant_eval]
  exact box_of_majorant (unit_project P.unit _) _ _ (P.majorizes hb hc hg hz a) hx hm hl hu

end GroupOptimization.TrimodularIP.Representatives
