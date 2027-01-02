import TrimodularIP.Sites.Realize

/-! # Extracting one minimal cancellation of full right-hand side

Use a separating objective on the support of the integral cancellation.
When the objective forces at least its whole budget on the selected
circuit, all leftover inequalities are lower positions.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

theorem summand (h : LocalData D F γ I) (hq : 0 ≤ q) (ho : realVec q ∈ orth (freeSpace D F I))
    (b : Index ι κ → ℝ) (hb : realVec q ⬝ᵥ b < 0) :
    ∃ t, Cancellation D F I t ∧ t ≤ q ∧ realVec t ⬝ᵥ b < 0 := by
  let W := orth (freeSpace D F I)
  let S := support (realVec q)
  have hw := unit_inside (free_unit h).dual S
  have hx : realVec q ∈ inside W S := mem_inside.mpr ⟨ho,Set.Subset.rfl⟩
  have hn : 0 ≤ realVec q := fun i ↦ by simpa using (show 0 ≤ q i from hq i)
  by_contra! hneg
  refine hb.not_ge ?_
  rw [dotProduct_comm]
  apply cone_nonneg hw.stable (row b) _ _ hx hn
  intro t ht hp
  have hc : Cancellation D F I t := ⟨circuit_inside ht,hp⟩
  change 0 ≤ b ⬝ᵥ realVec t
  rw [dotProduct_comm]
  apply hneg _ hc
  intro i
  have hi : 0 ≤ q i := hq i
  rcases binary h hc i with he|he
  · exact he.trans_le hi
  have hs : realVec q i ≠ 0 := (mem_inside.mp ht.elementary.mem).2
    (show i ∈ support (realVec t) by simp [he])
  have hi' : q i ≠ 0 := by simpa using hs
  exact he.trans_le (by omega : 1 ≤ q i)

theorem budget (ht : t ≤ q) : beta t ≤ beta q := by
  have hn := beta_nn (sub_nonneg.mpr ht)
  have he := beta_add (q-t) t
  rw [sub_add_cancel] at he
  linarith

theorem residual (h : LocalData D F γ I) (ht : t ≤ q) (he : beta t = beta q) (i : I) :
    coeff h q i ≤ coeff h t i := by
  have hb := beta_add (q-t) t
  rw [sub_add_cancel] at hb
  have hz : beta (q-t) = 0 := by linarith
  have hn := lower_only F (sub_nonneg.mpr ht) hz (unit_eval h i).1.nonneg
  have ha := read_add D F (q-t) t (realVec (lift h i))
  rw [sub_add_cancel] at ha
  unfold coeff
  linarith

theorem positive_budget (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (hq : 0 ≤ q) (hp : 0 < beta q) : 1/3 ≤ beta q := by
  obtain ⟨t,ht,_,_,he⟩ := peel_positive D F hq hp
  have := beta_nn ht
  rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩ <;> linarith

theorem minimal_hit (h : LocalData D F γ I) (hq : 0 ≤ q) (hb : beta q = 1/3)
    (ho : realVec q ∈ orth (freeSpace D F I)) :
    ∃ t, Cancellation D F I t ∧ beta t = 1/3 ∧ ∀ i : I, coeff h q i ≤ coeff h t i := by
  obtain ⟨t,ht,hle,hn⟩ := summand h hq ho (-rhs) (by rw [dotProduct_neg];change -beta q < 0;linarith)
  rw [dotProduct_neg,neg_lt_zero] at hn
  have he : beta t = beta q := (budget hle).antisymm (hb.trans_le (positive_budget D F ht.2 hn))
  exact ⟨t,ht,he.trans hb,residual h hle he⟩

theorem coeff_abs (h : LocalData D F γ I) (hq : Cancellation D F I q) (i : I) :
    |coeff h q i| ≤ 1 := coefficient h hq i.property (unit_eval h i).2

theorem hit_values (h : LocalData D F γ I) (hq : Cancellation D F I q) (hb : beta q = 1/3)
    (i : I) : coeff h q i = 2/3 ∨ coeff h q i = -1/3 := by
  obtain ⟨a,b,ha,hb',hd,hl,hu,_⟩ := thirds h hq i
  have : b = 1 := by exact_mod_cast (show (b:ℝ) = 1 by linarith)
  rcases (show a = 2 ∨ a = -1 by omega) with e|e
  · left;rw [e] at ha;norm_num at ha;linarith
  right;rw [e] at ha;norm_num at ha;linarith

theorem cover_values (h : LocalData D F γ I) (hq : Cancellation D F I q) (hb : beta q = 1)
    (i : I) : coeff h q i = 1 ∨ coeff h q i = 0 ∨ coeff h q i = -1 := by
  obtain ⟨a,b,ha,hb',hd,hl,hu,_⟩ := thirds h hq i
  have : b = 3 := by exact_mod_cast (show (b:ℝ) = 3 by linarith)
  rcases (show a = 3 ∨ a = 0 ∨ a = -3 by omega) with e|e|e
  · left;rw [e] at ha;norm_num at ha;linarith
  · right;left;rw [e] at ha;norm_num at ha;linarith
  right;right;rw [e] at ha;norm_num at ha;linarith

end Projection
end GroupOptimization.TrimodularIP.Sites
