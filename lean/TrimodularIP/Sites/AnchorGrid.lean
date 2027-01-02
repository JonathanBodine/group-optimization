import TrimodularIP.Sites.Hit
import TrimodularIP.Positive.Fiber
import TrimodularIP.Positive.Half

/-! # Anchor vertices in physical coordinates

We use the padded tight map T from §10. The site sum detects the
physical lattice coset, even when no distinguished loose row has been
selected in the initial coordinates.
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

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

def wt (D : Matrix ι (Fin n) ℤ) (I : Finset ι) : Form n := charge D I 1

omit [Fintype ι] in
theorem wt_eval (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x : Fin n → ℝ) :
    wt D I x = ∑ i ∈ I, (realMat D *ᵥ x) i := by simp [wt,charge_eval]

omit [Fintype ι] in
theorem wt_int (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (r : Fin n → ℤ) :
    wt D I (realVec r) = ((∑ i ∈ I, (D *ᵥ r) i : ℤ) : ℝ) := by
  simp [wt_eval,← realVec_mulVec]

omit [Fintype κ] in
theorem wt_target (h : LocalData D F γ I) (hr : TargetResidue γ r) :
    ∃ k : ℤ, wt D I (realVec r) = 2 + 3 * (k:ℝ) := by
  obtain ⟨k,hk⟩ := dvd_add (h.character r) hr
  refine ⟨k,?_⟩
  rw [wt_int]
  exact_mod_cast (show ∑ i ∈ I, (D *ᵥ r) i = 2 + 3*k by omega)

omit [Fintype κ] in
theorem grid_height (h : LocalData D F γ I) (m : ℤ)
    (hg : ∀ i, ∃ k : ℤ, (m:ℝ) * read D F v i = k) :
    ∃ t : ℤ, (m:ℝ) * wt D I v + m = 3 * (t:ℝ) := by
  choose i hi using h.rows.identityRows
  choose w hw using hg
  let r := fun j ↦ w (.inl (i j))
  have he : realVec r = (m:ℝ) • v := by
    ext j
    have e := hw (.inl (i j))
    rw [read_old,hi] at e
    exact e.symm
  obtain ⟨b⟩ := h.rows.loose
  have hb := hw (.inr b)
  rw [read_loose] at hb
  obtain ⟨t,ht⟩ := residue_eval h.rows.rounding r b
  rw [he,mulVec_smul,Pi.smul_apply,smul_eq_mul] at ht
  obtain ⟨c,hc⟩ := h.character r
  have hz := congrArg (Int.cast (R := ℝ)) hc
  rw [Int.cast_sub,← wt_int,he,map_smul,smul_eq_mul] at hz
  push_cast at hz
  refine ⟨w (.inr b) - t + c,?_⟩
  push_cast
  linarith

theorem anchor_chart (h : LocalData D F γ I) (hv : Vertex D F v) (hw : wt D I v = 1) :
    Chart D F γ v 3 := by
  obtain ⟨m,hc⟩ := chart_exists h.rows hv (by
    rintro ⟨r,rfl,hr⟩
    obtain ⟨u,hu⟩ := wt_target h hr
    have : 3 * u = (-1:ℤ) := by exact_mod_cast (show 3 * (u:ℝ) = -1 by linarith)
    omega)
  rcases hc.prime with rfl|rfl
  · obtain ⟨t,ht⟩ := grid_height h 2 hc.grid
    rw [hw] at ht
    norm_num at ht
    have : (4:ℤ) = 3 * t := by exact_mod_cast ht
    omega
  exact hc

theorem anchor_loose (h : LocalData D F γ I) (hc : Chart D F γ v 3)
    (hw : wt D I v = 1) :
    ∃ a, read D F v a = 1/3 ∨ read D F v a = 2/3 := by
  by_contra! hn
  have hg (a) : ∃ k : ℤ, ((1:ℤ):ℝ) * read D F v a = k := by
    obtain ⟨k,hk⟩ := hc.grid a
    norm_num at hk
    obtain ⟨h₀,h₁⟩ := slab.mp hc.feasible a
    have hl : (0:ℤ) ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith)
    have hu : k ≤ (3:ℤ) := by exact_mod_cast (show (k:ℝ) ≤ 3 by linarith)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with e|e|e|e
    · exact ⟨0,by rw [e] at hk;norm_num at hk ⊢;linarith⟩
    · exact ((hn a).1 (by rw [e] at hk;norm_num at hk;linarith)).elim
    · exact ((hn a).2 (by rw [e] at hk;norm_num at hk;linarith)).elim
    exact ⟨1,by rw [e] at hk;norm_num at hk ⊢;linarith⟩
  obtain ⟨t,ht⟩ := grid_height h 1 hg
  norm_num [hw] at ht
  have : (2:ℤ) = 3 * t := by exact_mod_cast ht
  omega

end Projection
end GroupOptimization.TrimodularIP.Sites
