import TrimodularIP.Sites.Minkowski

/-! # Unit minima and centered rows -/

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

abbrev Form (n : ℕ) := (Fin n → ℝ) →ₗ[ℝ] ℝ

def Free (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) :=
  ∀ y ∈ fiber D I ∅, 0 ≤ P y

def Lower (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) (i : ι) (a : ℝ) :=
  ∀ y ∈ fiber D I {i}, a ≤ P y

def UnitMin (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) (i : ι) (a : ℝ) :=
  Lower D I P i a ∧ ∃ r, IsLift D I i r ∧ P (realVec r) = a

def centered (F : Matrix κ (Fin n) ℝ) (j : κ) : Form n := -row (F j)

def position (D : Matrix ι (Fin n) ℤ) (i : ι) : Form n := row (realMat D i)

def Universal (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) (i : ι) :=
  ∀ r, IsLift D I i r → P (realVec r) = 2/3

variable {P : Form n} {a : ℝ}

theorem lift_lower (h : LocalData D F γ I) (hi : i ∈ I) (hf : Free D I P) :
    Lower D I P i a ↔ ∀ r, IsLift D I i r → a ≤ P (realVec r) := by
  refine ⟨fun hb _ hr ↦ hb _ (lift_mem h hr),fun hb x hx ↦ ?_⟩
  have hm : NoMulti D I {i} := fun _ _ hs ↦ (card_le_card hs).trans (by simp)
  obtain ⟨y,hy,u,hu,rfl⟩ := (minkowski h (singleton_subset_iff.mpr hi) hm).mp hx
  have hsub : convexHull ℝ (Lifts D I i) ⊆ {x | a ≤ P x} := by
    apply convexHull_min _ ((convex_Ici a).linear_preimage P)
    rintro _ ⟨r,hr,rfl⟩
    exact hb r hr
  rw [sum_singleton,map_add]
  exact le_add_of_nonneg_of_le (hf y hy) (hsub (hu i (mem_singleton_self i)))

theorem finite_lifts (h : LocalData D F γ I) (i : ι) :
    Set.Finite {r | IsLift D I i r} := by
  refine (Set.finite_Icc (0 : Fin n → ℤ) 1).subset ?_
  intro r hr
  have hbit (j : Fin n) : r j = 0 ∨ r j = 1 := by
    obtain ⟨l,hl⟩ := (show HasIdentityRows D from h.rows.identityRows).integral j
    rw [← hl r]
    exact hr.1.binary h.rows.tu l
  exact ⟨fun j ↦ by change 0 ≤ r j;have := hbit j;omega,
    fun j ↦ by change r j ≤ 1;have := hbit j;omega⟩

theorem minimum (h : LocalData D F γ I) (hi : i ∈ I) (hf : Free D I P) :
    ∃ a, UnitMin D I P i a := by
  let T := (finite_lifts h i).toFinset
  have hn : T.Nonempty := by
    obtain ⟨r,hr⟩ := lift_exists h hi
    exact ⟨r,by simpa [T] using hr⟩
  obtain ⟨r,hr,he⟩ := exists_min_image T (fun u ↦ P (realVec u)) hn
  exact ⟨_,(lift_lower h hi hf).mpr fun u hu ↦ he u (by simpa [T] using hu),
    r,by simpa [T] using hr,rfl⟩

theorem centered_lift (h : LocalData D F γ I) (hr : IsLift D I i r) (j : κ) :
    centered F j (realVec r) = 2/3 ∨ centered F j (realVec r) = -1/3 := by
  have hc := h.character r
  rw [height h hr.1,hr.2,card_singleton] at hc
  obtain ⟨t,ht⟩ := h.rows.gain_eq r j
  have hb := abs_le.mp (h.rows.loose_le hr.1 j)
  unfold gain at ht
  have h1 : (-3:ℤ) ≤ γ ⬝ᵥ r + 3*t := by
    exact_mod_cast (show (-3:ℝ) ≤ ((γ ⬝ᵥ r + 3*t : ℤ) : ℝ) by linarith)
  have h2 : γ ⬝ᵥ r + 3*t ≤ (3:ℤ) := by
    exact_mod_cast (show ((γ ⬝ᵥ r + 3*t : ℤ) : ℝ) ≤ (3:ℝ) by linarith)
  change -(F *ᵥ realVec r) j = _ ∨ -(F *ᵥ realVec r) j = _
  rcases (show γ ⬝ᵥ r + 3*t = -2 ∨ γ ⬝ᵥ r + 3*t = 1 by omega) with he|he
  · left;rw [he] at ht;norm_num at ht;linarith
  right;rw [he] at ht;norm_num at ht;linarith

theorem universal_iff (h : LocalData D F γ I) (hi : i ∈ I) {j : κ}
    (hf : Free D I (centered F j)) :
    Universal D I (centered F j) i ↔ UnitMin D I (centered F j) i (2/3) := by
  constructor
  · intro hu
    obtain ⟨r,hr⟩ := lift_exists h hi
    exact ⟨(lift_lower h hi hf).mpr (fun r hr ↦ (hu r hr).ge),r,hr,hu r hr⟩
  intro hm r hr
  exact (centered_lift h hr j).resolve_right fun he ↦ by
    have := hm.1 _ (lift_mem h hr)
    linarith

end Projection
end GroupOptimization.TrimodularIP.Sites
