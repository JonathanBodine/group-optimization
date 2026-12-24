import TrimodularIP.Linkage.Prism

/-! # Explicit exposing rows for the edge and two-face in Lemma 6.3(b) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {V : Submodule ℝ (Fin n → ℝ)} {e q v : Fin n → ℝ}

def Exposes (D : Matrix ι (Fin n) ℤ) (V : Submodule ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) (E : Set (Fin n → ℝ)) :=
  ∃ f : Form n, (∀ y, Slice D V x y → 0 ≤ f y) ∧
    ∀ y, Slice D V x y ∧ f y = 0 ↔ y ∈ E

theorem expose_zeros (D : Matrix ι (Fin n) ℤ) (V : Submodule ℝ (Fin n → ℝ))
    (x y : Fin n → ℝ) :
    Exposes D V x {z | Slice D V x z ∧ Below D z y} := by
  let Z := univ.filter fun j ↦ position D j y = 0
  refine ⟨∑ j ∈ Z, position D j,fun z hz ↦ ?_,fun z ↦ ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ hz.2 i
  rw [LinearMap.sum_apply]
  refine and_congr_right fun hz ↦ ?_
  rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ show 0 ≤ position D i z from hz.2 i)]
  simp [Z,Below]

theorem Prism.exposes (h : Prism D V x e c i)
    (hb : ∀ q, Slice D V x q → c q = c x → Below D q x) :
    Exposes D V x {y | ∃ q, Slice D V x q ∧ c q = c x ∧
      ∃ t : ℝ, 0 ≤ t ∧ y = q + t • e} := by
  convert expose_zeros D V x (x + e) using 1
  ext y
  constructor
  · rintro ⟨q,hq,he,t,ht,rfl⟩
    refine ⟨(h.ray.scale ht).add hq,fun j hj ↦ ?_⟩
    rw [map_add] at hj
    have hx : 0 ≤ position D j x := h.base j
    have hv : 0 ≤ position D j e := h.ray.2 j
    rw [map_add,map_smul,hb q hq he j (by linarith),
      show position D j e = 0 by linarith,smul_zero,zero_add]
  exact fun hy ↦ h.remove hy.1 hy.2

theorem Prism.edge (h : Prism D V x e c i)
    (hv : ∀ q, Slice D V x q → c q = c x → q = x) :
    Exposes D V x {y | ∃ t : ℝ, 0 ≤ t ∧ y = x + t • e} := by
  convert h.exposes (fun q hq he ↦ by rw [hv q hq he]; exact fun _ hz ↦ hz) using 1
  ext y
  constructor
  · exact fun hy ↦ ⟨x,⟨by simp,h.base⟩,rfl,hy⟩
  rintro ⟨q,hq,he,hy⟩
  rwa [hv q hq he] at hy

theorem Prism.twoFace (h : Prism D V x e c i) (hd : d ≠ 0)
    (hs : ∀ q, Slice D V x q ∧ c q = c x ↔
      ∃ a : ℝ, -1 ≤ a ∧ a ≤ 1 ∧ q = x + a • d) :
    Exposes D V x {y | ∃ a t : ℝ, -1 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ y = x + a • d + t • e} ∧
      (∀ a t : ℝ, a • d + t • e = 0 → a = 0 ∧ t = 0) := by
  have hp := (hs (x+d)).mpr ⟨1,by norm_num,le_rfl,by simp⟩
  have hn := (hs (x-d)).mpr ⟨-1,le_rfl,by norm_num,by simp [sub_eq_add_neg]⟩
  constructor
  · have hb (q) (hq : Slice D V x q) (he : c q = c x) : Below D q x := by
      obtain ⟨a,_,_,rfl⟩ := (hs q).mp ⟨hq,he⟩
      intro j hj
      have h₁ : 0 ≤ position D j (x+d) := hp.1.2 j
      have h₂ : 0 ≤ position D j (x-d) := hn.1.2 j
      rw [map_add] at h₁
      rw [map_sub] at h₂
      simp [hj,show position D j d = 0 by linarith]
    convert h.exposes hb using 1
    ext y
    constructor
    · rintro ⟨a,t,h₁,h₂,ht,rfl⟩
      exact ⟨_,((hs _).mpr ⟨a,h₁,h₂,rfl⟩).1,((hs _).mpr ⟨a,h₁,h₂,rfl⟩).2,t,ht,rfl⟩
    rintro ⟨q,hq,he,t,ht,rfl⟩
    obtain ⟨a,h₁,h₂,rfl⟩ := (hs q).mp ⟨hq,he⟩
    exact ⟨a,t,h₁,h₂,ht,rfl⟩
  intro a t hz
  have he := h.pivot.1
  have hx := h.avoids i (ne_zero_of_eq_one he)
  have hv := h.avoid hp.1 hp.2 i (ne_zero_of_eq_one he)
  rw [map_add,hx,zero_add] at hv
  have ht := congrArg (position D i) hz
  simp [he,hv] at ht
  rw [ht,zero_smul,add_zero] at hz
  exact ⟨(smul_eq_zero.mp hz).resolve_right hd,ht⟩

end GroupOptimization.TrimodularIP.Linkage
