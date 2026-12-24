import TrimodularIP.Positive.Anchor

/-!
# A half-unit vertex at a fixed anchor

On a one-site patch, the hit inequality ensures the projected
endpoint is extreme. This gives the vertex without a rank calculation.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {p : ι} {P : Set ι} {ℓ : ι → ℝ} {δ : ℝ}

omit [Fintype κ] in
theorem ray_half (hm : MassRows D F γ) (hq : PositionRay D q)
    (hg : gain F j (realVec q) = 1) : InQ3 D F ((1/2:ℝ) • realVec q) := by
  constructor
  · intro i
    rw [mulVec_smul,Pi.smul_apply,← realVec_mulVec]
    rcases hq.binary hm.tu i with he|he <;> norm_num [he]
  intro a
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  obtain ⟨t,ht⟩ := hm.gain_eq q j
  rw [hg] at ht
  have he : (1:ℤ) = γ ⬝ᵥ q + 3 * t := by exact_mod_cast ht
  obtain ⟨u,hu⟩ := hm.gain_eq q a
  have hb := abs_le.mp (hm.loose_le hq a)
  unfold gain at hu
  have h1 : -3 ≤ γ ⬝ᵥ q + 3 * u := by
    exact_mod_cast (show (-3:ℝ) ≤ ((γ ⬝ᵥ q + 3 * u : ℤ):ℝ) by linarith)
  have h2 : (-2:ℝ) ≤ ((γ ⬝ᵥ q + 3 * u : ℤ):ℝ) := by
    exact_mod_cast (show -2 ≤ γ ⬝ᵥ q + 3 * u by omega)
  constructor <;> linarith

theorem Anchors.half_extreme (ha : Anchors) (h : Patch D F γ j P {p}) :
    ProjectedVertex D F P {p} (fun _ ↦ 1/2) := by
  intro x y hx hy hox hoy he i hi
  have hh := he i hi
  obtain rfl := mem_singleton.mp hi
  have h₁ := ha.hit h i (mem_singleton_self _) x hox hx
  have h₂ := ha.hit h i (mem_singleton_self _) y hoy hy
  rw [sumAt,sum_singleton] at h₁ h₂
  linarith


theorem Context.half_vertex (h : Context D F γ j S I L ℓ δ)
    (ha : Anchors) (hi : p ∈ I) (hd : 2 * δ < 1/12) :
    ∃ v, Vertex D F v ∧ Fiber D F S I (fun i ↦ (1/2:ℝ) * single p i) v ∧
      fee ℓ (supp D v) ≤ 2 * δ := by
  obtain ⟨q,hq,hc⟩ := h.cheap p hi
  have hw : Within (supp D (realVec q)) S I {p} := by
    refine ⟨hq.2.1,fun i hi' he ↦ ?_⟩
    by_contra hn
    exact he ((hq.2.2 i hi').trans (ite_eq_right (mt mem_singleton.mpr hn)))
  have hb : fee ℓ (supp D (realVec q)) + ({p} : Finset ι).card * δ ≤ 2 * δ := by
    rw [h.loss.ray h.data.rows hq.1,card_singleton,Nat.cast_one]
    linarith
  obtain ⟨P,hp,hw',hf,hpatch⟩ := h.patch (singleton_subset_iff.mpr hi) hw (hb.trans_lt hd)
  have hg := (h.data.eq _ hq.2.1).trans (hq.sum hi)
  have hx : Fiber D F P {p} (fun _ ↦ 1/2) ((1/2:ℝ) • realVec q) := by
    refine ⟨?_,ray_half h.data.rows hq.1 hg,?_⟩
    · intro i he
      apply hp
      rw [mem_support,mulVec_smul,Pi.smul_apply,smul_eq_mul] at he
      exact right_ne_zero_of_mul he
    intro i he
    obtain rfl := mem_singleton.mp he
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,hq.2.2 _ hi,ite_eq_left rfl,mul_one]
  obtain ⟨v,hv,_⟩ := hx.corner h.data.rows L
  refine ⟨v,hv.vertex hv.1.onFace (ha.half_extreme hpatch) (Subset.refl _) (fun _ a b ↦ (b a).elim),
    ⟨hv.1.onFace.mono hw'.1,hv.1.slab,?_⟩,
    (fee_mono h.loss.nonneg hv.1.onFace).trans (hf.trans hb)⟩
  intro i hi'
  by_cases e : i = p
  · subst i; rw [hv.1.readings p (mem_singleton_self _)];simp [single]
  rw [hv.1.onFace.off (fun h' ↦ e (mem_singleton.mp (hw'.2 _ hi' h')))]
  simp [single,e]

end GroupOptimization.TrimodularIP.Positive
