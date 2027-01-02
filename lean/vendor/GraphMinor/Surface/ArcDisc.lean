-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.ArcPlane
public import GraphMinor.Surface.Cap
import Mathlib.Analysis.Complex.ReImTopology

/-!
# A closed disc around an arc

Every arc `L` of a closed surface lies inside a closed disc (`exists_disc_of_arc`), and this disc can be chosen with a chart that makes `L` a straight segment.

Near an arc in a chart we use the strip coordinates of `exists_straight`: the arc lies on the real axis (`exists_stripChart`). A map of the plane that is the identity on the frontier of a compact set extends to the surface by the identity (`exists_glue`).

To swallow an arc, suppose that a disc holds the first part of it. The next part lies in a chart. Slide the points of this strip to the left along the real axis, by a homeomorphism `h` of the surface that is the identity off a thin rectangle. If the rectangle is thin enough, `h` maps all of the longer arc into the disc, so the preimage under `h` of the disc holds the longer arc.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric Filter Complex

local notation "𝕀" => unitInterval

variable {T : Type} [TopologicalSpace T]

/-- `K` is an injective continuous open map on the open set `O` of the plane. -/
structure StripChart (O : Set ℂ) (K : ℂ → T) : Prop where
  isOpen : IsOpen O
  hc : ContinuousOn K O
  hi : InjOn K O
  ho : ∀ W, IsOpen W → W ⊆ O → IsOpen (K '' W)

theorem exp_strip_inj {x x' y y' : ℝ} (hx : x ∈ Ioo (-Real.pi) Real.pi) (hx' : x' ∈ Ioo (-Real.pi) Real.pi)
    (hy : 0 < 1 + y) (hy' : 0 < 1 + y')
    (h : ((1 + y : ℝ) : ℂ) * exp (x * I) = ((1 + y' : ℝ) : ℂ) * exp (x' * I)) : x = x' ∧ y = y' := by
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hy'.le, mul_one, mul_one] at h1
  have hyy : y = y' := by linarith
  subst hyy
  have h2 : exp (x * I) = exp (x' * I) := mul_left_cancel₀ (by exact_mod_cast hy.ne') h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  have h3 : x = x' + n * (2 * Real.pi) := by
    have h4 := congrArg Complex.im hn
    simp at h4
    linarith
  have hpi := Real.pi_pos
  have h5 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hx.2, hx'.1]
  have h6 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith [hx.1, hx'.2]
  have h7 : (n : ℝ) < 1 := by nlinarith
  have h8 : (-1 : ℝ) < n := by nlinarith
  have h9 : n = 0 := by
    have h10 : n < 1 := by exact_mod_cast h7
    have h11 : -1 < n := by exact_mod_cast h8
    omega
  subst h9
  exact ⟨by simpa using h3, rfl⟩

/-- An arc in a chart of a surface lies on the real axis of a strip chart. -/
theorem exists_stripChart (hman : ∀ x : T, IsManifoldPoint x) {R : ℝ} {U : Set T} {h : T → ℂ} {g : ℂ → T}
    (c : BallChart R U h g) {a : 𝕀 → T} (ha : IsArcMap a) (hU : range a ⊆ U) :
    ∃ (O : Set ℂ) (K : ℂ → T) (θ : 𝕀 → ℝ), StripChart O K ∧ Continuous θ ∧ StrictMono θ ∧
      ∀ t, (θ t : ℂ) ∈ O ∧ K (θ t) = a t := by
  have hac : Continuous fun t => h (a t) :=
    c.hc.comp_continuous ha.1 fun t => hU (mem_range_self t)
  have hai : Function.Injective fun t => h (a t) := fun s t he => ha.2 (by
    have := congrArg g he
    rwa [c.gh (hU (mem_range_self s)), c.gh (hU (mem_range_self t))] at this)
  obtain ⟨G, θ, hθc, hθm, hθr, hGa⟩ := exists_straight (a := fun t => h (a t)) ⟨hac, hai⟩
  let S : ℂ → ℂ := fun z => G.symm (((1 + z.im : ℝ) : ℂ) * exp ((z.re : ℂ) * I))
  have hSc : Continuous S := by
    refine G.symm.continuous.comp ?_
    have h1 : Continuous fun z : ℂ => (z.re : ℂ) := continuous_ofReal.comp continuous_re
    have h2 : Continuous fun z : ℂ => ((1 + z.im : ℝ) : ℂ) := continuous_ofReal.comp (by fun_prop)
    fun_prop
  let O : Set ℂ := {z | z.re ∈ Ioo (-Real.pi) Real.pi ∧ z.im ∈ Ioo (-1 : ℝ) 1 ∧ S z ∈ ball 0 R}
  have hOo : IsOpen O := by
    refine IsOpen.inter (isOpen_Ioo.preimage continuous_re) (IsOpen.inter (isOpen_Ioo.preimage continuous_im) (isOpen_ball.preimage hSc))
  have hK : ContinuousOn (fun z => g (S z)) O :=
    c.gc.comp hSc.continuousOn fun z hz => hz.2.2
  have hKi : InjOn (fun z => g (S z)) O := by
    intro z hz w hw he
    have h1 : S z = S w := by
      have := congrArg h he
      simpa only [c.hg hz.2.2, c.hg hw.2.2] using this
    have h2 := exp_strip_inj hz.1 hw.1 (by linarith [hz.2.1.1]) (by linarith [hw.2.1.1]) (G.symm.injective h1)
    exact Complex.ext h2.1 h2.2
  refine ⟨O, fun z => g (S z), θ, ⟨hOo, hK, hKi, fun W hW hWO => ?_⟩, hθc, hθm, fun t => ?_⟩
  · exact isOpen_image_of_manifold hW (hK.mono hWO) (hKi.mono hWO) fun z _ => hman _
  · have hS : S (θ t) = h (a t) := by
      simp only [S, ofReal_re, ofReal_im, add_zero, ofReal_one, one_mul]
      rw [← hGa, G.symm_apply_apply]
    refine ⟨⟨by simpa using hθr t, by simp, ?_⟩, ?_⟩
    · rw [hS]
      exact c.hm (hU (mem_range_self t))
    · simp only [hS]
      exact c.gh (hU (mem_range_self t))

end GraphMinor.Surface
