-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.ArcErase
public import GraphMinor.Surface.Gluing
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Growing a closed disc along chords

Let `Y` be a set of a surface in which every `O`-arc bounds a closed disc. This file shows that a
closed disc `D ⊆ Y` can be made to swallow an `O`-arc `P ⊆ Y` that leaves `D` only finitely
often (`exists_disc_cover`).

The step is `exists_disc_of_chord`. A chord `ℓ` of `D` outside `D` makes two `O`-arcs with the two arcs
of `bd D`. The disc bounded by the first one either contains `D`, or it meets `D` exactly in the
first arc of `bd D`, and then its union with `D` is a closed disc by `disc_union`.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

local notation "𝕀" => unitInterval

universe u

variable {S : Type u} [TopologicalSpace S]

/-- The range of an arc is a line. -/
theorem IsArcMap.isLineWithEnds [T2Space S] {a : 𝕀 → S} (ha : IsArcMap a) :
    IsLineWithEnds (range a) (a 0) (a 1) := by
  have hemb : IsEmbedding a := (ha.1.isClosedEmbedding ha.2).isEmbedding
  exact ⟨hemb.toHomeomorph, rfl, rfl⟩

/-- A line is the range of an arc. -/
theorem IsLineWithEnds.exists_arc {L : Set S} {u v : S} (h : IsLineWithEnds L u v) :
    ∃ a : 𝕀 → S, IsArcMap a ∧ range a = L ∧ a 0 = u ∧ a 1 = v := by
  obtain ⟨f, h0, h1⟩ := h
  refine ⟨fun t => (f t).1, ⟨continuous_subtype_val.comp f.continuous,
    fun s t he => f.injective (Subtype.ext he)⟩, ?_, h0, h1⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (f t).2
  · intro hx
    exact ⟨f.symm ⟨x, hx⟩, by simp⟩

/-- Every point of the circle is at a unique angle from `u`, in `[0, 2π)`. -/
theorem exists_circle_angle (u w : Circle) : ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), w = u * Circle.exp t := by
  have hpi := Real.pi_pos
  have h := Complex.arg_mem_Ioc ((u⁻¹ * w : Circle) : ℂ)
  have he := Circle.exp_arg (u⁻¹ * w)
  have he' : w = u * Circle.exp (Complex.arg ((u⁻¹ * w : Circle) : ℂ)) := by
    rw [he]
    simp
  by_cases h0 : 0 ≤ Complex.arg ((u⁻¹ * w : Circle) : ℂ)
  · exact ⟨_, ⟨h0, by linarith [h.2]⟩, he'⟩
  · refine ⟨Complex.arg ((u⁻¹ * w : Circle) : ℂ) + 2 * Real.pi, ⟨by linarith [h.1], ?_⟩, ?_⟩
    · linarith
    · rw [Circle.exp_add_two_pi]
      exact he'

/-- The two arcs of the circle from `1` to the point at angle `θ`. -/
theorem circle_two_arcs {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    IsArcMap (fun r : 𝕀 => Circle.exp (r.1 * θ)) ∧
    IsArcMap (fun r : 𝕀 => Circle.exp (2 * Real.pi - r.1 * (2 * Real.pi - θ))) ∧
    (∀ s t : 𝕀, Circle.exp (s.1 * θ) = Circle.exp (2 * Real.pi - t.1 * (2 * Real.pi - θ)) →
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
    ∀ w : Circle, (∃ r : 𝕀, Circle.exp (r.1 * θ) = w) ∨
      ∃ r : 𝕀, Circle.exp (2 * Real.pi - r.1 * (2 * Real.pi - θ)) = w := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := hθ
  have hθ' : 0 < 2 * Real.pi - θ := by linarith
  refine ⟨⟨by fun_prop, ?_⟩, ⟨by fun_prop, ?_⟩, ?_, ?_⟩
  · intro s t he
    have hin : ∀ r : 𝕀, r.1 * θ ∈ Icc (0 : ℝ) θ := fun r =>
      ⟨mul_nonneg r.2.1 h1.le, by nlinarith [r.2.2]⟩
    have := Circle.exp_injOn_Icc (a := 0) (b := θ) (by linarith) (hin s) (hin t) he
    exact Subtype.ext (mul_right_cancel₀ h1.ne' this)
  · intro s t he
    have hin : ∀ r : 𝕀, 2 * Real.pi - r.1 * (2 * Real.pi - θ) ∈ Icc θ (2 * Real.pi) :=
      fun r => ⟨by nlinarith [r.2.2], by nlinarith [r.2.1]⟩
    have h5 := Circle.exp_injOn_Icc (a := θ) (b := 2 * Real.pi) (by linarith) (hin s) (hin t) he
    exact Subtype.ext (mul_right_cancel₀ hθ'.ne' (by linarith))
  · intro s t he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he
    have hs0 := s.2.1
    have hs1 := s.2.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    have h3 : s.1 * θ + t.1 * (2 * Real.pi - θ) = 2 * Real.pi * (m + 1) := by linarith
    have h4 : 0 ≤ s.1 * θ + t.1 * (2 * Real.pi - θ) := by positivity
    have h5 : s.1 * θ + t.1 * (2 * Real.pi - θ) ≤ 2 * Real.pi := by nlinarith
    have h6 : (0 : ℝ) ≤ m + 1 := by
      by_contra hc
      nlinarith
    have h7 : (m : ℝ) + 1 ≤ 1 := by
      by_contra hc
      nlinarith
    have h6' : 0 ≤ m + 1 := by exact_mod_cast h6
    have h7' : m + 1 ≤ 1 := by exact_mod_cast h7
    obtain h | h : m + 1 = 0 ∨ m + 1 = 1 := by omega
    · left
      have h8 : (m : ℝ) + 1 = 0 := by exact_mod_cast h
      rw [h8, mul_zero] at h3
      have h9 : 0 ≤ s.1 * θ := by positivity
      have h10 : 0 ≤ t.1 * (2 * Real.pi - θ) := by positivity
      have h11 : s.1 * θ = 0 := by linarith
      have h12 : t.1 * (2 * Real.pi - θ) = 0 := by linarith
      exact ⟨Subtype.ext ((mul_eq_zero.mp h11).resolve_right h1.ne'),
        Subtype.ext ((mul_eq_zero.mp h12).resolve_right hθ'.ne')⟩
    · right
      have h8 : (m : ℝ) + 1 = 1 := by exact_mod_cast h
      rw [h8, mul_one] at h3
      have h9 : s.1 * θ ≤ θ := by nlinarith
      have h10 : t.1 * (2 * Real.pi - θ) ≤ 2 * Real.pi - θ := by nlinarith
      have h11 : s.1 * θ = 1 * θ := by linarith
      have h12 : t.1 * (2 * Real.pi - θ) = 1 * (2 * Real.pi - θ) := by linarith
      exact ⟨Subtype.ext (mul_right_cancel₀ h1.ne' h11), Subtype.ext (mul_right_cancel₀ hθ'.ne' h12)⟩
  · intro w
    obtain ⟨x, hx, rfl⟩ := exists_circle_angle 1 w
    rw [one_mul]
    rcases le_total x θ with h | h
    · refine .inl ⟨⟨x / θ, div_nonneg hx.1 h1.le, (div_le_one h1).mpr h⟩, ?_⟩
      show Circle.exp (x / θ * θ) = _
      rw [div_mul_cancel₀ _ h1.ne']
    · refine .inr ⟨⟨(2 * Real.pi - x) / (2 * Real.pi - θ), div_nonneg (by linarith [hx.2]) hθ'.le,
        (div_le_one hθ').mpr (by linarith)⟩, ?_⟩
      show Circle.exp (2 * Real.pi - (2 * Real.pi - x) / (2 * Real.pi - θ) * (2 * Real.pi - θ)) = _
      rw [div_mul_cancel₀ _ hθ'.ne']
      congr 1
      ring

/-- Two arcs of the circle with the given ends. -/
structure IsTwoArcs {X : Type*} [TopologicalSpace X] (a b : 𝕀 → X) : Prop where
  arc_left : IsArcMap a
  arc_right : IsArcMap b
  zero : b 0 = a 0
  one : b 1 = a 1
  meet : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)

/-- The two arcs of the circle between `u` and the point at angle `θ` from `u`. -/
theorem circle_two_arcs' (u : Circle) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    ∃ a b : 𝕀 → Circle, IsTwoArcs a b ∧ (∀ r : 𝕀, a r = u * Circle.exp (r.1 * θ)) ∧
      (∀ r : 𝕀, b r = u * Circle.exp (2 * Real.pi - r.1 * (2 * Real.pi - θ))) ∧
      range a ∪ range b = univ := by
  obtain ⟨h1, h2, h3, h4⟩ := circle_two_arcs hθ
  have hmul : Continuous fun w : Circle => u * w := by fun_prop
  have hinj : Function.Injective fun w : Circle => u * w := mul_right_injective u
  refine ⟨fun r => u * Circle.exp (r.1 * θ),
    fun r => u * Circle.exp (2 * Real.pi - r.1 * (2 * Real.pi - θ)), ⟨⟨hmul.comp h1.1, hinj.comp h1.2⟩,
      ⟨hmul.comp h2.1, hinj.comp h2.2⟩, ?_, ?_, ?_⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  · simp
  · simp
  · intro s t he
    exact h3 s t (hinj he)
  · rw [eq_univ_iff_forall]
    intro w
    rcases h4 (u⁻¹ * w) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact .inl ⟨r, by simp [hr]⟩
    · exact .inr ⟨r, by simp [hr]⟩

/-- Two points of an `O`-arc split it into two arcs. -/
theorem IsOArc.exists_arcs {F : Set S} (hF : IsOArc F) {x y : S} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) :
    ∃ a b : 𝕀 → S, IsTwoArcs a b ∧ a 0 = x ∧ a 1 = y ∧ range a ∪ range b = F := by
  obtain ⟨φ⟩ := hF
  let u : Circle := φ.symm ⟨x, hx⟩
  let v : Circle := φ.symm ⟨y, hy⟩
  have huv : u ≠ v := fun h => hxy (congrArg Subtype.val (φ.symm.injective h))
  obtain ⟨θ, hθ, hv⟩ := exists_circle_angle u v
  have hθ0 : θ ≠ 0 := fun h => huv (by simpa [h] using hv.symm)
  obtain ⟨a, b, hab, ha, hb, hr⟩ := circle_two_arcs' u (θ := θ)
    ⟨lt_of_le_of_ne hθ.1 hθ0.symm, hθ.2⟩
  have hc : Continuous fun w : Circle => (φ w).1 := continuous_subtype_val.comp φ.continuous
  have hi : Function.Injective fun w : Circle => (φ w).1 := fun _ _ h =>
    φ.injective (Subtype.ext h)
  refine ⟨fun r => (φ (a r)).1, fun r => (φ (b r)).1, ⟨⟨hc.comp hab.1.1, hi.comp hab.1.2⟩,
    ⟨hc.comp hab.2.1, hi.comp hab.2.2⟩, congrArg (fun w => (φ w).1) hab.3,
    congrArg (fun w => (φ w).1) hab.4, ?_⟩, ?_, ?_, ?_⟩
  · exact fun s t he => hab.5 s t (hi he)
  · simp [ha, u]
  · simp [ha, ← hv, v]
  · ext z
    constructor
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> exact (φ _).2
    · intro hz
      have : φ.symm ⟨z, hz⟩ ∈ range a ∪ range b := hr ▸ mem_univ _
      rcases this with ⟨r, hr'⟩ | ⟨r, hr'⟩
      · exact .inl ⟨r, by simp [hr']⟩
      · exact .inr ⟨r, by simp [hr']⟩

/-! ### The inside of a closed disc -/

/-- A closed disc minus its boundary. -/
def discInt (D : Set S) : Set S := D \ discBd D

theorem IsChart.discInt_eq {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g) :
    discInt D = g '' ball 0 1 := by
  obtain ⟨h1, h2⟩ := c.union_ball
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    rw [← h1] at hx
    exact hx.resolve_right hb
  · intro hx
    exact ⟨h1 ▸ .inl hx, Set.disjoint_left.mp h2 hx⟩

theorem IsClosedDisc.isOpen_discInt (hman : ∀ x : S, IsManifoldPoint x) {D : Set S}
    (hD : IsClosedDisc D) : IsOpen (discInt D) := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  rw [c.discInt_eq]
  exact c.isOpen_image_ball hman

end GraphMinor.Surface
