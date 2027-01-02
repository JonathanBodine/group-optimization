import TrimodularIP.Linkage.Four
import TrimodularIP.Caps.Spokes

/-! # Joint inverse columns at a sum of arbitrarily many lifts (§6)

`Turn` describes a primitive incident direction by the active positions.
`Along` says the common active equalities cut out the plane of the two
directions in the fiber. Exclusive active positions follow from extremality.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {z d e : Fin n → ℝ} {c : Form n} {p : τ → ι} {u : τ → Fin n → ℝ}

/-- Containment of active supports would force the two normalized rays to agree. -/
theorem Turn.exclusivePosition (hd : Turn D I z d) (he : Turn D I z e)
    (h : LocalData D F γ I) (hne : d ≠ e) :
    ∃ a, position D a z = 0 ∧ position D a d = 1 ∧ position D a e = 0 := by
  by_contra! hn
  obtain ⟨t,ht⟩ := he.line d hd.kernel fun a hz ha ↦ by
    rcases (hd.tangent a hz).eq_or_lt with h₀|hp
    · exact h₀.symm
    exact (hn a hz (hd.bit h hp) ha).elim
  obtain ⟨b,hb,hb'⟩ := hd.active
  have hb₁ : position D b e = 1 :=
    he.bit h (lt_of_le_of_ne (he.tangent b hb) (hn b hb hb').symm)
  rw [ht,map_smul,smul_eq_mul,hb₁,mul_one] at hb'
  exact hne (by rw [ht,hb',one_smul])

theorem Turn.neighbor_of_plane (hd : Turn D I z d) (he : Turn D I z e)
    (h : LocalData D F γ I) (hne : d ≠ e) (hp : Along D I z d e) :
    Neighbor D I z d e := by
  obtain ⟨a,ha,ha₁,ha₀⟩ := hd.exclusivePosition he h hne
  obtain ⟨b,hb,hb₁,hb₀⟩ := he.exclusivePosition hd h hne.symm
  exact ⟨hd,he,hp,⟨a,ha,ha₁.symm ▸ zero_lt_one,ha₀⟩,⟨b,hb,hb₀,hb₁⟩⟩

/-- A single incident direction can be adjoined to the whole lift family. -/
theorem Turn.jointFamily (hd : Turn D I z d) (h : LocalData D F γ I)
    (hu : LiftFamily D I p u) (hb : ∀ t, Below D (u t) z) :
    Joint D (attachDir d u) := by
  obtain ⟨a,ha,ha'⟩ := hd.active
  have edge : Edge D p u d := by
    refine ⟨hu.unit h,fun t ↦ mem_kernel.mp hd.kernel _ (hu.inside t),?_⟩
    intro y hy hz
    refine hd.line y (mem_kernel.mpr fun i hi ↦ ?_) fun i hi ↦ hz i fun t ↦ hb t i hi
    by_cases he : i ∈ Set.range p
    · obtain ⟨t,rfl⟩ := he
      exact hy t
    exact hz i (fun t ↦ (hu.site h hi t).trans (ite_eq_right (fun e ↦ he ⟨t,e.symm⟩)))
      (mem_kernel.mp hd.kernel i hi)
  exact edge.append a (.inl rfl) ha' (fun t ↦ hb t a ha) fun _ ↦ .inl rfl

/-- Two incident directions spanning a two-face can be adjoined together. -/
theorem Neighbor.jointFamily (hn : Neighbor D I z d e) (h : LocalData D F γ I)
    (hu : LiftFamily D I p u) (hb : ∀ t, Below D (u t) z) :
    Joint D (attachDir e (attachDir d u)) := by
  obtain ⟨a,ha,ha',ha₀⟩ := hn.left
  obtain ⟨b,hb',hb₀,hb₁⟩ := hn.right
  have ha₁ := hn.first.bit h ha'
  have hd (i) (hi : i ∈ I) : position D i d = 0 := mem_kernel.mp hn.first.kernel i hi
  have he (i) (hi : i ∈ I) : position D i e = 0 := mem_kernel.mp hn.second.kernel i hi
  refine ⟨fun j ↦ j.elim b (fun k ↦ k.elim a p),?_,?_⟩
  · rintro (_|(_|s)) (_|(_|t)) <;>
      simp [attachDir,ha₀,ha₁,hb₀,hb₁,fun t ↦ hb t a ha,fun t ↦ hb t b hb',
        fun t ↦ hd _ (hu.inside t),fun t ↦ he _ (hu.inside t),hu.unit h _ _]
  intro y hz hy
  have hk : y ∈ kernel D I := by
    refine mem_kernel.mpr fun i hi ↦ ?_
    by_cases hp : i ∈ Set.range p
    · obtain ⟨t,rfl⟩ := hp
      exact hy (some (some t))
    refine hz i ?_
    rintro (_|(_|t))
    · exact he _ hi
    · exact hd _ hi
    exact (hu.site h hi t).trans (ite_eq_right (fun e ↦ hp ⟨t,e.symm⟩))
  obtain ⟨s,t,rfl⟩ := hn.plane y hk (by
    intro i hi hid hie
    apply hz i
    rintro (_|(_|j))
    · exact hie
    · exact hid
    exact hb j i hi)
  have hs : position D a (s • d + t • e) = 0 := hy (some none)
  have ht : position D b (s • d + t • e) = 0 := hy none
  simp [ha₁,ha₀,hb₀,hb₁] at hs ht
  simp [hs,ht]

variable [Fintype τ]

/-- The three jointness assertions for a generic selection, with no
restriction on the number of sites. Apply `Joint.inverse` and `Joint.minor`
to obtain the inverse columns and all stacked determinant bounds. -/
theorem Selected.incidentFamily (hu : Selected D I p u c) (h : LocalData D F γ I)
    (hg : Generic D c) (hm : NoMulti D I (univ.image p)) :
    let v := ∑ t, u t
    Corner D I v ∧ Joint D u ∧
      (∀ d, Turn D I v d → Joint D (attachDir d u)) ∧
      ∀ d e, Turn D I v d → Turn D I v e → d ≠ e → Along D I v d e →
        Joint D (attachDir e (attachDir d u)) := by
  have ho := hu.optimal h hm
  have hb (t : τ) : Below D (u t) (∑ j, u j) := fun _ hi ↦ hu.1.zero_sum h hi (mem_univ t)
  exact ⟨ho.corner hg (hu.1.sum_nonneg h univ),
    Caps.vertexJoint (hu.1.unit h) (Caps.optimalVertex h hu.1 hg ho),
    fun _ hd ↦ hd.jointFamily h hu.1 hb,
    fun _ _ hd he hne hp ↦ (hd.neighbor_of_plane he h hne hp).jointFamily h hu.1 hb⟩

end GroupOptimization.TrimodularIP.Linkage
