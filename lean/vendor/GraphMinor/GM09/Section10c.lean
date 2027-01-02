-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM09.ArcSides
public import GraphMinor.GM06.Section3Dual
public import GraphMinor.GM09.NestUncrossing
public import GraphMinor.GM09.Section11b
public import GraphMinor.GM09.Section2a
public import GraphMinor.GM09.Section2d
public import GraphMinor.GM09.Section2e
public import GraphMinor.GM09.Section3a
public import GraphMinor.GM09.Section9

/-!
# Graph Minors IX, (10.2): tools

A separation of a drawn graph from the two sides of an arc, and the two open arcs of an `O`-arc between two of its points.
-/

@[expose] public section

namespace GraphMinor.GM09

open Set Function Topology Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM11

universe u v

variable {α : Type u} {β : Type v}

/-- The open edge `e` has no point in `V(Γ)`. -/
theorem graphDrawingEdgeSet_subset_sdiff_V {G : Graph α β} (Γ : GraphDrawing G EuclideanPlane)
    {e : β} (he : e ∈ E(G)) : graphDrawingEdgeSet Γ e ⊆ Γ.drawing.U \ Γ.drawing.V := by
  rw [graphDrawingEdgeSet_eq Γ he]
  exact (Γ.iso.edgeEquiv ⟨e, he⟩).2.2.1

/-- The open edge `e` lies off the drawing of any subgraph that does not contain `e`. -/
theorem disjoint_graphDrawingEdgeSet_subgraphU {G Q : Graph α β} (Γ : GraphDrawing G EuclideanPlane)
    (hQ : Q ≤ G) {e : β} (he : e ∈ E(G)) (heQ : e ∉ E(Q)) :
    Disjoint (graphDrawingEdgeSet Γ e) (graphDrawingSubgraphU Γ Q) := by
  rw [Set.disjoint_left]
  intro x hxe hxU
  have hP := singleEdgeSubgraph_le G e
  have hd : Disjoint E(Q) E(singleEdgeSubgraph G e) := by
    rw [edgeSet_singleEdgeSubgraph he, Set.disjoint_singleton_right]
    exact heQ
  have hmem : x ∈ graphDrawingSubgraphU Γ Q ∩ graphDrawingSubgraphU Γ (singleEdgeSubgraph G e) :=
    ⟨hxU, graphDrawingEdgeSet_subset_subgraphU_of_mem Γ
      (by rw [edgeSet_singleEdgeSubgraph he]; rfl) hxe⟩
  rw [graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hQ hP hd] at hmem
  obtain ⟨v, ⟨hv, -⟩, hxv⟩ := mem_iUnion₂.mp hmem
  rw [graphDrawingVertexSet_eq_singleton Γ (hQ.vertexSet_mono hv)] at hxv
  exact (graphDrawingEdgeSet_subset_sdiff_V Γ he hxe).2
    (hxv ▸ (Γ.iso.vertexEquiv ⟨v, hQ.vertexSet_mono hv⟩).2)

theorem eq_of_circleExp_eq {c x y : ℝ} (hx : x ∈ Ico c (c + 2 * Real.pi))
    (hy : y ∈ Ico c (c + 2 * Real.pi)) (h : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_pos
  have h1 : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h2 : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h3 : (m : ℝ) < 1 := by nlinarith
  have h4 : -1 < (m : ℝ) := by nlinarith
  have h5 : m = 0 := by
    have : m < 1 := by exact_mod_cast h3
    have : -1 < m := by exact_mod_cast h4
    omega
  simpa [h5] using hm

theorem exists_mem_Ico_circleExp (c : ℝ) (z : Circle) :
    ∃ t ∈ Ico c (c + 2 * Real.pi), Circle.exp t = z := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨toIcoMod hp c (Complex.arg z), toIcoMod_mem_Ico hp c _, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul hp c (Complex.arg z)]
  have : Circle.exp (Complex.arg z - toIcoDiv hp c (Complex.arg z) • (2 * Real.pi)) =
      Circle.exp (Complex.arg z) := by
    rw [Circle.exp_eq_exp]
    refine ⟨-toIcoDiv hp c (Complex.arg z), ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg]
    ring
  rw [this, Circle.exp_arg]

/-- The two open arcs of an `O`-arc `C` between two distinct points `a, b`, read off from a parametrisation `φ`. A point between `a` and `b` in the sense of `φ` lies in `I₁`, and a point between `b` and `a` lies in `I₂`. -/
theorem exists_open_arcs {C : Set EuclideanPlane} (φ : Circle ≃ₜ C) {a b : EuclideanPlane}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    ∃ I₁ I₂ : Set EuclideanPlane, IsPreconnected I₁ ∧ IsPreconnected I₂ ∧ Disjoint I₁ I₂ ∧
      I₁ ∪ I₂ = C \ {a, b} ∧
      (∀ t₁ t₂ t₃ : ℝ, t₁ < t₂ → t₂ < t₃ → t₃ < t₁ + 2 * Real.pi →
        (φ (Circle.exp t₁)).1 = a → (φ (Circle.exp t₃)).1 = b → (φ (Circle.exp t₂)).1 ∈ I₁) ∧
      (∀ t₁ t₂ t₃ : ℝ, t₁ < t₂ → t₂ < t₃ → t₃ < t₁ + 2 * Real.pi →
        (φ (Circle.exp t₁)).1 = b → (φ (Circle.exp t₃)).1 = a → (φ (Circle.exp t₂)).1 ∈ I₂) ∧
      IsLineWithEnds (I₁ ∪ {a, b}) a b ∧ IsLineWithEnds (I₂ ∪ {a, b}) b a := by
  have hpi := Real.pi_pos
  let f : ℝ → EuclideanPlane := fun t => (φ (Circle.exp t)).1
  have hf : Continuous f :=
    continuous_subtype_val.comp (φ.continuous.comp Circle.exp.continuous)
  have hf_exp : ∀ {s t : ℝ}, f s = f t → Circle.exp s = Circle.exp t := fun h =>
    φ.injective (Subtype.ext h)
  obtain ⟨ta, -, hta⟩ := exists_mem_Ico_circleExp 0 (φ.symm ⟨a, ha⟩)
  obtain ⟨tb, htb, htb'⟩ := exists_mem_Ico_circleExp ta (φ.symm ⟨b, hb⟩)
  have hfa : f ta = a := by simp [f, hta]
  have hfb : f tb = b := by simp [f, htb']
  have hab' : ta ≠ tb := fun e => hab (by rw [← hfa, ← hfb, e])
  have htb1 : ta < tb := lt_of_le_of_ne htb.1 hab'
  have hfa2 : f (ta + 2 * Real.pi) = a := by
    simp only [f, Circle.exp_add_two_pi]
    exact hfa
  have shift : ∀ {t u : ℝ}, Circle.exp t = Circle.exp u → ∃ m : ℤ, t = u + m * (2 * Real.pi) ∧
      ∀ s : ℝ, f (s - m * (2 * Real.pi)) = f s := by
    intro t u h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
    refine ⟨m, hm, fun s => ?_⟩
    have : Circle.exp (s - m * (2 * Real.pi)) = Circle.exp s :=
      Circle.exp_eq_exp.mpr ⟨-m, by push_cast; ring⟩
    simp only [f, this]
  have key : ∀ s₀ s₁ : ℝ, s₀ < s₁ → s₁ < s₀ + 2 * Real.pi →
      IsLineWithEnds (f '' Ioo s₀ s₁ ∪ {f s₀, f s₁}) (f s₀) (f s₁) := by
    intro s₀ s₁ h₀ h₁
    let e : unitInterval → EuclideanPlane := fun s => f (s₀ + s * (s₁ - s₀))
    have hpos : 0 < s₁ - s₀ := by linarith
    have hmem : ∀ s : unitInterval, s₀ + s * (s₁ - s₀) ∈ Ico s₀ (s₀ + 2 * Real.pi) := by
      intro s
      have h₂ := s.2.1
      have h₃ := s.2.2
      have h₄ : (s : ℝ) * (s₁ - s₀) ≤ 1 * (s₁ - s₀) := by gcongr
      constructor <;> nlinarith
    have hearc : IsArcMap e := by
      refine ⟨hf.comp (by fun_prop), fun s u h => ?_⟩
      have := eq_of_circleExp_eq (hmem s) (hmem u) (hf_exp h)
      have h' : (s : ℝ) * (s₁ - s₀) = u * (s₁ - s₀) := by linarith
      exact Subtype.ext (mul_right_cancel₀ hpos.ne' h')
    have hline := hearc.isLineWithEnds
    have he₀ : e 0 = f s₀ := by simp [e]
    have he₁ : e 1 = f s₁ := by simp [e]
    rw [he₀, he₁] at hline
    have hrange : range e = f '' Ioo s₀ s₁ ∪ {f s₀, f s₁} := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        by_cases h₂ : (s : ℝ) = 0
        · exact Or.inr (Or.inl (by simp [e, h₂]))
        by_cases h₃ : (s : ℝ) = 1
        · exact Or.inr (Or.inr (by simp [e, h₃]))
        have hs₀ : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm h₂)
        have hs₁ : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 h₃
        refine Or.inl ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> nlinarith
      · rintro (⟨t, ht, rfl⟩ | (rfl | rfl))
        · have hs : (t - s₀) / (s₁ - s₀) ∈ Icc (0 : ℝ) 1 := by
            constructor
            · exact div_nonneg (by linarith [ht.1]) hpos.le
            · rw [div_le_one hpos]
              linarith [ht.2]
          refine ⟨⟨_, hs⟩, ?_⟩
          simp only [e]
          congr 1
          field_simp
          ring
        · exact ⟨0, he₀⟩
        · exact ⟨1, he₁⟩
    rwa [hrange] at hline
  refine ⟨f '' Ioo ta tb, f '' Ioo tb (ta + 2 * Real.pi), isPreconnected_Ioo.image _ hf.continuousOn,
    isPreconnected_Ioo.image _ hf.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    have := eq_of_circleExp_eq (c := ta) ⟨ht.1.trans' htb1 |>.le, ht.2⟩
      ⟨hs.1.le, hs.2.trans htb.2⟩ (hf_exp he)
    linarith [hs.2, ht.1]
  · apply Subset.antisymm
    · have hne : ∀ t ∈ Ico ta (ta + 2 * Real.pi), t ≠ ta → t ≠ tb → f t ≠ a ∧ f t ≠ b := by
        intro t ht h₁ h₂
        constructor
        · intro e
          exact h₁ (eq_of_circleExp_eq ht ⟨le_rfl, by linarith⟩ (hf_exp (e.trans hfa.symm)))
        · intro e
          exact h₂ (eq_of_circleExp_eq ht htb (hf_exp (e.trans hfb.symm)))
      rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · have h := hne t ⟨ht.1.le, ht.2.trans htb.2⟩ ht.1.ne' ht.2.ne
        refine ⟨(φ _).2, ?_⟩
        rintro (e | e)
        · exact h.1 e
        · exact h.2 e
      · have h := hne t ⟨(htb1.trans ht.1).le, ht.2⟩ (htb1.trans ht.1).ne' ht.1.ne'
        refine ⟨(φ _).2, ?_⟩
        rintro (e | e)
        · exact h.1 e
        · exact h.2 e
    · rintro x ⟨hx, hne⟩
      obtain ⟨t, ht, hte⟩ := exists_mem_Ico_circleExp ta (φ.symm ⟨x, hx⟩)
      have hfx : f t = x := by simp [f, hte]
      have h1 : t ≠ ta := fun e => hne (Or.inl (by rw [← hfx, e, hfa]))
      have h2 : t ≠ tb := fun e => hne (Or.inr (show x = b by rw [← hfx, e, hfb]))
      rcases lt_or_gt_of_ne h2 with h | h
      · exact Or.inl ⟨t, ⟨lt_of_le_of_ne ht.1 h1.symm, h⟩, hfx⟩
      · exact Or.inr ⟨t, ⟨h, ht.2⟩, hfx⟩
  · intro t₁ t₂ t₃ h₁₂ h₂₃ h₃₁ ea eb
    obtain ⟨m, hm, hs⟩ := shift (t := t₁) (u := ta) (hf_exp (ea.trans hfa.symm))
    refine ⟨t₂ - m * (2 * Real.pi), ?_, hs t₂⟩
    have hb2 : Circle.exp (t₃ - m * (2 * Real.pi)) = Circle.exp tb :=
      hf_exp ((hs t₃).trans (eb.trans hfb.symm))
    have h3 : t₃ - m * (2 * Real.pi) = tb :=
      eq_of_circleExp_eq (c := ta) ⟨by linarith, by linarith⟩ htb hb2
    exact ⟨by linarith, by linarith⟩
  · intro t₁ t₂ t₃ h₁₂ h₂₃ h₃₁ eb ea
    obtain ⟨m, hm, hs⟩ := shift (t := t₁) (u := tb) (hf_exp (eb.trans hfb.symm))
    refine ⟨t₂ - m * (2 * Real.pi), ?_, hs t₂⟩
    have hb2 : Circle.exp (t₃ - m * (2 * Real.pi)) = Circle.exp (ta + 2 * Real.pi) :=
      hf_exp ((hs t₃).trans (ea.trans hfa2.symm))
    have h3 : t₃ - m * (2 * Real.pi) = ta + 2 * Real.pi :=
      eq_of_circleExp_eq (c := tb) ⟨by linarith, by linarith⟩
        ⟨by linarith [htb.2], by linarith⟩ hb2
    exact ⟨by linarith, by linarith⟩
  · refine ⟨?_, ?_⟩
    · have := key ta tb htb1 (by linarith [htb.2])
      rwa [hfa, hfb] at this
    · have := key tb (ta + 2 * Real.pi) (by linarith [htb.2]) (by linarith)
      rwa [hfb, hfa2, pair_comm b a] at this

end GraphMinor.GM09
