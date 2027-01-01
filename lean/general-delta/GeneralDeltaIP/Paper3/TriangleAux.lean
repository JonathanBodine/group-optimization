import GeneralDeltaChallenges.Paper3Triangle
import GeneralDeltaIP.TerminalResult.Core
import GeneralDeltaIP.TerminalResult.Full

/-! # Translating the modularity and connectivity hypotheses of Lemma 3.9 -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Module (finrank)
open Function Relations Terminal
open scoped Classical

theorem graphicClique : GraphicClique := by
  intro K _ _ _ M _ S Q t ht hm hs hc
  have : Nonempty M := Fintype.card_pos_iff.mp (by have := ht.large; omega)
  have hq : 3 ≤ finrank (ZMod 2) Q := by
    have hl := Submodule.finrank_map_le t Q
    rw [ht.full] at hl
    have := finrank_even M
    have := ht.large
    omega
  apply represent S Q t ht hm
  intro X hX hne
  have ht' : whole (S \ X) Q ≠ ⊤ := by
    simpa only [whole, hs, sup_top_eq] using hne
  have hsub : lin (enlarged S Q t \ X) ≤ whole (S \ X) Q := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨hy, hn⟩
    rcases hy with hy | hy
    · exact (show lin (S \ X) ≤ whole (S \ X) Q from le_sup_right)
        (Submodule.subset_span ⟨hy, hn⟩)
    exact (show Q ≤ whole (S \ X) Q from le_sup_left) hy.1
  by_contra! h
  have hle := Submodule.finrank_mono (inf_le_inf (le_refl (lin X)) hsub)
  change finrank (ZMod 2) ↥(lin X ⊓ lin (enlarged S Q t \ X)) ≤
    finrank (ZMod 2) (boundary X (S \ X) Q) at hle
  rcases hc X (fun _ hx ↦ Or.inl (hX hx)) (by omega) with hx | hx
  · have hq' : Q ≤ boundary X (S \ X) Q := by
      rw [boundary, hx, top_inf_eq]
      exact le_sup_left
    exact h.not_ge (hq.trans (Submodule.finrank_mono hq'))
  exact ht' (top_unique (hx.symm.trans_le hsub))

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
  {E C M : Type} [Fintype E] [Fintype C] [Fintype M]
  {p : E → C} {F : Bits E →ₗ[ZMod 2] K} {Q : Submodule (ZMod 2) K}
  {t : K →ₗ[ZMod 2] Bits M}

omit [Fintype E] in
theorem elementary_line {U : Space E} {x y : Bits E}
    (hx : Pair.Elementary U x) (hy : y ∈ U) (hz : y ≠ 0) (hs : support y ⊆ support x) :
    y = x := by
  have h := hx.2.2 y hy hz hs
  funext i
  by_cases he : x i = 0
  · exact (not_not.mp (fun h' ↦ hs (show i ∈ support y from h') he)).trans he.symm
  exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ (h he) he

omit [Fintype E] [Fintype C] in
theorem elementary_parent {U : Space E} {x : Bits E}
    (hp : Clique.Independent U p) (hx : Pair.Elementary U x) :
    ∃ a, support x ⊆ p ⁻¹' {a} := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.2.1
  let S := p ⁻¹' {p i}
  have hm : i ∈ S := rfl
  have hn : S.indicator x ≠ 0 := by
    intro he
    exact hi ((Set.indicator_of_mem hm _).symm.trans (congrFun he i))
  have hs : support (S.indicator x) ⊆ support x := by
    intro j hj
    by_cases h : j ∈ S
    · exact fun he ↦ hj ((Set.indicator_of_mem h x).trans he)
    exact (hj (Set.indicator_of_notMem h x)).elim
  exact ⟨p i, Set.indicator_eq_self.mp (elementary_line hx (hp _ _ hx.1) hn hs)⟩

omit [Fintype E] [Fintype C] in
theorem pairs_of_modularity (ht : Public Q t) (hp : Clique.Independent (Q.comap F) p)
    (hm : ∀ a, ∀ S ⊆ p ⁻¹' {a}, Generated (((only S).map F ⊓ Q).map t)) :
    Pair.Mapping (Q.comap F) (t.comp F) := by
  constructor
  · intro x hx
    have hv : t (F x) ∈ even M := ht.full ▸
      (show t (F x) ∈ Q.map t from ⟨F x, hx, rfl⟩)
    simpa [even, parity] using hv
  intro x hx
  obtain ⟨a, ha⟩ := elementary_parent hp hx
  let W := ((only (support x)).map F ⊓ Q).map t
  have hv : t (F x) ∈ W := ⟨F x, ⟨⟨x, mem_only.mpr Set.Subset.rfl, rfl⟩, hx.1⟩, rfl⟩
  change wt (t (F x)) ≤ 2
  by_contra! h
  have hz : Submodule.span (ZMod 2) (light W) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨_, ⟨⟨y, hy, rfl⟩, hq⟩, rfl⟩, hw⟩
    by_cases he : y = 0
    · simp [he]
    have he' := elementary_line hx hq he (mem_only.mp hy)
    exact (h.not_ge (he' ▸ hw)).elim
  have he : t (F x) = 0 := by simpa using hz ((hm a _ ha) hv)
  simp [he, wt] at h

end GroupOptimization.GeneralDeltaIP.Paper.S3
