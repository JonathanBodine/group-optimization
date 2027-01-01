import GeneralDeltaIP.Paper6.PotentialNetwork

/-! # Extension of signed colorings to the private mesh vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Component

variable (J : Component) (D : J.Plans) {r : ℕ}

theorem extension_color (valid : J.Valid r) (S : Finset (Fin J.n)) {c : Fin J.n → Bool}
    (col : ∀ i j : Literal (Fin J.n), i.1 ∈ S → j.1 ∈ S →
      J.palette.ban i j → (c i.1 == i.2) ≠ (c j.1 == j.2)) (j : Fin J.s) :
    ∃ b : Bool, ∀ v : Literal (Fin J.n), J.touch j v → v.1 ∈ S → b = (c v.1 == v.2) := by
  by_cases e : ∃ u : Literal (Fin J.n), J.touch j u ∧ u.1 ∈ S
  · obtain ⟨⟨u,a⟩,hu,mu⟩ := e
    refine ⟨c u == a,?_⟩
    rintro ⟨v,b⟩ hv mv
    change (c u == a) = (c v == b)
    by_cases eq : u = v
    · subst v
      rw [valid.consistent j u a b hu hv]
    have ban : J.palette.ban (u,a) (v,!b) := .inr ⟨eq,j,a,b,hu,hv,by simp⟩
    have neq := col (u,a) (v,!b) mu mv ban
    cases h₁ : c u <;> cases h₂ : c v <;> cases a <;> cases b <;> simp_all
  exact ⟨false,fun v h m ↦ (e ⟨v,h,m⟩).elim⟩

theorem extend (valid : J.Valid r) (S : Finset (Fin (J.N D)))
    (h : Clause.Balanced J.palette (J.projected S)) :
    Clause.Balanced (signs (J.expanded D)) S := by
  obtain ⟨c,col⟩ := h
  choose t agree using J.extension_color valid _ col
  let b : Fin (J.N D) → Bool :=
    Fin.append c fun i ↦ t ((finProdFinEquiv (m := J.s) (n := J.slots D)).symm i).1
  have ext (i) : b (i.castAdd (J.extra D)) = c i := Fin.append_left _ _ _
  have meshColor (j) (v) : b (J.vertex D j v) = t j := by
    simp only [b,vertex,extra,Fin.append_right,Equiv.symm_apply_apply]
  apply Panel.colored _ _ (b := b)
  apply Panel.merge_colors _ _ _ (J.public_colors _ _ S ext col)
  apply Panel.batch_colors
  intro j
  apply Panel.merge_colors
  · apply Panel.batch_colors
    intro i
    apply Tube.row_colors
    intro y e _ _
    cases e
    simp [mesh,meshColor]
  apply Panel.batch_colors
  intro a
  apply Tube.row_colors
  intro y e _ mem
  obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp e
  have mem' : v.1 ∈ J.projected S := mem_filter.mpr ⟨mem_univ _,mem⟩
  change b (J.vertex D j ((D j).anchor a)) = (b (v.1.castAdd (J.extra D)) == v.2)
  rw [meshColor,agree j v ⟨a,p⟩ mem',ext]

theorem pack (valid : J.Valid r) : Clause.Packing (signs (J.expanded D)) r := by
  intro m B dis bad
  apply valid.packed (fun j ↦ J.projected (B j))
  · intro i j ne
    exact disjoint_left.mpr fun v u w ↦
      disjoint_left.mp (dis ne) (mem_filter.mp u).2 (mem_filter.mp w).2
  exact fun i h ↦ bad i (J.extend D valid _ h)

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
