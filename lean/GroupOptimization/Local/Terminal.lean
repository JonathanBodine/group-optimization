module

public import GroupOptimization.Local.Rigid
public import GroupOptimization.Local.Scale

/-!
# The terminal set

Claim C.A, existence of a final set. Choose a largest state admitting label zero and satisfying
the strengthened invariant when rigid. The growth lemma rules out room for a
further step. The additive transversal theorem then rules out rigidity, leaving
a high-reward member with two different affordable labels at one table.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G] {d : ℕ}
variable {D L S : Finset (Finset V)} {F : Finset V → ℝ} {M : Menu V G ι d}
variable {T : Finset V} {J : Finset ι} {α η : ℝ} {Z : Finset G}

/-- Within the trimmed domain a terminal state has two different affordable
labels and at most (d+1)(m−1) independent extensions. -/
theorem Valid.terminal (h : M.Valid D J F) (hD : Rich D F T η)
    (hF : RewardSupermodular D F) (hz : F ∅ = 0) (ht : M.total J ∅ = 0)
    (hzero : ∀ X ∈ D, M.total J X = 0 → F X ≤ 0)
    (hh : Hard S (Fintype.card G - 1 + depth (Fintype.card G)))
    (hpos : ∀ X ∈ S, X ∈ D ∧ 0 < F X)
    (hm : 1 < Fintype.card G) (hη : 0 ≤ η)
    (hα : (Fintype.card G : ℝ) * (d * η) ≤ α) :
    ∃ Y ∈ D, M.Available J Y α 0 ∧ ¬ M.Rigid J Y α ∧
      (ready D Y).card ≤ (d + 1) * (Fintype.card G - 1) := by
  let π := fun j ↦ potential D F T (M.chain j)
  have he : M.Efficient D J η π := h.efficient hD hF hη
  have hroom : 2 * (d * η) ≤ α := le_trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)) hα
  have hstart : M.Available J ∅ α 0 :=
    ⟨fun j ↦ M.defaultLabel j ∅, fun _ hj ↦ h.cheap_default hj hD.empty
      (le_trans (by positivity) hα), ht⟩
  let C := D.filter fun Y ↦ M.Available J Y α 0 ∧
    (M.Rigid J Y α → M.Strong D J Y η π)
  have hne : ∅ ∈ C := mem_filter.mpr ⟨hD.empty, hstart, Strong.empty he hroom⟩
  obtain ⟨Y, hy, hmax⟩ := C.exists_max_image card ⟨∅, hne⟩
  obtain ⟨hyd, hyz, hstrong⟩ := mem_filter.mp hy
  have hstop : ¬ M.Room D J Y α := by
    intro hmore
    obtain ⟨B, hb, hn, hu, hr⟩ := he.advance h hD.ring hyd hη hα hyz hmore
    have hnext : full Y B ∈ C := mem_filter.mpr ⟨full_mem hD.ring hyd hb, hu, fun hr' ↦
      (hstrong (hr hr')).extend he h hD.ring hyd hb hη hroom hr'⟩
    exact (card_lt_card (strict_full hb hn)).not_ge (hmax _ hnext)
  have hmany (hr : M.Rigid J Y α) : Fintype.card G - 1 < (ready D Y).card :=
    (hstrong hr).many he h hD.ring hD.empty hyd hF hz ht hzero hh hpos
  refine ⟨Y, hyd, hyz, fun hr ↦ hstop ⟨hmany, fun hn ↦ (hn hr).elim⟩, ?_⟩
  exact le_of_not_gt fun hlt ↦ hstop ⟨hmany, fun _ ↦ hlt⟩

/-- A high-reward set with two affordable labels, now in the original family.
The near-optimality assertion applies to all original subsets of Y, including
intersections with members outside the trimmed domain. -/
theorem Valid.find_choice (h : M.Valid L J F) (hL : UnionInterClosed L)
    (h0 : ∅ ∈ L) (hF : RewardSupermodular L F) (hz : F ∅ = 0) (ht : M.total J ∅ = 0)
    (hZ : 0 ∈ Z) (hsafe : M.Safe L J F Z)
    (hd : 0 < d) (hm : 1 < Fintype.card G)
    (hh : Hard (minima L F) (threshold (Fintype.card G) d - 1)) :
    ∃ (R : ℝ) (Y : Finset V), Scale L F (threshold (Fintype.card G) d) R ∧
      Y ∈ L ∧ M.Available J Y (R / 2) 0 ∧ ¬ M.Rigid J Y (R / 2) ∧
      ∀ X ∈ L, X ⊆ Y → F X < F Y + R := by
  let m := Fintype.card G
  have hm' : 1 < m := hm
  let a := 2 * d * m
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨R, hr⟩ := exists_scale h0 hh
  let η := R / a
  have hη : 0 < η := div_pos hr.pos (by positivity)
  have hscale : (a : ℝ) * η = R := mul_div_cancel₀ R (by positivity)
  have hcost : R ≤ ((a : ℝ) + 1) * η := by linarith
  have hs : m - 1 + depth m + a ≤ threshold m d - 1 := by
    unfold threshold a
    omega
  obtain ⟨S, hmin, hhard, htrim⟩ := hr.trimmed hL h0 hF hz hs hcost
  obtain ⟨D, hsd, hdl, hD⟩ := rich_domain hL h0 hF hz hmin htrim
  have hfd : RewardSupermodular D F := fun _ _ hx hy ↦ hF (hdl hx) (hdl hy)
  have hzero : ∀ X ∈ D, M.total J X = 0 → F X ≤ 0 :=
    fun X hx he ↦ hsafe.default_le h (hdl hx) (he ▸ hZ)
  have hα : (m : ℝ) * (d * η) ≤ R / 2 := by
    unfold a at hscale
    push_cast at hscale
    linarith
  obtain ⟨Y, hyd, hyz, hn, hcount⟩ := (h.restrict hdl).terminal hD hfd hz ht
    hzero hhard (fun X hx ↦ ⟨hsd hx, (hmin X hx).2.1⟩) hm hη.le hα
  have hlt : (ready D Y).card < a := calc
    _ ≤ (d + 1) * (m - 1) := hcount
    _ < (d + 1) * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ ≤ 2 * d * m := Nat.mul_le_mul_right _ (by omega)
  have hnear := hD.ready_cost hfd hyd hη.le
  have hsmall : ((ready D Y).card : ℝ) * η < R :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hη).trans_eq hscale
  refine ⟨R, Y, hr, hdl hyd, hyz, hn, fun X hx hxy ↦ ?_⟩
  have htop := maximalUnion hL h0 hF hz hmin hx (hxy.trans (hD.largest hyd))
  linarith

end GroupOptimization.Positive.Local.Menu
