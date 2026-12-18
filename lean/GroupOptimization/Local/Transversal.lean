module

public import GroupOptimization.Local.Projection
public import GroupOptimization.Local.Select
public import GroupOptimization.Local.Shift
public import GroupOptimization.Local.Terminal
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G] {d : ℕ}
variable {I J : Finset ι} {L : Finset (Finset V)} {F : Finset V → ℝ}
variable {M : Menu V G ι d} {Z : Finset G}

/-- The gain in forbidden labels pays for the pattern pins and 2r blocks
of s vertices in the scaling argument. -/
theorem block_budget {m z z' r : ℕ} (hg : z + r ≤ z') (hz : z' ≤ m) (d : ℕ) :
    2 * r * threshold m d + (d * r + bound m d z') ≤ bound m d z := by
  unfold bound
  calc
    _ = (r + (m - z')) * (d + 2 * threshold m d) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- After the switchable block is set aside, no surviving member reaches the
scaled reward required by the remaining transversal number. -/
theorem Menu.Fixed.contradiction {Y : Finset V} {a b : ι → G} {u : G} {R : ℝ}
    (hf : M.Fixed J I Y u a b (I.card * (R / 2))) (h : M.Valid L J F)
    (hL : UnionInterClosed L) (h0 : ∅ ∈ L) (hF : RewardSupermodular L F) (hz : F ∅ = 0)
    (hsafe : M.Safe L J F Z)
    (hh : Hard (minima L F) (bound (Fintype.card G) d Z.card))
    (hr : Scale L F (threshold (Fintype.card G) d) R)
    (hy : Y ∈ L) (hne : I.Nonempty) (hu : u ∈ Z)
    (hnear : ∀ X ∈ L, X ⊆ Y → F X < F Y + R)
    (hg : Z.card + I.card ≤ (enlarged Z u (fun j ↦ b j - a j) I).card)
    (ih : BoundAt V ι d (enlarged Z u (fun j ↦ b j - a j) I)) : False := by
  obtain ⟨Q, hq, _, hlow⟩ := hf.exclude h hL hF hy hu hsafe ih
  have hbudget := block_budget hg (card_le_univ _) d
  let s := threshold (Fintype.card G) d
  have hs : 0 < s := by
    have := Fintype.card_pos (α := G)
    unfold s threshold
    omega
  have hhard : Hard (avoid (minima L F) Q) (2 * I.card * s - 1) := by
    apply Hard.avoid (c := Q.card) _ le_rfl
    intro U hU
    exact hh U (hU.trans (by unfold s; omega))
  obtain ⟨X, hx, hhigh⟩ := hr.high hL h0 hF hz hs hhard
  obtain ⟨hxl, hd⟩ := mem_avoid.mp hx
  have hlt := hnear (Y ∩ X) (hL.inter hy hxl) inter_subset_left
  have hone : (1 : ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hne
  have hpos := hr.pos
  have hmul := mul_le_mul_of_nonneg_right hone hpos.le
  push_cast at hhigh
  linarith [hF hy hxl, hlow X hxl hd]

/-- The case of no observations is already covered by the additive theorem.
All tables have constant default labels in this case. -/
private theorem no_chains (h : M.Valid L J F) (hL : UnionInterClosed L) (h0 : ∅ ∈ L)
    (hF : RewardSupermodular L F) (hz : F ∅ = 0) (ht : M.total J ∅ = 0) (hZ : 0 ∈ Z)
    (hsafe : M.Safe L J F Z) (hd : d = 0) (hne : Z ≠ univ) :
    ∃ P : Finset V, P.card ≤ bound (Fintype.card G) d Z.card ∧
      ∀ X ∈ L, 0 < F X → (X ∩ P).Nonempty := by
  have htotal : Modular L (M.total J) := by
    intro X Y hx hy
    have he (U : Finset V) (hu : U ∈ L) :
        M.total J U = M.base U + ∑ j ∈ J, M.defaultLabel j ∅ := by
      refine congrArg (M.base U + ·) (sum_congr rfl fun j hj ↦ ?_)
      exact (h.depends j hj hu h0 (fun i ↦ (by have := i.isLt; omega : False).elim)).1
    rw [he _ (hL.inter hx hy), he _ (hL.union hx hy), he _ hx, he _ hy,
      add_add_add_comm, h.modular hx hy, add_add_add_comm]
  obtain ⟨g, hg⟩ := htotal.additive hL h0 ht
  obtain ⟨P, hp, hit⟩ := transversalBound V G L F g hL h0 hF hz
    (fun X hx hzero ↦ hsafe.default_le h hx (by rw [hg X hx, hzero]; exact hZ))
  have hlt := Z.card_lt_iff_ne_univ.mpr hne
  have h1 : 1 ≤ Fintype.card G - Z.card := by omega
  have hmul := Nat.mul_le_mul_right (d + 2 * threshold (Fintype.card G) d) h1
  refine ⟨P, ?_, hit⟩
  unfold bound
  unfold threshold depth at *
  omega

/-- In the aperiodic case one can invoke induction at a strictly larger
forbidden set within the same group. -/
private theorem aperiodic (hap : ∀ z ∈ periods Z, z = 0)
    (ih : ∀ Z' : Finset G, Z.card < Z'.card → BoundAt V ι d Z') :
    BoundAt V ι d Z := by
  intro L J F M hL h0 hF hz h ht hZ hsafe
  by_cases hfull : Z = univ
  · refine ⟨∅, Nat.zero_le _, fun X hx hpos ↦ ?_⟩
    exact (hpos.not_ge (hsafe.default_le h hx (by simp [hfull]))).elim
  by_cases hd : d = 0
  · exact no_chains h hL h0 hF hz ht hZ hsafe hd hfull
  have hlt := Z.card_lt_iff_ne_univ.mpr hfull
  have hm : 1 < Fintype.card G := lt_of_le_of_lt (card_pos.mpr ⟨_, hZ⟩) hlt
  by_contra hbad
  have hh : Hard (minima L F) (bound (Fintype.card G) d Z.card) := by
    intro P hp
    by_contra hn
    apply hbad
    refine ⟨P, hp, fun X hx hpos ↦ ?_⟩
    obtain ⟨Y, hsub, hmin⟩ := exists_minimal_positive hx hpos
    exact not_disjoint_iff_nonempty_inter.mp (fun hd ↦
      hn ⟨Y, mem_minima.mpr hmin, Disjoint.mono_left hsub hd⟩)
  have hscale : Hard (minima L F) (threshold (Fintype.card G) d - 1) := by
    intro P hp
    have hmul := Nat.mul_le_mul_right (d + 2 * threshold (Fintype.card G) d)
      (show 1 ≤ Fintype.card G - Z.card by omega)
    exact hh P (by unfold bound; omega)
  obtain ⟨R, Y, hr, hy, hyz, hn, hnear⟩ := h.find_choice hL h0 hF hz ht hZ hsafe
    (Nat.pos_of_ne_zero hd) hm hscale
  obtain ⟨I, a, b, u, hne, hu, hf, hg⟩ := h.select hy (half_pos hr.pos).le hZ hap hyz hn
  have hcard := card_pos.mpr hne
  exact hf.contradiction h hL h0 hF hz hsafe hh hr hy hne hu hnear hg (ih _ (by omega))

universe w

private theorem bound_by_size (V ι : Type*) [DecidableEq V] [Fintype V] (d k : ℕ) :
    ∀ (G : Type w) [AddCommGroup G] [Fintype G] (Z : Finset G),
      Fintype.card G + (Fintype.card G - Z.card) = k → BoundAt V ι d Z := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G _ _ Z he
    by_cases hap : ∀ z ∈ periods Z, z = 0
    · refine aperiodic hap (fun Z' hlt ↦ ih _ ?_ G Z' rfl)
      have := card_le_univ Z'
      omega
    have hlt := smaller_quotient hap
    have hcomp := complement_image_le (QuotientAddGroup.mk' (periods Z))
      (QuotientAddGroup.mk'_surjective _) Z
    exact BoundAt.project (ih _ (by omega) _ _ rfl)

/-- A stronger form of Theorem 6.1. Any normalized real supermodular reward on a finite
ring family, with independent local choices obeying per-table uncrossing and
the stated forbidden-label condition, admits a positive-set transversal of
size at most (m−|Z|)(d+2s), where s = m+12(m−1)+2dm. The argument also covers
zero observed chains, a modular base label and infinite sets of offers. -/
theorem localTransversal (V G ι : Type*) [DecidableEq V] [Fintype V] [AddCommGroup G]
    [Fintype G] (d : ℕ) : LocalTransversal V G ι d :=
  fun Z ↦ bound_by_size V ι d _ G Z rfl

end GroupOptimization.Positive.Local
