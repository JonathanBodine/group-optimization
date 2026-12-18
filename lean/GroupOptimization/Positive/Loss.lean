module

public import GroupOptimization.Positive.Layers
import Mathlib.Tactic.Linarith

/-!
# Paying for deletions in disjoint regions

Paper I, Section 3, the cost of deleting full regions and the comparison with an arbitrary
deletion. The global loss may have either sign. We shift it separately in each region to
get nonnegative costs without changing any difference within that region.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive

open Finset
open scoped Classical

variable {V G : Type*} [DecidableEq V] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℝ} {g : V → G} {δ : ℝ}

/-- Deletions from `Q` supported in `D`. In applications `D` is a region or `Q` itself. -/
def deletions (L : Finset (Finset V)) (Q D : Finset V) : Finset (Finset V) :=
  D.powerset.filter fun Y ↦ Q \ Y ∈ L

/-- Shifting the starting reward from `F Q` to `b` makes the local costs nonnegative. -/
def charge (F : Finset V → ℝ) (Q : Finset V) (b : ℝ) (Y : Finset V) : ℝ :=
  b - F (Q \ Y)

variable {Q D X Y : Finset V}

theorem mem_deletions : Y ∈ deletions L Q D ↔ Y ⊆ D ∧ Q \ Y ∈ L := by
  simp [deletions]

theorem empty_mem_deletions (hQ : Q ∈ L) (D : Finset V) : ∅ ∈ deletions L Q D :=
  mem_deletions.mpr ⟨Finset.empty_subset _, by simpa using hQ⟩

theorem UnionInterClosed.deletions (hL : UnionInterClosed L) (Q D : Finset V) :
    UnionInterClosed (GroupOptimization.Positive.deletions L Q D) := by
  constructor
  · intro X Y hX hY
    obtain ⟨hsX, htX⟩ := mem_deletions.mp hX
    obtain ⟨hsY, htY⟩ := mem_deletions.mp hY
    exact mem_deletions.mpr ⟨Finset.union_subset hsX hsY,
      by rw [Finset.sdiff_union_distrib]; exact hL.inter htX htY⟩
  · intro X Y hX hY
    obtain ⟨hsX, htX⟩ := mem_deletions.mp hX
    obtain ⟨_, htY⟩ := mem_deletions.mp hY
    exact mem_deletions.mpr ⟨Finset.inter_subset_left.trans hsX,
      by rw [Finset.sdiff_inter_distrib_right]; exact hL.union htX htY⟩

theorem RewardSupermodular.charge (hF : RewardSupermodular L F) (Q D : Finset V) (b : ℝ) :
    Submodular (deletions L Q D) (GroupOptimization.Positive.charge F Q b) := by
  intro X Y hX hY
  have hs := hF (mem_deletions.mp hX).2 (mem_deletions.mp hY).2
  unfold GroupOptimization.Positive.charge
  rw [Finset.sdiff_union_distrib, Finset.sdiff_inter_distrib_right]
  linarith only [hs]

@[simp] theorem charge_empty (F : Finset V → ℝ) (Q : Finset V) : charge F Q (F Q) ∅ = 0 := by
  simp [charge]

theorem charge_complement (F : Finset V → ℝ) (b : ℝ) (hX : X ⊆ Q) :
    charge F Q b (Q \ X) = b - F X := by
  rw [charge, Finset.sdiff_sdiff_eq_self hX]

namespace Regions

variable (r : Regions L F g δ)

/-- The deletion region belonging to one of the two copies of a character. -/
def region (i : Test G × Bool) : Finset V := r.Q \ r.N i

theorem Q_subset_T : r.Q ⊆ r.T := fun v hv ↦ ((r.penult v).mp hv).1

theorem region_subset (i : Test G × Bool) : r.region i ⊆ r.Q := Finset.sdiff_subset

theorem disjoint {i j : Test G × Bool} (hij : i ≠ j) : Disjoint (r.region i) (r.region j) := by
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  obtain ⟨hv, hni⟩ := Finset.mem_sdiff.mp hvi
  exact hij (((r.penult v).mp hv).2 i j hni (Finset.mem_sdiff.mp hvj).2)

variable [Fintype G]

/-- Adding arbitrary parts of `Q` to the inputs preserves the penultimate layer. Equivalently
the layer covered at least twice by the complements is `T ∖ Q`. -/
private theorem complements_layer (Z : Test G × Bool → Finset V) (hZ : ∀ i, Z i ⊆ r.Q) :
    pairLayer Finset.univ (fun i ↦ r.T \ (Z i ∪ r.N i)) = r.T \ r.Q := by
  ext v
  rw [mem_pairLayer, Finset.mem_sdiff]
  constructor
  · rintro ⟨i, _, j, _, hij, hvi, hvj⟩
    obtain ⟨hvT, hi⟩ := Finset.mem_sdiff.mp hvi
    have hj := (Finset.mem_sdiff.mp hvj).2
    refine ⟨hvT, fun hv ↦ hij (((r.penult v).mp hv).2 i j ?_ ?_)⟩
    · exact fun h ↦ hi (Finset.mem_union_right _ h)
    · exact fun h ↦ hj (Finset.mem_union_right _ h)
  · rintro ⟨hvT, hvQ⟩
    have hmiss : ¬ ∀ i j, v ∉ r.N i → v ∉ r.N j → i = j :=
      fun h ↦ hvQ ((r.penult v).mpr ⟨hvT, h⟩)
    push Not at hmiss
    obtain ⟨i, j, hi, hj, hij⟩ := hmiss
    have hnot (k) (h : v ∉ r.N k) : v ∈ r.T \ (Z k ∪ r.N k) :=
      Finset.mem_sdiff.mpr ⟨hvT, fun hv ↦
        (Finset.mem_union.mp hv).elim (fun hvZ ↦ hvQ (hZ k hvZ)) h⟩
    exact ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij, hnot i hi, hnot j hj⟩

/-- Total charge of a full deletion in each region. The term `F T - F Q` is retained
to offset the possible negative global loss. -/
theorem full_charge (hL : UnionInterClosed L) (hF : RewardSupermodular L F) (hm : 1 < Fintype.card G)
    (Z : Test G × Bool → Finset V) (hZ : ∀ i, Z i ∈ L)
    (hlo : ∀ i, r.Q ∩ r.N i ⊆ Z i) (hhi : ∀ i, Z i ⊆ r.Q) :
    (∑ i, charge F r.Q (F (Z i)) (r.region i)) + (F r.T - F r.Q) ≤
      ((2 * (Fintype.card G - 1) : ℕ) : ℝ) * δ := by
  let A := fun i ↦ r.T \ (Z i ∪ r.N i)
  have hA (i) : A i ∈ deletions L r.T r.T := by
    have hsub := Finset.union_subset ((hhi i).trans r.Q_subset_T) (r.sub i)
    refine mem_deletions.mpr ⟨Finset.sdiff_subset, ?_⟩
    dsimp only [A]
    rw [Finset.sdiff_sdiff_eq_self hsub]
    exact hL.union (hZ i) (r.hN i)
  have hn (Y) (hY : Y ∈ deletions L r.T r.T) : 0 ≤ charge F r.T (F r.T) Y :=
    sub_nonneg.mpr (r.top (mem_deletions.mp hY).2 Finset.sdiff_subset)
  have hcard : Fintype.card (Test G × Bool) = 2 * (Fintype.card G - 1) := by
    rw [Fintype.card_prod, card_test, Fintype.card_bool, mul_comm]
  have hsize : 2 ≤ (Finset.univ : Finset (Test G × Bool)).card := by
    rw [Finset.card_univ, hcard]
    omega
  have hA' : ∀ i ∈ Finset.univ, A i ∈ deletions L r.T r.T := fun i _ ↦ hA i
  have hsel := (pairLayer_cost (hL.deletions r.T r.T) (hF.charge r.T r.T (F r.T))
    hn hsize hA').2
  have he : pairLayer Finset.univ A = r.T \ r.Q := r.complements_layer Z hhi
  rw [he, charge_complement F _ r.Q_subset_T] at hsel
  have hU := hn _ ((hL.deletions r.T r.T).biUnion_nonempty
    (Finset.card_pos.mp (by omega)) hA')
  have hprice (i) :
      charge F r.Q (F (Z i)) (r.region i) + charge F r.T (F r.T) (A i) ≤ δ := by
    have hinter : Z i ∩ r.N i = r.Q ∩ r.N i := by
      exact Finset.Subset.antisymm (Finset.inter_subset_inter (hhi i) Finset.Subset.rfl)
        (Finset.subset_inter (hlo i) Finset.inter_subset_right)
    have hs := hF (hZ i) (r.hN i)
    rw [hinter] at hs
    have hsub := Finset.union_subset ((hhi i).trans r.Q_subset_T) (r.sub i)
    change F (Z i) - F (r.Q \ (r.Q \ r.N i)) + charge F r.T (F r.T)
      (r.T \ (Z i ∪ r.N i)) ≤ δ
    rw [Finset.sdiff_sdiff_self_left, charge_complement F _ hsub]
    linarith only [hs, r.cost i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hprice i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  linarith only [hsum, hsel, hU]

end Regions

end GroupOptimization.Positive
