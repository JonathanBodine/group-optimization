module

public import GroupOptimization.Local.Growth
public import GroupOptimization.Local.Modular
public import GroupOptimization.Positive.Transversal

/-!
# Rigidity on the lower interval

The backwards uncrossing in Appendix C is encoded by an invariant with a
potential-dependent threshold. This avoids recording the whole growth sequence.
If the current set is rigid, all options of penalty at most dη + π(X) at a member
X below it have the default label. One uncrossing against the complementary new
classes suffices to propagate the invariant.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] {d : ℕ}
variable {D B S : Finset (Finset V)} {F : Finset V → ℝ} {M : Menu V G ι d}
variable {Y : Finset V} {J : Finset ι} {α η : ℝ} {π : ι → Finset V → ℝ}

/-- The lower interval bounded by Y. -/
def below (D : Finset (Finset V)) (Y : Finset V) := D.filter fun X ↦ X ⊆ Y

@[simp] theorem mem_below {X : Finset V} : X ∈ below D Y ↔ X ∈ D ∧ X ⊆ Y := mem_filter

theorem below_ring (hD : UnionInterClosed D) (Y : Finset V) : UnionInterClosed (below D Y) := by
  constructor
  · intro X U hx hu
    obtain ⟨hx', hs⟩ := mem_below.mp hx
    obtain ⟨hu', ht⟩ := mem_below.mp hu
    exact mem_below.mpr ⟨hD.union hx' hu', union_subset hs ht⟩
  intro X U hx hu
  obtain ⟨hx', hs⟩ := mem_below.mp hx
  exact mem_below.mpr ⟨hD.inter hx' (mem_below.mp hu).1, inter_subset_left.trans hs⟩

namespace Menu

/-- The potential at X supplies the slack for all previous growth steps. -/
def Strong (M : Menu V G ι d) (D : Finset (Finset V)) (J : Finset ι) (Y : Finset V)
    (η : ℝ) (π : ι → Finset V → ℝ) : Prop :=
  ∀ j ∈ J, ∀ X ∈ D, X ⊆ Y → ∀ a,
    M.Cheap j X (d * η + π j X) a → a = M.defaultLabel j X

theorem Strong.empty (he : M.Efficient D J η π) (hα : 2 * (d * η) ≤ α)
    (hr : M.Rigid J ∅ α) : M.Strong D J ∅ η π := by
  intro j hj X hx hs a ha
  obtain ⟨p, hp, hc⟩ := ha
  have hle : p ≤ α := by linarith [(he.bounds j hj hx).2]
  have heq := Subset.antisymm hs (empty_subset _)
  subst X
  exact hr _ hj a ⟨p, hp, hle⟩

/-- If both endpoints are rigid, propagate the strengthened invariant. -/
theorem Strong.extend (hs : M.Strong D J Y η π) (he : M.Efficient D J η π)
    (h : M.Valid D J F) (hD : UnionInterClosed D) (hy : Y ∈ D) (hb : B ⊆ ready D Y)
    (hη : 0 ≤ η) (hα : 2 * (d * η) ≤ α) (hr : M.Rigid J (full Y B) α) :
    M.Strong D J (full Y B) η π := by
  intro j hj X hx hxsub a ha
  obtain ⟨Z, hz, hi, hu⟩ := full_complement hD hy hb hx hxsub
  have hmeet := hD.inter hx hy
  have hjoin := full_mem hD hy hb
  have label (b : G) (hc : M.Cheap j X (d * η + π j X) b) :
      M.defaultLabel j (X ∩ Y) + M.defaultLabel j (full Y B) =
        b + M.defaultLabel j Z := by
    obtain ⟨p, hp, hpc⟩ := hc
    obtain ⟨u, v, r, s, hur, hvs, heq, hsum⟩ :=
      he.cross _ hj hx hz hp (h.defaults _ hj hz)
    rw [hi] at hur hsum
    rw [hu] at hvs
    have hnr := h.nonneg _ hj hmeet hur
    have hns := h.nonneg _ hj hjoin hvs
    have hl : u = M.defaultLabel j (X ∩ Y) :=
      hs j hj _ hmeet inter_subset_right u ⟨r, hur, by linarith⟩
    have ht : v = M.defaultLabel j (full Y B) :=
      hr j hj v ⟨s, hvs, by linarith [(he.bounds j hj hmeet).2]⟩
    rwa [← hl, ← ht]
  have hd := h.cheap_default hj hx (add_nonneg (show 0 ≤ (d : ℝ) * η by positivity)
    (he.bounds _ hj hx).1)
  exact add_right_cancel ((label _ ha).symm.trans (label _ hd))

/-- On the lower interval, any uncrossing of defaults preserves the sum of
default labels. Thus the total default label is modular. -/
theorem Strong.modular (hs : M.Strong D J Y η π) (he : M.Efficient D J η π)
    (h : M.Valid D J F) (hD : UnionInterClosed D) : Modular (below D Y) (M.total J) := by
  intro X U hx hu
  have hi := (below_ring hD Y).inter hx hu
  have hj := (below_ring hD Y).union hx hu
  obtain ⟨hx', _⟩ := mem_below.mp hx
  obtain ⟨hu', _⟩ := mem_below.mp hu
  obtain ⟨hi', hiy⟩ := mem_below.mp hi
  obtain ⟨hj', hjy⟩ := mem_below.mp hj
  have hsum (j) (hmem : j ∈ J) :
      M.defaultLabel j (X ∩ U) + M.defaultLabel j (X ∪ U) =
        M.defaultLabel j X + M.defaultLabel j U := by
    obtain ⟨u, v, r, s, hur, hvs, heq, hcost⟩ :=
      he.cross _ hmem hx' hu' (h.defaults _ hmem hx') (h.defaults _ hmem hu')
    have hnr := h.nonneg _ hmem hi' hur
    have hns := h.nonneg _ hmem hj' hvs
    have hxi := he.bounds _ hmem hx'
    have hmeet := he.bounds _ hmem hi'
    have hjoin := he.bounds _ hmem hj'
    have hl := hs j hmem _ hi' hiy u ⟨r, hur, by linarith⟩
    have ht := hs j hmem _ hj' hjy v ⟨s, hvs, by linarith⟩
    rwa [← hl, ← ht]
  unfold total value
  rw [add_add_add_comm, h.modular hx' hu', ← sum_add_distrib, sum_congr rfl hsum,
    sum_add_distrib, add_add_add_comm]

/-- A rigid terminal state would yield a transversal in the lower interval by
Theorem 1.2. Together with representatives of the missing classes, this
contradicts hardness. -/
theorem Strong.many [Fintype V] [Fintype G]
    (hs : M.Strong D J Y η π) (he : M.Efficient D J η π)
    (h : M.Valid D J F) (hD : UnionInterClosed D) (h0 : ∅ ∈ D) (hy : Y ∈ D)
    (hF : RewardSupermodular D F) (hz : F ∅ = 0) (ht : M.total J ∅ = 0)
    (hzero : ∀ X ∈ D, M.total J X = 0 → F X ≤ 0)
    (hh : Hard S (Fintype.card G - 1 + depth (Fintype.card G)))
    (hpos : ∀ X ∈ S, X ∈ D ∧ 0 < F X) :
    Fintype.card G - 1 < (ready D Y).card := by
  have hem : ∅ ∈ below D Y := mem_below.mpr ⟨h0, empty_subset _⟩
  have hb : below D Y ⊆ D := filter_subset _ _
  obtain ⟨g, hg⟩ := (hs.modular he h hD).additive (below_ring hD Y) hem ht
  have hf : RewardSupermodular (below D Y) F := fun _ _ hx hu ↦ hF (hb hx) (hb hu)
  obtain ⟨Q, hq, hit⟩ := transversalBound V G _ F g (below_ring hD Y) hem hf hz
    (fun X hx hg0 ↦ hzero X (hb hx) ((hg X hx).trans hg0))
  obtain ⟨P, hp, _, hmax⟩ := ready_representatives hD hy
  by_contra! hsmall
  obtain ⟨X, hx, hd⟩ := hh (P ∪ Q)
    ((card_union_le _ _).trans (Nat.add_le_add (hp.trans hsmall) hq))
  obtain ⟨hxd, hfx⟩ := hpos X hx
  obtain ⟨hp', hq'⟩ := disjoint_union_right.mp hd
  exact not_disjoint_iff_nonempty_inter.mpr
    (hit X (mem_below.mpr ⟨hxd, hmax hxd hp'⟩) hfx) hq'

end Menu

end GroupOptimization.Positive.Local
