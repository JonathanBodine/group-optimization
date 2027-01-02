import TrimodularIP.Representatives.ColorForms

/-! # The bipartite components in Lemma 4.3(c)

Each component is named by one of its vertices. Unused names index zero
forms. A path telescopes to a signed transfer in the internal kernel,
with no condition on the third color.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}

def paired (I : Finset ι) (c : ι → Fin p) (a b : Fin p) :=
  part I c a ∪ part I c b

def colorEdge (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (c : ι → Fin p)
    (a b : Fin p) (i j : ι) : Prop :=
  i ∈ part I c a ∧ j ∈ part I c b ∧
    ∃ q, Circuit (inside V I) q ∧ 0 ≤ q ∧ q i = 1 ∧ q j = 1

def Labels (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (c : ι → Fin p)
    (a b : Fin p) (L : ι → ι) : Prop :=
  ∀ i j, L i = L j ↔ Relation.EqvGen (colorEdge V I c a b) i j

theorem label_exists (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (c : ι → Fin p)
    (a b : Fin p) : ∃ L, Labels V I c a b L := by
  let R := Relation.EqvGen (colorEdge V I c a b)
  have h (i : ι) : ∃ j, R i j := ⟨i, .refl _⟩
  let L := fun i ↦ Classical.choose (h i)
  have he (i : ι) : R i (L i) := Classical.choose_spec (h i)
  refine ⟨L, fun i j ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩
  · have hh := he i
    rw [hij] at hh
    exact .trans _ _ _ hh (.symm _ _ (he j))
  · have eq : R i = R j := by
      ext k
      exact ⟨fun hk ↦ .trans _ _ _ (.symm _ _ hij) hk, fun hk ↦ .trans _ _ _ hij hk⟩
    unfold L
    congr 1

omit [Fintype ι] in
theorem paired_mem (hi : i ∈ paired I c a b) : i ∈ I :=
  (mem_union.mp hi).elim (fun h ↦ (mem_filter.mp h).1) (fun h ↦ (mem_filter.mp h).1)

omit [Fintype ι] in
theorem parts_ne (hab : a ≠ b) (hi : i ∈ part I c a) (hj : j ∈ part I c b) : i ≠ j := by
  rintro rfl
  exact hab ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem Labels.edge (hl : Labels V I c a b L) (hi : i ∈ part I c a) (hj : j ∈ part I c b)
    (hq : Circuit (inside V I) q) (hn : 0 ≤ q) (hqi : q i = 1) (hqj : q j = 1) :
    L i = L j :=
  (hl _ _).mpr (.rel _ _ ⟨hi, hj, q, hq, hn, hqi, hqj⟩)

theorem Labels.both (hl : Labels V I c a b L) (s : ColoringSetup V I p r)
    (hc : Valid V I c) (hi : i ∈ paired I c a b) :
    (∃ j ∈ part I c a, L j = L i) ∧ (∃ j ∈ part I c b, L j = L i) := by
  obtain ⟨q, hq, hn, hqi⟩ := s.through (paired_mem hi)
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨j, hj, hqj, _⟩ := hc.unique hq hn b
    exact ⟨⟨i, hi, rfl⟩, j, hj, (hl.edge hi hj hq hn hqi hqj).symm⟩
  · obtain ⟨j, hj, hqj, _⟩ := hc.unique hq hn a
    exact ⟨⟨j, hj, hl.edge hj hi hq hn hqj hqi⟩, i, hi, rfl⟩

/-- The sign of a position in the two chosen classes. -/
def side (c : ι → Fin p) (a : Fin p) (i : ι) : ℤ := if c i = a then 1 else -1

/-- Only the paired entries are prescribed by a transfer. -/
theorem Labels.transfer (hl : Labels V I c a b L) (hc : Valid V I c) (hab : a ≠ b)
    (he : L i = L j) :
    ∃ z : ι → ℤ, realVec z ∈ inside V I ∧ ∀ k ∈ paired I c a b, z k =
      (if k = i then side c a i else 0) - (if k = j then side c a j else 0) := by
  replace he := (hl i j).mp he
  induction he with
  | refl i => exact ⟨0, by simp, by simp⟩
  | symm i j _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    exact ⟨-x, by rw [show realVec (-x) = -realVec x by ext; simp]; exact Submodule.neg_mem _ hx, fun k hk ↦ by rw [Pi.neg_apply, h k hk, neg_sub]⟩
  | trans i j l _ _ ih ih' =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨y, hy, h'⟩ := ih'
    exact ⟨x + y, by rw [real_add]; exact Submodule.add_mem _ hx hy, fun k hk ↦ by
      rw [Pi.add_apply, h k hk, h' k hk]; ring⟩
  | rel i j h =>
    obtain ⟨hi, hj, q, hq, hn, hqi, hqj⟩ := h
    refine ⟨q, hq.elementary.mem, fun k hk ↦ ?_⟩
    have hij := parts_ne hab hi hj
    by_cases hki : k = i
    · subst k
      simp [hqi, side, (mem_filter.mp hi).2, hij]
    by_cases hkj : k = j
    · subst k
      simp [hqj, side, (mem_filter.mp hj).2, hab.symm, hij.symm]
    have hz : q k = 0 := (mem_union.mp hk).elim
      (fun ha ↦ hc.hit hq hn hi hqi k ha hki) (fun hb ↦ hc.hit hq hn hj hqj k hb hkj)
    simp [hki, hkj, hz]

end GroupOptimization.TrimodularIP.Representatives
