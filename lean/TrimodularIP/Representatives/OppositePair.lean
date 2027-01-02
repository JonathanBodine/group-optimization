import TrimodularIP.Representatives.Coordinates

/-!
# A minimal restriction with opposite sign ratios (Lemma 4.4)

Choose a support-minimal pair of circuits, normalized to (+,+) and (+,−)
on a,b. Use coordinates a and a basis chosen from the zero rows of the
first circuit. Every other inverse column can be oriented so that it has
b-entry +1. Otherwise a pivot would give a smaller witness.

This gives a direct proof of the needed restriction, avoiding a dependency
on the general inseparability theorem for oriented matroids.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {a b : ι} {B : Set ι}
  {q r : ι → ℤ}

/-- Both signs, with both circuits oriented positively at a. -/
structure OppositePair (V : Submodule ℝ (ι → ℝ)) (a b : ι) (q r : ι → ℤ) : Prop where
  first : Circuit V q
  second : Circuit V r
  qa : q a = 1
  qb : q b = 1
  ra : r a = 1
  rb : r b = -1

/-- We work after deleting all positions outside the minimal union. -/
structure ReducedPair (V : Submodule ℝ (ι → ℝ)) (a b : ι) (q r : ι → ℤ)
    : Prop extends OppositePair V a b q r where
  minimal : ∀ u v, OppositePair V a b u v → support q ∪ support r ⊆ support u ∪ support v
  full : ∀ t, Circuit V t → support t ⊆ support q ∪ support r

private theorem orientPair (hV : UnitSpace V) (hq : Circuit V q) (hr : Circuit V r)
    (hp : q a * q b = 1) (hn : r a * r b = -1) :
    ∃ u v, OppositePair V a b u v := by
  have h₁ := abs_le.mp (hV.unit _ hq a)
  have h₂ := abs_le.mp (hV.unit _ hr a)
  have qne : q a ≠ 0 := left_ne_zero_of_mul (by rw [hp]; decide : q a * q b ≠ 0)
  have rne : r a ≠ 0 := left_ne_zero_of_mul (by rw [hn]; decide : r a * r b ≠ 0)
  rcases (show q a = 1 ∨ q a = -1 by omega) with eq | eq <;>
    rcases (show r a = 1 ∨ r a = -1 by omega) with er | er <;>
    simp only [eq, er, one_mul, neg_mul] at hp hn
  · exact ⟨q, r, hq, hr, eq, hp, er, hn⟩
  · exact ⟨q, -r, hq, hr.neg, eq, hp, by simp [er], hn⟩
  · exact ⟨-q, r, hq.neg, hr, by simp [eq], hp, er, hn⟩
  · exact ⟨-q, -r, hq.neg, hr.neg, by simp [eq], hp, by simp [er], hn⟩

theorem minimalRestriction (hV : UnitSpace V) (hq : Circuit V q) (hr : Circuit V r)
    (hp : q a * q b = 1) (hn : r a * r b = -1) :
    ∃ S : Set ι, a ∈ S ∧ b ∈ S ∧ ∃ u v, ReducedPair (inside V S) a b u v := by
  let P (n : ℕ) := ∃ u v, OppositePair V a b u v ∧ (support u ∪ support v).ncard = n
  obtain ⟨q', r', he⟩ := orientPair hV hq hr hp hn
  have ex : ∃ n, P n := ⟨_, q', r', he, rfl⟩
  obtain ⟨u, v, hu, hmin⟩ := Nat.find_spec ex
  let S := support u ∪ support v
  have full (t : ι → ℤ) (ht : Circuit (inside V S) t) : support t ⊆ S := by
    simpa using (mem_inside.mp ht.elementary.mem).2
  have hs : OppositePair (inside V S) a b u v :=
    ⟨circuit_restrict hu.first Set.subset_union_left, circuit_restrict hu.second Set.subset_union_right,
      hu.qa, hu.qb, hu.ra, hu.rb⟩
  refine ⟨S, .inl (by simp [hu.qa]), .inl (by simp [hu.qb]), u, v, hs, ?_, full⟩
  intro s t hst
  have hst' : OppositePair V a b s t :=
    ⟨circuit_inside hst.first, circuit_inside hst.second, hst.qa, hst.qb, hst.ra, hst.rb⟩
  have lo := Nat.find_min' ex (show P (support s ∪ support t).ncard from ⟨s, t, hst', rfl⟩)
  by_contra hh
  have hlt : support s ∪ support t ⊂ S :=
    ⟨Set.union_subset (full _ hst.first) (full _ hst.second), hh⟩
  exact (Set.ncard_lt_ncard hlt).not_ge (hmin ▸ lo)

namespace ReducedPair

/-- Positions present in q but absent from r. -/
def exclusive (q r : ι → ℤ) : Set ι := {i | q i ≠ 0 ∧ r i = 0}

theorem exclusive_nonempty (h : ReducedPair V a b q r) : (exclusive q r).Nonempty := by
  by_contra he
  have hs : support (realVec q) ⊆ support (realVec r) := by
    rw [support_realVec, support_realVec]
    exact fun i hi hi' ↦ he ⟨i, hi, hi'⟩
  obtain ⟨t, ht⟩ := h.second.elementary.line h.first.elementary.mem hs
  have ht' : t = 1 := by simpa [h.qa, h.ra] using (congrFun ht a).symm
  have bad := congrFun ht b
  norm_num [h.qb, h.rb, ht'] at bad

theorem meets_exclusive (h : ReducedPair V a b q r) {g : ι → ℤ} (hg : Circuit V g)
    (hga : g a = 0) : ∃ i ∈ exclusive q r, g i ≠ 0 := by
  by_contra! he
  apply hg.elementary.ne
  refine elementary_zero h.second.elementary hg.elementary.mem ?_
    (show realVec r a ≠ 0 by simp [h.ra]) (by simp [hga])
  rw [support_realVec, support_realVec]
  intro i hi hi'
  have hqi : q i ≠ 0 := (h.full _ hg hi).resolve_right (fun h ↦ h hi')
  exact hi (he i ⟨hqi, hi'⟩)

theorem first_column (h : ReducedPair V a b q r) (hz : ∀ i ∈ B, q i = 0) :
    Column V (insert a B) a q := by
  refine ⟨h.first, by simp [h.qa], fun i hi hia ↦ ?_⟩
  exact hz i (hi.resolve_left hia)

/-- Oriented at b, an inverse column has only entries 0 or qᵢ on
the support of q. Every column meets the exclusive positions. -/
structure Aligned (V : Submodule ℝ (ι → ℝ)) (B : Set ι) (a b j : ι)
    (q g : ι → ℤ) : Prop where
  col : Column V (insert a B) j g
  zero : g a = 0
  one : g b = 1
  entry : ∀ i, q i ≠ 0 → g i = 0 ∨ g i = q i

theorem alignedColumn (h : ReducedPair V a b q r) (hV : UnitSpace V)
    (hB : CoordBasis V (insert a B)) (ha : a ∉ B) (hz : ∀ i ∈ B, q i = 0)
    (j : B) : ∃ g, Aligned V B a b j q g := by
  obtain ⟨f, hf, hj, hzero⟩ := hB.col j (.inr j.property)
  have hfa : f a = 0 := hzero a (.inl rfl) (fun e ↦ ha (e.symm ▸ j.property))
  obtain ⟨i, ⟨hqi, hri⟩, hfi⟩ := h.meets_exclusive hf hfa
  have hf' : Column V (insert a B) j f := ⟨hf, by simp [hj], hzero⟩
  have h₁ := abs_le.mp (hV.unit _ hf i)
  have h₂ := abs_le.mp (hV.unit _ h.first i)
  have orient : ∃ g, Column V (insert a B) j g ∧ g a = 0 ∧ g i = q i := by
    rcases (show f i = q i ∨ -(f i) = q i by omega) with e | e
    · exact ⟨f, hf', hfa, e⟩
    · exact ⟨-f, hf'.neg, by simp [hfa], e⟩
  obtain ⟨g, hg, hga, hgi⟩ := orient
  have hc := exchangeColumn hB.sep (h.first_column hz) hg h.qa hga hgi hqi
  have agree (l : ι) (hl : q l ≠ 0) : g l = 0 ∨ g l = q l := by
    have hq := abs_le.mp (hV.unit _ h.first l)
    have hg' := abs_le.mp (hV.unit _ hg.circ l)
    have hdiff := abs_le.mp (hV.unit _ hc l)
    rw [Pi.sub_apply] at hdiff
    omega
  refine ⟨g, hg, hga, ?_, agree⟩
  rcases agree b (by simp [h.qb]) with he | he
  · have hp : OppositePair V a b (q - g) r := ⟨hc, h.second,
      by simp [h.qa, hga], by simp [h.qb, he], h.ra, h.rb⟩
    have hh := h.minimal _ _ hp (show i ∈ support q ∪ support r from .inl hqi)
    exact ((hh.resolve_right (fun hr ↦ hr hri)) (by simp [hgi])).elim
  · exact he.trans h.qb

end ReducedPair
end GroupOptimization.TrimodularIP.Representatives
