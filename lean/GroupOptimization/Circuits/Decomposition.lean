module

public import GroupOptimization.Circuits.Rational
public import GroupOptimization.Circuits.Orthant

/-!
# The dimension bound in conformal decomposition

Paper II, Lemma 2.2. Each subtraction passes to a strictly smaller
subspace. A pivot records a coordinate where the tail sum vanishes.
This extra property will force integer multiplicities for TU kernels.
-/

@[expose] public section

namespace GroupOptimization.Circuits

open Function Module

variable {ι : Type} {U : Submodule ℝ (ι → ℝ)} {x : ι → ℝ}

/-- Intersect the subspace with one coordinate hyperplane. -/
def slice (U : Submodule ℝ (ι → ℝ)) (i : ι) : Submodule ℝ (ι → ℝ) :=
  U ⊓ LinearMap.ker (LinearMap.proj i)

theorem mem_slice {i : ι} : x ∈ slice U i ↔ x ∈ U ∧ x i = 0 := Iff.rfl

theorem Stable.slice_stable (hu : Stable U) (i : ι) : Stable (slice U i) := by
  intro z hz f
  obtain ⟨hm, h0⟩ := mem_slice.mp hz
  exact mem_slice.mpr ⟨hu z hm f, by simp [specialize, h0]⟩

theorem slice_lt {i : ι} (hx : x ∈ U) (hi : x i ≠ 0) : slice U i < U :=
  lt_of_le_not_ge inf_le_left fun h ↦ hi ((mem_slice.mp (h hx)).2)

theorem Circuit.of_slice [Fintype ι] {g : ι → ℤ} {i : ι} (hg : Circuit (slice U i) g) :
    Circuit U g := by
  obtain ⟨hm, hz⟩ := mem_slice.mp hg.elementary.mem
  refine ⟨⟨hg.elementary.ne, hm, ?_⟩, hg.primitive⟩
  intro y hy hn hs
  exact hg.elementary.minimal y (mem_slice.mpr ⟨hy, by
    by_contra hi
    exact hs hi hz⟩) hn hs

/-- One weighted integral direction. -/
structure Term (ι : Type) where
  weight : ℝ
  dir : ι → ℤ

def Term.value (t : Term ι) : ι → ℝ := t.weight • realVec t.dir

def total (l : List (Term ι)) := (l.map Term.value).sum

@[simp] theorem total_nil : total ([] : List (Term ι)) = 0 := rfl

@[simp] theorem total_cons (t : Term ι) (l : List (Term ι)) :
    total (t :: l) = t.value + total l := by simp [total]

/-- Each term uses a coordinate that is already settled after that term. -/
def Pivots : List (Term ι) → Prop
  | [] => True
  | t :: l => (∃ i, t.dir i ≠ 0 ∧ total l i = 0) ∧ Pivots l

structure Decomposes [Fintype ι] (U : Submodule ℝ (ι → ℝ)) (x : ι → ℝ)
    (l : List (Term ι)) : Prop where
  sum : total l = x
  bound : l.length ≤ finrank ℝ U
  terms : ∀ t ∈ l, 0 < t.weight ∧ Circuit U t.dir ∧ Conforms (realVec t.dir) x
  pivots : Pivots l

theorem Decomposes.conforms [Fintype ι] {l : List (Term ι)} (h : Decomposes U x l)
    {t : Term ι} (ht : t ∈ l) : Conforms t.value x :=
  (h.terms t ht).2.2.scale (h.terms t ht).1.le

theorem peel [Fintype ι] (h : Stable U) (hx : x ∈ U) (hne : x ≠ 0) :
    ∃ (t : Term ι) (i : ι), 0 < t.weight ∧ Circuit U t.dir ∧
      Conforms (realVec t.dir) x ∧ t.dir i ≠ 0 ∧ x i ≠ 0 ∧
      x - t.value ∈ slice U i ∧ Conforms (x - t.value) x := by
  obtain ⟨y, hy, hc⟩ := elementary_in_orthant hx hne
  obtain ⟨g, hg, a, ha, he⟩ := hy.generator h
  have cg : Conforms (realVec g) x := he.symm ▸ hc.scale ha.le
  obtain ⟨j, hj⟩ := exists_coord hg.elementary.ne
  obtain ⟨b, i, hb, hi, hz, hrest⟩ := boundary cg.subset ⟨j, cg.strict hj⟩
  exact ⟨⟨b,g⟩, i, hb, hg, cg, by simpa using hi, cg.subset hi,
    mem_slice.mpr ⟨U.sub_mem hx (U.smul_mem b hg.elementary.mem), sub_eq_zero.mpr hz⟩, hrest⟩

theorem decomposition [Fintype ι] {U : Submodule ℝ (ι → ℝ)} {x : ι → ℝ}
    (h : Stable U) (hx : x ∈ U) :
    ∃ l, Decomposes U x l := by
  by_cases hz : x = 0
  · subst x
    exact ⟨[], ⟨rfl, Nat.zero_le _, by simp, trivial⟩⟩
  obtain ⟨t, i, ht, hg, hc, hi, hxi, hsl, hrest⟩ := peel h hx hz
  have dim := Submodule.finrank_lt_finrank_of_lt (slice_lt hx hxi)
  obtain ⟨l, hl⟩ := decomposition (h.slice_stable i) hsl
  refine ⟨t :: l, ?_, ?_, ?_, ?_⟩
  · rw [total_cons, hl.sum, add_sub_cancel]
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt hl.bound dim)
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨ht, hg, hc⟩
    obtain ⟨hw, hg', hc'⟩ := hl.terms u hu
    exact ⟨hw, hg'.of_slice, hc'.trans hrest⟩
  · exact ⟨⟨i, hi, by rw [hl.sum]; exact (mem_slice.mp hsl).2⟩, hl.pivots⟩
termination_by finrank ℝ U

end GroupOptimization.Circuits
