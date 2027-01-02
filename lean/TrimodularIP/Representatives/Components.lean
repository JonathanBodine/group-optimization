import TrimodularIP.Representatives.Splitting

/-!
# Connected components and forms in a TU kernel

This file treats the consequences of Lemma 2.1(e) needed for §4.
We use the common-circuit definition of a component and prove transitivity
by the splitting rule. The decomposition works with zero coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι : Type} [Fintype ι] {V W : Submodule ℝ (ι → ℝ)}
  {i j k : ι} {q r : ι → ℤ} {f g : (ι → ℝ) →ₗ[ℝ] ℝ}

/-- A linear property of circuits extends to every vector. -/
theorem fromCircuits (hV : UnitSpace V) (h : ∀ q, Circuit V q → realVec q ∈ W) :
    V ≤ W := by
  intro z hz
  obtain ⟨l, hl⟩ := decomposition hV.stable hz
  have aux (m : List (Term ι)) (hm : ∀ t ∈ m, t ∈ l) : total m ∈ W := by
    induction m with
    | nil => rw [total_nil]; exact W.zero_mem
    | cons t m ih =>
      rw [total_cons]
      exact W.add_mem (W.smul_mem t.weight (h _ (hl.terms t (hm _ List.mem_cons_self)).2.1))
        (ih fun u hu ↦ hm _ (List.mem_cons_of_mem _ hu))
  rw [← hl.sum]
  exact aux l fun _ h' ↦ h'

/-- The subgroup of integral vectors missed by a linear form. -/
def formKernel (f : (ι → ℝ) →ₗ[ℝ] ℝ) : AddSubgroup (ι → ℤ) where
  carrier := { q | f (realVec q) = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change f (realVec a) = 0 at ha
    change f (realVec b) = 0 at hb
    change f (realVec (a + b)) = 0
    rw [real_add, map_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change f (realVec a) = 0 at ha
    change f (realVec (-a)) = 0
    rw [show realVec (-a) = -realVec a by ext; simp, map_neg, ha, neg_zero]

theorem seesForm (hV : UnitSpace V) (hf : ∃ z ∈ V, f z ≠ 0) :
    ∃ q, Circuit V q ∧ f (realVec q) ≠ 0 := by
  by_contra! hn
  obtain ⟨z, hz, hnz⟩ := hf
  exact hnz (fromCircuits (W := LinearMap.ker f) hV hn hz)

/-- Lemma 2.1(e), splitting a circuit missed by a nonzero form. -/
theorem splitForm (hV : UnitSpace V) (hc : CircuitConnected V)
    (hf : ∃ z ∈ V, f z ≠ 0) (hq : Circuit V q) (h0 : f (realVec q) = 0) :
    ∃ u v, Circuit V u ∧ Circuit V v ∧ f (realVec u) ≠ 0 ∧ f (realVec v) ≠ 0 ∧
      q = u + v := by
  obtain ⟨r, hr, hn⟩ := seesForm hV hf
  exact connectedSplit (G := formKernel f) hV hc hq h0 hr hn

/-- Lemma 2.1(e), finding one circuit seeing two nonzero forms. -/
theorem bothForms (hV : UnitSpace V) (hc : CircuitConnected V)
    (hf : ∃ z ∈ V, f z ≠ 0) (hg : ∃ z ∈ V, g z ≠ 0) :
    ∃ q, Circuit V q ∧ f (realVec q) ≠ 0 ∧ g (realVec q) ≠ 0 := by
  obtain ⟨q, hq, hn⟩ := seesForm hV hf
  by_cases h : g (realVec q) = 0
  · obtain ⟨u, v, hu, hv, hu', hv', he⟩ := splitForm hV hc hg hq h
    by_cases h' : f (realVec u) = 0
    · exact ⟨v, hv, by simpa [he, real_add, h'] using hn, hv'⟩
    · exact ⟨u, hu, h', hu'⟩
  · exact ⟨q, hq, hn, h⟩

/-- Lemma 2.1(e), generation of the integral lattice. -/
theorem generatesForm (hV : UnitSpace V) (hc : CircuitConnected V)
    (hf : ∃ z ∈ V, f z ≠ 0) :
    lattice V = AddSubgroup.closure {q | Circuit V q ∧ f (realVec q) ≠ 0} := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).mpr (fun q hq ↦ hq.1.elementary.mem))
  intro z hz
  apply fromConformal hV hz
  intro q hq _
  by_cases h : f (realVec q) = 0
  · obtain ⟨u, v, hu, hv, hu', hv', he⟩ := splitForm hV hc hf hq h
    rw [he]
    exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨hu, hu'⟩)
      (AddSubgroup.subset_closure ⟨hv, hv'⟩)
  · exact AddSubgroup.subset_closure ⟨hq, h⟩

/-- The support of the component through i. It is empty for an inactive i. -/
def piece (V : Submodule ℝ (ι → ℝ)) (i : ι) : Set ι :=
  {j | ∃ q, Circuit V q ∧ q i ≠ 0 ∧ q j ≠ 0}

theorem piece_symm (h : j ∈ piece V i) : i ∈ piece V j := by
  obtain ⟨q, hq, hi, hj⟩ := h
  exact ⟨q, hq, hj, hi⟩

theorem piece_trans (hV : UnitSpace V) (h : j ∈ piece V i) (h' : k ∈ piece V j) :
    k ∈ piece V i := by
  obtain ⟨q, hq, hi, hj⟩ := h
  obtain ⟨r, hr, hj', hk⟩ := h'
  by_cases h : q k = 0
  · let f : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
    have zero : ∀ z, z ∈ formKernel f ↔ z k = 0 := by
      intro z
      change realVec z k = 0 ↔ _
      simp
    obtain ⟨u, v, hu, hv, hnu, hnv, he⟩ := splitMeeting hV hq hr ((zero _).mpr h)
      (fun h ↦ hk ((zero _).mp h)) hj hj'
    by_cases h' : u i = 0
    · exact ⟨v, hv, by simpa [he, h'] using hi, fun h ↦ hnv ((zero _).mpr h)⟩
    · exact ⟨u, hu, h', fun h ↦ hnu ((zero _).mpr h)⟩
  · exact ⟨q, hq, hi, h⟩

theorem piece_eq (hV : UnitSpace V) (h : j ∈ piece V i) : piece V i = piece V j :=
  Set.Subset.antisymm (fun _ hk ↦ piece_trans hV (piece_symm h) hk)
    (fun _ hk ↦ piece_trans hV h hk)

theorem piece_self (hV : UnitSpace V) (hi : ∃ z ∈ V, z i ≠ 0) : i ∈ piece V i := by
  obtain ⟨_, hz, hi'⟩ := hi
  obtain ⟨q, hq, _, hn⟩ := conformalAt hV.stable hz hi'
  exact ⟨q, hq, hn, hn⟩

theorem circuit_piece (hq : Circuit V q) (hi : q i ≠ 0) : support q ⊆ piece V i :=
  fun _ hj ↦ ⟨_, hq, hi, hj⟩

theorem connectedPiece (hV : UnitSpace V) (i : ι) :
    CircuitConnected (inside V (piece V i)) := by
  rintro j k ⟨x, hx, hj⟩ ⟨y, hy, hk⟩
  have hj' := (mem_inside.mp hx).2 hj
  have hk' := (mem_inside.mp hy).2 hk
  obtain ⟨q, hq, hjq, hkq⟩ := piece_trans hV (piece_symm hj') hk'
  refine ⟨q, circuit_restrict hq ?_, hjq, hkq⟩
  rw [piece_eq hV hj']
  exact circuit_piece hq hjq

/-- Taking an arbitrary union of whole components commutes with vector
restriction. This is the direct sum property, expressed with a padded
coordinate mask rather than a chosen order of the components. -/
theorem hide_components (hV : UnitSpace V) {S : Set ι}
    (hs : ∀ i ∈ S, piece V i ⊆ S) {x : ι → ℝ} (hx : x ∈ V) :
    hide S x ∈ V := by
  change x ∈ V.comap (forget S)
  apply fromCircuits hV _ hx
  intro q hq
  change hide S (realVec q) ∈ V
  by_cases h : ∃ i ∈ S, q i ≠ 0
  · obtain ⟨i, hi, hi'⟩ := h
    rw [hide_eq_zero.mpr (by simpa using (circuit_piece hq hi').trans (hs i hi))]
    exact V.zero_mem
  · push Not at h
    have he : hide S (realVec q) = realVec q := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi, h _ hi]
      · exact hide_of_notMem _ hi
    rw [he]
    exact hq.elementary.mem

theorem hide_piece (hV : UnitSpace V) (i : ι) {x : ι → ℝ} (hx : x ∈ V) :
    hide (piece V i) x ∈ V :=
  hide_components hV (fun _ hj _ hk ↦ piece_trans hV hj hk) hx

theorem isolate_piece (hV : UnitSpace V) (i : ι) {x : ι → ℝ} (hx : x ∈ V) :
    hide (piece V i)ᶜ x ∈ inside V (piece V i) := by
  refine mem_inside.mpr ⟨hide_components hV (S := (piece V i)ᶜ) (fun _ hj _ hk hi ↦
    hj (piece_trans hV hi (piece_symm hk))) hx, ?_⟩
  rw [hide_support]
  exact fun _ h ↦ not_not.mp h.2

end GroupOptimization.TrimodularIP.Representatives
