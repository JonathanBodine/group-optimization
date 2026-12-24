import TrimodularIP.Representatives.ExchangeLift

/-! # Mark bounds and parity for the exchange graph, Lemma 4.3(c) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {G : Fin p → ι → ℤ} {d : Fin p} {S : Set ι}

omit [Fintype ι] in
theorem paired_two (hp : p = 2) (hab : a ≠ b) (I : Finset ι) (c : ι → Fin p) :
    paired I c a b = I := by
  have hu : ({a,b} : Finset (Fin p)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hab, card_univ, Fintype.card_fin, hp])
  ext i
  have hh : c i = a ∨ c i = b := by
    simpa using (show c i ∈ ({a,b} : Finset (Fin p)) by rw [hu]; exact mem_univ _)
  simp only [paired, part, mem_union, mem_filter]
  tauto

omit [Fintype ι] in
theorem sum_three {A : Type} [AddCommMonoid A] (hp : p = 3)
    (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (f : Fin p → A) :
    ∑ i, f i = f d + (f a + f b) := by
  have hu : ({d,a,b} : Finset (Fin p)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [hda, hdb, hab, hp])
  rw [← hu, sum_insert (by simp [hda, hdb]), sum_pair hab]

omit [Fintype ι] in
theorem sum_paired_three (hp : p = 3) (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (I : Finset ι) (c : ι → Fin p) (v : ι → ℤ) :
    ∑ i ∈ I, v i = (∑ i ∈ part I c d, v i) + ∑ i ∈ paired I c a b, v i := by
  have hd : Disjoint (part I c a) (part I c b) :=
    disjoint_left.mpr fun _ hi hj ↦ parts_ne hab hi hj rfl
  rw [← sum_parts I c v, sum_three hp hab hda hdb, paired, sum_union hd]

namespace Labels

variable (hl : Labels V I c a b L) (s : ColoringSetup V I p r) (hc : Valid V I c)
  (hab : a ≠ b) (hf : ExchangeForms V I c a b L F)
include hl s hc hab hf

theorem marks_two (hp : p = 2)
    (hq : Circuit (graph (project V I) F) (graphVec F q)) :
    |r ⬝ᵥ q| + markCount F q ≤ 3 := by
  have aux (e : ℤ) (he : e = 1 ∨ e = -1) : |e * markCount F q + r ⬝ᵥ q| ≤ 3 := by
    obtain ⟨v, hv, heq, hm⟩ := hl.extreme s hc hab hf hq he
    rw [paired_two hp hab] at hm
    have hb := s.bound _ hv
    rw [gain, add_dotProduct, indicator_dot, hm,
      ← dot_hide (k := r) (S := (I : Set ι)) s.exterior v, heq] at hb
    exact hb
  have h1 := abs_le.mp (aux 1 (.inl rfl))
  have h2 := abs_le.mp (aux (-1) (.inr rfl))
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> omega

theorem parity_two (hg : ColorForms V I r c G) (hp : p = 2) (hr : r ⬝ᵥ q = 0)
    (hq : Circuit (graph (project V I) F) (graphVec F q)) (d : Fin p) :
    markCount F q ≡ G d ⬝ᵥ q [ZMOD 2] := by
  obtain ⟨v, hv, heq, hm⟩ := hl.extreme s hc hab hf hq (.inl rfl)
  have he := hg.congr d _ hv.elementary.mem
  rw [paired_two hp hab, one_mul] at hm
  rw [heq, gain, add_dotProduct, indicator_dot, hm,
    ← dot_hide (k := r) (S := (I : Set ι)) s.exterior v, heq, hr, add_zero] at he
  simpa [hp] using he.symm

theorem marks_three (hg : ColorForms V I r c G)
    (hp : p = 3) (hda : d ≠ a) (hdb : d ≠ b) (hr : r ⬝ᵥ q = 0)
    (hq : Circuit (graph (project V I) F) (graphVec F q)) :
    3 * markCount F q + |G d ⬝ᵥ q| ≤ 6 ∧ G d ⬝ᵥ q ≡ markCount F q [ZMOD 2] := by
  have aux (e : ℤ) (he : e = 1 ∨ e = -1) :
      ∃ C : ℤ, |C + e * markCount F q| ≤ 3 ∧ G d ⬝ᵥ q = e * markCount F q - 2 * C := by
    obtain ⟨v, hv, heq, hm⟩ := hl.extreme s hc hab hf hq he
    have hg' := (hg d).eval hv.elementary.mem
    have hb := s.bound _ hv
    rw [heq, color_eval] at hg'
    rw [gain, add_dotProduct, indicator_dot, sum_paired_three hp hab hda hdb, hm,
      ← dot_hide (k := r) (S := (I : Set ι)) s.exterior v, heq, hr, add_zero] at hb hg'
    refine ⟨_, hb, ?_⟩
    have hp' : (p : ℤ) = 3 := by omega
    rw [hp'] at hg'
    omega
  obtain ⟨u, hu, heu⟩ := aux 1 (.inl rfl)
  obtain ⟨v, hv, hev⟩ := aux (-1) (.inr rfl)
  rw [abs_le] at hu hv
  rw [← le_sub_iff_add_le', abs_le, Int.modEq_iff_dvd]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- On any restriction avoiding the exterior row, a color row and the
exchange rows satisfy the hypotheses used by the sign-ratio argument. -/
theorem control (hg : ColorForms V I r c G)
    (hd : p = 3 → d ≠ a ∧ d ≠ b)
    (hr : ∀ q, realVec q ∈ inside (project V I) S → r ⬝ᵥ q = 0) :
    ExchangeControl (inside (project V I) S) F p (G d) := by
  refine ⟨s.modulus, unit_graph_inside (hl.graphUnit s hc hab hf) _, ?_, ?_⟩
  · intro hp q hq
    have hq' := baseCircuit F (circuit_inside hq)
    have hm := hl.marks_two s hc hab hf hp hq'
    rw [hr _ hq.elementary.mem, abs_zero, zero_add] at hm
    exact ⟨hm, hl.parity_two s hc hab hf hg hp (hr _ hq.elementary.mem) hq' d⟩
  · intro hp q hq
    exact ⟨s.color_bound hc (hg d) (circuit_inside hq),
      hl.marks_three s hc hab hf hg hp (hd hp).1 (hd hp).2 (hr _ hq.elementary.mem)
        (baseCircuit F (circuit_inside hq))⟩

end Labels

end GroupOptimization.TrimodularIP.Representatives
