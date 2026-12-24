import TrimodularIP.Representatives.Numerical

/-! # Simultaneous component interchanges

A switch is the same permutation on all positions of any one positive
internal circuit. It preserves every third color and reverses precisely
the selected component rows.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {G : Fin p → ι → ℤ} {d : Fin p} {S : Set ι}
  {σ : ι → ℤ}

def swapIf (a b : Fin p) (z : ℤ) : Equiv.Perm (Fin p) :=
  if z = -1 then Equiv.swap a b else Equiv.refl _

def switched (c : ι → Fin p) (a b : Fin p) (L : ι → ι) (σ : ι → ℤ) : ι → Fin p :=
  fun i ↦ swapIf a b (σ (L i)) (c i)

theorem swapIf.fixed (hda : d ≠ a) (hdb : d ≠ b) (z : ℤ) : swapIf a b z d = d := by
  unfold swapIf
  split
  · exact Equiv.swap_apply_of_ne_of_ne hda hdb
  · rfl

omit [Fintype ι] in
theorem third_part (I : Finset ι) (c : ι → Fin p) (hda : d ≠ a) (hdb : d ≠ b)
    (L : ι → ι) (σ : ι → ℤ) : part I (switched c a b L σ) d = part I c d := by
  ext i
  rw [part, part, mem_filter, mem_filter, switched]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ (swapIf a b (σ (L i))).injective
    (h.trans (swapIf.fixed hda hdb _).symm), fun h ↦ by rw [h, swapIf.fixed hda hdb]⟩

omit [Fintype ι] in
theorem third_row (I : Finset ι) (r : ι → ℤ) (c : ι → Fin p) (hda : d ≠ a) (hdb : d ≠ b)
    (L : ι → ι) (σ : ι → ℤ) :
    colorRow I r (switched c a b L σ) d = colorRow I r c d := by
  rw [colorRow, third_part I c hda hdb, colorRow]

theorem Labels.switch_valid (hl : Labels V I c a b L) (hc : Valid V I c) (σ : ι → ℤ) :
    Valid V I (switched c a b L σ) := by
  intro q hq hn d
  obtain ⟨i, hi, hqi, hzi⟩ := hc.unique hq hn a
  obtain ⟨j, hj, hqj, hzj⟩ := hc.unique hq hn b
  let e := swapIf a b (σ (L i))
  have same (k : ι) (hk : k ∈ I) (hnz : q k ≠ 0) : switched c a b L σ k = e (c k) := by
    by_cases hka : c k = a
    · have he : k = i := by
        by_contra hne
        exact hnz (hzi k (mem_filter.mpr ⟨hk, hka⟩) hne)
      subst k; rfl
    by_cases hkb : c k = b
    · have he : k = j := by
        by_contra hne
        exact hnz (hzj k (mem_filter.mpr ⟨hk, hkb⟩) hne)
      subst k
      rw [switched, ← hl.edge hi hj hq hn hqi hqj]
    rw [switched, swapIf.fixed hka hkb]
    exact (swapIf.fixed hka hkb _).symm
  rw [← hc q hq hn (e.symm d), part, part, sum_filter, sum_filter]
  refine sum_congr rfl fun k hk ↦ ?_
  by_cases h : q k = 0
  · simp [h]
  simp only [same k hk h, ← e.eq_symm_apply]

omit [Fintype ι] in
theorem switched_paired (I : Finset ι) (c : ι → Fin p) (a b : Fin p) (L : ι → ι)
    (σ : ι → ℤ) : paired I (switched c a b L σ) a b = paired I c a b := by
  ext i
  rw [paired, paired, mem_union, mem_union, part, part, part, part, mem_filter, mem_filter, mem_filter, mem_filter]
  by_cases hia : c i = a
  · by_cases h : σ (L i) = -1 <;> simp [switched, swapIf, hia, h]; tauto
  by_cases hib : c i = b
  · by_cases h : σ (L i) = -1 <;> simp [switched, swapIf, hib, h]; tauto
  simp [switched, swapIf.fixed hia hib]

omit [Fintype ι] in
theorem switched_exchange (I : Finset ι) (c : ι → Fin p) (hab : a ≠ b) (L : ι → ι)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (j : ι) :
    exchangeRow I (switched c a b L σ) a b L j = σ j • exchangeRow I c a b L j := by
  ext i
  rw [exchangeRow, switched_paired, Pi.smul_apply, smul_eq_mul, exchangeRow]
  by_cases h : i ∈ paired I c a b ∧ L i = j
  · rw [ite_eq_left h, ite_eq_left h, side, switched, h.2]
    rcases hσ j with he | he
    · simp [he, swapIf, side]
    · rcases mem_union.mp h.1 with hi | hi <;>
        simp [he, swapIf, side, (mem_filter.mp hi).2, hab.symm]
  · simp [h]

theorem ExchangeForms.switch (hf : ExchangeForms V I c a b L F) (hab : a ≠ b)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    ExchangeForms V I (switched c a b L σ) a b L (fun j ↦ σ j • F j) := by
  intro j
  rw [switched_exchange I c hab L hσ]
  refine ⟨fun i hi ↦ by simp [(hf j).exterior i hi], fun x hx ↦ ?_⟩
  rw [real_zsmul, real_zsmul, smul_dotProduct, smul_dotProduct, (hf j).eq x hx]

theorem Labels.switch_pair (hl : Labels V I c a b L) (σ : ι → ℤ)
    (hi : i ∈ part I c a) (hj : j ∈ part I c b)
    (hq : Circuit (inside V I) q) (hn : 0 ≤ q) (hqi : q i = 1) (hqj : q j = 1) :
    let c' := switched c a b L σ
    (i ∈ part I c' a ∧ j ∈ part I c' b) ∨ (j ∈ part I c' a ∧ i ∈ part I c' b) := by
  have he := hl.edge hi hj hq hn hqi hqj
  obtain ⟨hi, ei⟩ := mem_filter.mp hi
  obtain ⟨hj, ej⟩ := mem_filter.mp hj
  by_cases h : σ (L j) = -1
  · right
    exact ⟨mem_filter.mpr ⟨hj, by simp [switched, swapIf, ej, h]⟩,
      mem_filter.mpr ⟨hi, by simp [switched, swapIf, ei, he, h]⟩⟩
  · left
    exact ⟨mem_filter.mpr ⟨hi, by simp [switched, swapIf, ei, he, h]⟩,
      mem_filter.mpr ⟨hj, by simp [switched, swapIf, ej, h]⟩⟩

theorem Labels.switch (hl : Labels V I c a b L) (hc : Valid V I c) (σ : ι → ℤ) :
    Labels V I (switched c a b L σ) a b L := by
  have hc' := hl.switch_valid hc σ
  have uniq {u v : ι} {d : Fin p} {q : ι → ℤ} (hq : Circuit (inside V I) q) (hn : 0 ≤ q)
      (hu : u ∈ part I (switched c a b L σ) d) (hv : v ∈ part I (switched c a b L σ) d)
      (hu' : q u = 1) (hv' : q v = 1) : v = u := by
    by_contra h
    exact one_ne_zero (hv'.symm.trans (hc'.hit hq hn hu hu' v hv h))
  intro i j
  constructor
  · intro h
    replace h := (hl i j).mp h
    induction h with
    | rel i j h =>
      obtain ⟨hi, hj, q, hq, hn, hqi, hqj⟩ := h
      rcases hl.switch_pair σ hi hj hq hn hqi hqj with h' | h'
      · exact .rel _ _ ⟨h'.1, h'.2, q, hq, hn, hqi, hqj⟩
      · exact .symm _ _ (.rel _ _ ⟨h'.1, h'.2, q, hq, hn, hqj, hqi⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    induction h with
    | rel i j h =>
      obtain ⟨hi, hj, q, hq, hn, hqi, hqj⟩ := h
      obtain ⟨u, hu, hqu, _⟩ := hc.unique hq hn a
      obtain ⟨v, hv, hqv, _⟩ := hc.unique hq hn b
      have he := hl.edge hu hv hq hn hqu hqv
      rcases hl.switch_pair σ hu hv hq hn hqu hqv with h' | h'
      · rwa [uniq hq hn h'.1 hi hqu hqi, uniq hq hn h'.2 hj hqv hqj]
      · rw [uniq hq hn h'.1 hi hqv hqi, uniq hq hn h'.2 hj hqu hqj, he]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end GroupOptimization.TrimodularIP.Representatives
