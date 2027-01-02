import TrimodularIP.Representatives.Exchanges

/-! # Lifting through prescribed survivor positions

Choose the surviving side of each component independently. Clearing every
other paired coordinate works in the original lattice by integer transfers.
The third color is unrestricted throughout.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {t : ι → ι} {ε v : ι → ℤ}

def Survivors (I : Finset ι) (c : ι → Fin p) (a b : Fin p)
    (L t : ι → ι) (ε : ι → ℤ) : Prop :=
  ∀ i ∈ paired I c a b, t (L i) ∈ paired I c a b ∧ L (t (L i)) = L i ∧
    side c a (t (L i)) = ε (L i)

def Sparse (I : Finset ι) (c : ι → Fin p) (a b : Fin p)
    (L t : ι → ι) (v : ι → ℤ) : Prop :=
  ∀ i ∈ paired I c a b, i ≠ t (L i) → v i = 0

theorem Labels.survivors (hl : Labels V I c a b L) (s : ColoringSetup V I p r)
    (hc : Valid V I c) (hab : a ≠ b) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∃ t, Survivors I c a b L t ε := by
  have pick (j : ι) : ∃ k, (∃ i ∈ paired I c a b, L i = j) →
      k ∈ paired I c a b ∧ L k = j ∧ side c a k = ε j := by
    by_cases h : ∃ i ∈ paired I c a b, L i = j
    · obtain ⟨i, hi, rfl⟩ := h
      obtain ⟨⟨u, hu, heu⟩, ⟨v, hv, hev⟩⟩ := hl.both s hc hi
      rcases hε (L i) with he | he
      · exact ⟨u, fun _ ↦ ⟨mem_union_left _ hu, heu, by simp [side, (mem_filter.mp hu).2, he]⟩⟩
      · exact ⟨v, fun _ ↦ ⟨mem_union_right _ hv, hev, by
          simp [side, (mem_filter.mp hv).2, hab.symm, he]⟩⟩
    exact ⟨j, fun he ↦ (h he).elim⟩
  choose t ht using pick
  exact ⟨t, fun i hi ↦ ht _ ⟨i, hi, rfl⟩⟩

theorem Labels.clear (hl : Labels V I c a b L) (hc : Valid V I c) (hab : a ≠ b)
    (ht : Survivors I c a b L t ε) (hv : realVec v ∈ V) :
    ∃ w : ι → ℤ, realVec w ∈ V ∧ hide (I : Set ι) w = hide (I : Set ι) v ∧
      Sparse I c a b L t w := by
  let P := paired I c a b
  let T := P.filter fun i ↦ i ≠ t (L i)
  have aux (J : Finset ι) (hj : J ⊆ T) :
      ∃ w : ι → ℤ, realVec w ∈ V ∧ hide (I : Set ι) w = hide (I : Set ι) v ∧
        ∀ i ∈ J, w i = 0 := by
    induction J using Finset.induction_on with
    | empty => exact ⟨v, hv, rfl, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨w, hw, he, hz⟩ := ih ((subset_insert i J).trans hj)
      obtain ⟨hip, hit⟩ := mem_filter.mp (hj (mem_insert_self i J))
      obtain ⟨_, ht', _⟩ := ht i hip
      obtain ⟨z, hm, hval⟩ := hl.transfer hc hab ht'.symm
      obtain ⟨hzm, hzs⟩ := mem_inside.mp hm
      let d := w i * side c a i
      refine ⟨w - d • z, ?_, ?_, ?_⟩
      · rw [real_sub, real_zsmul]
        exact V.sub_mem hw (V.smul_mem _ hzm)
      · have hd : hide (I : Set ι) (d • z) = 0 := by
          apply hide_eq_zero.mpr
          intro k hk
          apply hzs
          intro h
          exact hk (by simp [show z k = 0 by simpa using h])
        rw [hide_sub, hd, sub_zero, he]
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hval _ hip,
          ite_true, ite_eq_right hit, sub_zero, d, side]
        split <;> ring
      · obtain ⟨hkp, hkt⟩ := mem_filter.mp (hj (mem_insert_of_mem hk))
        have hne : k ≠ i := by rintro rfl; contradiction
        have hne' : k ≠ t (L i) := by
          intro h
          apply hkt
          rw [h, ht']
        simp [hz k hk, hval _ hkp, hne, hne']
  obtain ⟨w, hw, he, hz⟩ := aux T (by rfl)
  exact ⟨w, hw, he, fun i hi h ↦ hz i (mem_filter.mpr ⟨hi, h⟩)⟩

omit [Fintype ι] in
theorem Sparse.conforms (hs : Sparse I c a b L t v) (hc : Conforms (realVec q) (realVec v)) :
    Sparse I c a b L t q :=
  fun i hi he ↦ by simpa using (hc i).1 (by simp [hs i hi he])

theorem Sparse.value (hs : Sparse I c a b L t v) (ht : Survivors I c a b L t ε)
    (hi : i ∈ paired I c a b) :
    exchangeRow I c a b L (L i) ⬝ᵥ v = ε (L i) * v (t (L i)) := by
  obtain ⟨hm, he, he'⟩ := ht i hi
  rw [exchange_dot, sum_eq_single_of_mem (t (L i)) hm, ite_eq_left he, he']
  intro j hj hne
  split
  · rename_i eq
    rw [hs j hj (by rwa [eq]), mul_zero]
  · rfl

theorem no_label (hj : ¬∃ i ∈ paired I c a b, L i = j) (v : ι → ℤ) :
    exchangeRow I c a b L j ⬝ᵥ v = 0 := by
  rw [exchange_dot]
  exact sum_eq_zero fun i hi ↦ ite_eq_right fun h ↦ hj ⟨i, hi, h⟩

theorem Sparse.sum (hs : Sparse I c a b L t v) (ht : Survivors I c a b L t ε)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∑ i ∈ paired I c a b, v i = ∑ j, ε j * (exchangeRow I c a b L j ⬝ᵥ v) := by
  simp only [exchange_dot, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_eq_single_of_mem (L i) (mem_univ _), ite_eq_left rfl]
  · by_cases he : i = t (L i)
    · have hside : side c a i = ε (L i) := (congrArg (side c a) he).trans (ht i hi).2.2
      rcases hε (L i) with h|h <;> simp [hside, h]
    · simp [hs i hi he]
  · intro j _ hne
    simp [hne.symm]

end GroupOptimization.TrimodularIP.Representatives
