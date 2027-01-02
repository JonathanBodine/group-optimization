import TrimodularIP.Representatives.Bipartite
import TrimodularIP.Representatives.ExchangeBounds

/-! # Integral exchange forms on the exterior projection -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F G' : ι → ι → ℤ} {G : Fin p → ι → ℤ}

def exchangeRow (I : Finset ι) (c : ι → Fin p) (a b : Fin p) (L : ι → ι) (j i : ι) : ℤ :=
  if i ∈ paired I c a b ∧ L i = j then side c a i else 0

def ExchangeForms (V : Submodule ℝ (ι → ℝ)) (I : Finset ι)
    (c : ι → Fin p) (a b : Fin p) (L : ι → ι) (F : ι → ι → ℤ) : Prop :=
  ∀ j, Realizes V I (exchangeRow I c a b L j) (F j)

theorem exchange_dot (I : Finset ι) (c : ι → Fin p) (a b : Fin p) (L : ι → ι)
    (j : ι) (q : ι → ℤ) :
    exchangeRow I c a b L j ⬝ᵥ q =
      ∑ i ∈ paired I c a b, if L i = j then side c a i * q i else 0 := by
  unfold dotProduct
  rw [← sum_subset (subset_univ (paired I c a b))
    (fun i _ hi ↦ by simp [exchangeRow, hi])]
  exact sum_congr rfl fun i hi ↦ by simp [exchangeRow, hi, ite_mul]

theorem exchange_diff (I : Finset ι) (c : ι → Fin p) (hab : a ≠ b) (L : ι → ι)
    (j : ι) (q : ι → ℤ) :
    exchangeRow I c a b L j ⬝ᵥ q =
      (∑ i ∈ part I c a, if L i = j then q i else 0) -
       ∑ i ∈ part I c b, if L i = j then q i else 0 := by
  have hd : Disjoint (part I c a) (part I c b) :=
    disjoint_left.mpr fun _ hi hj ↦ parts_ne hab hi hj rfl
  rw [exchange_dot, paired, sum_union hd, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun i hi ↦ by simp [side, (mem_filter.mp hi).2]
  · exact sum_congr rfl fun i hi ↦ by
      simp [side, (mem_filter.mp hi).2, hab.symm, apply_ite Neg.neg]

theorem Labels.descend (hl : Labels V I c a b L) (s : ColoringSetup V I p r)
    (hc : Valid V I c) (hab : a ≠ b) : ∃ F, ExchangeForms V I c a b L F := by
  have each (k : ι) : ∃ f, Realizes V I (exchangeRow I c a b L k) f := by
    apply s.descend
    intro q hq hn
    obtain ⟨i, hi, hqi, hzi⟩ := hc.unique hq hn a
    obtain ⟨j, hj, hqj, hzj⟩ := hc.unique hq hn b
    rw [exchange_diff I c hab, sum_eq_single_of_mem i hi (by
      intro l hl hne; simp [hzi l hl hne]), sum_eq_single_of_mem j hj (by
      intro l hl hne; simp [hzj l hl hne]), hl.edge hi hj hq hn hqi hqj, hqi, hqj, sub_self]
  exact Classical.skolem.mp each

theorem ExchangeForms.sum (hf : ExchangeForms V I c a b L F) (hab : a ≠ b)
    (hq : realVec q ∈ V) :
    ∑ j, F j ⬝ᵥ hide (I : Set ι) q = (∑ i ∈ part I c a, q i) - ∑ i ∈ part I c b, q i := by
  calc
    _ = ∑ j, exchangeRow I c a b L j ⬝ᵥ q :=
      sum_congr rfl fun j _ ↦ (hf j).eval hq
    _ = _ := by
      simp only [exchange_diff I c hab, sum_sub_distrib]
      rw [sum_comm, sum_comm (s := univ) (t := part I c b)]
      simp

theorem ExchangeForms.difference (hf : ExchangeForms V I c a b L F) (hab : a ≠ b)
    (s : ColoringSetup V I p r) (hg : ColorForms V I r c G)
    (hq : realVec q ∈ project V I) :
    G b ⬝ᵥ q - G a ⬝ᵥ q = (p : ℤ) * ∑ j, F j ⬝ᵥ q := by
  obtain ⟨v, hv, rfl⟩ := latticeLift s.unit hq
  rw [(hg b).eval hv, (hg a).eval hv, color_eval, color_eval, hf.sum hab hv]
  ring

end GroupOptimization.TrimodularIP.Representatives
