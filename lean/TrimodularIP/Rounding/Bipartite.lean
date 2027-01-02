import TrimodularIP.Rounding.Neighbors
import TrimodularIP.Rounding.IndependentSet
import TrimodularIP.Rounding.Rainbow

/-!
# Bipartite neighborhoods of cheap pair graphs (cor:neighbors)

The price comparison on a union of circuit supports uses binarity
of all nonnegative circuits, including any singleton on that face.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)} {X : κ → ι}
  {q : ι → ℤ} {π : (ι → ℝ) →ₗ[ℝ] ℝ}

namespace Marked

/-- The graph in Corollary 8.6. -/
def cheapGraph (V : Submodule ℝ (ι → ℝ)) (X : κ → ι) (π : (ι → ℝ) →ₗ[ℝ] ℝ) :=
  pairGraph V X (fun r ↦ π (realVec r) < 10^17)

/-- Every positive circuit on the support of an integral nonnegative
vector is dominated by that vector, hence also in price. -/
theorem price_on_support (hv : UnitSpace V) (hc : Price V π)
    {u : ι → ℤ} (hu : ConePoint V u)
    (hq : Circuit (inside V (support u)) q) (hp : 0 ≤ q) :
    π (realVec q) ≤ π (realVec u) := by
  have hs : support q ⊆ support u := by simpa using (mem_inside.mp hq.elementary.mem).2
  have hle : q ≤ u := by
    intro i
    have hi : 0 ≤ u i := hu.2 _
    rcases Marked.binary hv (circuit_inside hq) hp i with h | h
    · exact h.le.trans hi
    have hne : u i ≠ 0 := hs (show q i ≠ 0 by omega)
    exact h.le.trans (show 1 ≤ u i by omega)
  have hm := (hu.sub ⟨(circuit_inside hq).elementary.mem, hp⟩ hle)
  have h := hc _ hm.1 (fun i ↦ by simpa using hm.2 i)
  rw [show realVec (u - q) = realVec u - realVec q by ext; simp, map_sub] at h
  exact sub_nonneg.mp h

omit [Fintype ι] in
private theorem support_subset {v u : ι → ℤ} (hn : 0 ≤ v) (hle : v ≤ u) :
    support v ⊆ support u := by
  intro i hi
  have hi' : v i ≠ 0 := hi
  have hv : 0 ≤ v i := hn i
  exact (lt_of_lt_of_le (lt_of_le_of_ne hv hi'.symm) (hle i)).ne'

private theorem edge_inside {S : Set ι} {i j : κ} (hne : i ≠ j)
    {r : ι → ℤ} (hr : Circuit V r) (hp : 0 ≤ r)
    (hs : indices X r = {i,j}) (hu : support r ⊆ S) :
    (pairGraph (inside V S) X (fun _ ↦ True)).Adj i j :=
  ⟨hne, r, circuit_restrict hr hu, hp, hs, trivial⟩

/-- A cheap triple in a single neighborhood would restrict to a
singleton-free support face with a forbidden triple of neighbors. -/
theorem triple_price (hclique : NoFourMarkClique) (hv : UnitSpace V)
    (h : Marked.Bounded V X) (hc : Price V π)
    (h1 : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card = 1 → 10^30 ≤ π (realVec q))
    (i : κ) (hq : Circuit V q) (hp : 0 ≤ q) (h3 : (indices X q).card = 3)
    (hn : ∀ j ∈ indices X q, (cheapGraph V X π).Adj i j) :
    10^25 ≤ π (realVec q) := by
  by_contra! hcheap
  obtain ⟨a, b, d, _, _, _, hs⟩ := card_eq_three.mp h3
  obtain ⟨hia, r, hr, hrp, hrs, hrc⟩ := hn a (by simp [hs])
  obtain ⟨hib, s, ht, htp, hts, htc⟩ := hn b (by simp [hs])
  obtain ⟨hid, t, hu, hup, hus, huc⟩ := hn d (by simp [hs])
  let w := q + r + s + t
  have hw : ConePoint V w :=
    (((show ConePoint V q from ⟨hq.elementary.mem, hp⟩).add
      ⟨hr.elementary.mem, hrp⟩).add ⟨ht.elementary.mem, htp⟩).add ⟨hu.elementary.mem, hup⟩
  have hwc : π (realVec w) < 10^30 := by
    rw [show realVec w = realVec q + realVec r + realVec s + realVec t by ext; simp [w],
      map_add, map_add, map_add]
    linarith
  have hex (u) (hcu : Circuit (inside V (support w)) u) (hpu : 0 ≤ u) :
      (indices X u).card ≠ 1 := fun he ↦
    hwc.not_ge ((h1 u (circuit_inside hcu) hpu he).trans (price_on_support hv hc hw hcu hpu))
  have hq' : Circuit (inside V (support w)) q :=
    circuit_restrict hq (support_subset hp (le_add_of_nonneg_right hrp |>.trans
      (le_add_of_nonneg_right htp) |>.trans (le_add_of_nonneg_right hup)))
  apply noTripleOfNeighbors hclique (unit_inside hv _) (h.restrict _) hex hq' hp h3 i
  intro j hj
  rw [hs] at hj
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact edge_inside hia hr hrp hrs (support_subset hrp (le_add_of_nonneg_left hp |>.trans
      (le_add_of_nonneg_right htp) |>.trans (le_add_of_nonneg_right hup)))
  · exact edge_inside hib ht htp hts (support_subset htp
      ((le_add_of_nonneg_left (add_nonneg hp hrp)).trans (le_add_of_nonneg_right hup)))
  · exact edge_inside hid hu hup hus (support_subset hup
      (le_add_of_nonneg_left (add_nonneg (add_nonneg hp hrp) htp)))

/-- Apply the rainbow statement on the face fixing all marks outside
J to zero. The color function keeps the full original domain. -/
theorem rainbow_on_subset (hr : RainbowLemma) (hv : UnitSpace V)
    (h : Marked.Bounded V X) (hc : Price V π) {p : ℕ} (hp : p = 2 ∨ p = 3)
    (J : Set κ)
    (hcost : ∀ q, Circuit V q → 0 ≤ q → (indices X q : Set κ) ⊆ J →
      ¬ p ∣ (indices X q).card → 1 ≤ π (realVec q)) :
    ∃ color : κ → Fin p, ∀ q, Circuit V q → 0 ≤ q → (indices X q : Set κ) ⊆ J →
      (indices X q).card = p → π (realVec q) < delta →
      ∀ j, ∃ i ∈ indices X q, color i = j := by
  obtain ⟨color, hcolor⟩ := hr (unit_inside hv (allowed X J)) (h.restrict _) (hc.restrict _) hp
    (fun q hq hn ↦ hcost q (circuit_allowed.mp hq).1 hn (circuit_allowed.mp hq).2)
  exact ⟨color, fun q hq hn hs ↦ hcolor q (circuit_allowed.mpr ⟨hq, hs⟩) hn⟩

end Marked

/-- **Bipartite neighborhoods** (cor:neighbors), using Lemmas 5.4 and 8.4. -/
theorem bipartiteNeighborhoods (hclique : NoFourMarkClique) (hswitch : ColoringSwitchMarks)
    (hv : UnitSpace V) (h : Marked.Bounded V X) (hc : Price V π)
    (h1 : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card = 1 → 10^30 ≤ π (realVec q)) :
    LocallyBipartite (cheapGraph V X π) := by
  intro i
  let J := {j | (cheapGraph V X π).Adj i j}
  let c := ((1 : ℝ) / 10^25) • π
  have hcost (q) (hq : Circuit V q) (hp : 0 ≤ q) (hs : (indices X q : Set κ) ⊆ J)
      (hodd : ¬ 2 ∣ (indices X q).card) : 1 ≤ c (realVec q) := by
    have h3 := h.card_le hv hq hp
    change 1 ≤ (1 : ℝ) / 10^25 * π (realVec q)
    rcases (show (indices X q).card = 1 ∨ (indices X q).card = 3 by omega) with he | he
    · linarith [h1 q hq hp he]
    · linarith [triple_price hclique hv h hc h1 i hq hp he (fun j hj ↦ hs hj)]
  have hcp : Price V c := hc.scale (by norm_num)
  obtain ⟨color, hcolor⟩ := rainbow_on_subset (rainbowColoring hswitch) hv h hcp (Or.inl rfl) J hcost
  refine ⟨fun j ↦ decide (color j = 0), ?_⟩
  rintro a b ha hb ⟨hab, r, hq, hp, hs, hπ⟩
  have hsub : (indices X r : Set κ) ⊆ J := by
    intro j hj
    rw [hs] at hj
    simp only [mem_coe, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption
  have htwo : (indices X r).card = 2 := by rw [hs, card_pair hab]
  have hδ : c (realVec r) < delta := by
    change (1 : ℝ) / 10^25 * π (realVec r) < 1 / 10^7
    linarith
  have hall := hcolor r hq hp hsub htwo hδ
  obtain ⟨j, hj, hj0⟩ := hall 0
  obtain ⟨k, hk, hk1⟩ := hall 1
  rw [hs] at hj hk
  simp only [mem_insert, mem_singleton] at hj hk
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp_all

end GroupOptimization.TrimodularIP
