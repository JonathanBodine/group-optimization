import TrimodularIP.Rounding.Bipartite
import TrimodularIP.Rounding.ByDegree

/-!
# Color-class selection for marked circuits (lem:color-select)

An arbitrary finite type indexes the entries, so repetitions of both
the entries themselves and their designated marks are allowed. The
bound has constant 1/48, including lists of length one.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type}

theorem LocallyBipartite.comap {G : SimpleGraph κ} (h : LocallyBipartite G) (f : τ → κ) :
    LocallyBipartite (G.comap f) := by
  intro i
  obtain ⟨color, hcolor⟩ := h (f i)
  exact ⟨color ∘ f, fun x y ↦ hcolor (f x) (f y)⟩

namespace Marked

theorem indep_image {G : SimpleGraph κ} {f : τ → κ} {S : Finset τ}
    (h : (G.comap f).IsIndepSet (S : Set τ)) :
    G.IsIndepSet ((S.image f : Finset κ) : Set κ) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact h hx hy (fun hxy ↦ hab (congrArg f hxy))

/-- The largest color class contains at least one third of the entries. -/
theorem third (S : Finset τ) (color : τ → Fin 3) :
    ∃ A ⊆ S, (S.card : ℝ) ≤ 3 * A.card ∧ ∃ j, ∀ i ∈ A, color i = j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := univ) (f := color) (b := (S.card : ℝ) / 3)
    (fun _ _ ↦ mem_univ _) univ_nonempty (by simp; linarith)
  exact ⟨_, filter_subset _ _, by linarith, j, fun _ hi ↦ (mem_filter.mp hi).2⟩

/-- Price threshold below which the three-mark circuits must be rainbow. -/
def eta : ℝ := 1 / 10^20

variable [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)} {X : κ → ι}
  {c : (ι → ℝ) →ₗ[ℝ] ℝ}

/-- Independent mark sets exclude every cheap two-mark circuit. -/
theorem pair_price {J : Finset κ}
    (hi : (cheapGraph V X ((10 : ℝ)^30 • c)).IsIndepSet (J : Set κ))
    {q : ι → ℤ} (hq : Circuit V q) (hp : 0 ≤ q) (hs : (indices X q : Set κ) ⊆ J)
    (h2 : (indices X q).card = 2) : 1 / 10^13 ≤ c (realVec q) := by
  by_contra! hcheap
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp h2
  have ha := hs (show a ∈ indices X q by simp [he])
  have hb := hs (show b ∈ indices X q by simp [he])
  apply hi ha hb hab
  exact ⟨hab, q, hq, hp, he, show (10 : ℝ)^30 * c (realVec q) < 10^17 by linarith⟩

/-- On an independent mark set, a suitable three-coloring makes
every nonempty monochromatic circuit expensive. -/
theorem expensive_class (hr : RainbowLemma) (hv : UnitSpace V)
    (h : Marked.Bounded V X) (hc : Price V c)
    (h1 : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card = 1 → 1 < c (realVec q))
    {J : Finset κ} (hi : (cheapGraph V X ((10 : ℝ)^30 • c)).IsIndepSet (J : Set κ)) :
    ∃ color : κ → Fin 3, ∀ q, Circuit V q → 0 ≤ q → (indices X q : Set κ) ⊆ J →
      (indices X q).Nonempty → (∃ j, ∀ i ∈ indices X q, color i = j) → eta ≤ c (realVec q) := by
  let c' := (10 : ℝ)^13 • c
  have hcost (q) (hq : Circuit V q) (hp : 0 ≤ q) (hs : (indices X q : Set κ) ⊆ J)
      (hnd : ¬ 3 ∣ (indices X q).card) : 1 ≤ c' (realVec q) := by
    change 1 ≤ (10 : ℝ)^13 * c (realVec q)
    have h3 := h.card_le hv hq hp
    rcases (show (indices X q).card = 1 ∨ (indices X q).card = 2 by omega) with he | he
    · linarith [h1 q hq hp he]
    · linarith [pair_price hi hq hp hs he]
  have hcp : Price V c' := hc.scale (by positivity)
  obtain ⟨color, hcolor⟩ := rainbow_on_subset hr hv h hcp (Or.inr rfl) J hcost
  refine ⟨color, ?_⟩
  rintro q hq hp hs hn ⟨j, hj⟩
  have h3 := h.card_le hv hq hp
  have hpos := card_pos.mpr hn
  by_contra! hcheap
  unfold eta at hcheap
  have he : (indices X q).card = 3 := by
    by_contra he
    have hlow : 1 ≤ (10 : ℝ)^13 * c (realVec q) := hcost q hq hp hs (by omega)
    linarith
  have hδ : c' (realVec q) < delta := by
    change (10 : ℝ)^13 * c (realVec q) < 1 / 10^7
    linarith
  obtain ⟨a, ha, ha0⟩ := hcolor q hq hp hs he hδ 0
  obtain ⟨b, hb, hb1⟩ := hcolor q hq hp hs he hδ 1
  have : (0 : Fin 3) = 1 := ha0.symm.trans ((hj _ ha).trans ((hj _ hb).symm.trans hb1))
  contradiction

end Marked

variable [Fintype ι] [Fintype κ] [Fintype τ] [Nonempty τ]
  {V : Submodule ℝ (ι → ℝ)} {X : κ → ι} {c : (ι → ℝ) →ₗ[ℝ] ℝ}

/-- **Color-class selection for marked circuits** (lem:color-select),
using Lemmas 5.4 and 8.4. The selected marks J are exactly the image
of the selected entries A. -/
theorem colorClassSelection (hclique : NoFourMarkClique) (hswitch : ColoringSwitchMarks)
    (hv : UnitSpace V) (h : Marked.Bounded V X) (hc : Price V c)
    (h1 : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card = 1 → 1 < c (realVec q))
    (f : τ → κ) :
    ∃ (A : Finset τ) (J : Finset κ), A.Nonempty ∧ J = A.image f ∧
      Real.sqrt ((Fintype.card τ : ℝ) * Real.log (2 * Fintype.card τ)) ≤ 48 * A.card ∧
      (∀ q, Circuit V q → 0 ≤ q → (indices X q : Set κ) ⊆ J →
        (indices X q).card = 2 → 1 / 10^13 ≤ c (realVec q)) ∧
      (∀ q, Circuit V q → 0 ≤ q → (indices X q : Set κ) ⊆ J →
        (indices X q).Nonempty → eta ≤ c (realVec q)) := by
  have hπ : Price V ((10 : ℝ)^30 • c) := hc.scale (by positivity)
  have hb := bipartiteNeighborhoods hclique hswitch hv h hπ
    (fun q hq hp he ↦ show 10^30 ≤ (10 : ℝ)^30 * c (realVec q) by
      linarith [h1 q hq hp he])
  obtain ⟨S, hs, hne, hsize⟩ := independentSetViaDegree _ (hb.comap f)
  have hi := indep_image (G := cheapGraph V X ((10 : ℝ)^30 • c)) (f := f) hs
  obtain ⟨color, hcolor⟩ := expensive_class (rainbowColoring hswitch) hv h hc h1 hi
  obtain ⟨A, ha, hthird, j, hj⟩ := third S (color ∘ f)
  have hsub : (A.image f : Set κ) ⊆ (S.image f : Set κ) :=
    fun _ h ↦ image_mono f ha h
  refine ⟨A, A.image f, ?_, rfl, by linarith, ?_, ?_⟩
  · have hpos : (0 : ℝ) < S.card := by
      exact_mod_cast card_pos.mpr (hne inferInstance)
    exact card_pos.mp (by exact_mod_cast (show (0 : ℝ) < A.card by linarith))
  · intro q hq hp hu htwo
    exact pair_price hi hq hp (hu.trans hsub) htwo
  · intro q hq hp hu hn
    apply hcolor q hq hp (hu.trans hsub) hn
    refine ⟨j, fun i hi ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (hu hi)
    exact hj _ ht

end GroupOptimization.TrimodularIP
