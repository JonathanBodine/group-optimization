import GeneralDeltaChallenges.MarkAnchor
import GeneralDeltaIP.MarkInnerTest.Shore

/-! # Separating surviving anchors by a vertex cut

A union of components outside Z induces an edge cut with boundary
contained in Z. Each surviving anchor votes for the corresponding shore.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Mass

open Finset Thinning
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {e : C → Fin 3 → ι}
    {D : Set ι} {Z K : Set V} {p : C → V}

def Closed (G : Ends ι V) (D : Set ι) (Z K : Set V) : Prop :=
  ∀ u ∈ K, ∀ v ∉ Z, Near G Dᶜ u v → v ∈ K

def edges (G : Ends ι V) (D : Set ι) (K : Set V) : Set ι :=
  {i | i ∉ D ∧ ∃ u ∈ K, Incident G i u}

theorem propagate (h : Closed G D Z K) {v : V} (hv : v ∉ Z)
    {i : ι} (hi : i ∈ edges G D K) (inc : Incident G i v) : v ∈ K := by
  obtain ⟨away,u,hu,hu'⟩ := hi
  rcases LocalTest.pair hu' inc with rfl|meet
  · exact hu
  exact h u hu v hv ⟨i,away,meet⟩

theorem cut (bound : border G D ⊆ Z) (h : Closed G D Z K) :
    border G (edges G D K) ⊆ Z := by
  rintro v ⟨⟨i,hi,inc⟩,j,hj,touch⟩
  by_contra hv
  have away : j ∉ D := fun a ↦ hv (bound ⟨⟨j,a,touch⟩,i,hi.1,inc⟩)
  exact hj ⟨away,v,propagate h hv hi inc,touch⟩

variable [Fintype C]

noncomputable abbrev tally (e : C → Fin 3 → ι) (p : C → V) (D : Set ι) (K : Set V) :=
  (side e univ Dᶜ).filter (fun c ↦ p c ∈ K)

theorem mem_tally {c : C} : c ∈ tally e p D K ↔ c ∈ side e univ Dᶜ ∧ p c ∈ K :=
  mem_filter

theorem voting (anc : Anchors G e p) {c : C} {S : Set ι}
    (inc : ∀ j, Incident G (e c j) (p c) → e c j ∈ S) : c ∈ side e univ S := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases anc.2 c with h|h|h
  · exact .inl ⟨inc 0 h.1,inc 1 h.2⟩
  · exact .inr (.inl ⟨inc 0 h.1,inc 2 h.2⟩)
  exact .inr (.inr ⟨inc 1 h.1,inc 2 h.2⟩)

theorem inside (anc : Anchors G e p) (clean : Clean e univ D) :
    tally e p D K ⊆ side e univ (edges G D K) := by
  intro c hc
  obtain ⟨mem,hit⟩ := mem_filter.mp hc
  exact voting anc fun j inc ↦ ⟨((clean_compl clean) c (mem_univ _) j).mpr
    (mem_filter.mp mem).2,p c,hit,inc⟩

theorem outside (anc : Anchors G e p) (closed : Closed G D Z K) :
    tally e p D Zᶜ \ tally e p D K ⊆ side e univ (edges G D K)ᶜ := by
  intro c hc
  obtain ⟨live,off⟩ := mem_sdiff.mp hc
  obtain ⟨mem,safe⟩ := mem_tally.mp live
  exact voting anc fun _ inc h ↦ off (mem_filter.mpr ⟨mem,propagate closed safe h inc⟩)

variable [Fintype V]

theorem survives (anc : Anchors G e p) (Z : Set V) (D : Set ι) :
    Fintype.card C ≤ (side e univ D).card + Z.ncard + (tally e p D Zᶜ).card := by
  have sub : p '' (↑(tally e p D Z) : Set C) ⊆ Z := by
    rintro _ ⟨c,hc,rfl⟩
    exact (mem_filter.mp hc).2
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_image_of_injective _ anc.1,Set.ncard_coe_finset] at le
  have eq : (tally e p D Z).card + (tally e p D Zᶜ).card = (side e univ Dᶜ).card := by
    rw [show tally e p D Zᶜ = (side e univ Dᶜ).filter (fun c ↦ p c ∉ Z) by
      ext; simp]
    exact card_filter_add_card_filter_not (s := side e univ Dᶜ) (fun c ↦ p c ∈ Z)
  have part := partition e univ D
  rw [card_univ] at part
  omega

theorem big [Fintype ι] {a : C → Fin 3 → V} {cog : Bool}
    (net : Network G cog e a) (anc : Anchors G e p) (clean : Clean e univ D)
    (bound : border G D ⊆ Z) (large : 8 * (Z.ncard + (side e univ D).card + 1) ≤ Fintype.card C)
    (closed : Closed G D Z K) (many : Z.ncard < (tally e p D K).card) :
    Big e p D K := by
  have left := many.trans_le (card_le_card (inside anc clean))
  have small : width G (edges G D K) ≤ Z.ncard := Set.ncard_le_ncard (cut bound closed)
  have low := net.lower (edges G D K)
  have right := card_le_card (outside anc closed)
  have := survives anc Z D
  have : (tally e p D Zᶜ).card ≤ (tally e p D Zᶜ \ tally e p D K).card +
      (tally e p D K).card := card_le_card_sdiff_add_card
  change Fintype.card C < 2 * (tally e p D K).card
  omega

end GroupOptimization.GeneralDeltaIP.Mark.Mass
