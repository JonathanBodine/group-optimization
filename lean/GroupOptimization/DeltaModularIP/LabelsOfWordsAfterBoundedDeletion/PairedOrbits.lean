import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MateOrbits
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.PairedOrbitsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared
open GainGraphs PackingTransversals WallAccess in
private lemma pairedOrbits_aux_trap (hG : 2 ≤ Fintype.card G) (cDir : ℕ)
    (hII : Wall.PackingGainsAfterDeletion.{0,0,0} (Fintype.card G) cDir)
    (D : GainMultidigraph V E G) (U : Finset V) (h : spectrumOn D U ≠ Set.univ) :
    ∃ (X : Finset V) (K : AddSubgroup G), X.card ≤ cDir ∧ K ≠ ⊤ ∧
      ∀ C : SimpleCycle D, C.verts ⊆ U → Disjoint C.verts X → C.gain ∈ K := by
  let D' := onArcs D (inside D U)
  have eq : packingGains D' = spectrumOn D U := by
    change gainSpectrum D' = _
    rw [← spectrumOn_univ, restrict_spectrum, Finset.inter_univ]
  obtain ⟨X,K,small,proper,res⟩ := hII G hG le_rfl _ _ D' (eq ▸ h)
  refine ⟨X,K,small,proper,fun C sub hd ↦ ?_⟩
  obtain ⟨Z,verts,gain⟩ := restrict_cycle (inside D U) C
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      sub ((cycle_visit C).mp (tail_mem_verts _ he)),
      sub ((cycle_visit C).mp (head_mem_verts _ he))⟩)
  change C.gain ∈ (K : Set G)
  rw [← res, ← gain]
  exact avoiding_cycle_gain X Z (by rwa [verts])

/-- Lemma K.11 (Paired orbits). For a graph missing a word label, in each non-self-mate
component all surviving cycle labels lie in a proper subgroup after at most c_dir vertex
deletions. Paper II, Theorem 1.3 supplies c_dir for groups of order at most |G|. -/
theorem pairedOrbits (hG : 2 ≤ Fintype.card G) (cDir : ℕ)
    (hII : Wall.PackingGainsAfterDeletion.{0,0,0} (Fintype.card G) cDir)
    (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) (hmiss : 𝓢 H γ Set.univ ≠ Set.univ)
    (Ω : Set (State V)) (hΩ : StrongComponent (cover H) Ω) (hpair : Ω ≠ mates Ω) :
    ∃ (G₀ : AddSubgroup G) (X : Finset V), G₀ ≠ ⊤ ∧ X.card ≤ cDir ∧
      ∀ C : DirectedCycle H, C.states ⊆ Ω → C.states ⊆ (delete H X).states → C.label γ ∈ G₀ := by
  have free := ((mateOrbits H hH γ).2.2.2.2 Ω hΩ hpair).1
  let D := Flow.gainLift (rounding_aux_dart hH) γ
  have miss : PackingTransversals.spectrumOn D (rounding_aux_set Ω) ≠ Set.univ := by
    intro he
    apply hmiss
    apply Set.eq_univ_of_forall
    intro g
    exact pairedOrbits_aux_realized hH (Flow.Equality.sheet_realized
      (rounding_aux_sheet free) g (show g ∈ PackingTransversals.spectrumOn D _
        by rw [he]; trivial))
  obtain ⟨X,K,hx,proper,all⟩ := pairedOrbits_aux_trap hG cDir hII D _ miss
  refine ⟨K,Flow.sites X,proper,Finset.card_image_le.trans hx,fun C sub safe ↦ ?_⟩
  obtain ⟨P,ep,hp⟩ := pairedOrbits_aux_cycle hH γ C
  rw [← ep]
  exact all P (fun x hu ↦ (rounding_aux_mem Ω x).mpr (sub (hp x hu)))
    (Finset.disjoint_left.mpr fun x hu hz ↦ safe (hp x hu) (Finset.mem_image_of_mem _ hz))

end
end GroupOptimization.DeltaModularIP.Words
end
