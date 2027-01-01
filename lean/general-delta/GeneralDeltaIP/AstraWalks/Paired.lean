import GeneralDeltaIP.AstraWalks.Orbits
import GeneralDeltaIP.Paper5.Sheets

/-! # Paired components with precisely the Paper II bound -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths Relation
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X O R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I}


open PackingTransversals WallAccess

private theorem confine {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]
    (D : GainMultidigraph V E G) (U : Finset V) (c : ℕ) (big : 2 ≤ Fintype.card G)
    (bound : Wall.PackingGainsAfterDeletion.{0,0,0} (Fintype.card G) c)
    (miss : spectrumOn D U ≠ Set.univ) :
    ∃ (Z : Finset V) (H : AddSubgroup G), Z.card ≤ c ∧ H ≠ ⊤ ∧
      ∀ C : SimpleCycle D, C.verts ⊆ U → Disjoint C.verts Z → C.gain ∈ H := by
  let D' := onArcs D (PackingTransversals.inside D U)
  have eq : packingGains D' = spectrumOn D U := by
    change gainSpectrum D' = _
    rw [← spectrumOn_univ,restrict_spectrum,inter_univ]
  have notFull : packingGains D' ≠ Set.univ := by rwa [eq]
  obtain ⟨Z,H,small,proper,res⟩ := bound G big le_rfl _ _ D' notFull
  refine ⟨Z,H,small,proper,?_⟩
  intro C sub avoid
  obtain ⟨W,verts,gain⟩ := restrict_cycle (PackingTransversals.inside D U) C
    (fun e he ↦ mem_filter.mpr ⟨mem_univ _,sub ((cycle_visit C).mp (tail_mem_verts _ he)),
      sub ((cycle_visit C).mp (head_mem_verts _ he))⟩)
  change C.gain ∈ (H : Set G)
  rw [← res,← gain]
  refine avoiding_cycle_gain Z W ?_
  rw [verts]
  exact avoid

theorem paired : Paired := by
  intro V I G _ _ _ _ f γ c big bound miss x pair
  let U := block f x
  let D := gainLift f γ
  have notFull : spectrumOn D U ≠ Set.univ := by
    intro full
    apply miss
    rw [Set.eq_univ_iff_forall]
    intro g
    have hit : g ∈ spectrumOn D U := by rw [full]; trivial
    obtain ⟨S,z,val,_⟩ := Equality.sheet_realized (of_different pair) g hit
    exact ⟨S,fun _ _ ↦ ⟨trivial,mem_univ _,mem_univ _⟩,z,val⟩
  obtain ⟨Z,H,small,proper,hit⟩ := confine D U c big bound notFull
  refine ⟨sites Z,H,card_image_le.trans small,proper,?_⟩
  intro C sub avoid
  apply hit C sub
  exact disjoint_left.mpr fun y hy hz ↦ disjoint_left.mp avoid (mem_image_of_mem _ hy)
    (mem_image_of_mem _ hz)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
