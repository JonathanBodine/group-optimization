import GeneralDeltaIP.Paper5.Regions
import GeneralDeltaIP.FlowEquality.Sheet

/-! # Keep the deletion set when using Paper II on the paired components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset GainGraphs PackingTransversals WallAccess BrambleWall Packing GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Critical
open scoped Classical

open private reverse_gain from GeneralDeltaIP.FlowEquality.Sheet

private theorem directedSurvivors (h : ℕ) :
    ∃ d : ℕ, ∀ {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]
      (D : GainMultidigraph V E G) (U : Finset V), Fintype.card G ≤ h →
      ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ d ∧ Trapped D (U \ X) H ∧
        (H : Set G) ⊆ spectrumOn D (U \ X) := by
  obtain ⟨κ,_,_,bound⟩ := GroupConstrainedIP.confiningPackingGains.{0,0,0}
  refine ⟨κ (h+2),?_⟩
  intro V E G _ _ _ _ D U size
  let D' := onArcs D (inside D U)
  have eq : packingGains D' = spectrumOn D U := by
    change gainSpectrum D' = _
    rw [← spectrumOn_univ,restrict_spectrum,inter_univ]
  by_cases full : packingGains D' = Set.univ
  · exact ⟨∅,⊤,by simp,fun _ _ ↦ AddSubgroup.mem_top _,
      fun _ _ ↦ by rw [sdiff_empty,← eq,full]; trivial⟩
  have big : 2 ≤ Fintype.card G := by
    by_contra! small
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    apply full
    rw [eq,Set.eq_univ_iff_forall]
    exact fun g ↦ (Subsingleton.elim (0:G) g) ▸ zero_mem_on _
  obtain ⟨X,H,small,_,res⟩ := bound (h+2) (by omega) G big (by omega) _ _ D' full
  refine ⟨X,H,small,?_,?_⟩
  · intro C sub
    have inU := sub.trans sdiff_subset
    obtain ⟨Z,verts,gain⟩ := restrict_cycle (inside D U) C
      (fun e he ↦ mem_filter.mpr ⟨mem_univ _,inU ((cycle_visit C).mp (tail_mem_verts _ he)),
        inU ((cycle_visit C).mp (head_mem_verts _ he))⟩)
    change C.gain ∈ (H : Set G)
    rw [← res,← gain]
    exact avoiding_cycle_gain X Z (by rw [verts]; exact disjoint_left.mpr fun _ hv ↦
      (mem_sdiff.mp (sub hv)).2)
  rw [← res]
  have sub : gainSpectrum (D'.deleteVerts X) ⊆ spectrumOn D' (univ \ X) := deletion_spectrum X
  rw [show spectrumOn D' (univ \ X) = spectrumOn D (U \ X) by
    change spectrumOn (onArcs D (inside D U)) _ = _
    rw [restrict_spectrum]
    congr 1
    ext; simp] at sub
  exact sub

theorem cleanSurvivors (h : ℕ) :
    ∃ d : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
      (f : I → Dart V) (γ : I → G) (R : Finset V), Fintype.card G ≤ h →
      Clean f R → Survives f γ R d := by
  obtain ⟨d,bound⟩ := directedSurvivors h
  refine ⟨d,?_⟩
  intro V I G _ _ _ _ f γ R size clean
  obtain ⟨S,sheet,inside,all⟩ := orient clean
  obtain ⟨X,H,small,cut,hit⟩ := bound (gainLift f γ) S size
  have cut' : Trapped (gainLift f γ) (S \ X) H := by
    convert cut using 3
  have le : gains f γ (R \ sites (S ∩ X)) ≤ H := by
    apply gains_le.mpr
    intro C sub
    have inc := sites_sub.mpr sub
    have dis {T} (h : sites T ⊆ R \ sites (S ∩ X)) (k : T ⊆ S) : T ⊆ S \ X :=
      fun x hx ↦ mem_sdiff.mpr ⟨k hx,fun hx' ↦ (mem_sdiff.mp
        (h (mem_image_of_mem Prod.fst hx))).2 (mem_image_of_mem Prod.fst (mem_inter.mpr ⟨k hx,hx'⟩))⟩
    rcases all _ (inc.trans sdiff_subset) (cycle_strong C) (cycle_live C) with k | k
    · exact cut' C (dis inc k)
    exact reverse_gain cut' C (dis (by rwa [sites_reverse]) k)
  refine ⟨sites (S ∩ X),card_image_le.trans ((card_le_card inter_subset_right).trans small),?_⟩
  intro g hg
  have thin : Sheet (S \ X) := fun x hx hm ↦ sheet x (sdiff_subset hx) (sdiff_subset hm)
  have hit' : g ∈ spectrumOn (gainLift f γ) (S \ X) := by convert hit (le hg) using 4
  refine (sheet_realized thin g hit').mono ?_
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hs,avoid⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨inside (mem_image_of_mem _ hs),?_⟩
  intro he
  obtain ⟨y,hy,eq⟩ := mem_image.mp he
  obtain ⟨hsy,hxy⟩ := mem_inter.mp hy
  exact avoid (sheet.inj hsy hs eq ▸ hxy)


end GroupOptimization.GeneralDeltaIP.Paper.S5
