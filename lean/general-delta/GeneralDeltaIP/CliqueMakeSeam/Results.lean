import GeneralDeltaIP.CliqueMakeSeam.Basic

/-! # Independent spare prices and matching both sides of the seam -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Binary Block Function Module
open scoped Classical

theorem poleRank : PoleRank := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ _ layout H retain
  let a : Fin m → Poles S F m := fun i ↦ .inr (.inr i)
  have inj : Injective (r₀ ∘ a) := by
    intro i j eq
    have same : a i = a j := by
      by_contra ne
      have atj := layout.root (a j)
      rw [← show r₀ (a i) = r₀ (a j) from eq] at atj
      exact Set.disjoint_left.mp (layout.full.2.1 ne) (layout.root (a i)) atj
    exact Sum.inr.inj (Sum.inr.inj same)
  let read : Bits (Poles S F m) →ₗ[ZMod 2] Bits (Fin m) :=
    { toFun := fun v ↦ v ∘ a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have top : (H.map (marks E _)).map read = ⊤ := by
    apply top_unique
    intro v _
    let p := extend (r₀ ∘ a) v 0
    obtain ⟨x,hx⟩ := exists_traced (center X (t ⁻¹' I)ᶜ) f g p 0
    obtain ⟨z,hz,_,eq⟩ := (retain x (scores r₀ p 0)).mpr ⟨p,0,hx,rfl⟩
    exact ⟨_,⟨z,hz,eq⟩,funext fun i ↦ inj.extend_apply v 0 i⟩
  have bound := Submodule.finrank_map_le read (H.map (marks E _))
  rw [top,finrank_top,finrank_pi,Fintype.card_fin] at bound
  exact bound

theorem makeSeam_of_external (ex : ExternalRead) : MakeSeam := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ vis layout pos U H dualEq retain
  let J := t ⁻¹' I
  obtain ⟨a,c,check,adjust⟩ := ex X t f g R Y D I S F j₀ r₀ L₀ vis layout pos
  have split := vis.pieces.1
  refine ⟨a,c,?_,?_,?_⟩
  · intro z hz e he
    exact fun h ↦ he ((Wing.mem_center_iff.mp hz).2 _ h)
  · intro x
    rw [mem_iff_traced dualEq]
    constructor
    · rintro ⟨p,u,tr⟩
      obtain ⟨inside,outside⟩ := (split.traced_iff I).mp tr
      obtain ⟨z,hz,same,eq⟩ := (retain x (scores r₀ p u)).mpr ⟨p,u,inside,rfl⟩
      exact ⟨z,hz,p,same,eq.symm ▸ check _ _ _ outside⟩
    rintro ⟨z,hz,v,same,tests⟩
    obtain ⟨p,u,inside,eq⟩ := (retain x (marks E _ z)).mp ⟨z,hz,same,rfl⟩
    obtain ⟨q,_,keep,outside⟩ := adjust p u v
    rw [← eq] at tests
    exact ⟨q,u,(split.traced_iff I).mpr ⟨keep x inside,(outside x).mpr tests⟩⟩
  intro z hz v
  obtain ⟨p,u,_,eq⟩ := (retain (phys E _ z) (marks E _ z)).mp ⟨z,hz,Set.eqOn_refl _ _,rfl⟩
  obtain ⟨q,_,_,outside⟩ := adjust p u v
  obtain ⟨x,hx⟩ := exists_traced (center X J) f g q u
  let y := J.piecewise (phys E _ z) x
  have tr : Traced (center X J) f g y q u :=
    hx.congr_outside (fun _ he ↦ (Set.piecewise_eq_of_notMem _ _ _ he).symm)
  refine ⟨y,fun _ he ↦ (Set.piecewise_eq_of_mem _ _ _ he).symm,?_⟩
  rw [← eq]
  exact (outside y).mp tr

end GroupOptimization.GeneralDeltaIP.Clique
