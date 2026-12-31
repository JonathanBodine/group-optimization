import GeneralDeltaChallenges.FabricPort
import GeneralDeltaIP.FabricForest.Results
import GeneralDeltaIP.FabricPuncture.Results
import GeneralDeltaIP.FabricPlane.Results
import GeneralDeltaIP.ShoreSubblock.Restrict

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

theorem even : Even := by
  intro n b k S v p u j y hy
  cases e : S.slot u j with
  | empty => simp [sensor,PortChart.even]
  | single i =>
    change 0 = y i + y i
    exact (by decide : ∀ b : Bin, 0 = b + b) _
  | triple f =>
    cases p
    · exact triangle v u j f e y hy
    change y (f 1) + y (f 2) = (y (f 0) + y (f 1)) + (y (f 0) + y (f 2))
    exact (by decide : ∀ a b c : Bin, b + c = (a + b) + (a + c)) _ _ _

theorem withPort : WithPort := by
  intro n b k S v u j X
  let f := location v.toPlacement ∘ X.orderEmbOfFin rfl
  let g : Words S →ₗ[Bin] (Fin X.card ⊕ Fin 3 → Bin) :=
    LinearMap.pi (Sum.elim (fun i ↦ LinearMap.proj (f i))
      (fun r ↦ (LinearMap.proj r).comp (port S false u j)))
  refine ⟨(joined S false).map g,Device.copyBits _ _ (forest v univ) ?_,?_⟩
  · rintro (i|r)
    · exact .inr ⟨f i,fun _ _ ↦ rfl⟩
    change (∀ x ∈ joined S false, sensor (S.slot u j) false (atNode S u x) r = 0) ∨
      ∃ s, ∀ x ∈ joined S false, sensor (S.slot u j) false (atNode S u x) r = x s
    cases S.slot u j with
    | empty => exact .inl (fun _ _ ↦ rfl)
    | single i =>
      by_cases hr : r = 2
      · subst r
        exact .inl (fun _ _ ↦ rfl)
      exact .inr ⟨⟨u,i⟩,fun x _ ↦ by simp [sensor,hr,atNode]⟩
    | triple a => exact .inr ⟨⟨u,a r⟩,fun _ _ ↦ rfl⟩
  intro z t
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx,funext fun i ↦ congrFun eq (.inl i),funext fun r ↦ congrFun eq (.inr r)⟩
  rintro ⟨x,hx,rfl,rfl⟩
  exact ⟨x,hx,funext fun i ↦ by cases i <;> rfl⟩

theorem puncture : Puncture := punctureOf shrink

theorem markedOf (separate : Separate) : Marked := by
  intro n b k r A S home model own u j inc
  let X := shore S home u j
  have words := (modelWords model).2
  obtain ⟨W,reg,spec⟩ := withPort model.1 u j X
  apply puncture _ _ W _ reg
  · intro w hw
    have eq : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
      funext i
      cases i <;> rfl
    obtain ⟨x,hx,_,ht⟩ := (spec _ _).mp (eq.symm ▸ hw)
    rw [← ht]
    exact even model.1 false u j _ ((mem_joined.mp hx).1 u)
  · intro z
    rw [Shore.segment_project,← words model.1.toPlacement,copies_comp]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,(spec _ _).mpr ⟨x,hx,rfl,rfl⟩⟩
    rintro ⟨t,ht⟩
    obtain ⟨x,hx,hz,_⟩ := (spec z t).mp ht
    exact ⟨x,hx,hz⟩
  · intro z hz
    obtain ⟨x,hx,rfl,zero⟩ := (spec z 0).mp hz
    apply (Shore.segment_word ..).mpr
    refine ⟨_,separate model.1 own inc words _ hx zero,?_,?_⟩
    · exact fun _ i hi ↦ Set.indicator_of_notMem hi _
    exact funext fun i ↦ Set.indicator_of_mem (X.orderEmbOfFin_mem rfl i) _
  intro z hz
  obtain ⟨x,hx,_,eq⟩ := (Shore.segment_word ..).mp hz
  exact (Shore.segment_word ..).mpr ⟨x,hx,by simp,eq⟩

end GroupOptimization.GeneralDeltaIP.Fabric
