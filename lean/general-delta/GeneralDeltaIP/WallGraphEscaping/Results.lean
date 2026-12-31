import GeneralDeltaChallenges.WallGraphCarry
import GeneralDeltaIP.WallGraphVents.Results
import GeneralDeltaIP.WallGraphTest.Results
import GeneralDeltaIP.WallGraphCloth.Results

/-! # Using a bridge that crosses the test perimeter -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem barriers_of_cases (rows : Straight) (corners : Turned) : Barriers := by
  intro h x y w i j g d fit v z inside middle off
  by_cases out : col z ≤ i ∨ i+2*g < col z ∨ row z ≤ j ∨ j+g < row z
  · exact rows h x y w i j g d fit v z inside middle out
  apply Or.inl
  apply corners h x y w i j g d fit v z inside middle
  simp only [test,Set.mem_ofPred_eq] at off
  omega

theorem useBridge {B : Set V} (W : Drawing a b X h) (hu : u ∈ B) (edge : bridge W D u v) :
    ∃ J, Tied a b Set.univ J ∧ u ∈ J ∧ v ∈ J ∧ J ⊆ insert u (insert v (vents W D B)) := by
  rcases edge with ⟨e,_,next⟩ | ⟨S,clear,connected,⟨l,hl,f⟩,r,hr,g⟩
  · have single : Tied a b Set.univ {v} := by
      rintro w _ a ha b hb
      rw [Set.mem_singleton_iff.mp ha,Set.mem_singleton_iff.mp hb]
    have step : Adj a b Set.univ u v := ⟨e,trivial,next⟩
    refine ⟨insert u {v},single.adjoin (show v ∈ ({v} : Set V) from rfl) step.flip,
      .inl rfl,.inr rfl,?_⟩
    exact Set.insert_subset (Set.mem_insert _ _) (Set.singleton_subset_iff.mpr (.inr (.inl rfl)))
  refine ⟨insert u (insert v S),(connected.adjoin hr g.flip).adjoin (.inr hl) f.flip,
    .inl rfl,.inr (.inl rfl),?_⟩
  exact Set.insert_subset_insert (Set.insert_subset_insert
    (fun _ hv ↦ ⟨S,clear,connected,hv,u,hu,l,hl,f⟩))

theorem escaping_of_barriers (split : Barriers) (carry : CarryAcross) : Escaping := by
  intro M V a b X h g W R B D d x y w i j fit aligned safe incl bad
  unfold Divides at bad
  push Not at bad
  obtain ⟨u,hu,_,⟨⟨n,rfl⟩,alive⟩,edge,outside⟩ := bad
  obtain ⟨m,rfl⟩ := aligned.sub hu.1
  have closeBy := safe.2 m (incl hu.1) n alive edge
  have first := coreAnchors a b X h g i j W R fit.high fit.odd aligned hu
  obtain ⟨v,lv,inside⟩ := ((anchorRead a b X h W m).2 _).2.mp first
  rw [testRange a b X h g i j W R fit.high fit.odd aligned,
    ((anchorRead a b X h W n).2 _).1] at outside
  push Not at outside
  obtain ⟨z,lz,off⟩ := outside
  have mid : middle x y w z := by
    have atLeft := (anchorRead a b X h W m).1 v lv
    have atRight := (anchorRead a b X h W n).1 z lz
    have := fit.smallX
    have := fit.smallY
    have := fit.bigX
    have := fit.bigY
    simp only [centerBox,rect,Perimeter.box,Set.mem_ofPred_eq] at inside
    unfold far within close at closeBy atLeft atRight
    unfold middle
    omega
  obtain ⟨J,tied,first,last,sub⟩ := useBridge W hu.1 edge
  exact carry a b X h W _ x y w v z m n J (vents_disjoint W D _) lv lz tied first last sub
    (split h x y w i j g d fit v z inside mid off)

end GroupOptimization.GeneralDeltaIP.WallGraph
