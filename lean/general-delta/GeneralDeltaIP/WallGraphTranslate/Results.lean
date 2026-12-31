import GeneralDeltaChallenges.WallGraphTranslate
import GeneralDeltaIP.WallRegionPlace.Results
import GeneralDeltaIP.WallRegionRestrict.Results

/-! # Induced subdivision paths at the interior of a translated subwall -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Subdivision Wall Tracks WallRegion

variable {g h i j : ℕ} {p : Site g → Site h} {l : Link g → Link h}
    {D : Link h → ℕ} {M V : Type} {a b : M → V} {X : Set M}

private theorem neighbor_inside (place : Placed i j p l) {u : Site g} (inner : ¬ rimSite u)
    {v : Site h} (near : far 1 (p u) v) : v ∈ Set.range p := by
  have bounds := (wallPoints g).1 u
  have inside : Point g (col v - i) (row v - j) := by
    unfold far within close at near
    rw [place.column,place.level] at near
    unfold rimSite at inner
    unfold Point at bounds ⊢
    split <;> omega
  obtain ⟨w,x,y⟩ := (wallPoints g).2.1 _ _ inside
  refine ⟨w,(wallPoints h).2.2 _ _ ?_ ?_⟩
  · rw [place.column,x]
    unfold Point at inside
    omega
  rw [place.level,y]
  unfold Point at inside
  omega

private def OnLink (e : Link h) : Tracks.Mark D → Prop :=
  Sum.elim (fun v ↦ lo h e = v ∨ hi h e = v) (fun k ↦ k.1 = e)

private theorem on_link (k : Steps D) :
    OnLink k.1 (source (lo h) D k) ∧ OnLink k.1 (target (hi h) D k) := by
  constructor
  · unfold source
    cases k.2 using Fin.cases <;> simp [OnLink]
  unfold target
  cases k.2 using Fin.lastCases <;> simp [OnLink]

private theorem link_inside (place : Placed i j p l) {e : Link h}
    {v : Tracks.Mark (D ∘ l)} (inner : v ∉ rim (D ∘ l))
    (on : OnLink e (node D p l v)) : e ∈ Set.range l := by
  rcases v with u|⟨f,k⟩
  · change ¬ rimSite u at inner
    change lo h e = p u ∨ hi h e = p u at on
    have near := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
    apply (fill _ _ _ _ p l place).2
    · apply neighbor_inside place inner
      rcases on with eq|eq <;> rw [← eq] <;> unfold far within close <;> omega
    apply neighbor_inside place inner
    rcases on with eq|eq <;> rw [← eq] <;> unfold far within close <;> omega
  exact ⟨f,on⟩

private theorem step_inside (place : Placed i j p l) (W : Drawing a b X h)
    (k : Steps W.d) (v : Tracks.Mark (W.d ∘ l)) (inner : v ∉ rim (W.d ∘ l))
    (atNode : W.nodes (node W.d p l v) = a (W.steps k) ∨
      W.nodes (node W.d p l v) = b (W.steps k)) :
    k ∈ Set.range (step W.d l) := by
  have on : OnLink k.1 (node W.d p l v) := by
    obtain ⟨src,tgt⟩ := on_link k
    rcases W.reads k with ⟨left,right⟩ | ⟨right,left⟩ <;>
      rcases atNode with eq|eq <;> first | rw [left] at eq | rw [right] at eq
    all_goals rwa [W.vertices eq]
  have inc := link_inside place inner on
  rcases k with ⟨e,n⟩
  change e ∈ Set.range l at inc
  obtain ⟨f,rfl⟩ := inc
  exact ⟨⟨f,n⟩,rfl⟩

theorem translate : Translate := by
  intro M V a b X h W g i j _ _ left bottom right top parity
  obtain ⟨p,l,placed⟩ := place h g i j left bottom right top parity
  obtain ⟨steps,nodes,src,tgt,_⟩ := WallRegion.restrict h g i j W.d p l placed
  let R : Drawing a b X g := {
    d := W.d ∘ l
    nodes := W.nodes ∘ node W.d p l
    steps := W.steps ∘ step W.d l
    vertices := W.vertices.comp nodes
    edges := W.edges.comp steps
    sub := fun k ↦ W.sub _
    reads := by
      intro k
      have read := W.reads (step W.d l k)
      rw [src,tgt] at read
      exact read }
  refine ⟨R,?_,?_,?_,?_,⟨p,l,placed,rfl,rfl,rfl,fun _ ↦ rfl⟩,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨node W.d p l v,rfl⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨step W.d l k,rfl⟩
  · exact fun u ↦ ⟨p u,placed.column u,placed.level u,rfl⟩
  · intro e
    refine ⟨l e,?_,?_,?_,?_,fun k ↦ ⟨k,rfl⟩⟩ <;>
      simp only [placed.left,placed.right,placed.column,placed.level]
  rintro _ ⟨k,rfl⟩ hit
  have inc : k ∈ Set.range (step W.d l) := by
    rcases hit with ⟨⟨v,eq⟩,inner⟩|⟨⟨v,eq⟩,inner⟩
    · exact step_inside placed W k v (fun hv ↦ inner ⟨v,hv,eq⟩) (.inl eq)
    exact step_inside placed W k v (fun hv ↦ inner ⟨v,hv,eq⟩) (.inr eq)
  obtain ⟨t,rfl⟩ := inc
  rcases R.reads t with ⟨one,two⟩|⟨one,two⟩ <;> exact ⟨⟨_,one.symm⟩,⟨_,two.symm⟩⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
