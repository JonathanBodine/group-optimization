import GeneralDeltaChallenges.WallRegionFringe
import GeneralDeltaIP.WallRegionPlace.Results
import GeneralDeltaIP.PatchworkRow.Results

/-! # The translated wall contains every step near its middle square -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall PortCut Subdivision

variable {r x y t k : ℕ} {p : Site (12*t) → Site r} {l : Link (12*t) → Link r}
    {P : Site r}

private theorem near_site (h : Placed x y p l) (size : k+2 ≤ t)
    (hit : P ∈ middleBox r x y t) {Q : Site r} (near : far k P Q) :
    Q ∈ Set.range p := by
  simp only [middleBox,square,Set.mem_ofPred_eq,far,within,close] at hit near
  apply (fill _ _ _ _ p l h).1 <;> omega

private theorem near_link (h : Placed x y p l) (size : k+3 ≤ t)
    (hit : P ∈ middleBox r x y t) {e : Link r} (near : far k P (lo r e)) :
    e ∈ Set.range l := by
  apply (fill _ _ _ _ p l h).2
  · exact near_site h (by omega) hit near
  apply near_site (k := k+1) h (by omega) hit
  have step := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
  unfold far within close at near ⊢
  omega

theorem inside : Inside := by
  rintro r x y t k D p l size h P hit (Q|⟨e,i⟩) near
  · change far k P Q at near
    obtain ⟨u,rfl⟩ := near_site h (by omega) hit near
    exact ⟨.inl u,rfl⟩
  change far k P (lo r e) at near
  obtain ⟨j,rfl⟩ := near_link h (by omega) hit near
  exact ⟨.inr ⟨j,i⟩,rfl⟩

theorem omitted : Omitted := by
  intro r x y t D p l size h e absent
  have out : e.1 ∉ Set.range l := by
    rcases e with ⟨i,j⟩
    change i ∉ Set.range l
    rintro ⟨a,rfl⟩
    exact absent ⟨⟨a,j⟩,rfl⟩
  obtain ⟨first,last,_⟩ := Patchwork.pathEnds r 0 0 0 0 D e
  rw [first]
  constructor
  · intro hit
    exact out (near_link (k := 0) h (by omega) hit (by simp [far,within,close]))
  intro hit
  apply out
  apply near_link (k := 1) h (by omega) hit
  unfold far within close at last ⊢
  omega

end GroupOptimization.GeneralDeltaIP.WallRegion
