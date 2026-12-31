import GeneralDeltaChallenges.CarveRim
import GeneralDeltaIP.WallGraphSector.Results

/-! # Incidence and connectivity along a carved rim -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open WallGraph Angular

theorem attach : Attach := by
  intro E V F m n a b H c d q y e t u A loop _ reg
  have edge {v : V} (hv : v ∈ A) {i : E} (hi : i ∈ H) (hit : incident a b v i) :
      i ∈ side c d H t u := by
    obtain ⟨incl,eq⟩ := reg.inc v (Set.disjoint_left.mp reg.dis hv) i hi hit
    exact ⟨hi,incl.mp hv,eq.symm.trans (incl.mp hv)⟩
  have ends {i : E} (hi : i ∈ side c d H t u) (v : V) (hit : incident a b v i) :
      v ∈ closed y A := by
    by_cases onRim : v ∈ Set.range y
    · exact Or.inr onRim
    exact Or.inl ((reg.inc v onRim i hi.1 hit).1.mpr hi.2.1)
  refine ⟨?_,?_,?_,?_⟩
  · rintro i ⟨hi,h|h⟩
    · exact edge h hi (Or.inl rfl)
    exact edge h hi (Or.inr rfl)
  · intro i hi
    exact ⟨hi.1,ends hi _ (Or.inl rfl),ends hi _ (Or.inr rfl)⟩
  · rintro S tied dis ⟨v,hv,inside⟩
    apply tied.closed A hv inside
    rintro x _ hx z hz ⟨i,hi,⟨l,r⟩|⟨l,r⟩⟩
    · exact (ends (edge hx hi (.inl l)) z (.inr r)).resolve_right (Set.disjoint_left.mp dis hz)
    exact (ends (edge hx hi (.inr r)) z (.inl l)).resolve_right (Set.disjoint_left.mp dis hz)
  intro w flat
  have along (i : Fin (n+1)) : w (y 0) = w (y i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      apply ih.trans
      apply flat _ (Set.mem_range_self _) _ (Set.mem_range_self _)
      refine ⟨e j.castSucc,loop.sub (Set.mem_range_self _),?_⟩
      simpa only [show finRotate _ j.castSucc = j.succ by simp] using loop.join j.castSucc
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (along i).symm.trans (along j)

end GroupOptimization.GeneralDeltaIP.Carve
