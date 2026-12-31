import GeneralDeltaChallenges.SwitchStrip
import GeneralDeltaIP.GridRead.Results

/-! # Contracting the matrix readings of a strip -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Grid Function Matrix

private theorem read_pairs {V J : Type} [Fintype V] (C : PairIndex J → Bits V) (x : Bits V) :
    applyRows (pairRows C) x =
      Sum.elim (applyRows C x) (fun j ↦ applyRows C x (j,false) + applyRows C x (j,true)) := by
  funext i
  rcases i with i | j
  · rfl
  exact add_dotProduct (C (j,false)) (C (j,true)) x

/-- Pinning the last coordinates forces the auxiliary variables to be the
transformed row readings, leaving both the individual and paired outputs. -/
theorem stripMinor : StripMinor := by
  intro E V J _ a z A C M inj transform
  let P : Set ((E ⊕ StripLabels J) ⊕ PairIndex J) := Set.range Sum.inr
  have off (i : E ⊕ StripLabels J) : Sum.inl i ∉ P := by
    rintro ⟨j,eq⟩
    exact Sum.inr_ne_inl eq
  have cancel : ∀ u v : ZMod 2, u + v = 0 ↔ u = v := by decide
  refine (readMinor _ _).mpr ⟨P,Sum.inl,Sum.inl_injective,off,?_⟩
  ext y
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨⟨x,u⟩,rfl⟩,zero,rfl⟩
    have eq : applyRows C x = u := by
      apply inj
      rw [transform]
      exact funext fun j ↦ (cancel _ _).mp (zero _ (Set.mem_range_self j))
    subst u
    refine ⟨x,?_⟩
    exact congrArg (Sum.elim _) (read_pairs C x)
  rintro ⟨x,rfl⟩
  refine ⟨_,⟨(x,applyRows C x),rfl⟩,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact (cancel _ _).mpr (congrFun (transform x).symm j)
  exact congrArg (Sum.elim _) (read_pairs C x).symm

end GroupOptimization.GeneralDeltaIP.Switch
