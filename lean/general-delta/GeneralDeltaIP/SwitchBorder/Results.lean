import GeneralDeltaChallenges.SwitchBorder
import GeneralDeltaIP.SwitchContract.Basic

/-! # Potentials at the paired vertices relative to their common base -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Subdivision Matrix

variable {F W J : Type}

private def relative (o : W) (p : Bits W) (y : Bits (PairIndex J)) : Bits (W ⊕ PairIndex J) :=
  (p ∘ fold J o) + Sum.elim (0 : Bits W) y

private theorem relative_diff (l r : F → W) (o : W) (p : Bits W) (y : Bits (PairIndex J)) :
    diff (ZMod 2) (foot J l o) (tip J r) (relative o p y) =
      Sum.elim (diff (ZMod 2) l r p) (Sum.elim y (fun j ↦ y (j,false) + y (j,true))) := by
  funext e
  rcases e with e | (i | j)
  · change p (r e) + 0 - (p (l e) + 0) = p (r e) - p (l e)
    simp
  · change p o + y i - (p o + 0) = y i
    simp
  change p o + y (j,true) - (p o + y (j,false)) = y (j,false) + y (j,true)
  rw [add_sub_add_left_eq_sub]
  exact (show ∀ a b : ZMod 2, a - b = b + a by decide) _ _

private theorem relative_rows [Fintype W] [Fintype J] (A : PairIndex J → Bits (W ⊕ PairIndex J))
    (o : W) (p : Bits W) (y : Bits (PairIndex J)) :
    applyRows A (relative o p y) =
      applyRows (collect A (fold J o)) p + applyRows (fun i ↦ A i ∘ Sum.inr) y := by
  rw [relative,map_add,(collectRows A (fold J o)).1]
  congr 1
  funext i
  change A i ⬝ᵥ Sum.elim (0 : Bits W) y = (A i ∘ Sum.inr) ⬝ᵥ y
  simp [dotProduct,Fintype.sum_sum_type]

/-- Splitting off the relative potentials yields the strip coordinates and
the additional row readings without imposing any restriction on the potentials. -/
theorem borderSpace : BorderSpace := by
  intro F W J _ _ A l r o
  have calcRead (p : Bits W) (y : Bits (PairIndex J)) :=
    congrArg₂ Sum.elim (relative_diff l r o p y) (relative_rows A o p y)
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    let p := v ∘ Sum.inl
    let y : Bits (PairIndex J) := fun i ↦ v (.inr i) - p o
    have recov : relative o p y = v := by
      funext i
      rcases i with w | j
      · exact add_zero (v (.inl w))
      · exact add_sub_cancel (p o) (v (.inr j))
    refine ⟨(p,y),?_⟩
    have eq := calcRead p y
    rw [recov] at eq
    exact eq.symm
  rintro ⟨⟨p,y⟩,rfl⟩
  exact ⟨relative o p y,calcRead p y⟩

end GroupOptimization.GeneralDeltaIP.Switch
