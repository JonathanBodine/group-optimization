import GeneralDeltaChallenges.SwitchBorder
import GeneralDeltaIP.SwitchContract.Results

/-! # Composing the two vertex identifications in a border scheme -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Matrix
open scoped Classical

theorem collect_comp {I V W Z : Type} [Fintype V] [Fintype W] [Fintype Z]
    (A : I → Bits V) (f : V → W) (g : W → Z) :
    collect (collect A f) g = collect A (g ∘ f) := by
  have eq (x : Bits Z) :
      applyRows (collect (collect A f) g) x = applyRows (collect A (g ∘ f)) x := by
    rw [(collectRows _ g).1,(collectRows _ f).1,(collectRows _ (g ∘ f)).1]
    rfl
  funext i z
  have h : collect (collect A f) g i ⬝ᵥ Pi.single z 1 = collect A (g ∘ f) i ⬝ᵥ Pi.single z 1 :=
    congrFun (eq (Pi.single z 1)) i
  simpa only [dotProduct_single,mul_one] using h

theorem allStrips_of_border (border : BorderSpace) : AllStrips := by
  intro E F V W J _ _ _ a z l r o q x u scheme A b
  have minor := contract A a z _ _ _ (scheme.1 b)
  rw [border _ l r o,collect_comp,scheme.2.1 b] at minor
  exact minor

end GroupOptimization.GeneralDeltaIP.Switch
