import GeneralDeltaChallenges.CliqueWire
import GeneralDeltaIP.CliqueTracePins.Results
import GeneralDeltaIP.CliqueRead.Results

/-! # Simultaneous pins for a family of private link readings -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Binary Matrix Function
open scoped Classical

variable {E M C : Type} {k : ℕ} {A : Space E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {r : C → M} {h : C → Reading M k} {J : C → Set E} {slot : C → M → E}

private theorem independent_pins (split : Independent A tag)
    (rel : ∀ i, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g (r i) (h i) (J i) (slot i))
    (x : Bits E) (hx : x ∈ A) (sub : support x ⊆ {e | e ∈ J (tag e)}) : x = 0 := by
  funext e
  let S := tag ⁻¹' {tag e}
  have mem : S.indicator x ∈ privateSpace A tag (tag e) :=
    Wing.mem_center_iff.mpr ⟨split {tag e} x hx,fun _ hi ↦ Set.indicator_of_notMem hi x⟩
  have small : support (S.indicator x) ⊆ J (tag e) := by
    intro v hv
    have inside : v ∈ S := by
      by_contra out
      exact hv (Set.indicator_of_notMem out x)
    have nz : x v ≠ 0 := fun zero ↦ hv ((Set.indicator_of_mem inside x).trans zero)
    have eq : tag v = tag e := inside
    exact eq ▸ (show v ∈ J (tag v) from sub nz)
  have zero := (rel (tag e)).indep _ mem small
  exact (Set.indicator_of_mem (show e ∈ S from rfl) x).symm.trans (congrFun zero e)

private theorem slot_word
    (rel : ∀ i, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g (r i) (h i) (J i) (slot i))
    (z : Wire (boundary A tag f) r) :
    ∃ w, LocalWord A {e | e ∈ J (tag e)} tag (slot z.val.1 z.target) w ∧
      f w = pair z.source z.target ∧ g w = Wire.gain h z := by
  obtain ⟨inSlot,_,w,hw,sub,one,fw,gw⟩ :=
    (rel z.val.1).link z.target z.property.1 z.property.2
  refine ⟨w,⟨hw.1,one,?_⟩,fw,gw⟩
  intro e he
  rcases sub he with eq|mem
  · subst e
    exact ⟨.inl rfl,rfl⟩
  have cell : tag e = z.val.1 := (rel z.val.1).inside mem
  have same : tag (slot z.val.1 z.target) = z.val.1 := inSlot
  exact ⟨.inr (show e ∈ J (tag e) by rwa [cell]),cell.trans same.symm⟩

theorem wireMinor : WireMinor := by
  intro E M C _ _ _ k A U tag f g r h duality split release
  choose J slot rel using release
  let P := {e | e ∈ J (tag e)}
  obtain ⟨read,realize⟩ := tracePins U A P f g duality (independent_pins split rel)
  let q (z : Wire (boundary A tag f) r) := slot z.val.1 z.target
  have value (x) (hx : x ∈ center U P) (p u) (tr : Traced A f g x p u)
      (z : Wire (boundary A tag f) r) :
      x (q z) = p z.source + p z.target + Wire.gain h z ⬝ᵥ u := by
    obtain ⟨w,loc,fw,gw⟩ := slot_word rel z
    exact (loc.dot hx).symm.trans ((tr w loc.1).trans (by rw [fw,gw,ScalarChoices.pair_dot]))
  refine ⟨P,q,?_,?_⟩
  · intro x hx
    obtain ⟨p,u,tr⟩ := read x hx
    exact ⟨p,u,value x hx p u tr⟩
  intro p u
  obtain ⟨x,hx,tr⟩ := realize p u
  exact ⟨x,hx,value x hx p u tr⟩

end GroupOptimization.GeneralDeltaIP.Clique
