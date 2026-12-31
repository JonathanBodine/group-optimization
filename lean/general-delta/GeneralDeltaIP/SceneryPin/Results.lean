import GeneralDeltaChallenges.SceneryContract
import GeneralDeltaIP.Scenery.Results
import GeneralDeltaIP.SceneryDivide.Results
import GeneralDeltaIP.RepairBasics.Results

/-! # Contracting a set of graph edges by pinning its values -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations PairRepair

variable {E V : Type} {G : Scene E V} {P A : Set E} {c : V → V}

private theorem rerouted (fixed : ∀ v ∈ G.rim, c v = v) (A : Set E)
    (x : Bits V) (z : Bits E) :
    wave (reroute G c) A x z = wave G A (x ∘ c) z := by
  have same := boundaryValues G (x ∘ c) x (fun v hv ↦ congrArg x (fixed v hv))
  funext e
  simp only [wave,reroute,Function.comp_apply,same]

private theorem vanishes (hc : Collapse G P c) (sub : P ⊆ A)
    (x : Bits V) (z : Bits E) (e : E) (he : e ∈ P) :
    wave (reroute G c) A x z e = 0 := by
  simp only [wave,ite_eq_left (sub he),reroute,Function.comp_apply,hc.constant e he]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

private theorem preserved (hc : Collapse G P c) (sub : P ⊆ A)
    (fixed : ∀ v ∈ G.rim, c v = v) (x : Bits V) (z : Bits E)
    (off : ∀ e ∈ P, wave G A x z e = 0) :
    wave (reroute G c) A x z = wave G A x z := by
  rw [rerouted fixed, hc.preserve x]
  intro e he
  have h := off e he
  rw [wave,ite_eq_left (sub he)] at h
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h

theorem totalPin : TotalPin := by
  intro E V G P c hc sub fixed
  ext u
  rw [totalSpec,mem_cut,totalSpec]
  constructor
  · rintro ⟨x,z,hz,rfl⟩
    exact ⟨⟨x ∘ c,z,hz,(rerouted fixed G.graph x z).symm⟩,vanishes hc sub x z⟩
  rintro ⟨⟨x,z,hz,rfl⟩,off⟩
  exact ⟨x,z,hz,preserved hc sub fixed x z off⟩

theorem shorePin : ShorePin := by
  intro E V M G P c hc S p sub fixed roots
  apply le_antisymm
  · rintro _ ⟨⟨x,z⟩,rfl⟩
    refine mem_cut.mpr ⟨⟨(x ∘ c,z),?_⟩,?_⟩
    · funext i
      cases i with
      | inl e => exact congrFun (rerouted fixed (G.graph \ S) x z.val).symm e
      | inr i => exact congrArg x (roots i)
    rintro _ ⟨e,he,rfl⟩
    exact vanishes hc sub x z.val e he
  intro u hu
  obtain ⟨⟨⟨x,z⟩,rfl⟩,off⟩ := mem_cut.mp hu
  have eq := preserved hc sub fixed x z.val (fun e he ↦ off _ ⟨e,he,rfl⟩)
  refine ⟨(x,z),?_⟩
  funext i
  cases i with
  | inl e => exact congrFun eq e
  | inr _ => rfl

end GroupOptimization.GeneralDeltaIP.Scenery
