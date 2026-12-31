import GeneralDeltaChallenges.SurfacePin

/-! # Contracting independent edges preserves the surface data -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Angular

theorem pinOf (pinLaw : PinLaw) (pinFlat : PinFlat) : Pin := by
  intro E V F _ m n a b H p y c d q r data P g sub idn ind sep
  constructor
  · intro z s t
    rw [pinLaw a b H P p y g sub idn]
    constructor
    · rintro ⟨w,hw,agree⟩
      obtain ⟨f,u,v,edge,left,right⟩ := (data.law w s t).mp hw
      exact ⟨f,u,v,fun e he ↦ (edge e he.1).trans (agree e he),left,right⟩
    rintro ⟨f,u,v,edge,left,right⟩
    exact ⟨Clique.cuts c d f,(data.law _ s t).mpr ⟨f,u,v,fun _ _ ↦ rfl,left,right⟩,edge⟩
  intro x f flat
  have all := pinFlat data sub idn ind sep x f flat
  have chooseValue (w : V) : ∃ z : ZMod 2, (g w ≠ x → z = 0) ∧
      (g w = x → (∀ e ∈ H, incident a b w e → f (c e) = z ∧ f (d e) = z) ∧
        ∀ i, p i = w → f (q i) = z) := by
    by_cases hit : g w = x
    · have localEq (e) (he : e ∈ H) (inc : incident a b w e) : f (c e) = f (d e) := by
        apply all e he
        exact inc.imp (fun ha ↦ (congrArg g ha).trans hit) (fun hb ↦ (congrArg g hb).trans hit)
      obtain ⟨z,hz⟩ := data.localFaces w f localEq
      exact ⟨z,fun h ↦ (h hit).elim,fun _ ↦ hz⟩
    exact ⟨0,fun _ ↦ rfl,fun h ↦ (hit h).elim⟩
  choose h zero value using chooseValue
  have fixed : h ∘ g = h := by
    apply idn.preserve
    intro e he
    have eq := idn.pin e he
    by_cases ha : g (a e) = x
    · have hb := eq.symm.trans ha
      exact ((value _ ha).1 e (sub he) (Or.inl rfl)).1.symm.trans
        ((value _ hb).1 e (sub he) (Or.inr rfl)).1
    exact (zero _ ha).trans (zero _ (fun hb ↦ ha (eq.trans hb))).symm
  have atX (w : V) (hw : g w = x) : h w = h x :=
    (congrFun fixed w).symm.trans (congrArg h hw)
  refine ⟨h x,?_,?_⟩
  · rintro e he (ha|hb)
    · rw [← atX (a e) ha]
      exact (value _ ha).1 e he.1 (Or.inl rfl)
    rw [← atX (b e) hb]
    exact (value _ hb).1 e he.1 (Or.inr rfl)
  intro i hi
  exact ((value (p i) hi).2 i rfl).trans (atX _ hi)

end GroupOptimization.GeneralDeltaIP.Surface
