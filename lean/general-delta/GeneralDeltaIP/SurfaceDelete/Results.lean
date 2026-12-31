import GeneralDeltaChallenges.SurfaceDelete

/-! # Deleting edges by identifying the adjacent faces -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Relations

variable {E V F I J : Type} {H L : Set E} {c d : E → F} {q : I → F} {r : J → F}
    {g : F → F}

private theorem restrict_dot [Fintype E] (sub : L ⊆ H) (a b : E → V) (x : Bits V)
    (z : Bits E) : word a b L x ⬝ᵥ z = word a b H x ⬝ᵥ Device.keep L z := by
  apply Finset.sum_congr rfl
  intro e _
  change L.indicator (Clique.cuts a b x) e * z e =
    H.indicator (Clique.cuts a b x) e * L.indicator z e
  by_cases he : e ∈ L
  · simp [he,sub he]
  simp [he]

private theorem restrict_reads (sub : L ⊆ H) (idn : Identify c d (H \ L) g)
    (z : Bits E) (s : Bits I) (t : Bits J) :
    reads c d H q r (Device.keep L z) s t ↔
      reads (g ∘ c) (g ∘ d) L (g ∘ q) (g ∘ r) z s t := by
  constructor
  · rintro ⟨f,u,v,edge,left,right⟩
    have const : f ∘ g = f := by
      apply idn.preserve
      intro e he
      have eq : f (c e) + f (d e) = L.indicator z e := edge e he.1
      rw [Set.indicator_of_notMem he.2] at eq
      exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero (f (d e))).symm)
    have fixed (x : F) : f (g x) = f x := congrFun const x
    refine ⟨f,u,v,?_,?_,?_⟩
    · intro e he
      change f (g (c e)) + f (g (d e)) = z e
      rw [fixed,fixed]
      exact (edge e (sub he)).trans (Set.indicator_of_mem he z)
    · intro i
      simp only [Function.comp_apply,fixed,left]
    intro j
    simp only [Function.comp_apply,fixed,right]
  rintro ⟨f,u,v,edge,left,right⟩
  refine ⟨f ∘ g,u,v,?_,left,right⟩
  intro e he
  change f (g (c e)) + f (g (d e)) = L.indicator z e
  by_cases hl : e ∈ L
  · rw [Set.indicator_of_mem hl]
    exact edge e hl
  rw [Set.indicator_of_notMem hl,idn.pin e ⟨he,hl⟩,CharTwo.add_self_eq_zero]

theorem delete : Delete := by
  intro E V F _ m n a b H p y c d q r data L g sub idn
  constructor
  · intro z s t
    rw [← restrict_reads sub idn,← data.law]
    simp only [balanced,restrict_dot sub a b _ z]
  intro x f localEq
  have agree : ∀ e ∈ H, Angular.incident a b x e → (f ∘ g) (c e) = (f ∘ g) (d e) := by
    intro e he hit
    by_cases hl : e ∈ L
    · exact localEq e hl hit
    exact congrArg f (idn.pin e ⟨he,hl⟩)
  obtain ⟨z,all,root⟩ := data.localFaces x (f ∘ g) agree
  exact ⟨z,fun e he ↦ all e (sub he),root⟩

theorem seamDelete : SeamDelete := by
  rintro E I J F H L S c d q r g sub idn ⟨f,left,right,edge⟩ keep
  have const : f ∘ g = f := idn.preserve f fun e he ↦
    edge e he.1 (fun hs ↦ he.2 (keep ⟨hs,he.1⟩))
  refine ⟨f,?_,?_,?_⟩
  · exact (congrArg (fun h ↦ h ∘ q) const).trans left
  · exact (congrArg (fun h ↦ h ∘ r) const).trans right
  intro e he hs
  exact (congrFun const (c e)).trans ((edge e (sub he) hs).trans (congrFun const (d e)).symm)

end GroupOptimization.GeneralDeltaIP.Surface
