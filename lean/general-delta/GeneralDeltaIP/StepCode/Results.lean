import GeneralDeltaIP.StepCode.Calls

/-! # Executing one iteration of price separation

Infeasibility of the stored inequalities refutes the threshold. A price
that passes those tests is checked against the entire relaxed set by
one optimization. A violation supplies a cheapest word at a new gain.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω Ξ : Type} {J : Ω → Task}

namespace StepCode

/-- Return a terminal decision using the index unit of the request. -/
private theorem answer {src : Ξ → Value} (arg : Binary src (fun _ ↦ .idx 1)) (b : Bool) :
    Binary src (fun _ ↦ .pair (.bit false) (.bit b)) :=
  Act.pair (Act.bool arg false) (Act.bool arg b)

theorem priced (h : FactorCode J) (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ} {V : Ξ → ℤ}
    {xs : ∀ i, List (Fin (J (π i)).n → ℤ)} {src : Ξ → Value}
    (ht : ∀ i, (J (π i)).fiber.ThresholdAt (J (π i)).S)
    (hs : ∀ i, Oracles.Stored (J (π i)).fiber (I i) (J (π i)).S (c i) (xs i))
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (p : ∀ i, Price (J (π i)).r) (price : Binary src (fun i ↦ (p i).encode))
    (hp : ∀ i, ∀ x ∈ xs i, (J (π i)).fiber.Cut (c i) (V i) x (p i).val) :
    Procedure src (fun i ↦ stepReply (J (π i)) (I i) (c i) (V i) (xs i)) := by
  have seed := arg.fst.fst.fst
  have done := answer seed.fst true
  have obj := Binary.map seed (arg.pair price) fun _ a ↦
    objective a.fst.fst.fst.snd.fst.fst a.fst.fst.snd.snd a.snd
  have query := arg.fst.fst.pair (arg.fst.snd.fst.pair obj)
  have opt := minimize h π query
  refine dispatch (Y := fun i ↦ Fin (J (π i)).n → ℤ)
    (pack := fun _ ↦ Value.integerVector) opt ?_ ?_
  · intro Λ f x word hx
    have cmp := Binary.map (seed.pull f)
      (((obj.pair arg.snd).pair (arg.fst.fst.snd.fst.snd.pair price)).pull f |>.pair word)
      fun _ a ↦ test a.fst.fst.fst a.fst.fst.snd a.fst.snd.fst a.fst.snd.snd a.snd
    refine Procedure.branch cmp ?_ ?_
    · refine ((done.pull f).pull Subtype.val).result fun i ↦ ?_
      refine Or.inl ⟨true,rfl,fun _ ↦ (ht (f i.val) _ _ _).mpr ⟨(p (f i.val)).val,?_⟩,
        fun _ ↦ rfl⟩
      intro y hy
      exact ((p (f i.val)).cut_iff _ _ _ _).mpr
        (i.property.trans ((hx i.val).2 y hy))
    · have tag : Binary src (fun _ ↦ .bit true) := Act.bool seed.fst true
      refine (((tag.pull f).pair word).pull Subtype.val).result fun i ↦ ?_
      exact Or.inr ⟨x i.val,rfl,(hs (f i.val)).add (p := p (f i.val))
        (hx i.val).1 (hx i.val).2 (hp (f i.val)) i.property⟩
  · intro Λ f empty
    refine (done.pull f).result fun i ↦ ?_
    exact Or.inl ⟨true,rfl,fun _ ↦ (ht (f i) _ _ _).mpr
      ⟨(p (f i)).val,fun y hy ↦ (empty i ⟨y,hy⟩).elim⟩,fun _ ↦ rfl⟩

end StepCode

/-- One uniform binary-time step, starting with any valid stored list. -/
theorem FactorCode.step (h : FactorCode J) (R M : ℕ) (good : ∀ i, (J i).Good R M)
    {Ξ : Type} (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ} {V : Ξ → ℤ}
    {xs : ∀ i, List (Fin (J (π i)).n → ℤ)} {src : Ξ → Value}
    (hs : ∀ i, Oracles.Stored (J (π i)).fiber (I i) (J (π i)).S (c i) (xs i))
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (list : Binary src (fun i ↦ WordList.encode (xs i))) :
    Procedure src (fun i ↦ stepReply (J (π i)) (I i) (c i) (V i) (xs i)) := by
  have call := StepCode.prices R M (fun i ↦ good (π i)) hs arg list
  refine StepCode.dispatch (Y := fun i ↦ Price (J (π i)).r)
    (pack := fun _ ↦ Price.encode) call ?_ ?_
  · intro Λ f p price hp
    exact StepCode.priced h (fun i ↦ π (f i)) (fun i ↦ (good (π (f i))).2.2.2)
      (fun i ↦ hs (f i)) (arg.pull f) p price hp
  · intro Λ f infeasible
    refine ((StepCode.answer arg.fst.fst.fst.fst false).pull f).result fun i ↦ ?_
    refine Or.inl ⟨false,rfl,by simp,fun lower ↦ ?_⟩
    obtain ⟨p,hp⟩ := ((good (π (f i))).2.2.2 _ _ _).mp lower
    exact (infeasible i ⟨p,fun x hx ↦ hp x ((hs (f i)).1 x hx).1⟩).elim

end GroupOptimization.GeneralDeltaIP.Gain
