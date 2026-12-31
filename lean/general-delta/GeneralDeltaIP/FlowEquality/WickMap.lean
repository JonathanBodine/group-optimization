import GeneralDeltaIP.FlowEquality.WickBasic

/-! # Transport and polynomial specialization of pairing sums -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

variable {U V K F : Type} [Field K] [Field F]

theorem pf_rel (R : K → F → Prop) (one : R 1 1) (zero : R 0 0)
    (mul : ∀ {a b c d}, R a b → R c d → R (a*c) (b*d))
    (sub : ∀ {a b c d}, R a b → R c d → R (a-c) (b-d))
    (f : U → V) (A : U → U → K) (B : V → V → F)
    (ent : ∀ x y, R (A x y) (B (f x) (f y))) (L : List U) :
    R (pf A L) (pf B (L.map f)) := by
  suffices h : ∀ (n : ℕ) (L : List U), R (expand A n L) (expand B n (L.map f)) by
    simpa only [pf,List.length_map] using h L.length L
  intro n
  induction n with
  | zero => intro L; cases L; exact one; exact zero
  | succ n ih =>
    have contract_rel (x : U) (T : List U) (P : List U → K) (Q : List V → F)
        (rel : ∀ M, R (P M) (Q (M.map f))) :
        R (contract (A x) P T) (contract (B (f x)) Q (T.map f)) := by
      induction T generalizing P Q with
      | nil => exact zero
      | cons y T rec =>
        exact sub (mul (ent x y) (rel T))
          (rec (fun M ↦ P (y :: M)) (fun M ↦ Q (f y :: M)) (fun M ↦ rel (y :: M)))
    intro L
    cases L with
    | nil => exact one
    | cons x L => exact contract_rel x L _ _ ih

theorem pf_map (f : U → V) (B : V → V → K) (L : List U) :
    pf B (L.map f) = pf (fun x y ↦ B (f x) (f y)) L :=
  (pf_rel Eq rfl rfl (fun e g ↦ congrArg₂ _ e g) (fun e g ↦ congrArg₂ _ e g)
    f (fun x y ↦ B (f x) (f y)) B (fun _ _ ↦ rfl) L).symm

end GroupOptimization.GeneralDeltaIP.Flow.Wick
