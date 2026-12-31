import GeneralDeltaIP.BranchCode.Offer
import GeneralDeltaIP.StepCode.Calls

/-! # Checking the original equations after a comparison call -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.Panel

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {D : Ω → Panel} {k L M : ℕ}
  {I : ∀ i, Box (D i).J.n} {c : ∀ i, Fin (D i).J.n → ℤ} {v : ∀ i, Fin (D i).j → ℤ}
  {f : ∀ i, Fin (D i).J.h → ℤ} {t : ∀ i, Fin (D i).J.r → ℤ}

theorem checkCode {x : ∀ i, Fin (D i).J.n → ℤ}
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (word : Binary src (fun i ↦ .integerVector (x i))) :
    Binary src (fun i ↦ .bit (decide ((D i).H *ᵥ x i = (D i).b))) := by
  refine Binary.map arg.fst.fst.fst (arg.snd.pair word) fun _ h ↦ ?_
  have a := h.fst.fst.matrixVecZ h.snd
  have b := h.fst.snd.fst
  refine (b.len.all (R := fun i j ↦ ((D i).H *ᵥ x i) j = (D i).b j) ?_).iff
    (fun _ ↦ funext_iff.symm)
  exact fun _ l j ↦ (((a.pull l).entry j).eqQ ((b.pull l).entry j)).iff fun _ ↦ by norm_cast

theorem validate
    (h : ∀ i, (D i).Valid k L) (read : ∀ i, (D i).Reads M (v i) (f i) (t i))
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (call : Procedure src (fun i ↦ ((D i).J.retarget (f i) (t i)).optimal (I i) (c i))) :
    Procedure src (fun i ↦ (D i).Offer (I i) (c i) (v i)) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst.fst.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst.fst.fst false
  have empty : Binary src (fun _ ↦ noResult) := no.pair no
  refine StepCode.dispatch (Y := fun i ↦ Fin (D i).J.n → ℤ)
    (pack := fun _ ↦ Value.integerVector) call ?_ ?_
  · intro Ξ π x word hx
    have test := checkCode (D := fun i ↦ D (π i)) (I := fun i ↦ I (π i))
      (c := fun i ↦ c (π i)) (x := x) (arg.pull π) word
    refine Procedure.branch test ?_ ?_
    · refine (((yes.pull π).pair word).pull Subtype.val).result fun i ↦ ?_
      have hw := (hx i.val).1
      exact .inr ⟨x i.val,rfl,⟨hw.1,i.property,hw.2.2.1⟩,
        fun y hy hp ↦ (hx i.val).2 y ((read _).exact hy hp)⟩
    refine ((empty.pull π).pull Subtype.val).result fun i ↦ .inl ⟨rfl,?_⟩
    rintro ⟨y,hy,hp⟩
    exact i.property ((h _).transmit hy ((read _).exact hy hp) (hx i.val).1).2.1
  · intro Ξ π none
    refine (empty.pull π).result fun i ↦ .inl ⟨rfl,?_⟩
    rintro ⟨y,hy,hp⟩
    exact none i ⟨y,(read _).exact hy hp⟩

end GroupOptimization.GeneralDeltaIP.Gain.Panel
