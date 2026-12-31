import GeneralDeltaIP.PriceProducts.Offers
import GeneralDeltaIP.CutRows.Results
import GeneralDeltaIP.CapRecursion.Choice
import GeneralDeltaIP.RegularBase.Base

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix GroupConstrainedIP Gain Cap DisplayTree
open GroupSFM GroupSFM.Machine Certificates TrimodularIP.Margin
open scoped Classical

namespace Product

variable {E : Encoding} {D g : ℕ}

private def node (E : Encoding) : Encoding := fun n T z ↦
  ∃ (X : Finset (Fin n)) (V : Rational X.card) (Y : Rational Xᶜ.card) (l r : Value),
    T = assemble X V Y ∧ E _ V l ∧ E _ Y r ∧ z = .pair (.mask X) (.pair l r)

private theorem nodePricing (solve : BasePricingAt E D g) : BasePricingAt (node E) D g := by
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  choose X V Y l r eq left right enc using fun i ↦ (ready i).display
  have payload := arg.snd.snd.fst.congr enc
  have bits : Binary src (fun i ↦ Cut.mask (side (X i))) := by
    refine Binary.map arg.fst payload.fst fun _ s ↦ s.len.vec fun _ t j ↦ ?_
    exact ((s.pull t).mem j).neg
  have mat : Binary src (fun i ↦ .integerMatrix (J i).T) := arg.snd.fst.fst
  obtain ⟨L,lc,hl⟩ := Cut.shoreCode false arg.fst mat bits
  obtain ⟨R,rc,hr⟩ := Cut.shoreCode true arg.fst mat bits
  let A := fun i ↦ Cut.glued (side (X i)) {L i with extra := l i} {R i with extra := r i}
  have parts : Binary src (fun i ↦ (A i).input) :=
    bits.pair ((lc.fst.pair payload.snd.fst).pair (rc.fst.pair payload.snd.snd))
  refine optimize (J := J) (A := A) (X := X) solve ?_ (fun i ↦ (ready i).full)
    (fun i ↦ (ready i).order) arg payload.fst parts
  intro i
  exact pair ⟨(hl i).1,(hl i).2.1,(hl i).2.2⟩ ⟨(hr i).1,(hr i).2.1,(hr i).2.2⟩
    (eq i) (ready i).cap (left i) (right i)

private def terminal (E : Encoding) : Encoding := fun n L z ↦ n = 0 ∨ E n L z

private theorem terminalPricing (solve : BasePricingAt E D g) :
    BasePricingAt (terminal E) D g := by
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have dim : Binary src (fun i ↦ .idx (J i).n) := arg.snd.snd.snd.snd.snd.len
  have pos : Binary src (fun i ↦ .bit (decide (0 < (J i).n))) :=
    Binary.map arg.fst dim fun F n ↦ (Run.zero F).lt n
  refine Procedure.branch pos ?_ ?_
  · obtain ⟨q,d,e,run⟩ := solve
    exact ⟨q,d,e,fun i ↦ run (J i.val) ⟨(ready _).full,(ready _).cap,(ready _).order,
      (ready i.val).display.resolve_left (Nat.ne_of_gt i.property)⟩ (I i.val) (c i.val)⟩
  obtain ⟨q,d,e,run⟩ := regularBase D g
  refine ⟨q,d,e,fun i ↦ run (J i.val)
    ⟨(ready _).full,(ready _).cap,(ready _).order,?_⟩ (I i.val) (c i.val)⟩
  have zero := Nat.eq_zero_of_not_pos i.property
  have eq : rowSpace (J i.val).T = ⊥ := by
    apply eq_bot_iff.mpr
    intro x _
    rw [Submodule.mem_bot]
    funext j
    have hj := j.isLt
    omega
  change rho (rowSpace (J i.val).T) ≤ 1
  rw [eq,rho_bot]

private theorem leaf_choice {F : Encoding} {n : ℕ} {L : Rational n} {z : Value}
    (h : leaf E n L z) : Cut.choice (terminal E) F n L z := by
  rcases h with ⟨zero,eq⟩ | ⟨v,hv,eq⟩
  · exact .inl ⟨.bit false,eq,.inl zero⟩
  exact .inl ⟨v,eq,.inr hv⟩

theorem price (solve : BasePricingAt E D g) (h : ℕ) :
    BasePricingAt (products E h) D g := by
  have stop := terminalPricing solve
  induction h with
  | zero =>
    exact Cut.weaken (fun _ _ _ cap data ↦ ⟨cap,leaf_choice data⟩)
      (Cut.choicePrice _ _ D g stop solve)
  | succ h ih =>
    refine Cut.weaken ?_ (Cut.choicePrice _ _ D g stop (nodePricing ih))
    intro n L z cap data
    refine ⟨cap,?_⟩
    rcases data with one | ⟨X,V,Y,l,r,eq,left,right,enc⟩
    · exact leaf_choice one
    exact .inr ⟨_,enc,X,V,Y,l,r,eq,left,right,rfl⟩

end Product

theorem priceProducts : PriceProducts := fun _ h _ _ _ solve ↦ Product.price solve h

end GroupOptimization.GeneralDeltaIP.Terminals
