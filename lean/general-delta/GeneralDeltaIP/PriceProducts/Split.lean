import GeneralDeltaIP.PriceProducts.Restrict
import GeneralDeltaIP.CutPrice.Pair
import GeneralDeltaIP.DisplayJoin.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.Product

open Finset Matrix Module GroupConstrainedIP Gain DisplayTree Binary Replication
open scoped Classical

variable {n D : ℕ}

def side (X : Finset (Fin n)) (i : Fin n) := decide (i ∉ X)

theorem left_side (X : Finset (Fin n)) : Cut.shore (side X) false = ↑X := by
  ext i
  simp [Cut.shore,side]

theorem right_side (X : Finset (Fin n)) :
    Cut.shore (side X) true = (↑X : Set (Fin n))ᶜ := by
  ext i
  simp [Cut.shore,side]

private theorem both (S : Set (Fin n)) (U : Submodule ℚ (S → ℚ))
    (V : Submodule ℚ (↥(Sᶜ : Set (Fin n)) → ℚ)) :
    project (cutSum S U V) S = U ∧ project (cutSum S U V) Sᶜ = V := by
  constructor
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact (mem_cutSum.mp hx).1
    intro w hw
    obtain ⟨x,zero,eq⟩ := exists_zero_extension S w
    exact ⟨x,mem_cutSum.mpr ⟨eq.symm ▸ hw,zero.symm ▸ V.zero_mem⟩,eq⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (mem_cutSum.mp hx).2
  intro w hw
  obtain ⟨x,zero,eq⟩ := exists_zero_extension Sᶜ w
  rw [compl_compl] at zero
  exact ⟨x,mem_cutSum.mpr ⟨zero.symm ▸ U.zero_mem,eq.symm ▸ hw⟩,eq⟩

structure Fits (E : Encoding) (D : ℕ) (X : Finset (Fin n)) (B : Block n) : Prop where
  full : LinearIndependent ℚ (overQ (restrictCols X B.T)).row
  cap : Cap.rho (Cap.rowSpace (restrictCols X B.T)) ≤ D
  data : E X.card (Cap.rowSpace (restrictCols X B.T)) B.extra

private theorem fits {E : Encoding} {X : Finset (Fin n)} {B : Block n}
    {L : Rational n} {s : Fin n → Bool} {d : Bool} {S : Set (Fin n)}
    (proj : Cut.Projects L s d B) (side_eq : Cut.shore s d = S)
    (e : Fin X.card ≃ S) (enum : Subtype.val ∘ e = X.orderEmbOfFin rfl)
    {V : Rational X.card} (space : project L S = copies V e.symm)
    (cap : Cap.rho V ≤ D) (data : E X.card V B.extra) : Fits E D X B := by
  have pad := proj.space
  rw [side_eq,space] at pad
  have eq : Cap.rowSpace (restrictCols X B.T) = V := by
    refine (show Cap.rowSpace (restrictCols X B.T) =
      copies (Cap.rowSpace B.T) (X.orderEmbOfFin rfl) from span_read _ _).trans ?_
    rw [← enum,← copies_comp,pad]
    change copies (project (padded S (copies V e.symm)) S) e = V
    rw [project_padded]
    exact copies_leftInverse V (show Function.RightInverse e e.symm from e.symm_apply_apply)
  refine ⟨?_,eq.symm ▸ cap,eq.symm ▸ data⟩
  have li := proj.full
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank] at li ⊢
  change _ = finrank ℚ (Cap.rowSpace B.T) at li
  change _ = finrank ℚ (Cap.rowSpace (restrictCols X B.T))
  rw [eq,li,pad,padded,finrank_cutSum,finrank_copies_equiv]
  simp

structure Pair (E : Encoding) (D : ℕ) (X : Finset (Fin n)) (T : Rational n)
    (A : Duo n) : Prop where
  split : T = A.space
  support : A.Supported
  side_eq : A.side = side X
  left : Fits E D X (A.part false)
  right : Fits E D Xᶜ (A.part true)

theorem pair {E : Encoding} {X : Finset (Fin n)} {L R : Block n} {T : Rational n}
    {V : Rational X.card} {Y : Rational Xᶜ.card}
    (l : Cut.Projects T (side X) false L) (r : Cut.Projects T (side X) true R)
    (whole : T = assemble X V Y) (cap : Cap.rho T ≤ D)
    (left : E X.card V L.extra) (right : E Xᶜ.card Y R.extra) :
    Pair E D X T (Cut.glued (side X) L R) := by
  subst T
  rw [joinCap] at cap
  obtain ⟨a,b⟩ := both (↑X : Set (Fin n)) (copies V (X.orderIsoOfFin rfl).symm)
    (copies Y (outside X).symm)
  refine ⟨?_,?_,rfl,?_,?_⟩
  · rw [Cut.glued_space l r,Cut.separate,left_side,assemble,a,b]
  · intro d
    cases d
    · exact l.support
    exact r.support
  · exact fits l (left_side X) (X.orderIsoOfFin rfl).toEquiv rfl a
      ((Nat.le_mul_of_pos_right _ (Cap.rho_pos Y)).trans cap) left
  exact fits r (right_side X) (outside X) rfl b
    ((Nat.le_mul_of_pos_left _ (Cap.rho_pos V)).trans cap) right

end GroupOptimization.GeneralDeltaIP.Terminals.Product
