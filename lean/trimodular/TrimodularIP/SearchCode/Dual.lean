import TrimodularIP.SearchCode.Face
import TrimodularIP.Algorithm.OptimalPrices

/-! # Extracting optimal prices from the computed dual vector -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.FaceLP

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {w : Vec ℤ n}
    {x : Query n} {y : Fractions (m+m)}

def side (X : UnitBox (Fin m) n) (x : Query n) (i : Fin m) :=
  if X.slack (liftQ x) i = 0 then Fin.natAdd m i else Fin.castAdd m i

def prices (X : UnitBox (Fin m) n) (x : Query n) (y : Fractions (m+m)) : Fractions m where
  num i := if i ∈ X.fixed then 0 else y.num (side X x i)
  den i := y.den (side X x i)
  pos _ := y.pos _

theorem prices_val (i : Fin m) :
    liftQ (prices X x y).val i = if i ∈ X.fixed then 0 else liftQ y.val (side X x i) := by
  by_cases hi : i ∈ X.fixed <;> simp [prices,liftQ,Fractions.val,hi]

variable (h : SearchLP.Optimal (rows X) (rhs X ∅ 0) w x y.val)
include h

theorem off_top (i : Fin m) (hi : i ∉ X.fixed) (ht : X.slack (liftQ x) i ≠ 1) :
    liftQ y.val (Fin.castAdd m i) = 0 := by
  have e := h.complement (Fin.castAdd m i)
  rw [← Pi.sub_apply, top] at e
  exact (mul_eq_zero.mp e).resolve_right (by simp [upper,hi,sub_eq_zero,Ne.symm ht])

theorem off_bottom (i : Fin m) (ht : X.slack (liftQ x) i ≠ 0) :
    liftQ y.val (Fin.natAdd m i) = 0 := by
  have e := h.complement (Fin.natAdd m i)
  rw [← Pi.sub_apply, bottom] at e
  exact (mul_eq_zero.mp e).resolve_right (by simp [lower,ht])

theorem optimal_prices :
    X.OptimalPrices (liftQ x) w (liftQ (prices X x y).val ∘ Subtype.val) := by
  constructor
  · intro i
    rw [Function.comp_apply,prices_val]
    split
    · exact le_rfl
    · exact h.nonneg _
  · intro i hi
    rw [Function.comp_apply,prices_val,ite_eq_left (show i.val ∈ X.fixed from hi)]
  intro z hz
  rw [← h.slack z,dotProduct,dotProduct,Fin.sum_univ_add,← Finset.sum_add_distrib,
    ← Fintype.sum_subtype_add_sum_subtype
      (fun i ↦ X.slack (liftQ x) i = 0 ∨ X.slack (liftQ x) i = 1)]
  rw [Finset.sum_eq_zero (f := fun i : {i : Fin m // ¬ (X.slack (liftQ x) i = 0 ∨
      X.slack (liftQ x) i = 1)} ↦
    liftQ y.val (Fin.castAdd m i.val) * (realVec (rhs X ∅ 0) - realMat (rows X) *ᵥ z) (Fin.castAdd m i.val) +
    liftQ y.val (Fin.natAdd m i.val) * (realVec (rhs X ∅ 0) - realMat (rows X) *ᵥ z) (Fin.natAdd m i.val))
    (fun i _ ↦ by
      have a := not_or.mp i.property
      have b : i.val ∉ X.fixed := by
        intro hi
        exact a.1 (((domain X ∅ 0 (by simp [Pattern]) _).mp h.feasible).1.2 _ hi)
      rw [off_top h _ b a.2,off_bottom h _ a.1,zero_mul,zero_mul,add_zero])]
  rw [add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply,prices_val,top,bottom]
  by_cases hf : i.val ∈ X.fixed
  · simp [upper,lower,hf,hz i.val hf]
  rcases i.property with hi|hi
  · rw [changeAt_zero hi,off_top h _ hf (by rw [hi]; norm_num)]
    simp [side,hf,hi,lower,mulVec_sub]
    unfold slack at *
    left
    linarith
  · have hn : X.slack (liftQ x) i.val ≠ 0 := by rw [hi]; norm_num
    rw [changeAt_one hi,off_bottom h _ hn]
    simp [side,hf,hn,upper,mulVec_sub]
    unfold slack at *
    left
    linarith

omit h
section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {w : ∀ i, Vec ℤ (n i)}
    {x : ∀ i, Query (n i)} {y : ∀ i, Fractions (m i + m i)}
    {j : ∀ i, Fin (m i)}

theorem slackZero (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((X i).slack (liftQ (x i)) (j i) = 0))) := by
  have hs := (h.snd.fst.entry hj).addQ ((h.fst.mulVec hx).entry hj)
  refine (hs.eqQ (Run.zeroQ E)).iff fun i ↦ ?_
  unfold slack
  change _ ↔ _ + (realMat _ *ᵥ LP.toReal _) _ = 0
  rw [LP.cast_mul]
  unfold LP.toReal ratVec LP.rational
  norm_cast

theorem sideCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (side (X i) (x i) (j i)).val) := by
  exact ((slackZero h hx hj).iteIdx (h.snd.fst.len.add hj) hj).congr
    fun i ↦ by simp [side,apply_ite Fin.val,Nat.add_comm]

theorem pricesCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hy : SP E (fun i ↦ .fractions (y i))) :
    SP E (fun i ↦ .fractions (prices (X i) (x i) (y i))) := by
  apply Run.both
  · refine h.snd.fst.len.vector fun D l hj ↦ ?_
    have k := sideCode (j := fun i ↦ i.2) (h.pull l) (hx.pull l) hj
    have a := (h.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hj
    exact (a.iteQ (.zeroQ D) ((hy.fst.pull l).entry k)).congr
      fun i ↦ by simp [prices,apply_ite Int.cast]
  · refine h.snd.fst.len.vector fun _ l hj ↦ ?_
    have k := sideCode (j := fun i ↦ i.2) (h.pull l) (hx.pull l) hj
    exact (hy.snd.pull l).entry k

end

end GroupOptimization.TrimodularIP.UnitBox.FaceLP
