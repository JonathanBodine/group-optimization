import GeneralDeltaChallenges.ForestCodes
import GeneralDeltaIP.OddChart.Basic

/-! # Finite codes for shared chart differences -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Module
open scoped Classical

theorem alphabet : Alphabet := by
  intro V E _ d L f dim mem small
  let n := finrank ℚ L
  obtain ⟨s,_,_,_,_,inj,_⟩ := OddChart.choose L (n := n) rfl
  choose x bound val using small
  let digits (e : E) (i : Fin n) : Fin 9 :=
    ⟨(x e (s i) + 4).toNat,by
      obtain ⟨lo,hi⟩ := abs_le.mp (bound e (s i))
      omega⟩
  have size : Fintype.card (Fin n → Fin 9) = 9^n := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  let pack := Fintype.equivFinOfCardEq size
  have le : 9^n ≤ 9^d := Nat.pow_le_pow_right (by decide) dim
  refine ⟨fun e ↦ Fin.castLE le (pack (digits e)),?_⟩
  intro e g same
  have valEq := congrArg Fin.val same
  have eq : digits e = digits g := pack.injective (Fin.ext valEq)
  apply inj (mem e) (mem g)
  funext i
  change f e (s i) = f g (s i)
  rw [val,val]
  have h : (x e (s i) + 4).toNat = (x g (s i) + 4).toNat :=
    congrArg Fin.val (congrFun eq i)
  have el := (abs_le.mp (bound e (s i))).1
  have gl := (abs_le.mp (bound g (s i))).1
  rw [show x e (s i) = x g (s i) by omega]

private theorem smallTerm {V : Type} {a : V → ℚ} {b : ℚ} (S : Set V) (t : V)
    (ha : polarity (a t)) (hb : polarity b) :
    ∃ r : ℤ, |r| ≤ 1 ∧ term a S b t = (r : ℚ) := by
  by_cases ht : t ∈ S
  · rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact ⟨1,by decide,by simp [term,mark,ht,ha,hb]⟩
    · exact ⟨-1,by decide,by simp [term,mark,ht,ha,hb]⟩
    · exact ⟨-1,by decide,by simp [term,mark,ht,ha,hb]⟩
    exact ⟨1,by decide,by simp [term,mark,ht,ha,hb]⟩
  exact ⟨0,by decide,by simp [term,mark,ht]⟩

private theorem smallGap {V E : Type} {T : Tree V} (C : Charts T E) (i j : View) (e : E)
    (t : V) : ∃ r : ℤ, |r| ≤ 4 ∧ C.gap i j e t = (r : ℚ) := by
  unfold Charts.gap delta
  split
  · obtain ⟨r,hr,er⟩ := smallTerm (T.P (C.u e)) t (C.signed i t) (C.left e i)
    obtain ⟨s,hs,es⟩ := smallTerm (T.P (C.v e)) t (C.signed i t) (C.right e i)
    obtain ⟨u,hu,eu⟩ := smallTerm (T.P (C.u e)) t (C.signed j t) (C.left e j)
    obtain ⟨v,hv,ev⟩ := smallTerm (T.P (C.v e)) t (C.signed j t) (C.right e j)
    refine ⟨r+s-(u+v),?_,?_⟩
    · simp only [abs_le] at hr hs hu hv ⊢
      omega
    simp only [Pi.sub_apply,column,Pi.add_apply,er,es,eu,ev,Int.cast_sub,Int.cast_add]
  exact ⟨0,by decide,by simp⟩

private theorem sign_eq {x y : ℚ} (hx : polarity x) (hy : polarity y)
    (eq : decide (x = 1) = decide (y = 1)) : x = y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | contradiction

theorem classify : Classify := by
  intro V E _ d T C close
  choose code distinguish using fun i j ↦ alphabet _ (C.gap i j) (close i j)
    (fun e ↦ Submodule.subset_span ⟨e,rfl⟩) (smallGap C i j)
  let Key := (View → Bool × Bool × Bool) × (View × View → Fin (9^d))
  have size : Fintype.card Key = codeCount d := by
    simp only [Key,View,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rfl
  let key (e : E) : Key :=
    ⟨fun i ↦ (decide (C.R e i),decide (C.a e i = 1),decide (C.b e i = 1)),
      fun ij ↦ code ij.1 ij.2 e⟩
  let pack := Fintype.equivFinOfCardEq size
  refine ⟨pack ∘ key,?_⟩
  intro e g same
  have eq := pack.injective same
  have bits (i : View) := congrFun (congrArg Prod.fst eq) i
  refine ⟨?_,?_,?_,fun i j ↦ distinguish i j e g (congrFun (congrArg Prod.snd eq) (i,j))⟩
  · funext i
    have hr : decide (C.R e i) = decide (C.R g i) := congrArg Prod.fst (bits i)
    simpa using hr
  · exact funext fun i ↦ sign_eq (C.left e i) (C.left g i) (congrArg Prod.fst
      (congrArg Prod.snd (bits i)))
  exact funext fun i ↦ sign_eq (C.right e i) (C.right g i) (congrArg Prod.snd
    (congrArg Prod.snd (bits i)))

end GroupOptimization.GeneralDeltaIP.ForestLift
