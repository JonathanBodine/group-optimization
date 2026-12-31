import GeneralDeltaChallenges.MatesFill
import GeneralDeltaIP.MatesBase.Results

/-! # Retained terminals and filling the gaps on each shore -/

namespace GroupOptimization.GeneralDeltaIP.Mates

open Signal Relations Function
open scoped Classical

theorem shores : Shores := by
  intro n m M N g h
  have order (u v : Label n) : index (g u) < index (g v) ↔ index u < index v := by
    refine ⟨fun lt ↦ ?_,h.ordered u v⟩
    rcases lt_trichotomy (index u) (index v) with less | eq | more
    · exact less
    · exact (lt.ne (congrArg (index ∘ g) (coordinates.1 eq))).elim
    exact (lt.asymm (h.ordered v u more)).elim
  have side (b : Bool) (i : Fin (n+1)) : g (i,b) = (shore g b i,b) :=
    Prod.ext rfl (h.side _)
  refine ⟨?_,?_,?_,side,?_⟩
  · intro i j eq
    apply coordinates.1
    exact le_antisymm (le_of_not_gt (fun lt ↦ (h.ordered j i lt).ne (congrArg index eq.symm)))
      (le_of_not_gt (fun lt ↦ (h.ordered i j lt).ne (congrArg index eq)))
  · intro i
    rw [primary,← h.paired,order]
    rfl
  · intro b i j lt
    have cmp := h.ordered (i,b) (j,b) ((coordinates.2.2.1 i j b).mpr lt)
    rw [side,side] at cmp
    exact (coordinates.2.2.1 _ _ b).mp cmp
  intro b j
  constructor
  · rintro ⟨⟨i,c⟩,eq⟩
    rw [side] at eq
    obtain ⟨e,rfl⟩ := Prod.mk.inj eq
    exact ⟨i,e⟩
  rintro ⟨i,rfl⟩
  exact ⟨(i,b),side b i⟩

theorem anchors : Anchors := by
  intro n m M N g h
  have prev (b : Bool) (i : Fin m) (hi : i ∈ holes N g b) : primary N (i.castSucc,b) := by
    by_contra notFirst
    refine hi.2 (h.anchored ⟨hi.1,?_⟩)
    rintro ⟨j,eq,hj⟩
    have e : j = i := Fin.succ_injective _ eq
    exact notFirst (e ▸ hj)
  refine ⟨prev,?_⟩
  intro v ok zero
  have retained (i : Label m) (hi : i ∈ Set.range g) : v i = 0 := by
    obtain ⟨j,rfl⟩ := hi
    exact congrFun zero j
  rintro ⟨i,b⟩
  induction i using Fin.induction with
  | zero =>
    intro hi
    apply retained
    refine h.anchored ⟨hi,?_⟩
    rintro ⟨j,eq,_⟩
    exact Fin.succ_ne_zero j eq
  | succ i ih =>
    intro hi
    by_cases hit : (i.succ,b) ∈ Set.range g
    · exact retained _ hit
    have hole : i ∈ holes N g b := ⟨hi,hit⟩
    exact (ok b i hole).symm.trans (ih (prev b i hole))

theorem fill : Fill := by
  intro n m M N g h v
  let row (b : Bool) := Fin.induction (motive := fun _ : Fin (m+1) ↦ ZMod 2)
    (v (0,b)) (fun i a ↦ if (i.succ,b) ∈ Set.range g then v (i.succ,b) else a)
  let w : Bits (Label m) := fun i ↦ row i.2 i.1
  have keep (i : Label m) (hi : i ∈ Set.range g) : w i = v i := by
    obtain ⟨j,b⟩ := i
    change row b j = v (j,b)
    cases j using Fin.cases with
    | zero => rfl
    | succ j => simp only [row, Fin.induction_succ, ite_eq_left hi]
  have copy (b : Bool) (i : Fin m) (off : (i.succ,b) ∉ Set.range g) :
      w (i.castSucc,b) = w (i.succ,b) := by
    change row b i.castSucc = row b i.succ
    simp only [row, Fin.induction_succ, ite_eq_right off]
  refine ⟨w,fun i ↦ keep _ (Set.mem_range_self i),copy,?_⟩
  intro ok i hi
  have agree : joined N g (w - v) := by
    intro b j hj
    rw [Pi.sub_apply,Pi.sub_apply,copy b j hj.2,ok b j hj]
  have zero : (w - v) ∘ g = 0 :=
    funext fun j ↦ sub_eq_zero.mpr (keep _ (Set.mem_range_self j))
  exact sub_eq_zero.mp ((anchors h).2 _ agree zero i hi)

end GroupOptimization.GeneralDeltaIP.Mates
