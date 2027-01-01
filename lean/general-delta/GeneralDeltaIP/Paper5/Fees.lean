import GeneralDeltaChallenges.Paper5Penalties
import GeneralDeltaIP.Paper5.Reward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Why a zero default at the empty set alone does not suffice -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

namespace SingletonFees

variable {V : Type} [Fintype V] [DecidableEq V]

def value (X : Finset V) : ℝ := (X.card : ℝ)

def fee (j : V) (X : Finset V) : ℝ := if j ∈ X then 1 else 0

def terms (V : Type) [DecidableEq V] : Terms V (ZMod 1) V where
  U j := {j}
  cost j X _ p := p = fee j X
  slack _ _ _ := 0

omit [Fintype V] in
theorem pays (j : V) (X : Finset V) (a : ZMod 1) (p : ℝ) :
    (terms V).pay j X a p ↔ p = fee j X := by
  simp [Terms.pay,terms,fee]

omit [Fintype V] in
theorem modular (X Y : Finset V) :
    value (X ∩ Y) + value (X ∪ Y) = value X + value Y := by
  rw [add_comm]
  unfold value
  exact_mod_cast card_union_add_card_inter X Y

theorem data : Tables 1 univ value Set.univ (terms V) := by
  refine ⟨⟨mem_univ _,fun _ _ _ _ ↦ mem_univ _,fun _ _ _ _ ↦ mem_univ _,by simp [value],
    fun {A B} _ _ ↦ (modular A B).ge⟩,Set.mem_univ _,fun _ ↦ by simp [terms],?_,?_,?_,?_,?_,?_⟩
  · intro j X a p h
    rw [(pays _ _ _ _).mp h]
    unfold fee
    split <;> simp
  · intro j X a p q u v
    exact ((pays _ _ _ _).mp u).trans ((pays _ _ _ _).mp v).symm
  · intro j
    simp [pays,fee]
  · intro j A B a b p q _ _ ha hb
    refine ⟨a,b,_,_,rfl,(pays _ _ _ _).mpr rfl,(pays _ _ _ _).mpr rfl,?_⟩
    rw [(pays _ _ _ _).mp ha,(pays _ _ _ _).mp hb]
    by_cases x : j ∈ A <;> by_cases y : j ∈ B <;> simp [terms,fee,x,y]
  · intro A _ B _
    rw [modular]
    simp only [terms,sum_const_zero]
    linarith
  intro X _ a p h _
  have eq : p = fun j ↦ fee j X := funext fun j ↦ (pays _ _ _ _).mp (h j)
  simp [eq,value,fee]

theorem full {P : Finset V} (hit : ∀ X ∈ (univ : Finset (Finset V)),
    0 < value X → (X ∩ P).Nonempty) : P = univ := by
  apply eq_univ_of_forall
  intro j
  obtain ⟨x,hx⟩ := hit {j} (mem_univ _) (by simp [value])
  obtain ⟨u,v⟩ := mem_inter.mp hx
  exact mem_singleton.mp u ▸ v

end SingletonFees

theorem emptyOnlyFails : EmptyOnlyFails := by
  intro law
  obtain ⟨b,hit⟩ := law 1 1 le_rfl le_rfl
  obtain ⟨P,c,h⟩ := hit univ SingletonFees.value Set.univ (SingletonFees.terms (Fin (b+1)))
    (by simp) SingletonFees.data (by simp)
  rw [SingletonFees.full h,card_univ,Fintype.card_fin] at c
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S5
