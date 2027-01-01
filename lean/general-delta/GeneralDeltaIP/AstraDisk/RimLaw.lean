import GeneralDeltaIP.AstraDisk.CrownFan
import GeneralDeltaIP.RepairCycle.Results

/-! # Exchanging spokes for cyclic rim edges by summation by parts -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V B : Type} {n : B → ℕ} {a b : E → V}
    {v : V → Plane} {p : Gleams n → V} {c : B → Plane}
    {u : E → Plane} {J : E × Bool → Set Plane} {U : B → Set Sphere}
    {Y : Gleams n → Set Plane} {L R : Extended E n → Set Plane} {z : Plane}
    {F : Type} {l r : E → F} {q : Gleams n → F}
open Relations Matrix

open PairRepair

lemma rotate (m : ℕ) (i : Fin (m+1)) : after m i = finRotate _ i := by
  cases i using Fin.lastCases <;> simp [after]

def border (a b : E → V) (p : Gleams n → V) (z : Bits E) (t : Bits (Gleams n)) :=
  ∃ x : Bits V, z = Clique.cuts a b x ∧
    ∀ s i, t ⟨s,i⟩ = x (p ⟨s,i⟩) + x (p ⟨s,finRotate _ i⟩)

def rimTests [Fintype E] [Fintype B] (l r : E → F) (q : Gleams n → F)
    (z : Bits E) (t : Bits (Gleams n)) :=
  ∀ (f : Bits F) (g : Bits B), z ⬝ᵥ Clique.cuts l r f +
    ∑ s, ∑ i, t ⟨s,i⟩ * (f (q ⟨s,i⟩) + g s) = 0

def diff (t : Bits (Gleams n)) (i : Gleams n) := t i + t ⟨i.1,finRotate _ i.2⟩

lemma parts {m : ℕ} (x y : Bits (Fin (m+1))) (g : ZMod 2) :
    ∑ i, (x i + x (finRotate _ i)) * (y i + g) =
    ∑ i, x i * (y i + y ((finRotate _).symm i)) := by
  have eq : ∑ i, x (finRotate _ i) * y i = ∑ i, x i * y ((finRotate _).symm i) := by
    apply Fintype.sum_equiv (finRotate _)
    intro i
    simp
  simp only [add_mul,mul_add,Finset.sum_add_distrib,eq]
  have h : ∑ i, x (finRotate _ i) * g = ∑ i, x i * g :=
    Equiv.sum_comp (finRotate _) (fun i ↦ x i * g)
  rw [h,doubleZero,add_zero]

variable [Fintype E] [Fintype B]

lemma integrate {z : Bits E} {t : Bits (Gleams n)} (k : rimTests l r q z t) :
    ∃ d, diff d = t := by
  have even (s : B) : ∑ i, t ⟨s,i⟩ = 0 := by
    have h := k 0 (fun b ↦ if b = s then 1 else 0)
    rw [map_zero,dotProduct_zero,zero_add,Finset.sum_eq_single s] at h
    · simpa using h
    · intro b _ ne
      simp [ne]
    simp
  choose d h using fun s ↦ (cycleLaws (n s)).2.2 (fun i ↦ t ⟨s,i⟩) (even s)
  refine ⟨fun i ↦ d i.1 i.2,funext ?_⟩
  rintro ⟨s,i⟩
  change d s i + d s (finRotate _ i) = t ⟨s,i⟩
  rw [← rotate]
  exact congrFun (h s) i

lemma exchange {z : Bits E} {t : Bits (Gleams n)} :
    rimTests l r q z (diff t) ↔ speechTests l r q z t := by
  have k (f : Bits F) (g : Bits B) (s : B) :=
    parts (fun i ↦ t ⟨s,i⟩) (fun i ↦ f (q ⟨s,i⟩)) (g s)
  constructor
  · intro r f
    have h := r f 0
    simp only [diff,k f 0] at h
    exact h
  intro h f g
  simp only [diff,k f g]
  exact h f

lemma rim (h : ∀ z t, speech a b p z t ↔ speechTests l r q z t) (z t) :
    border a b p z t ↔ rimTests l r q z t := by
  constructor
  · rintro ⟨x,hx,ht⟩
    have eq : t = diff (x ∘ p) := funext fun ⟨s,i⟩ ↦ ht s i
    rw [eq,exchange,← h]
    exact ⟨x,0,hx,fun i ↦ (zero_add _).symm⟩
  intro k
  obtain ⟨d,rfl⟩ := integrate k
  obtain ⟨x,y,hx,hd⟩ := (h _ _).mpr (exchange.mp k)
  refine ⟨x,hx,fun s i ↦ ?_⟩
  simp only [diff,hd,add_add_add_comm (y s) _ (y s),doubleZero,zero_add]

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
