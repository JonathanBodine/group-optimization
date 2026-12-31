import GeneralDeltaChallenges.GridReduction
import GeneralDeltaIP.GridTransfer.Minor

/-! # Linear combinations of the unit face boundaries

Each of the four sides places the coefficient of a square on one grid
edge. At a shared edge only the two adjacent coefficients contribute.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid.Faces

open Binary Function Finset

variable {I J : Type} [Fintype I] [DecidableEq J]

def scatter (f : I → J) : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
  ∑ i, (LinearMap.proj i).smulRight (Pi.single (f i) 1)

theorem at_image {f : I → J} (inj : Injective f) (x : I → ZMod 2) (i : I) :
    scatter f x (f i) = x i := by
  rw [scatter,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro k _ ne
  simp [show f i ≠ f k from fun eq ↦ ne (inj eq.symm)]

theorem off_image {f : I → J} {j : J} (away : ∀ i, f i ≠ j) (x : I → ZMod 2) :
    scatter f x j = 0 := by
  simp [scatter,LinearMap.sum_apply,Finset.sum_apply,Ne.symm (away _)]

theorem dot [Fintype J] (f : I → J) (x : I → ZMod 2) (y : J → ZMod 2) :
    y ⬝ᵥ scatter f x = ∑ i, x i * y (f i) := by
  simp [scatter,LinearMap.sum_apply,dotProduct_sum,dotProduct_smul,dotProduct_single]

variable {n : ℕ}

abbrev Face (n : ℕ) := Fin n × Fin n

def bottom (x : Face n) : Edge n := .inl (x.1,x.2.castSucc)
def top (x : Face n) : Edge n := .inl (x.1,x.2.succ)
def left (x : Face n) : Edge n := .inr (x.1.castSucc,x.2)
def right (x : Face n) : Edge n := .inr (x.1.succ,x.2)

theorem bottom_inj : Injective (bottom (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [bottom]

theorem top_inj : Injective (top (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [top]

theorem left_inj : Injective (left (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [left]

theorem right_inj : Injective (right (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [right]

def cycle (n : ℕ) : (Face n → ZMod 2) →ₗ[ZMod 2] (Edge n → ZMod 2) :=
  scatter bottom - scatter top - scatter left + scatter right

theorem perpendicular : LinearMap.range (cycle n) ≤ dual (gradient n) := by
  rintro _ ⟨x,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨y,rfl⟩
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,dotProduct_add,dotProduct_sub,dot,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ _
  simp [bottom,top,left,right,difference]
  ring

def across : Edge n → Edge (n+1)
  | .inl (i,j) => right (i.castSucc,j)
  | .inr (i,j) => top (i,j.castSucc)

theorem across_inj : Injective (across (n := n)) := by
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) <;> simp [across,right,top]

theorem value (x : Face (n+1) → ZMod 2) (e : Edge n) :
    cycle (n+1) x (across e) = difference n x e := by
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply]
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · let a := across (Sum.inl (i,j))
    have zero₁ : scatter bottom x a = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    have zero₂ : scatter top x a = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    have l : scatter left x a = x (i.succ,j) := at_image left_inj x (i.succ,j)
    have r : scatter right x a = x (i.castSucc,j) := at_image right_inj x (i.castSucc,j)
    rw [zero₁,zero₂,l,r]
    simp [difference,sub_eq_add_neg,add_comm]
  let a := across (Sum.inr (i,j))
  have zero₁ : scatter left x a = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have zero₂ : scatter right x a = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have b : scatter bottom x a = x (i,j.succ) := at_image bottom_inj x (i,j.succ)
  have t : scatter top x a = x (i,j.castSucc) := at_image top_inj x (i,j.castSucc)
  rw [zero₁,zero₂,b,t,sub_zero,add_zero]
  exact (by decide : ∀ a b : ZMod 2, a-b = b-a) _ _

theorem first (x : Face (n+1) → ZMod 2) :
    cycle (n+1) x (bottom (0,0)) = x (0,0) := by
  have zero₁ : scatter top x (bottom (0,0)) = 0 := off_image (by simp [top,bottom]) x
  have zero₂ : scatter left x (bottom (0,0)) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  have zero₃ : scatter right x (bottom (0,0)) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
  simp only [cycle,LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply,
    at_image bottom_inj,zero₁,zero₂,zero₃,sub_zero,add_zero]

end GroupOptimization.GeneralDeltaIP.Grid.Faces
