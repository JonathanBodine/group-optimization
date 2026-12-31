import GeneralDeltaChallenges.RegularRelation
import GeneralDeltaIP.BinaryAlgebra.Results

/-! # Eliminating the intermediate word in a binary linear relation -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Matrix BinaryCode RelationMatrix

variable {n p k r s : ℕ}

private theorem pair_eq {x x' : Fin n → ZMod 2} {y y' : Fin p → ZMod 2} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ by simpa using congrFun h (i.castAdd p),
      funext fun i ↦ by simpa using congrFun h (i.natAdd n)⟩
  rintro ⟨rfl,rfl⟩
  rfl

private theorem splitWord (u : Fin (n+p) → ZMod 2) :
    ∃ (x : Fin n → ZMod 2) (y : Fin p → ZMod 2), u = Fin.append x y := by
  refine ⟨u ∘ Fin.castAdd p,u ∘ Fin.natAdd n,?_⟩
  funext i
  cases i using Fin.addCases <;> simp

private theorem beside_eq (A : Rect r (n+p)) :
    beside (left p A) (right n A) = A := by
  ext i j
  cases j using Fin.addCases <;> simp [beside,left,right]

private theorem mul_beside (u : Fin r → ZMod 2) (A : Rect r n) (B : Rect r p) :
    u ᵥ* beside A B = Fin.append (u ᵥ* A) (u ᵥ* B) := by
  funext j
  cases j using Fin.addCases <;> simp [beside,vecMul,dotProduct]

private theorem mul_stack (u : Fin r → ZMod 2) (v : Fin s → ZMod 2)
    (A : Rect r n) (B : Rect s n) :
    Fin.append u v ᵥ* stack A B = u ᵥ* A + v ᵥ* B := by
  funext j
  simp only [vecMul,dotProduct,Fin.sum_univ_add,stack,of_apply,Fin.append_left,
    Fin.append_right,Pi.add_apply]
  rfl

private theorem outer_eq (u : Fin r → ZMod 2) (v : Fin s → ZMod 2)
    (A : Rect r n) (B : Rect s k) :
    Fin.append u v ᵥ* stack (beside A (0 : Rect r k)) (beside (0 : Rect s n) B) =
      Fin.append (u ᵥ* A) (v ᵥ* B) := by
  rw [mul_stack,mul_beside,mul_beside,vecMul_zero,vecMul_zero]
  funext j
  cases j using Fin.addCases <;> simp

private theorem process (D : Rect r p) (Y : Rect r k) (z : Fin k → ZMod 2) :
    z ∈ space (table (checks Dᵀ * Y)) ↔ ∃ u, u ᵥ* D = 0 ∧ u ᵥ* Y = z := by
  have compatible (u : Fin r → ZMod 2) :
      u ∈ space (checks Dᵀ) ↔ u ᵥ* D = 0 := by
    rw [BinaryCode.dual,mem_dual_space,mulVec_transpose]
  rw [(sweep _).2,mem_space_iff]
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w ᵥ* checks Dᵀ,(compatible _).mp ((mem_space_iff _ _).mpr ⟨w,rfl⟩),?_⟩
    rw [vecMul_vecMul]
  rintro ⟨u,hu,rfl⟩
  obtain ⟨w,rfl⟩ := (mem_space_iff _ _).mp ((compatible _).mpr hu)
  exact ⟨w,(vecMul_vecMul ..).symm⟩

private theorem link_iff (A : Mat (n+p)) (x : Fin n → ZMod 2) (y : Fin p → ZMod 2) :
    link A x y ↔ ∃ u, u ᵥ* left p A = x ∧ u ᵥ* right n A = y := by
  rw [link,mem_space_iff]
  refine exists_congr fun u ↦ ?_
  rw [← pair_eq,← mul_beside,beside_eq]

theorem link_identity : LinkIdentity := by
  intro n x y
  rw [link,identityLink,(sweep _).2,mem_space_iff]
  simp only [mul_beside,vecMul_one,pair_eq]
  exact ⟨fun ⟨_,a,b⟩ ↦ a.symm.trans b,fun eq ↦ ⟨x,rfl,eq⟩⟩

private theorem binary_sum (x y : Fin p → ZMod 2) : x + y = 0 ↔ x = y := by
  have neg : -y = y := funext fun i ↦ (by decide : ∀ a : ZMod 2, -a = a) (y i)
  rw [add_eq_zero_iff_eq_neg,neg]

theorem link_chain : LinkChain := by
  intro n p k M N x z
  unfold link chain
  rw [process]
  constructor
  · rintro ⟨u,mid,out⟩
    obtain ⟨a,b,rfl⟩ := splitWord (n := n+p) (p := p+k) u
    rw [mul_stack,binary_sum] at mid
    rw [outer_eq,pair_eq] at out
    exact ⟨_,(link_iff M x _).mpr ⟨a,out.1,rfl⟩,(link_iff N _ z).mpr ⟨b,mid.symm,out.2⟩⟩
  rintro ⟨y,xy,yz⟩
  obtain ⟨a,ax,ay⟩ := (link_iff M x y).mp xy
  obtain ⟨b,by',bz⟩ := (link_iff N y z).mp yz
  refine ⟨Fin.append a b,?_,?_⟩
  · rw [mul_stack,binary_sum,ay,by']
  rw [outer_eq,ax,bz]

theorem mem_back : MemBack := by
  intro n p M B x
  have empty {m : ℕ} (v : Fin m → ZMod 2) : Fin.append v (0 : Fin 0 → ZMod 2) = v := by
    funext i
    exact Fin.append_left v (0 : Fin 0 → ZMod 2) i
  have h := link_chain (n := n) (p := p) (k := 0) M B x 0
  simp only [link,empty] at h
  exact h.trans (exists_congr fun _ ↦ and_comm)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
