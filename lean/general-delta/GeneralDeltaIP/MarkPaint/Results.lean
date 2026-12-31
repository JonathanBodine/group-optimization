import GeneralDeltaIP.MarkPaint.Local

/-! # Reading the direct product of painted groups

Orthogonality can be tested on one group at a time, since the potentials
in the other groups can all be set to zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Matrix Binary Finset

namespace Paint

variable {n : ℕ} {b : Fin n → Bool} {U : Submodule (ZMod 2) (Panel n → ZMod 2)}

def left (x : Panel n → ZMod 2) (i : Fin n) : Triple := fun j ↦ x (i,.inl j)

def right (x : Panel n → ZMod 2) (i : Fin n) : Triple := fun j ↦ x (i,.inr j)

theorem split_dot (y x : Panel n → ZMod 2) :
    y ⬝ᵥ x = ∑ i, (left y i ⬝ᵥ left x i + right y i ⬝ᵥ right x i) := by
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,left,right]

theorem test (h : Paints true b U) (x : Panel n → ZMod 2) :
    x ∈ dual U ↔ ∀ i (a : Triple) (u z : ZMod 2),
      voltage true a u ⬝ᵥ left x i + voltage (b i) a z ⬝ᵥ right x i = 0 := by
  rw [mem_dual]
  constructor
  · intro hx i a u z
    let y : Panel n → ZMod 2 := fun k ↦ if k.1 = i then
      Sum.elim (voltage true a u) (voltage (b i) a z) k.2 else 0
    have hy : y ∈ U := by
      rw [h]
      intro k
      by_cases eq : k = i
      · subst k
        exact ⟨a,u,z,fun j ↦ by simp [y],fun j ↦ by simp [y]⟩
      refine ⟨0,0,0,fun j ↦ ?_,fun j ↦ ?_⟩
      · simp [y,eq,voltage]
      cases b k <;> simp [y,eq,voltage]
    have t := hx y hy
    rw [split_dot, sum_eq_single i] at t
    · simpa [left,right,y,dotProduct] using t
    · intro k _ ne
      simp [left,right,y,ne,dotProduct]
    · simp
  intro hx y hy
  rw [split_dot]
  refine sum_eq_zero fun i _ ↦ ?_
  obtain ⟨a,u,z,hl,hr⟩ := (h y).mp hy i
  rw [show left y i = voltage true a u from funext hl,
    show right y i = voltage (b i) a z from funext hr]
  exact hx i a u z

end Paint

theorem readPaint : ReadPaint := by
  intro n cog b U h
  ext x
  cases cog
  · change x ∈ U ↔ _
    simp only [h x,Bool.false_xor]
    exact forall_congr' fun i ↦ Paint.direct (b i) (Paint.left x i) (Paint.right x i)
  · change x ∈ dual U ↔ _
    simp only [Paint.test h,Bool.true_xor]
    exact forall_congr' fun i ↦ Paint.orthogonal (b i) (Paint.left x i) (Paint.right x i)

end GroupOptimization.GeneralDeltaIP.Mark
