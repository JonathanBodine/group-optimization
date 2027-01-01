import GeneralDeltaIP.AstraWalks.Annihilate

/-! # Determinant-one coordinate changes for nonzero wedge classes -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Equality Finset Matrix Module
open scoped Classical

variable {U K L J : Type} [Field K] [Field L] {W : Submodule K (U → K)}
  {x y a b : U → K} {Y : Matrix U U K} {θ : Matrix (Fin 2) (Fin 2) K}

theorem lin_unique {c d e f : K} (h : Independent W x y)
    (m : a - (c • x + d • y) ∈ W) (n : a - (e • x + f • y) ∈ W) :
    c = e ∧ d = f := by
  have t := W.sub_mem n m
  rw [sub_sub_sub_cancel_left] at t
  have g : (c-e) • x + (d-f) • y ∈ W := by
    rw [sub_smul,sub_smul]
    convert t using 1
    abel
  simpa only [sub_eq_zero] using h _ _ g

theorem fits_unique (h : Independent W x y) {φ : Two K}
    (m : fits W x y a b θ) (n : fits W x y a b φ) : θ = φ := by
  obtain ⟨t,u⟩ := lin_unique h m.1 n.1
  obtain ⟨r,s⟩ := lin_unique h m.2 n.2
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem lin_ex (m : a ∈ W ⊔ plane K x y) : ∃ c d : K, a - (c • x + d • y) ∈ W := by
  obtain ⟨u,n,z,t,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,d,rfl⟩ := plane_mem.mp t
  exact ⟨c,d,by rwa [add_sub_cancel_right]⟩

variable [Fintype U]

theorem wedge_rule (sk : Yᵀ = -Y) (h : modulo Y (wedge x y) (wedge a b)) :
    Rule (space Y) 1 x y a b := by
  intro u k
  rw [one_smul]
  exact (modulo_iff sk _ _).mp h u k

theorem represented (sk : Yᵀ = -Y) (h : modulo Y (wedge x y) (wedge a b))
    (l : Independent (space Y) x y) :
    ∃ θ : Two K, fits (space Y) x y a b θ := by
  have e := wedgePlane _ _ _ _ _ _ one_ne_zero (wedge_rule sk h) l
  have m : plane K a b ≤ space Y ⊔ plane K x y := by rw [e]; exact le_sup_right
  obtain ⟨c,d,u⟩ := lin_ex (m plane_left)
  obtain ⟨g,k,v⟩ := lin_ex (m plane_right)
  exact ⟨!![c,g;d,k],u,v⟩

theorem determinant_one (sk : Yᵀ = -Y) (h : modulo Y (wedge x y) (wedge a b))
    (l : Independent (space Y) x y) (m : fits (space Y) x y a b θ) : θ.det = 1 := by
  obtain ⟨u,i,p,r⟩ := l.dual
  obtain ⟨v,j,q,t⟩ := l.swap.dual
  have e := h u v ((kernel_eq sk _).mp i) ((kernel_eq sk _).mp j)
  rw [sub_mulVec,dotProduct_sub,wedge_eval,wedge_eval,congr_dots m.1 i,
    congr_dots m.1 j,congr_dots m.2 i,congr_dots m.2 j] at e
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,r,t] at e
  apply mul_left_cancel₀ (mul_ne_zero p q)
  rw [Matrix.det_fin_two]
  linear_combination -e

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports