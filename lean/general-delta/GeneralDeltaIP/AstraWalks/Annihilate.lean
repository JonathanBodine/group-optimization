import GeneralDeltaChallenges.AstraWalksWedges
import GeneralDeltaIP.FlowEquality.Wedge

/-! # Testing wedge identities on the kernel -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Equality Finset Matrix Module
open scoped Classical

variable {U K L J : Type} [Field K] [Field L] {W : Submodule K (U → K)}
  {x y a b : U → K} {Y : Matrix U U K} {θ : Matrix (Fin 2) (Fin 2) K}

variable [Fintype U]

theorem wedge_eval (x y u v : U → K) :
    u ⬝ᵥ wedge x y *ᵥ v = (x ⬝ᵥ u)*(y ⬝ᵥ v) - (y ⬝ᵥ u)*(x ⬝ᵥ v) := by
  rw [wedge_action,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm u x,dotProduct_comm u y]
  ring

theorem vanishing {z : U → K} : z ∈ W ↔ ∀ u, Kills W u → z ⬝ᵥ u = 0 := by
  constructor
  · exact fun m u h ↦ h z m
  intro h
  by_contra n
  obtain ⟨u,a,b⟩ := separates n
  exact b (h u a)

theorem kernel_eq (sk : Yᵀ = -Y) (u : U → K) : Kills (space Y) u ↔ Y *ᵥ u = 0 := by
  constructor
  · intro h
    have z : Yᵀ *ᵥ u = 0 := funext fun i ↦ h _ (col_mem Y i)
    rwa [sk,neg_mulVec,neg_eq_zero] at z
  rintro m _ ⟨x,rfl⟩
  rw [mulVecLin_apply,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,sk,neg_mulVec,m,
    neg_zero,zero_dotProduct]

theorem modulo_iff (sk : Yᵀ = -Y) (M N : Matrix U U K) :
    modulo Y M N ↔ ∀ u, Kills (space Y) u → (M-N) *ᵥ u ∈ space Y := by
  constructor
  · intro h u a
    rw [vanishing]
    intro v b
    rw [dotProduct_comm]
    exact h v u ((kernel_eq sk _).mp b) ((kernel_eq sk _).mp a)
  intro h u v a b
  rw [dotProduct_comm]
  exact (kernel_eq sk _).mpr a _ (h _ ((kernel_eq sk _).mpr b))

theorem congr_dots {u : U → K} (m : x-y ∈ W) (h : Kills W u) :
    x ⬝ᵥ u = y ⬝ᵥ u := by
  simpa only [sub_dotProduct,sub_eq_zero] using h _ m

theorem wedge_congr (sk : Yᵀ = -Y) (m : x-a ∈ space Y) (n : y-b ∈ space Y) :
    modulo Y (wedge x y) (wedge a b) := by
  intro u v h k
  have l := (kernel_eq sk _).mpr h
  have r := (kernel_eq sk _).mpr k
  rw [sub_mulVec,dotProduct_sub,wedge_eval,wedge_eval,congr_dots m l,congr_dots m r,
    congr_dots n l,congr_dots n r,sub_self]

theorem wedge_zero (sk : Yᵀ = -Y) :
    modulo Y (wedge x y) 0 ↔ ¬ Independent (space Y) x y := by
  constructor
  · intro h i
    obtain ⟨u,l,m,n⟩ := i.dual
    obtain ⟨v,r,t,z⟩ := i.swap.dual
    have g := h u v ((kernel_eq sk _).mp l) ((kernel_eq sk _).mp r)
    rw [sub_zero,wedge_eval,n,zero_mul,sub_zero] at g
    exact mul_ne_zero m t g
  intro d u v h k
  have l := (kernel_eq sk _).mpr h
  have r := (kernel_eq sk _).mpr k
  unfold Independent at d
  push Not at d
  obtain ⟨c,e,a,b⟩ := d
  have f := l _ a
  have g := r _ a
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at f g
  rw [sub_zero,wedge_eval]
  by_cases z : c = 0
  · have n : e ≠ 0 := by tauto
    apply mul_left_cancel₀ n
    linear_combination (x ⬝ᵥ u)*g - (x ⬝ᵥ v)*f
  apply mul_left_cancel₀ z
  linear_combination (y ⬝ᵥ v)*f - (y ⬝ᵥ u)*g

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports