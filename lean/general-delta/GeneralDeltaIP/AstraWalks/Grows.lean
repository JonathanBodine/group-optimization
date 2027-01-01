import GeneralDeltaChallenges.AstraWalksWedges
import GeneralDeltaIP.FlowEquality.Wedge

/-! # Transport of a subspace and its annihilator to an extension field -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Equality Finset Matrix Module
open scoped Classical

variable {U K L J : Type} [Field K] [Field L] {W : Submodule K (U → K)}
  {x y a b : U → K} {Y : Matrix U U K} {θ : Matrix (Fin 2) (Fin 2) K}

variable [Fintype U] {φ : K →+* L} {W' : Submodule L (U → L)}

structure Grows (φ : K →+* L) (W : Submodule K (U → K)) (W' : Submodule L (U → L)) : Prop where
  map : ∀ x ∈ W, φ ∘ x ∈ W'
  dual : ∀ u, Kills W u → Kills W' (φ ∘ u)

theorem move_dot (φ : K →+* L) (x u : U → K) :
    (φ ∘ x) ⬝ᵥ (φ ∘ u) = φ (x ⬝ᵥ u) := by simp [dotProduct,map_sum]

omit [Fintype U] in
theorem move_vec {J : Type} [Fintype J] (φ : K →+* L) (A : Matrix U J K) (u : J → K) :
    A.map φ *ᵥ (φ ∘ u) = φ ∘ (A *ᵥ u) := by ext; simp [mulVec,dotProduct,map_sum]

theorem grow_space (φ : K →+* L) (Y : Matrix U U K) :
    Grows φ (space Y) (space (Y.map φ)) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,move_vec φ Y x⟩
  intro u k
  rintro _ ⟨x,rfl⟩
  have h : Yᵀ *ᵥ u = 0 := funext fun i ↦ k _ (col_mem Y i)
  rw [mulVecLin_apply,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,← Matrix.transpose_map,
    move_vec,h,show φ ∘ (0 : U → K) = 0 from funext fun _ ↦ map_zero φ,zero_dotProduct]

theorem Grows.sup (h : Grows φ W W') (H : Set (U → K)) :
    Grows φ (W ⊔ Submodule.span K H)
      (W' ⊔ Submodule.span L ((fun z ↦ φ ∘ z) '' H)) := by
  constructor
  · intro x m
    obtain ⟨a,b,c,d,rfl⟩ := Submodule.mem_sup.mp m
    rw [show φ ∘ (a+c) = (φ ∘ a) + (φ ∘ c) from funext fun i ↦ map_add φ _ _]
    apply Submodule.add_mem_sup (h.map a b)
    clear m
    induction d using Submodule.span_induction with
    | mem x m => exact Submodule.subset_span ⟨_,m,rfl⟩
    | zero => rw [show φ ∘ (0 : U → K) = 0 from funext fun _ ↦ map_zero φ]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show φ ∘ (x+y) = (φ ∘ x) + (φ ∘ y) from funext fun i ↦ map_add φ _ _]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [show φ ∘ (c • x) = φ c • (φ ∘ x) from funext fun i ↦ map_mul φ _ _]
      exact Submodule.smul_mem _ _ hx
  intro u k z m
  obtain ⟨a,b,c,d,rfl⟩ := Submodule.mem_sup.mp m
  rw [add_dotProduct,h.dual _ (fun i t ↦ k i (Submodule.mem_sup_left t)) _ b,zero_add]
  clear m
  induction d using Submodule.span_induction with
  | mem x m =>
    obtain ⟨x,n,rfl⟩ := m
    rw [move_dot,k _ (Submodule.mem_sup_right (Submodule.subset_span n)),map_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
  | smul c x _ hx => rw [smul_dotProduct,hx,smul_zero]

theorem Grows.iff (h : Grows φ W W') (x : U → K) : x ∈ W ↔ φ ∘ x ∈ W' := by
  refine ⟨h.map x,?_⟩
  intro t
  by_contra n
  obtain ⟨u,b,r⟩ := separates n
  have e := h.dual u b _ t
  rw [move_dot,map_eq_zero] at e
  exact r e

theorem Grows.indep (h : Grows φ W W') (x y : U → K) :
    Independent W x y ↔ Independent W' (φ ∘ x) (φ ∘ y) := by
  constructor
  · intro t a b m
    obtain ⟨u,g,n,r⟩ := t.dual
    obtain ⟨v,l,k,e⟩ := t.swap.dual
    have p := h.dual u g _ m
    have q := h.dual v l _ m
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,move_dot,r,e,map_zero,mul_zero,zero_add,add_zero] at p q
    exact ⟨(mul_eq_zero.mp p).resolve_right ((map_ne_zero_iff _ φ.injective).mpr n),
      (mul_eq_zero.mp q).resolve_right ((map_ne_zero_iff _ φ.injective).mpr k)⟩
  intro t a b m
  have e : φ a • (φ ∘ x) + φ b • (φ ∘ y) = φ ∘ (a • x + b • y) := by ext; simp
  obtain ⟨p,q⟩ := t _ _ (e.symm ▸ h.map _ m)
  exact ⟨φ.injective (p.trans (map_zero _).symm),φ.injective (q.trans (map_zero _).symm)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports