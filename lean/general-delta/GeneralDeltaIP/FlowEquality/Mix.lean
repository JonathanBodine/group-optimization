import GeneralDeltaChallenges.FlowEqualityMix
import GeneralDeltaIP.FlowEquality.Swing

/-! # Infinitesimal obstruction to an independent incident pair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {K U V : Type} [Field K] {W : Submodule K (U → K)} {u v t r : U → K}

theorem Independent.extend (h : Independent W u v) (k : Independent (W ⊔ plane K u v) t r) :
    Independent (W ⊔ plane K t r) u v := by
  intro a b m
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,d,rfl⟩ := plane_mem.mp hy
  have mem : c • t + d • r ∈ W ⊔ plane K u v := by
    rw [show c • t + d • r = a • u + b • v - x by rw [← e]; abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (plane_mem.mpr ⟨_,_,rfl⟩))
      (Submodule.mem_sup_left hx)
  obtain ⟨rfl,rfl⟩ := k _ _ mem
  apply h
  rw [← e]
  simpa

theorem dependent_mem (no : ¬ Independent W u v) (out : u ∉ W) :
    v ∈ W ⊔ Submodule.span K {u} := by
  unfold Independent at no
  push Not at no
  obtain ⟨a,b,m,ne⟩ := no
  have nz : b ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at m
    exact out (smul_out (fun eq ↦ ne eq e) m)
  rw [add_comm] at m
  exact solve_mem (Submodule.mem_sup_left m) nz
    (Submodule.mem_sup_right (Submodule.subset_span (by simp)))

variable [Fintype U] [Algebra ℂ K] {P Q : Matrix U (State V) K} {Z : Matrix U U K}
  {A B : Matrix (State V) (State V) K} {x y : State V}
  {s a b : K} {c : U → K} {d e : Derivation ℂ K K}

theorem Representation.derive (h : Representation P Q Z x a b c) (d : Derivation ℂ K K) :
    (Q.map d).col x = d a • P.col x + d b • P.col (mate x) +
      (a • (P.map d).col x + b • (P.map d).col (mate x)) +
      Z.map d *ᵥ c + Z *ᵥ (d ∘ c) := by
  have eq := congrArg (d ∘ ·) h.eqn
  ext i
  have z := congrFun (derive_vec d Z c) i
  have q := congrFun eq i
  simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
    map_add,Derivation.leibniz,Matrix.map_apply] at q z ⊢
  rw [q,z]
  ring

omit [Fintype U] in
theorem Pivot.in_plane (h : Pivot d P A x v) (i) :
    (P.map d).col i ∈ plane K (P.col x) v := by
  obtain ⟨a,e⟩ := h i
  rw [e]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ plane_left)
    (Submodule.smul_mem _ _ plane_right)

private theorem change_zero (rep : Representation P Q Z x a b c)
    (h : Swing d P Q A B Z s y v u) (sk : Zᵀ = -Z) (ns : s ≠ 0)
    (free : Independent (space Z ⊔ plane K (P.col x) (P.col (mate x))) (P.col y) v) :
    d b = 0 := by
  let R := space Z ⊔ plane K (P.col y) v
  have same : R = space Z ⊔ plane K (Q.col y) u :=
    wedgePlane _ _ _ _ _ _ ns (h.rule sk) (free.mono le_sup_left)
  have pv (i) : (P.map d).col i ∈ R := Submodule.mem_sup_right (h.left.in_plane i)
  have qu : (Q.map d).col x ∈ R := same.symm ▸ Submodule.mem_sup_right (h.right.in_plane x)
  have z : Z.map d *ᵥ c ∈ R := by
    rw [h.turn,sub_mulVec,smul_mulVec]
    apply R.sub_mem
    · exact R.smul_mem _ (Submodule.mem_sup_right (wedge_in _ _ _))
    rw [same]
    exact Submodule.mem_sup_right (wedge_in _ _ _)
  rw [rep.derive d] at qu
  have z0 : Z *ᵥ (d ∘ c) ∈ R := Submodule.mem_sup_left (show _ ∈ space Z from ⟨_,rfl⟩)
  have p := R.add_mem (R.smul_mem a (pv x)) (R.smul_mem b (pv (mate x)))
  exact (rep.free.extend free _ _ ((R.add_mem_iff_left p).mp
    ((R.add_mem_iff_left z).mp ((R.add_mem_iff_left z0).mp qu)))).2

theorem change_block (rep : Representation P Q Z x a b c) (sk : Zᵀ = -Z) (ns : s ≠ 0)
    (h : Swing d P Q A B Z s y v u) (k : Swing e P Q A B Z s y t r) (live : d b ≠ 0) :
    ¬Independent (space Z ⊔ plane K (P.col x) (P.col (mate x))) (P.col y) t := by
  intro free
  have zero := change_zero rep k sk ns free
  have no := mt (change_zero rep h sk ns) live
  have diff : (d + (1:K) • e) b ≠ 0 := by simp [zero,live]
  have no' := mt (change_zero rep (h.combine k 1) sk ns) diff
  have a := dependent_mem no free.left
  have b := dependent_mem no' free.left
  have sub := Submodule.sub_mem _ b a
  rw [one_smul,add_sub_cancel_left] at sub
  exact free.swap.out sub

end GroupOptimization.GeneralDeltaIP.Flow.Equality
