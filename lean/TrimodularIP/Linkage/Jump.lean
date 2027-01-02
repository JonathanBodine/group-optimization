import TrimodularIP.Linkage.Next

/-! # Which selected lifts change along a bounded edge -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}


variable [Fintype τ] {v : τ → Fin n → ℝ}

theorem LiftFamily.below (hu : LiftFamily D I p u) (h : LocalData D F γ I) (s : τ) :
    Below D (u s) (∑ t, u t) := fun _ hi ↦ hu.zero_sum h hi (mem_univ _)

structure Jump (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (p : τ → ι)
    (u v : τ → Fin n → ℝ) (d : Fin n → ℝ) : Prop where
  start : LiftFamily D I p u
  finish : LiftFamily D I p v
  corner : Corner D I (∑ t, v t)
  changed : ∃ t, v t ≠ u t
  step : ∀ t, v t = u t ∨ ∃ a : ℝ, 0 < a ∧ v t = u t + a • d

theorem LiftFamily.jump (hu : LiftFamily D I p u) (h : LocalData D F γ I)
    (hn : NoMulti D I (univ.image p)) (ht : Turn D I (∑ t, u t) d)
    (hb : ¬ 0 ≤ realMat D *ᵥ d) : ∃ v, Jump D I p u v d := by
  have hx := hu.sum_mem h univ
  obtain ⟨a,ha,hy,hc⟩ := ht.next hx.1 hb
  obtain ⟨v,hv,he⟩ := hc.decompose h hu.inside hu.distinct hn
    ⟨hy,fun i hi ↦ by
      rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,mem_kernel.mp ht.kernel i hi,
        smul_zero,add_zero,hx.2 _ hi]⟩
  obtain ⟨i,hi,hid⟩ := ht.active
  refine ⟨v,hu,hv,he.symm ▸ hc,?_,fun t ↦ ?_⟩
  · by_contra! heq
    have hh := congrArg (position D i) he
    rw [funext heq,map_add,map_smul,smul_eq_mul,hid,mul_one] at hh
    linarith
  have hk : v t - u t ∈ kernel D I := mem_kernel.mpr fun j hj ↦ by
    change position D j _ = 0
    rw [map_sub,hv.site h hj,hu.site h hj,sub_self]
  obtain ⟨b,hb⟩ := ht.line _ hk (by
    intro j hj hd
    have hz : position D j (∑ t, v t) = 0 := by rw [he];simp [hj,hd]
    rw [map_sub,hv.below h t j hz,hu.below h t j hj,sub_self])
  have hh := congrArg (position D i) hb
  rw [map_sub,hu.below h t i hi,sub_zero,map_smul,smul_eq_mul,hid,mul_one] at hh
  rcases ((hv.nonneg h t i).trans_eq hh).eq_or_lt with heq|hpos
  · left;rw [← heq,zero_smul] at hb;exact sub_eq_zero.mp hb
  exact .inr ⟨b,hpos,by rw [← hb];abel⟩

theorem Jump.flat (hj : Jump D I p u v d) (hp : P d = 0) (t : τ) : P (v t) = P (u t) := by
  rcases hj.step t with he|⟨a,_,he⟩ <;> simp [he,hp]

theorem Jump.decrease (hj : Jump D I p u v d) (hp : P d < 0) (he : v t ≠ u t) :
    P (v t) < P (u t) := by
  obtain ⟨a,ha,hv⟩ := (hj.step t).resolve_left he
  rw [hv,map_add,map_smul,smul_eq_mul]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ha hp)

theorem Jump.fixed (hj : Jump D I p u v d) (h : LocalData D F γ I) {k : κ}
    (hp : centered F k d < 0) (he : centered F k (u t) = -1/3) : v t = u t := by
  by_contra hn
  have hh := hj.decrease hp hn
  rcases lift_value h (hj.finish.lifts t) k with e|e <;> linarith

theorem Jump.pair (hj : Jump D I p u v d) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hne : s ≠ t) (hf : Free D I P)
    (hs : Best D I P (p s) (u s)) (ht : Best D I P (p t) (u t)) (hp : P d = 0) :
    Pair D I P (p s) (p t) (v s) (v t) := by
  have hs' : Best D I P (p s) (v s) :=
    ⟨hj.finish.lifts s,fun y hy ↦ (hj.flat hp s).le.trans (hs.2 y hy)⟩
  have ht' : Best D I P (p t) (v t) :=
    ⟨hj.finish.lifts t,fun y hy ↦ (hj.flat hp t).le.trans (ht.2 y hy)⟩
  refine ⟨hs',ht',fun y hy hb ↦ hj.corner y hy ?_,Best.pair h hn hf (hj.start.inside s)
    (hj.start.inside t) (hj.start.distinct.ne hne) hs' ht'⟩
  intro i hi
  apply hb
  rw [map_add,hj.finish.below h _ i hi,hj.finish.below h _ i hi,zero_add]

end GroupOptimization.TrimodularIP.Linkage
