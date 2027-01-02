import TrimodularIP.Linkage.Turn

/-! # Tight unit masks and directions decreasing a summand -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}

def triple (F : Matrix κ (Fin n) ℝ) (k l m : κ) := centered F k + centered F l + centered F m

def Strong (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) (i : ι) :=
  Free D I P ∧ Universal D I P i

def Down (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x : Fin n → ℝ) (P : Form n) :=
  ∃ e ∈ kernel D I, (∀ j, position D j x = 0 → 0 ≤ position D j e) ∧ P e < 0

theorem down_of_not_strong (h : LocalData D F γ I) (hx : x ∈ Lifts D I i)
    (hk : centered F k x = 2/3) (hs : ¬ Strong D I (centered F k) i) :
    Down D I x (centered F k) := by
  obtain ⟨r,hr,rfl⟩ := hx
  by_cases hf : Free D I (centered F k)
  · have hn : ¬ Universal D I (centered F k) i := fun hu ↦ hs ⟨hf,hu⟩
    unfold Universal at hn
    push Not at hn
    obtain ⟨q,hq,hne⟩ := hn
    refine ⟨realVec q - realVec r,mem_kernel.mpr fun j hj ↦ ?_,fun j hj ↦ ?_,?_⟩
    · rw [mulVec_sub,Pi.sub_apply,(lift_mem h hq).2 j hj,(lift_mem h hr).2 j hj,sub_self]
    · rw [map_sub,hj,sub_zero]
      exact hq.1.nonneg j
    rw [map_sub,hk,(centered_lift h hq k).resolve_left hne]
    norm_num
  unfold Free at hf
  push Not at hf
  obtain ⟨e,he,hp⟩ := hf
  exact ⟨e,mem_kernel.mpr fun j hj ↦ by rw [he.2 j hj];simp [bit],fun j _ ↦ he.1 j,hp⟩

theorem Down.at_turn (h : Down D I x P) (hv : Corner D I x) :
    ∃ d, Turn D I x d ∧ P d < 0 := by
  obtain ⟨e,he,hn,hp⟩ := h
  obtain ⟨d,hd,_,hp⟩ := hv.turn he hn hp
  exact ⟨d,hd,hp⟩

omit [Fintype ι] in
theorem below_add (hx : 0 ≤ realMat D *ᵥ x) (hy : 0 ≤ realMat D *ᵥ y) :
    Below D x (x + y) := by
  intro j hj
  rw [map_add] at hj
  have h₁ : 0 ≤ position D j x := hx j
  have h₂ : 0 ≤ position D j y := hy j
  linarith

omit [Fintype ι] in
theorem Down.up (h : Down D I x P) (hb : Below D x z) : Down D I z P := by
  obtain ⟨e,he,hn,hp⟩ := h
  exact ⟨e,he,fun j hj ↦ hn j (hb j hj),hp⟩

theorem Best.corner (h : Best D I P i x) (hm : LocalData D F γ I) (hi : i ∈ I) :
    Corner D I x := fun y hy hz ↦ (pivot_lift hm hi h.1).2 y hz (mem_kernel.mp hy _ hi)

theorem Turn.rise (ht : Turn D I z d) (h : LocalData D F γ I)
    (ho : Optimal D I P z) (hz : 0 ≤ realMat D *ᵥ z)
    (hp : P = triple F k l m) (hn : centered F k d < 0)
    (hi : i ∈ I) (hx : x ∈ Lifts D I i) (hb : Below D x z)
    (hk : centered F k x = 2/3) (hl : centered F l x = 2/3) :
    centered F k d = -1 ∧ centered F l d = 0 ∧ centered F m d = 1 ∧ P d = 0 := by
  have hpos := ho.tangent hz ht.kernel ht.tangent
  have h₁ := (ht.ternary h k).resolve_right (by rintro (he|he) <;> linarith)
  have hneq := ht.not_opposite h hi hx hb hk hl h₁
  have hle : centered F l d ≤ 0 := by
    rcases ht.ternary h l with e|e|e <;> first | linarith | exact (hneq e).elim
  have hle' : centered F m d ≤ 1 := by
    rcases ht.ternary h m with e|e|e <;> linarith
  rw [hp] at hpos ⊢
  simp only [triple,LinearMap.add_apply] at hpos ⊢
  exact ⟨h₁,by linarith,by linarith,by linarith⟩

end GroupOptimization.TrimodularIP.Linkage
