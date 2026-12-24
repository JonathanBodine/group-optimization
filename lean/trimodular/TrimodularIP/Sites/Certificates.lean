import TrimodularIP.Sites.Slacks

/-! # The four certificate types -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

theorem one_upper (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (hq : 0 ≤ q)
    (hb : beta q = 1/3) : ∃ j, Dominates D F q (centered F j) := by
  obtain ⟨t,ht,P,he,hp⟩ := peel_positive D F hq (by linarith)
  have hn := beta_nn ht
  rcases hp with ⟨hp,_⟩|⟨hp,_⟩|⟨hp,j,rfl⟩
  · linarith
  · linarith
  exact ⟨j,fun x hx ↦ by
    rw [he];exact add_le_of_nonpos_right (lower_only F ht (by linarith) hx)⟩

theorem two_upper (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (hq : 0 ≤ q)
    (hb : beta q = 2/3) :
    (∃ j, Dominates D F q (-centered F j)) ∨
    ∃ j k, Dominates D F q (centered F j + centered F k) := by
  obtain ⟨t,ht,P,he,hp⟩ := peel_positive D F hq (by linarith)
  have hn := beta_nn ht
  rcases hp with ⟨hp,_⟩|⟨hp,j,rfl⟩|⟨hp,j,rfl⟩
  · linarith
  · exact .inl ⟨j,fun x hx ↦ by
      rw [he];exact add_le_of_nonpos_right (lower_only F ht (by linarith) hx)⟩
  obtain ⟨k,hk⟩ := one_upper D F ht (by linarith)
  exact .inr ⟨j,k,fun x hx ↦ by rw [he];exact add_le_add le_rfl (hk x hx)⟩

theorem three_upper (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (hq : 0 ≤ q)
    (hb : beta q = 1) : ∃ P, UnitForm D F P ∧ Dominates D F q P := by
  obtain ⟨t,ht,P,he,hp⟩ := peel_positive D F hq (by linarith)
  rcases hp with ⟨hp,d,rfl⟩|⟨hp,j,rfl⟩|⟨hp,j,rfl⟩
  · exact ⟨_,.inl ⟨d,rfl⟩,fun x hx ↦ by
      rw [he];exact add_le_of_nonpos_right (lower_only F ht (by linarith) hx)⟩
  · obtain ⟨k,hk⟩ := one_upper D F ht (by linarith)
    exact ⟨_,.inr (.inl ⟨k,j,rfl⟩),fun x hx ↦ by
      rw [he,LinearMap.neg_apply,LinearMap.sub_apply];linarith [hk x hx]⟩
  rcases two_upper D F ht (by linarith) with ⟨k,hk⟩|⟨k,l,hk⟩
  · exact ⟨_,.inr (.inl ⟨j,k,rfl⟩),fun x hx ↦ by
      rw [he,sub_eq_add_neg];exact add_le_add le_rfl (hk x hx)⟩
  exact ⟨_,.inr (.inr ⟨j,k,l,rfl⟩),fun x hx ↦ by
    rw [he,add_assoc (centered F j)];exact add_le_add le_rfl (hk x hx)⟩

def Hit (h : LocalData D F γ I) (S : Finset ι) : Prop :=
  S ⊆ I ∧ ∃ q, Cancellation D F I q ∧ beta q = 1/3 ∧
    ∀ i : I, i.val ∈ S → coeff h q i = 2/3

def Covered (h : LocalData D F γ I) (S : Finset ι) : Prop :=
  S ⊆ I ∧ ∃ q, Cancellation D F I q ∧ beta q = 1 ∧
    ∀ i : I, i.val ∈ S → coeff h q i = 1

def Single (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I S : Finset ι) : Prop :=
  ∃ j, Free D I (centered F j) ∧ ∀ i ∈ S, Universal D I (centered F j) i

def Certificate (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I S : Finset ι) : Prop :=
  Single D F I S ∨ ∃ P, UnitForm D F P ∧ Free D I P ∧ ∀ i ∈ S, Lower D I P i 1

theorem dom_free (hq : Cancellation D F I q) (hd : Dominates D F q P) : Free D I P := by
  intro x hx
  have hz : x ∈ kernel D I := mem_kernel.mpr fun i hi ↦ by simp [hx.2 i hi,bit]
  have he : reading D F q x = 0 := hq.1.elementary.mem _ ⟨_,hz,rfl⟩
  exact he.ge.trans (hd x hx.1)

theorem dom_lower (h : LocalData D F γ I) (hq : Cancellation D F I q)
    (hd : Dominates D F q P) (i : I) : Lower D I P i (coeff h q i) := by
  intro x hx
  unfold coeff
  rw [same hq (x := realVec (lift h i)) (y := x) (fun j hj ↦ by
    rw [(unit_eval h i).2 j hj,hx.2 j hj];simp [bit])]
  exact hd _ hx.1

theorem hit_single (h : LocalData D F γ I) (hs : Hit h S) : Single D F I S := by
  obtain ⟨hs,q,hq,hb,he⟩ := hs
  obtain ⟨j,hj⟩ := one_upper D F hq.2 hb
  refine ⟨j,dom_free hq hj,fun i hi r hr ↦ ?_⟩
  have hl := dom_lower h hq hj ⟨i,hs hi⟩ (realVec r) (lift_mem h hr)
  rw [he _ hi] at hl
  exact (centered_lift h hr j).resolve_right (by intro e;linarith)

theorem cover_form (h : LocalData D F γ I) (hs : Covered h S) :
    ∃ P, UnitForm D F P ∧ Free D I P ∧ ∀ i ∈ S, Lower D I P i 1 := by
  obtain ⟨hs,q,hq,hb,he⟩ := hs
  obtain ⟨P,hp,hd⟩ := three_upper D F hq.2 hb
  exact ⟨_,hp,dom_free hq hd,fun i hi ↦ (he ⟨i,hs hi⟩ hi) ▸ dom_lower h hq hd ⟨i,hs hi⟩⟩

theorem hit_or_cover (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) : Hit h {i,j} ∨ Covered h {i,j} := by
  have hs : ({i,j} : Finset ι) ⊆ I := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hi
    exact hj
  obtain ⟨q,hq,he⟩ := pair h hex ⟨i,hi⟩ ⟨j,hj⟩ (by simp [hne])
  rcases he with ⟨hb,ha,hb'⟩|⟨hb,ha,hb'⟩
  · left
    refine ⟨hs,q,hq,hb,?_⟩
    rintro ⟨k,hk⟩ hk'
    simp only [mem_insert,mem_singleton] at hk'
    rcases hk' with rfl|rfl
    · exact ha
    exact hb'
  right
  refine ⟨hs,q,hq,hb,?_⟩
  rintro ⟨k,hk⟩ hk'
  simp only [mem_insert,mem_singleton] at hk'
  rcases hk' with rfl|rfl
  · exact ha
  exact hb'

theorem certificates (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) : Certificate D F I {i,j} :=
  (hit_or_cover h hex hi hj hne).imp (hit_single h) (cover_form h)

end Projection
end GroupOptimization.TrimodularIP.Sites
