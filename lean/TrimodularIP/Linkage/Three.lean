import TrimodularIP.Linkage.Sync

/-! # Universal hits propagated by single and difference certificates -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}


def three (i j a : ι) : Fin 3 → ι := ![i,j,a]

structure Three (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (i j a : ι) : Prop where
  inside : ∀ t, three i j a t ∈ I
  distinct : Injective (three i j a)
  marked : Projection.Marked D I (univ.image (three i j a))

theorem three_of_marked (hm : Projection.Marked D I {i,j,a}) : Three D I i j a := by
  have hs : ({i,j,a} : Finset ι) ⊆ I := by
    obtain ⟨_,r,_,he⟩ := hm
    rw [← he]
    exact filter_subset _ _
  have h₁ : i ≠ j := by
    intro he
    have hh := hm.1
    rw [he,insert_idem] at hh
    have := card_insert_le j {a}
    simp at this
    omega
  have h₂ : i ≠ a := by
    rintro rfl
    have hh := hm.1
    simp [h₁,h₁.symm] at hh
  have h₃ : j ≠ a := by
    rintro rfl
    have hh := hm.1
    simp [h₁] at hh
  constructor
  · intro t
    apply hs
    fin_cases t <;> simp [three]
  · intro s t
    fin_cases s <;> fin_cases t <;> simp [three,h₁,h₂,h₃,h₁.symm,h₂.symm,h₃.symm]
  rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
  simpa [three] using hm

theorem universal_apply (hu : Universal D I P i) (hx : x ∈ Lifts D I i) : P x = 2/3 := by
  obtain ⟨r,hr,rfl⟩ := hx
  exact hu _ hr

def Spans (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) (i j : ι) :=
  Universal D I P i ∧ Universal D I P j ∧
  ∀ a, Projection.Marked D I {i,j,a} → Universal D I P a

theorem Three.propagate (ht : Three D I i j a) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hc : Certified D F I P i j)
    (hi : Universal D I (centered F k) i) (hj : Universal D I (centered F k) j)
    (hx : Best D I P a x) : centered F k x = 2/3 := by
  obtain ⟨u,hu,he⟩ := prescribe (s := 2) h ht.inside ht.distinct hc.1 hx
  have hs := hu.nosplit (s := 0) (t := 1) h hn ht.marked (by decide) hc
  rw [← he]
  exact hs.hit k 0 1 (by decide) (universal_apply hi (hu.1.1.lifts 0))
    (universal_apply hj (hu.1.1.lifts 1)) 2

theorem spans_single (h : LocalData D F γ I) (hn : NoTwo D I)
    (hf : Free D I (centered F k)) (hi : Universal D I (centered F k) i)
    (hj : Universal D I (centered F k) j) : Spans D I (centered F k) i j := by
  refine ⟨hi,hj,fun a ha r hr ↦ ?_⟩
  have ht := three_of_marked ha
  obtain ⟨x,hx⟩ := best_exists h hf (show a ∈ I from ht.inside 2)
  have he := ht.propagate h hn (certified_single hf hi hj) hi hj hx
  have hb := hx.2 _ (lift_mem h hr)
  rcases centered_lift h hr k with e|e <;> linarith

theorem diff_universal (h : LocalData D F γ I)
    (hi : Lower D I (centered F k - centered F l) i 1) :
    Universal D I (centered F k) i :=
  fun r hr ↦ (diff_value h ⟨r,hr,rfl⟩ (hi _ (lift_mem h hr))).1

theorem spans_diff (h : LocalData D F γ I) (hn : NoTwo D I)
    (hf : Free D I (centered F k - centered F l))
    (hi : Lower D I (centered F k - centered F l) i 1)
    (hj : Lower D I (centered F k - centered F l) j 1) :
    Spans D I (centered F k) i j := by
  have h₁ := diff_universal h hi
  have h₂ := diff_universal h hj
  refine ⟨h₁,h₂,fun a ha r hr ↦ ?_⟩
  have ht := three_of_marked ha
  obtain ⟨x,hx⟩ := best_exists h hf (show a ∈ I from ht.inside 2)
  have H {y} (hy : Best D I (centered F k - centered F l) a y) :=
    ht.propagate h hn (certified_diff h hf hi hj) h₁ h₂ hy
  by_contra he
  apply he
  refine H ⟨⟨r,hr,rfl⟩,fun y hy ↦ le_trans ?_ (hx.2 _ hy)⟩
  have hmiss := (centered_lift h hr k).resolve_left he
  have hhit := H hx
  simp only [LinearMap.sub_apply]
  rcases centered_lift h hr l with e|e <;> rcases lift_value h hx.1 l with f|f <;> linarith

end GroupOptimization.TrimodularIP.Linkage
