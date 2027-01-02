import TrimodularIP.Linkage.ShiftNo

/-! # The same difference at two vertices (Lemma 6.8) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


variable [Fintype κ]

theorem omitted_negative (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hr : PositionRay D r) (he : realVec r ∈ kernel D I)
    (hk : centered F k (realVec r) = -1) (hl : centered F l (realVec r) = -1)
    (hm : centered F m (realVec r) = 1)
    (hs : S ⊆ I) (hi : i ∈ S) (hj : j ∈ S) (hu : ¬ Hit h {i,j})
    (hf : Free D I (centered F k - centered F l))
    (hp : ∀ b ∈ S, Lower D I (centered F k - centered F l) b 1)
    (ha : a ∈ I) (hn : ¬ Covered h (insert a S)) :
    UnitMin D I (centered F k - centered F l) a (-1) := by
  apply diff_negative h ha hf
  intro h₀
  have hno (T) (ht : T ⊆ S) :=
    match_exclusion h (no_two h hex) hr he hk hl (ht.trans hs) (fun _ h ↦ hp _ (ht h))
  have hh := forced_hit h hex hs hi hj hu hf hp ha hn h₀ hno
  obtain ⟨_,_,ι',κ',_,_,D',F',γ',I',s,h',hex',_⟩ := shift h hex hr he hm
  obtain ⟨k',hk'⟩ := (s.shift_centered k).2.1 hk
  obtain ⟨l',hl'⟩ := (s.shift_centered l).2.1 hl
  have hv : (centered F k - centered F l) (thirdStep r) = 0 := by
    simp [thirdStep,hk,hl]
  have hv' (z) : (centered F' l' - centered F' k') z = (centered F k - centered F l) (s.L z) := by
    rw [LinearMap.sub_apply,LinearMap.sub_apply,hk',hl'];ring
  have hh' := shifted_hit (s := s) h hex h' hex' hs ⟨i,hs hi⟩ ⟨j,hs hj⟩ hi hj hu
    hf hp ⟨a,ha⟩ hn h₀ hno hv hv'
  have hpos : Lower D I (centered F k - centered F l) a 1 := by
    apply (lift_lower h ha hf).mpr
    intro q hq
    have hy := shifted_lift (s := s) h h' ⟨a,ha⟩ ⟨q,hq,rfl⟩ hh hr he hk hm
      (s.L.apply_symm_apply (realVec q + thirdStep r))
    have he' := universal_apply hh' hy
    rw [hl',s.L.apply_symm_apply,thirdStep,map_add,map_smul,smul_eq_mul,hl] at he'
    rw [LinearMap.sub_apply,hh _ hq]
    linarith
  have hp' (b) (hb : b ∈ insert a S) : Lower D I (centered F k - centered F l) b 1 := by
    rcases mem_insert.mp hb with rfl|hb
    · exact hpos
    exact hp _ hb
  have hs' := insert_subset ha hs
  apply local_sign h hex hs hi hj hu hf hp ha hn _ h₀
  exact Admissible.noMulti (P := centered F k) ⟨hs',fun _ hb ↦ diff_universal h (hp' _ hb),
    fun _ ht ↦ match_exclusion h (no_two h hex) hr he hk hl (ht.trans hs')
      (fun _ hb ↦ hp' _ (ht hb))⟩ h hex

omit [Fintype κ] in
theorem negative_miss (h : LocalData D F γ I)
    (hn : UnitMin D I (centered F k - centered F l) a (-1)) :
    ¬ Universal D I (centered F k) a := by
  intro hu
  obtain ⟨_,r,hr,he⟩ := hn
  rw [LinearMap.sub_apply,hu _ hr] at he
  rcases centered_lift h hr l with e|e <;> linarith

theorem same_difference (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hr : PositionRay D r) (he : realVec r ∈ kernel D I)
    (hk : centered F k (realVec r) = -1) (hl : centered F l (realVec r) = -1)
    (hm : centered F m (realVec r) = 1)
    (hs : S ⊆ J) (hJ : J ⊆ I) (hi : i ∈ S) (hj : j ∈ S) (hu : ¬ Hit h {i,j})
    (hf : Free D I (centered F k - centered F l))
    (hp : ∀ b ∈ S, Lower D I (centered F k - centered F l) b 1)
    (hmax : ∀ a ∈ J, a ∉ S → ¬ Covered h (insert a S)) :
    (∀ a ∈ S, UnitMin D I (centered F k - centered F l) a 1) ∧
    (∀ a ∈ J, a ∉ S → UnitMin D I (centered F k - centered F l) a (-1)) ∧
    ∀ b ∈ S, ∀ c ∈ S, ∀ a ∈ J, ¬ Projection.Marked D I {b,c,a} := by
  have hsub := hs.trans hJ
  have hn (a) (ha : a ∈ J) (ha' : a ∉ S) :=
    omitted_negative h hex hr he hk hl hm hsub hi hj hu hf hp (hJ ha) (hmax a ha ha')
  refine ⟨fun _ ha ↦ diff_min h (hsub ha) (hp _ ha),hn,?_⟩
  intro b hb c hc a ha ht
  by_cases ha' : a ∈ S
  · have hT := insert_subset hb (insert_subset hc (singleton_subset_iff.mpr ha'))
    exact match_exclusion h (no_two h hex) hr he hk hl (hT.trans hsub)
      (fun _ hh ↦ hp _ (hT hh)) ht
  exact negative_miss h (hn _ ha ha')
    ((spans_diff h (no_two h hex) hf (hp _ hb) (hp _ hc)).2.2 _ ht)

end GroupOptimization.TrimodularIP.Linkage
