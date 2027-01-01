import GeneralDeltaIP.AstraPacking.CoverSpace

/-! # Oppositely translated copies detect the marked residue -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Marks
variable {p d : ℕ} {w : ℝ} {a : Fin r → ℤ} {c z q : Fin N → ℤ}

variable {S C : Set (Fin r → ℝ)} {t : ℝ}

theorem overlap (hc : IsCompact C) (zero : (0 : Fin r → ℝ) ∈ C)
    (test : ∃ j, ¬ (p : ℤ) ∣ a j)
    (meet : ∀ u : Fin r → ℝ, Meeting C Set.univ t u) :
    ∃ (v : Fin r → ℤ), ¬ (p : ℤ) ∣ a ⬝ᵥ v ∧ ∃ x ∈ C, ∃ y ∈ C,
      realGain v = t • x + t • y := by
  let E := {i : Fin r → ℤ | (p : ℤ) ∣ a ⬝ᵥ i}
  let U := {u | Meeting C E t u}
  let V := {u | Meeting C Eᶜ t u}
  have cu : IsClosed U := closed_meeting hc continuous_id continuous_const
  have cv : IsClosed V := closed_meeting hc continuous_id continuous_const
  have cover : Set.univ ⊆ U ∪ V := by
    intro u _
    obtain ⟨x,h,i,_,e⟩ := meet u
    by_cases k : i ∈ E
    · exact Or.inl ⟨x,h,i,k,e⟩
    exact Or.inr ⟨x,h,i,k,e⟩
  have first : (Set.univ ∩ U).Nonempty :=
    ⟨realGain 0,Set.mem_univ _,0,zero,0,by simp [E],by simp⟩
  obtain ⟨j,hj⟩ := test
  let e : Fin r → ℤ := Pi.single j 1
  have last : (Set.univ ∩ V).Nonempty :=
    ⟨realGain e,Set.mem_univ _,0,zero,e,by simpa [E,e] using hj,by simp⟩
  obtain ⟨u,_,⟨x,hx,i,hi,b⟩,⟨y,hy,j,hj,c⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ U V cu cv cover first last
  obtain ⟨z,hz,k,_,d⟩ := meet (-u)
  have pair (w : Fin r → ℝ) (l : Fin r → ℤ) (h : u + t • w = realGain l) :
      realGain (l+k) = t • w + t • z := by
    rw [show realGain (l+k) = realGain l + realGain k by ext;simp [realGain],← h,← d]
    abel
  by_cases m : (p : ℤ) ∣ a ⬝ᵥ (i+k)
  · refine ⟨j+k,?_,y,hy,z,hz,pair y j c⟩
    rw [dotProduct_add] at m ⊢
    intro q
    apply hj
    change (p : ℤ) ∣ a ⬝ᵥ j
    have h : (p : ℤ) ∣ a ⬝ᵥ k := (dvd_add_right hi).mp m
    exact (dvd_add_left h).mp q
  exact ⟨i+k,m,x,hx,z,hz,pair x i b⟩

theorem marked_level (fin : S.Finite) (zero : (0 : Fin r → ℝ) ∈ S)
    (rat : RationalPoints S) (wide : Wide S w) (hw : 0 < w)
    (sub : convexHull ℝ S ⊆ continuousGains T W) (test : ∃ j, ¬ (p : ℤ) ∣ a j) :
    ∃ (v : Fin r → ℤ) (x : Fin N → ℝ), ¬ (p : ℤ) ∣ a ⬝ᵥ v ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 2*(flatConstant r / w)) ∧
      realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = realGain v := by
  let t := flatConstant r / w
  have nn : 0 ≤ t := by
    unfold t flatConstant
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num)) hw.le
  obtain ⟨v,m,u,a,z,b,e⟩ := overlap (fin.isCompact_convexHull ℝ) (subset_convexHull ℝ S zero)
    test (all_shifts fin ⟨0,zero⟩ rat wide hw)
  obtain ⟨x,hx,k,rfl⟩ := sub a
  obtain ⟨y,hy,l,rfl⟩ := sub b
  refine ⟨v,t • x + t • y,m,fun i ↦ ?_,?_,?_⟩
  · exact ⟨add_nonneg (mul_nonneg nn (hx i).1) (mul_nonneg nn (hy i).1),
      (add_le_add (mul_le_of_le_one_right nn (hx i).2)
        (mul_le_of_le_one_right nn (hy i).2)).trans_eq (two_mul _).symm⟩
  · rw [mulVec_add,mulVec_smul,mulVec_smul,k,l,smul_zero,add_zero]
  rw [mulVec_add,mulVec_smul,mulVec_smul,e]

end Marks
end GroupOptimization.GeneralDeltaIP.AstraPacking