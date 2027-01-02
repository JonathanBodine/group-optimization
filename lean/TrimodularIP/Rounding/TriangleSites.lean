import TrimodularIP.Rounding.PrimitivePair
import TrimodularIP.Rounding.MarkedPairs

/-! # Three projected sites of the opposite triangle in Appendix A.4 -/
set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors
open Circuits Sites Sites.Clique Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {a v : ι → ℤ}

theorem triangleSites (hv : UnitSpace V) (he : Excludes V m) (ha : Shade V m 0 a)
    (ht : Triangle V m 0 v) (hb : ∀ i, v i ≤ 1)
    (hu : ∀ i, a i ≠ 0 → v i ≠ 0 → a i = 1 ∧
      ∃ p, ConePoint V p ∧ ∀ j, a j ≠ 0 → p j = if j = i then 1 else 0)
    (hadj : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q) : AllPairs V m := by
  let S := univ.filter fun i ↦ a i ≠ 0 ∧ v i ≠ 0
  have mem (i) : i ∈ S ↔ a i ≠ 0 ∧ v i ≠ 0 := by simp [S]
  have one (i) (hi : i ∈ S) : a i = 1 :=
    (hu i ((mem i).mp hi).1 ((mem i).mp hi).2).1
  have val (i) (hi : i ∈ S) : v i = 1 := by
    have h0 : 0 ≤ v i := ht.1.2 i
    have h1 := hb i
    have hn := ((mem i).mp hi).2
    omega
  have center : v (m 0) = 0 := by simp [ht.2]
  have card : S.card = 3 := by
    have eq : (S.card : ℤ) = a ⬝ᵥ v := calc
      _ = ∑ _i ∈ S, (1:ℤ) := by simp
      _ = ∑ i ∈ S, a i * v i := sum_congr rfl fun i hi ↦ by rw [one i hi,val i hi,one_mul]
      _ = _ := sum_subset (subset_univ S) (fun i _ hi ↦ by
        by_cases h : a i = 0
        · rw [h,zero_mul]
        rw [show v i = 0 from Classical.byContradiction fun e ↦ hi ((mem i).mpr ⟨h,e⟩),mul_zero])
    rw [ha.eval ht.1.1,weight_three ht,center] at eq
    omega
  refine markedPairs hv he ha card one ?_ hadj
  intro k hk
  have h2 : (S.erase k).card = 2 := by rw [card_erase_of_mem hk,card]
  obtain ⟨i,j,hij,eq⟩ := card_eq_two.mp h2
  have hi := mem_erase.mp (show i ∈ S.erase k by simp [eq])
  have hj := mem_erase.mp (show j ∈ S.erase k by simp [eq])
  obtain ⟨_,p,hp,ep⟩ := hu i ((mem i).mp hi.2).1 ((mem i).mp hi.2).2
  obtain ⟨_,q,hq,eq'⟩ := hu j ((mem j).mp hj.2).1 ((mem j).mp hj.2).2
  have read (s) (hs : a s ≠ 0) : (p+q) s = if s ∈ S.erase k then 1 else 0 := by
    rw [Pi.add_apply,ep s hs,eq' s hs,eq]
    by_cases e : s = i
    · simp [e,hij]
    simp [e]
  have hd (s) (hs : a s ≠ 0) : v s = (p+q) s + (if s = k then 1 else 0) := by
    rw [read s hs]
    by_cases e : s = k
    · simp [e,val k hk]
    by_cases h : s ∈ S
    · simp [e,h,val s h]
    have hz : v s = 0 := Classical.byContradiction fun he ↦ h ((mem s).mpr ⟨hs,he⟩)
    simp [hz,e,h]
  have dot : a ⬝ᵥ (p+q) = 2 := by
    rw [dotProduct,← sum_subset (subset_univ (S.erase k)) (f := fun s ↦ a s * (p+q) s)
      (by
        intro s _ h
        by_cases hs : a s = 0
        · rw [hs,zero_mul]
        rw [read s hs,ite_eq_right h,mul_zero])]
    rw [sum_congr rfl (g := fun _ ↦ (1:ℤ)) (fun s h ↦ by
      have h1 := one s (mem_erase.mp h).2
      rw [read s (by omega),h1,ite_eq_left h,one_mul])]
    simp [h2]
  obtain ⟨w,hw,hc,hw',hw2⟩ := zeroPair hv he ha ((mem k).mp hk).1 (hp.add hq) ht.1 center dot hd
  obtain ⟨u,hu',hn,hcu,heq,hu2⟩ := primitivePair hv he ha hw hc hw2
  refine ⟨u,⟨hu'.elementary.mem,hn⟩,hcu,fun s hs ↦ ?_,hu2⟩
  have h := ((mem s).mp hs).1
  rw [heq s h,hw' s h,read s h]
  by_cases e : s = k <;> simp [e,hs]

end GroupOptimization.TrimodularIP.Neighbors
