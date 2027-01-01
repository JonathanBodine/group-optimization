import GeneralDeltaIP.AstraHost.Transfer

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Confinement to a single site and deletion of unused new columns -/

open Circuits TrimodularIP.Sites
open TrimodularIP.Toolkit (null_iff)
open Function (support)

variable {m p q n a : ℕ} {M : Mat ℤ p n}

theorem confine {I : Type} {owner : Fin n → I} {row : Fin p → I}
    (locality : ∀ i j, row i ≠ owner j → M i j = 0)
    {z} (hz : Circuits.Circuit (Circuits.null M) z) {j l} (hj : z j ≠ 0) (hl : z l ≠ 0) :
    owner j = owner l := by
  let y : Fin n → ℤ := fun i ↦ if owner i = owner j then z i else 0
  have ker : M *ᵥ y = 0 := by
    ext i
    by_cases e : row i = owner j
    · have g : (M *ᵥ y) i = (M *ᵥ z) i := by
        simp only [mulVec,dotProduct]
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : owner b = owner j
        · simp [y,h]
        simp [locality i b (by rw [e]; exact Ne.symm h)]
      rw [g,null_iff.mp hz.elementary.mem]
    simp only [mulVec,dotProduct,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    ·
      by_cases h : owner b = owner j
      · simp [locality i b (by rw [h]; exact e)]
      simp [y,h]
  have ne : realVec y ≠ 0 := fun e ↦ hj (by simpa [realVec,y] using congrFun e j)
  have sub : support (realVec y) ⊆ support (realVec z) := by
    intro i h g
    exact h (by simp [realVec,y,show z i = 0 from by simpa [realVec] using g])
  have eq := hz.elementary.minimal _ (null_iff.mpr ker) ne sub
  by_contra h
  have nz : l ∈ support (realVec y) := by rw [eq]; simpa [Function.mem_support,realVec] using hl
  exact nz (by simp [realVec,y,Ne.symm h])

theorem sum_equal {I J : Type} [Fintype J] {A B : Matrix I J ℤ} {z : J → ℤ}
    (h : ∀ j, z j ≠ 0 → A.col j = B.col j) : A *ᵥ z = B *ᵥ z := by
  ext i
  apply Finset.sum_congr rfl
  intro j _
  by_cases a : z j = 0
  · simp [a]
  change A i j * z j = B i j * z j
  rw [show A i j = B i j from congrFun (h j a) i]

theorem sum_zero {I J : Type} [Fintype J] {A : Matrix I J ℤ} {z : J → ℤ}
    (h : ∀ j, z j ≠ 0 → A.col j = 0) : A *ᵥ z = 0 := by
  rw [sum_equal (B := 0) h,zero_mulVec]

theorem restrict_old {B : Mat ℤ q n} {C : Mat ℤ q a} {z}
    (tu : (grid M 0 B C).IsTotallyUnimodular)
    (h : Circuits.Circuit (Circuits.null (grid M 0 B C)) z)
    {j : Fin n} (ne : z (Fin.castAdd a j) ≠ 0)
    (vanish : ∀ i : Fin n, z (Fin.castAdd a i) ≠ 0 → B.col i = 0) :
    Circuits.Circuit (Circuits.null M) (z ∘ Fin.castAdd a) := by
  have bound := abs_le.mp ((UnitSpace.of_null tu).unit _ h (Fin.castAdd a j))
  have ker := null_iff.mp h.elementary.mem
  rw [grid,rjoin_vec,append_zero,cjoin_vec,zero_mulVec,add_zero] at ker
  refine ⟨⟨fun e ↦ ne (by simpa [realVec] using congrFun e j),null_iff.mpr ker.1,?_⟩,?_⟩
  · intro x hx nx sub
    let y := Fin.append x (0 : Fin a → ℝ)
    have ny : y ≠ 0 := by intro e; exact nx (append_zero.mp e).1
    have sy : support y ⊆ support (realVec z) := by
      intro b hb
      induction b using Fin.addCases with
      | left b =>
        have g := sub (show b ∈ support x by simpa [Function.mem_support,y] using hb)
        exact g
      | right b => simp [Function.mem_support,y] at hb
    have byx : realMat B *ᵥ x = 0 := by
      ext i
      simp only [mulVec,dotProduct,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro b _
      by_cases e : x b = 0
      · simp [e]
      have hb := sub e
      have t := vanish b (by simpa [Function.mem_support,realVec] using hb)
      have z : B i b = 0 := congrFun t i
      simp [realMat,z]
    have ky : y ∈ Circuits.null (grid M 0 B C) := by
      change realMat (grid M 0 B C) *ᵥ y = 0
      have he : realMat (grid M 0 B C) = grid (realMat M) 0 (realMat B) (realMat C) := by
        ext i b
        induction i using Fin.addCases <;> induction b using Fin.addCases <;> simp [grid,realMat]
      change realMat M *ᵥ x = 0 at hx
      rw [he,grid,rjoin_vec,append_zero,cjoin_vec,cjoin_vec,
        show y ∘ Fin.castAdd a = x from funext (Fin.append_left x 0),
        show y ∘ Fin.natAdd n = 0 from funext (Fin.append_right x 0),hx,byx,mulVec_zero,mulVec_zero]
      simp
    have eq := h.elementary.minimal _ ky ny sy
    refine Set.Subset.antisymm sub fun b hb ↦ ?_
    have g : Fin.castAdd a b ∈ support y := by rw [eq]; exact hb
    simpa [Function.mem_support,y] using g
  apply Nat.eq_one_of_dvd_one
  have e : ((z ∘ Fin.castAdd a) j).natAbs = 1 := by simp; omega
  exact e ▸ Finset.gcd_dvd (f := fun i ↦ ((z ∘ Fin.castAdd a) i).natAbs) (Finset.mem_univ j)

end GroupOptimization.GeneralDeltaIP.Astra.Host
