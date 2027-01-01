import GeneralDeltaIP.AstraRegular.Sample
import GeneralDeltaIP.Saturation.OddMinor

/-! # The two nonregular layers of the example -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Sample

open Matrix Cap Binary Saturation Relations GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

def L := Cap.rowSpace M

def B := M.map (Int.castRingHom (ZMod 2))

theorem basis : ∃ I, magnitude M I = 1 := by
  let x : List X := [.inr 4,.inr 5,.inr 6,.inr 0,.inl 3,.inl 1,.inl 2]
  have e : (Cofactor.laplace M x).natAbs = 1 := by decide +kernel
  rw [Cofactor.laplace_eq M x (by rfl)] at e
  exact ⟨_,e⟩

theorem presents : Presents M L := by
  obtain ⟨I,h⟩ := basis
  refine ⟨?_,rfl⟩
  apply (GroupConstrainedIP.MinorBounds.independent_iff_square
    (M.map (Int.castRingHom ℚ))ᵀ).mpr
  refine ⟨I,?_⟩
  rw [← transpose_submatrix,det_transpose]
  have nz : ((M.submatrix id I).det : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (show magnitude M I ≠ 0 by omega))
  rw [Int.cast_det] at nz
  exact nz

theorem cap : rho L ≤ 2 :=
  rho_le_iff.mpr ⟨_,M,presents,fun I ↦ (Nat.div_le_self _ _).trans (bound I)⟩

theorem shows : Clique.Shows (modTwo L) B := by
  obtain ⟨I,h⟩ := basis
  have odd : ¬ 2 ∣ content M := by
    intro d
    have bad : 2 ∣ magnitude M I := d.trans (Finset.gcd_dvd (Finset.mem_univ I))
    omega
  intro z
  rw [← rowSpace_eq_modTwo_of_odd_content presents odd,Binary.rowSpace,
      ← col_transpose,← range_mulVecLin]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,fun i ↦ by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
  rintro ⟨u,eq⟩
  exact ⟨u,by rw [mulVecLin_apply,mulVec_transpose]; exact (funext eq).symm⟩

def S : Set X := Set.range Sum.inl
def a (i : Fin 7) : S := ⟨.inl i,i,rfl⟩
def b (i : Fin 7) : ↥Sᶜ := ⟨.inr i,by simp [S]⟩

theorem left : ¬ Regular (project (modTwo L) S) := by
  apply Clique.fano _ (a 1) (a 2) (a 3) (a 4) (a 6) (a 5) (a 0)
  · intro u v w
    let x : Bits (Fin 7) := ![0,0,0,0,w,u,v]
    refine ⟨_,mem_project.mpr ⟨x ᵥ* B,(shows _).mpr ⟨x,fun _ ↦ rfl⟩,rfl⟩,?_⟩
    change (x ᵥ* B) (.inl 1) = u ∧ (x ᵥ* B) (.inl 2) = v ∧ (x ᵥ* B) (.inl 3) = w
    simp [x,B,M,vecMul,dotProduct,Fin.sum_univ_succ]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hz
  obtain ⟨x,eq⟩ := (shows _).mp hy
  change y (.inl 4) = y (.inl 1) + y (.inl 2) ∧
    y (.inl 6) = y (.inl 2) + y (.inl 3) ∧ y (.inl 5) = y (.inl 1) + y (.inl 3) ∧
    y (.inl 0) = y (.inl 1) + y (.inl 2) + y (.inl 3)
  have minus : (-1 : ZMod 2) = 1 := by decide
  have two : (2 : ZMod 2) = 0 := by decide
  simp [eq,B,M,dotProduct,Fin.sum_univ_succ,minus,two,add_comm]

def witness (u v w : ZMod 2) : Bits X :=
  Sum.elim ![0,w+v,w+v,0,0,0,0] ![w,v,u,u+v+w,u+v,u+w,v+w]

theorem right : ¬ Regular (sectionSpace (modTwo L) Sᶜ) := by
  apply mt regular_dual_iff.mpr
  rw [dual_sectionSpace,Paper.S3.Kp.dual_eq_kernel shows]
  apply Clique.fano _ (b 2) (b 1) (b 0) (b 4) (b 6) (b 5) (b 3)
  · intro u v w
    have good : ∀ u v w : ZMod 2, ∀ i, (B *ᵥ witness u v w) i = 0 := by
      simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_succ]
      decide +kernel
    exact ⟨_,mem_project.mpr ⟨witness u v w,LinearMap.mem_ker.mpr (funext (good u v w)),rfl⟩,
      rfl,rfl,rfl⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hz
  have hy' : B *ᵥ y = 0 := LinearMap.mem_ker.mp hy
  have h0 := congrFun hy' 0
  have h1 := congrFun hy' 1
  have h2 := congrFun hy' 2
  have h3 := congrFun hy' 3
  have minus : (-1 : ZMod 2) = 1 := by decide
  have two : (2 : ZMod 2) = 0 := by decide
  simp [B,M,mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_succ,minus,two] at h0 h1 h2 h3
  change y (.inr 4) = y (.inr 2) + y (.inr 1) ∧
    y (.inr 6) = y (.inr 1) + y (.inr 0) ∧ y (.inr 5) = y (.inr 2) + y (.inr 0) ∧
    y (.inr 3) = y (.inr 2) + y (.inr 1) + y (.inr 0)
  exact (by decide : ∀ a b c d e f g : ZMod 2, b+(c+e) = 0 → b+(d+f) = 0 →
    c+(d+g) = 0 → a+(b+(c+d)) = 0 →
    e = c+b ∧ g = b+a ∧ f = c+a ∧ d = c+b+a) _ _ _ _ _ _ _ h0 h1 h2 h3

theorem layers : 2 ≤ nonregularity (modTwo L) :=
  (Nat.add_le_add (flag_pos left) (flag_pos right)).trans (concat _ S)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Sample
