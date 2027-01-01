import GeneralDeltaIP.AstraStars.Program
import GeneralDeltaIP.Saturation.OddMinor
import GeneralDeltaIP.Cap.Duality

/-! # Both examples requiring a linear loss

Use the two disjoint halves of the labels for the identity and its
double. All rows of the requested output vanish on the second half.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision Actual
open scoped Classical


open GroupConstrainedIP.MinorBounds

namespace Examples
variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin (n+n)
def edge (i : Fin n) : Edge n := finSumFinEquiv (.inl i)
def loop (i : Fin n) : Edge n := finSumFinEquiv (.inr i)
def idx (e : Edge n) := Sum.elim id id (finSumFinEquiv.symm e : Fin n ⊕ Fin n)
def scale (e : Edge n) : ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  (finSumFinEquiv.symm e : Fin n ⊕ Fin n)
def base (n : ℕ) : Matrix (Fin n) (Edge n) ℤ :=
  Matrix.of fun i e ↦ scale e * (1 : Matrix (Fin n) (Fin n) ℤ) i (idx e)

theorem split (e : Edge n) : (∃ i, edge i = e) ∨ ∃ i, loop i = e := by
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv (m := n) (n := n)).surjective e
  · exact .inl ⟨i,rfl⟩
  exact .inr ⟨i,rfl⟩

@[simp] theorem left (i j : Fin n) : base n i (edge j) = if i = j then 1 else 0 := by
  simp [base,edge,idx,scale,Matrix.one_apply]
@[simp] theorem right (i j : Fin n) : base n i (loop j) = if i = j then 2 else 0 := by
  unfold base loop
  rw [Matrix.of_apply,Examples.idx,scale,Equiv.symm_apply_apply]
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem unit {m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ} {q : Fin n → Fin m}
    (h : A.submatrix id q = 1) : Presents A (Cap.rowSpace A) ∧ content A = 1 := by
  have mag : magnitude A q = 1 := by simp [magnitude,h]
  refine ⟨⟨?_,rfl⟩,Nat.eq_one_of_dvd_one (mag ▸ content_dvd A q)⟩
  change LinearIndependent ℚ (A.map (Int.castRingHom ℚ))ᵀ.col
  apply (independent_iff_square _).mpr
  refine ⟨q,?_⟩
  rw [← transpose_submatrix,det_transpose]
  change ((A.submatrix id q).map (Int.castRingHom ℚ)).det ≠ 0
  rw [h,show (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ) = 1 from by ext; simp [Matrix.one_apply],det_one]
  norm_num

theorem presentation (n : ℕ) :
    Presents (base n) (Cap.rowSpace (base n)) ∧ content (base n) = 1 :=
  unit (q := edge) (by ext; simp [Matrix.one_apply])

theorem height (n : ℕ) : rho (Cap.rowSpace (base n)) = 2^n := by
  obtain ⟨present,one⟩ := presentation n
  rw [present.rho_eq,one,Nat.div_one]
  apply le_antisymm
  · apply Finset.sup_le
    intro I _
    let J := idx ∘ I
    let X := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id J
    have bound : X.det.natAbs ≤ 1 := by
      by_cases h : Injective J
      · let σ := Equiv.ofBijective J (Finite.injective_iff_bijective.mp h)
        change ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id σ).det.natAbs ≤ 1
        rw [det_permute',det_one,mul_one]
        exact (Int.units_natAbs _).le
      obtain ⟨i,j,eq,ne⟩ := not_injective_iff.mp h
      rw [det_zero_of_column_eq ne (fun k ↦ by unfold X; rw [submatrix_apply,submatrix_apply,eq])]
      decide
    have val : (base n).submatrix id I =
        Matrix.of (fun i j ↦ scale (I j) * X i j) := rfl
    rw [magnitude,val,Matrix.det_mul_row,Int.natAbs_mul,Int.natAbs_prod]
    refine (Nat.mul_le_mul_left _ bound).trans ?_
    rw [mul_one,show 2^n = ∏ _i : Fin n, (2 : ℕ) by simp]
    apply Finset.prod_le_prod
    intro i _
    rcases split (I i) with ⟨j,h⟩|⟨j,h⟩ <;> rw [← h] <;>
      simp only [scale,edge,loop,Equiv.symm_apply_apply] <;> simp
  have value : (base n).submatrix id loop = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    simp [Matrix.one_apply]
  apply le_trans _ (Finset.le_sup (f := magnitude (base n)) (mem_univ loop))
  rw [magnitude,value,det_smul,det_one,mul_one,Int.natAbs_pow,Fintype.card_fin]
  exact le_rfl

def source (_e : Edge n) := Fin.last n
def target (e : Edge n) : Fin (n+1) := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  (finSumFinEquiv.symm e : Fin n ⊕ Fin n)

@[simp] theorem loop_target (i : Fin n) : target (loop i) = Fin.last n := by
  unfold target loop
  rw [Equiv.symm_apply_apply]
  rfl

theorem cut (n : ℕ) :
    modTwo (Cap.rowSpace (base n)) = tension (ZMod 2) source target := by
  obtain ⟨pres,one⟩ := presentation n
  rw [← rowSpace_eq_modTwo_of_odd_content pres (by rw [one]; decide)]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Fin.lastCases (motive := fun _ ↦ ZMod 2) 0 (fun j ↦ if i = j then 1 else 0),?_⟩
    ext e
    rcases split e with ⟨j,rfl⟩|⟨j,rfl⟩
    · simp [Subdivision.diff,source,target,edge,base,idx,scale,Matrix.one_apply]
    simp [Subdivision.diff,source,CharTwo.two_eq_zero]
  rintro x ⟨w,rfl⟩
  let A := (base n).map (Int.castRingHom (ZMod 2))
  have eq : Subdivision.diff (ZMod 2) source target w =
      ∑ i : Fin n, (w i.castSucc - w (Fin.last n)) • A.row i := by
    ext e
    rw [Finset.sum_apply]
    rcases split e with ⟨j,rfl⟩|⟨j,rfl⟩
    · simp [Subdivision.diff,source,target,edge,A,base,idx,scale,Matrix.one_apply]
    simp [Subdivision.diff,source,A,CharTwo.two_eq_zero]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i,rfl⟩)
end Examples
open Examples

theorem necessity : Necessity := by
  intro n l
  cases l
  · obtain ⟨h,_⟩ := presentation n
    refine ⟨n+n,n+1,base n,Examples.source,Examples.target,h.1,?_,?_,?_⟩
    · rw [beta,cut,height,distance_self,Nat.log_pow (by decide : 1 < 2),zero_add]
    · exact ⟨cut _,height _⟩
    intro W zero
    have eq : Cap.rowSpace (base n) ⊓ W = ⊥ := by
      apply bot_unique
      rintro x ⟨hx,hw⟩
      rw [Cap.rowSpace_eq_range] at hx
      obtain ⟨y,rfl⟩ := hx
      have zy : y = 0 := by
        ext i
        have val := zero _ hw (Examples.loop i) (loop_target i).symm
        change (∑ j, ((base n j (loop i) : ℤ) : ℚ) * y j) = 0 at val
        simpa [ite_mul] using val
      rw [zy,map_zero]
      exact Submodule.zero_mem _
    rw [distance,h.dim,eq,finrank_bot,Nat.sub_zero]
    exact le_max_left _ _
  let A := (1 : Matrix (Fin n) (Fin n) ℤ)
  obtain ⟨h,_⟩ := Examples.unit (A := A) (q := id) (by rfl)
  have top : Cap.rowSpace A = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [h.dim,finrank_pi,Fintype.card_fin])
  let a := fun _ : Fin n ↦ (0 : Fin 1)
  have zero : tension (ZMod 2) a a = ⊥ := by
    apply bot_unique
    rintro _ ⟨v,rfl⟩
    exact (Submodule.mem_bot ..).mpr (by ext; simp [Subdivision.diff])
  refine ⟨n,1,A,a,a,h.1,?_,?_,?_⟩
  · rw [beta,zero,distance,finrank_modTwo,h.dim,top,rho_top,inf_bot_eq]
    simp
  · exact ⟨fun _ ↦ rfl,by rw [top,rho_top]⟩
  intro W vanish
  have eq : W = ⊥ := by
    apply bot_unique
    intro x hx
    exact (Submodule.mem_bot ..).mpr (funext fun i ↦ vanish x hx i rfl)
  rw [distance,h.dim,eq,inf_bot_eq]
  simp

theorem signedLift : SignedLift := ⟨uniformLift,necessity⟩
end GroupOptimization.GeneralDeltaIP.Astra.Stars
