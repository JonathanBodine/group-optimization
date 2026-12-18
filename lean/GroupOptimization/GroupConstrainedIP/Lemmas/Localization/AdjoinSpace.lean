import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictFinish

/-!
# Adjoining one variable with arbitrary coefficients

Paper II, Claim 15.A. The final row of the reading matrix records the
new variable. Every nonzero maximal minor containing that row omits all
the data in the new column after a single cofactor expansion.
-/

namespace GroupOptimization.GroupConstrainedIP.Localization

open IP Polyhedra Matrix MinorBounds Distance

open Circuits (columns realMat)
variable {p n s D : ℕ} {α : Type} {A : Mat ℤ p n}

def MaxMinors {ι : Type} (M : Matrix ι (Fin n) ℤ) (Δ : ℕ) : Prop :=
  ∀ I, magn M I ≤ Δ

/-- Append one coefficient, including to the empty vector. -/
def attach (v : Vec α n) (a : α) : Vec α (n+1) :=
  Fin.snoc (α := fun _ ↦ α) v a

@[simp] theorem first (v : Vec α n) (a : α) (i : Fin n) :
    attach v a i.castSucc = v i := Fin.snoc_castSucc _ _ _

@[simp] theorem last (v : Vec α n) (a : α) :
    attach v a (Fin.last n) = a := Fin.snoc_last _ _

def drop (v : Vec α (n+1)) : Vec α n := fun i ↦ v i.castSucc

@[simp] theorem first_attach (v : Vec α n) (a : α) :
    drop (attach v a) = v := by ext; simp [drop]

@[simp] theorem eta (v : Vec α (n+1)) : attach (drop v) (v (Fin.last n)) = v :=
  Fin.snoc_init_self v

def border (A : Mat ℤ p n) (d : Vec ℤ p) : Mat ℤ (p+1) (n+1) :=
  of fun i ↦ Fin.lastCases (motive := fun _ ↦ Vec ℤ (n+1))
    (Pi.single (Fin.last n) 1) (fun j ↦ attach (A j) (d j)) i

@[simp] theorem row (A : Mat ℤ p n) (d : Vec ℤ p) (i : Fin p) :
    border A d i.castSucc = attach (A i) (d i) := by ext k; simp [border]

@[simp] theorem unit (A : Mat ℤ p n) (d : Vec ℤ p) :
    border A d (Fin.last p) = Pi.single (Fin.last n) 1 := by ext k; simp [border]

theorem expand (d : Vec ℤ p) (f : Fin (n+1) → Fin (p+1)) (j : Fin (n+1))
    (hj : f j = Fin.last p) (I : Fin n → Fin p)
    (hI : ∀ i, f (j.succAbove i) = (I i).castSucc) :
    magn (border A d) f = magn A I := by
  rw [magn,orderedDet,det_succ_row _ j,Fintype.sum_eq_single (Fin.last n)]
  · rw [submatrix_apply,hj,unit,id_eq,Pi.single_eq_same,mul_one,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul,Fin.succAbove_last]
    have he : ((border A d).submatrix f id).submatrix j.succAbove Fin.castSucc =
        A.submatrix I id := by
      ext i k
      simp [hI]
    rw [he]
    rfl
  intro i hi
  rw [submatrix_apply,hj,unit,id_eq,Pi.single_eq_of_ne hi,mul_zero,zero_mul]

theorem controlled (d : Vec ℤ p) (h : MaxMinors A D) (f : Fin (n+1) → Fin (p+1))
    (j : Fin (n+1)) (hj : f j = Fin.last p) :
    magn (border A d) f ≤ D := by
  by_cases hz : orderedDet (border A d) f = 0
  · simp [magn,hz]
  have hx (i : Fin n) : ∃ k : Fin p, f (j.succAbove i) = k.castSucc := by
    have hn := (injective_of_det hz).ne (j.succAbove_ne i)
    rw [hj] at hn
    exact (Fin.eq_castSucc_of_ne_last hn).imp fun _ h ↦ h.symm
  choose I hI using hx
  rw [expand d f j hj I hI]
  exact h I

theorem full (d : Vec ℤ p) (h : Full A) : Full (border A d) := by
  obtain ⟨I,hI⟩ := full_iff.mp h
  let f := attach (fun i ↦ (I i).castSucc) (Fin.last p)
  have he : magn (border A d) f = magn A I :=
    expand d f (Fin.last n) (last ..) I (by simp [f])
  refine full_iff.mpr ⟨f,fun hz ↦ ?_⟩
  exact hI (Int.natAbs_eq_zero.mp (by simpa only [magn,hz,Int.natAbs_zero] using he.symm))

end GroupOptimization.GroupConstrainedIP.Localization

/-!
# Rank and spanning columns after adjoining the last variable

Replacing the original matrix by a column basis commutes with the
border construction. Neither the magnitude of the last column nor its
position relative to the old span matters.
-/

namespace GroupOptimization.GroupConstrainedIP.Localization

open IP Polyhedra Matrix MinorBounds Distance

open Circuits (columns realMat)
variable {p n s : ℕ} {A : Mat ℤ p n} {C : Mat ℤ p s}

theorem read_real (A : Mat ℤ p n) (d : Vec ℤ p) (x : Vec ℝ n) (t : ℝ) :
    realMat (border A d) *ᵥ attach x t = attach (realMat A *ᵥ x + t • MinorBounds.realVec d) t := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    change (realMat (border A d)) (Fin.last p) ⬝ᵥ attach x t = _
    rw [dotProduct,Fin.sum_univ_castSucc]
    simp [realMat]
  | cast i =>
    change (realMat (border A d)) i.castSucc ⬝ᵥ attach x t = _
    rw [dotProduct,Fin.sum_univ_castSucc]
    simp [realMat,mulVec,dotProduct,mul_comm]

theorem read_rat (A : Mat ℤ p n) (d : Vec ℤ p) (x : Vec ℚ n) (t : ℚ) :
    (border A d).map (Int.castRingHom ℚ) *ᵥ attach x t =
      attach (A.map (Int.castRingHom ℚ) *ᵥ x + t • intVec ℚ d) t := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    change ((border A d).map (Int.castRingHom ℚ)) (Fin.last p) ⬝ᵥ attach x t = _
    rw [dotProduct,Fin.sum_univ_castSucc]
    simp
  | cast i =>
    change ((border A d).map (Int.castRingHom ℚ)) i.castSucc ⬝ᵥ attach x t = _
    rw [dotProduct,Fin.sum_univ_castSucc]
    simp [intVec,mulVec,dotProduct,mul_comm]

theorem monotone (d : Vec ℤ p) (h : columns C ≤ columns A) :
    columns (border C d) ≤ columns (border A d) := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨x,hx⟩ := h (show realMat C *ᵥ drop v ∈ columns C from ⟨_,rfl⟩)
  refine ⟨attach x (v (Fin.last s)),?_⟩
  change realMat A *ᵥ x = _ at hx
  rw [mulVecLin_apply,mulVecLin_apply,read_real,hx,← read_real,eta]

def extend (J : Fin s → Fin n) : Fin (s+1) → Fin (n+1) :=
  attach (fun i ↦ (J i).castSucc) (Fin.last n)

theorem submatrix (A : Mat ℤ p n) (d : Vec ℤ p) (J : Fin s → Fin n) :
    (border A d).submatrix id (extend J) = border (A.submatrix id J) d := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [extend]

theorem rank (A : Mat ℤ p n) (d : Vec ℤ p) :
    Module.finrank ℝ (columns (border A d)) = (A.map (Int.castRingHom ℚ)).rank + 1 := by
  obtain ⟨s,J,hs,hf,hc⟩ := column_basis (realMat A)
  have he : columns (A.submatrix id J) = columns A := hc
  change s = Module.finrank ℝ (columns A) at hs
  rw [le_antisymm (monotone d he.ge) (monotone d he.le),← columns_rank,← hs]
  exact (full d (A := A.submatrix id J) hf).dim

theorem all {P : Fin (n+1) → Prop} :
    (∀ i, P i) ↔ (∀ i : Fin n, P i.castSucc) ∧ P (Fin.last n) := by
  exact ⟨fun h ↦ ⟨fun i ↦ h i.castSucc,h _⟩,fun h i ↦ Fin.lastCases h.2 h.1 i⟩

theorem append_one {α : Type} (v : Vec α n) (u : Vec α 1) :
    Fin.append v u = attach v (u 0) := by
  rw [attach,Fin.snoc_eq_append]
  have hu : u = Fin.cons (α := fun _ ↦ α) (u 0) Fin.elim0 := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  exact congrArg (Fin.append v) hu

theorem eval {G : Type} [AddCommGroup G] (v : Vec G n) (g : G) (x : Vec ℤ n) (t : ℤ) :
    evaluate (attach v g) (attach x t) = evaluate v x + t • g := by
  simp [evaluate,Fin.sum_univ_castSucc]

end GroupOptimization.GroupConstrainedIP.Localization

/-!
# Directional cofactor bounds

The pivot must be tracked when bounding each coordinate of a lifted
circuit. Its reading at i is, up to sign, a minor using row i. Thus one
coordinate can have a short bound even when every other bound is large.
-/

namespace GroupOptimization.GroupConstrainedIP.Localization

open IP Polyhedra Matrix MinorBounds Distance Function Finset

open Circuits (columns realMat)
variable {p n s D : ℕ} {A : Mat ℤ p n} {C : Mat ℤ p s}

def realImage (A : Mat ℤ p n) (v : Vec ℤ n) := MinorBounds.realVec (A *ᵥ v)

theorem lift_columns {ι κ : Type} [Fintype κ] {r : ℕ} (A : Matrix ι κ ℤ) (J : Fin r → κ) (x : Fin r → ℤ) :
    ∃ d : κ → ℤ, A *ᵥ d = A.submatrix id J *ᵥ x := by
  classical
  refine ⟨∑ j, Pi.single (J j) (x j), ?_⟩
  rw [mulVec_sum]
  ext i
  simp only [Finset.sum_apply, mulVec_single]
  rfl

theorem incident {ι : Type} [Fintype ι] {M : Matrix ι (Fin s) ℤ}
    (h : Full M) (B : ι → ℕ) (hb : ∀ (f : Fin s → ι) (j : Fin s), magn M f ≤ B (f j))
    {g : ι → ℤ} (hg : MinorBounds.Circuit (columns M) g) :
    ∃ (v : Vec ℤ s) (t : ℝ), 0 < t ∧ MinorBounds.realVec (M *ᵥ v) = t • MinorBounds.realVec g ∧
      ∀ k, ((M *ᵥ v) k).natAbs ≤ B k := by
  obtain ⟨i,hi⟩ := exists_coord hg.elementary.ne
  obtain ⟨f,j,hf,he,hz⟩ := adapted h hg.elementary hi
  have hj : MinorBounds.realVec g (f j) ≠ 0 := he.symm ▸ hi
  let a := (orderedDet M f : ℝ) / MinorBounds.realVec g (f j)
  have hn : a ≠ 0 := div_ne_zero (by exact_mod_cast hf) hj
  have hu : MinorBounds.realVec (M *ᵥ cofactor M f j) = a • MinorBounds.realVec g :=
    cofactor_multiple hf hg.elementary.mem hj hz
  have hh (k) : ((M *ᵥ cofactor M f j) k).natAbs ≤ B k := by
    have hy := hb (Function.update f j k) j
    rw [Function.update_self] at hy
    rw [cofactor_image]
    exact hy
  rcases hn.lt_or_gt with ha|ha
  · refine ⟨-cofactor M f j,-a,neg_pos.mpr ha,?_,fun k ↦ ?_⟩
    · rw [mulVec_neg,neg_smul,← hu]
      ext; simp
    · rw [mulVec_neg,Pi.neg_apply,Int.natAbs_neg]; exact hh k
  exact ⟨_,a,ha,hu,hh⟩

def size (C : Mat ℤ p s) (d : Vec ℤ p) (D : ℕ) (i : Fin (p+1)) :=
  if i = Fin.last p then D else univ.sup (magn (border C d))

theorem lift (d : Vec ℤ p) (J : Fin s → Fin n)
    (hf : Full (A.submatrix id J)) (hc : columns (A.submatrix id J) = columns A)
    (hm : MaxMinors (A.submatrix id J) D)
    (g : Vec ℤ (p+1)) (hg : MinorBounds.Circuit (columns (border A d)) g) :
    ∃ (v : Vec ℤ (n+1)) (t : ℝ), 0 < t ∧ realImage (border A d) v = t • MinorBounds.realVec g ∧
      ∀ i, |realImage (border A d) v i| ≤ (size (A.submatrix id J) d D i : ℝ) := by
  let M := border (A.submatrix id J) d
  have he : columns M = columns (border A d) :=
    le_antisymm (monotone d hc.le) (monotone d hc.ge)
  rw [← he] at hg
  have hb (f : Fin (s+1) → Fin (p+1)) (j : Fin (s+1)) :
      magn M f ≤ size (A.submatrix id J) d D (f j) := by
    unfold size
    split
    · exact controlled d hm f j ‹_›
    exact le_sup (f := magn M) (mem_univ f)
  obtain ⟨x,t,ht,hx,hb'⟩ := incident (full d hf) _ hb hg
  obtain ⟨v,hv⟩ := lift_columns (border A d) (extend J) x
  rw [submatrix] at hv
  refine ⟨v,t,ht,?_,fun i ↦ ?_⟩
  · change MinorBounds.realVec (border A d *ᵥ v) = _
    rw [hv]; exact hx
  change |((border A d *ᵥ v) i : ℝ)| ≤ _
  rw [hv]
  simpa only [Nat.cast_natAbs,Int.cast_abs] using
    (Nat.cast_le.mpr (hb' i) : ((M *ᵥ x) i).natAbs ≤ (size (A.submatrix id J) d D i : ℝ))

end GroupOptimization.GroupConstrainedIP.Localization
