import GroupOptimization.GroupConstrainedIP.Lemmas.SignedPrice

/-!
# Weight and conformal length along the prefixes

The induction keeps a set of coordinates detecting violations of the
new equations. Every conforming circuit of an atom has to use at least
one of the selected coordinates, possibly after adding a single index.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Stages
open Polyhedra Matrix Finset IP OrderedRow Circuits
open scoped Classical

variable {p n k D L A : ℕ} {T : Mat ℤ p n} {U : AddSubgroup (Vec ℤ n)}
variable {h w z : Vec ℤ n} {ι : Type}

def moves (M : Matrix ι (Fin n) ℤ) : AddSubgroup (Vec ℤ n) :=
  (M.mulVecLin : Vec ℤ n →ₗ[ℤ] _).toAddMonoidHom.ker

theorem of_matrix (M : Matrix ι (Fin n) ℤ) [Fintype ι] :
    Decomposition.RepresentsSupports (kernel M) := by
  let e := (Fintype.equivFin ι).symm
  have eq : kernel M = kernel (M.submatrix e id) := by
    ext x
    change realMat M *ᵥ x = 0 ↔ realMat (M.submatrix e id) *ᵥ x = 0
    exact ⟨fun h ↦ funext fun i ↦ congrFun h (e i),
      fun h ↦ funext fun i ↦ by obtain ⟨j,rfl⟩ := e.surjective i; exact congrFun h j⟩
  rw [eq]
  exact Decomposition.of_kernel _

theorem moved {M : Matrix ι (Fin n) ℤ} :
    intVec ℝ z ∈ kernel M ↔ z ∈ moves M := by
  change realMat M *ᵥ intVec ℝ z = 0 ↔ M *ᵥ z = 0
  have eq : realMat M *ᵥ intVec ℝ z = fun i ↦ ((M *ᵥ z) i : ℝ) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec M z i).symm
  rw [eq]
  simp [funext_iff]

private theorem ortho (hc : Ports.Within z h) : ConformalTo z h := by
  intro j
  have := hc j
  refine ⟨by omega,mul_nonneg_iff.mpr ?_⟩
  omega

theorem graver_iff {M : Matrix ι (Fin n) ℤ} : Graver M h ↔ Atom (moves M) h := by
  constructor
  · rintro ⟨hn,hk,ha⟩
    refine ⟨hk,hn,fun z hz hc hne ↦ ?_⟩
    have hs : Ports.Within (h-z) h := by
      intro j
      have := hc j
      simp only [Pi.sub_apply]
      omega
    exact (sub_eq_zero.mp ((ha z (h-z) ⟨hz, (moves M).sub_mem hk hz, add_sub_cancel _ _,
      ortho hc, ortho hs⟩).resolve_left hne)).symm
  intro ha
  refine ⟨ha.ne,ha.mem,?_⟩
  rintro x y ⟨hx, hy, hxy, h1, h2⟩
  by_cases h0 : x = 0
  · exact Or.inl h0
  have he := ha.minimal x hx (fun j ↦ ?_) h0
  · rw [he] at hxy
    exact Or.inr (add_left_cancel (hxy.trans (add_zero h).symm))
  have hx := mul_nonneg_iff.mp (h1 j).2
  have hy := mul_nonneg_iff.mp (h2 j).2
  have hz := (h1 j).1
  have he := congrFun hxy j
  simp only [Pi.add_apply] at he
  omega

def Detection (T : Mat ℤ p n) (U : AddSubgroup (Vec ℤ n)) (D : ℕ) : Prop :=
  ∀ h ∈ U, ∀ L, Budget U h L → ∃ S, weight h S ≤ D * L ∧
    ∀ z, T *ᵥ z = 0 → Ports.Within z h → Miss z S → z ∈ U

theorem detection_zero (T : Mat ℤ p n) : Detection T (moves T) 0 := by
  intro h hh L hl
  exact ⟨∅, by simp [weight], fun _ hz _ _ ↦ hz⟩

def spend (D A : ℕ) := (D + 2 * A) * (2 * A + 1)

theorem Detection.step (tu : TotallyUnimodular T) (hd : Detection T U D)
    (hg : Gain U w A) : Detection T (U ⊓ (rowMap w).ker) (spend D A) := by
  intro h hh L hl
  have hb := hg.earlier hh hl
  obtain ⟨S, hs, hs'⟩ := hd h hh.1 _ hb
  have hm := more tu (w := w) (h := h) (S := S) (L := A * ((2 * A + 1) * L))
    (fun z ht hc hz ↦ hg.bound hb hh.1 (hs' z ht hc hz) hc)
  obtain ⟨V, hv, hv', he⟩ := hm
  refine ⟨V, ?_, fun z ht hc hz ↦ ⟨hs' z ht hc (hz.mono hv), AddMonoidHom.mem_ker.mpr ?_⟩⟩
  · refine hv'.trans ((Nat.add_le_add_right hs _).trans_eq ?_)
    unfold spend
    ring
  rw [evaluate_int]
  exact he z ht hc hz

/-- Same orthant, with no magnitude restriction. -/
def Signs (z h : Vec ℤ n) : Prop :=
  ∀ j, (0 ≤ h j → 0 ≤ z j) ∧ (h j ≤ 0 → z j ≤ 0)


def Small (T : Mat ℤ p n) (c : Vec ℤ n) :=
  c ≠ 0 ∧ T *ᵥ c = 0 ∧ ∀ j, |c j| ≤ 1

theorem extract_circuit (tu : TotallyUnimodular T) (hz : T *ᵥ z = 0) (hn : z ≠ 0)
    (hs : Signs z h) :
    ∃ c, Small T c ∧ Ports.Within c h ∧ ∀ j, z j = 0 → c j = 0 := by
  have dec := conformalDecomposition _ _ (Decomposition.of_kernel T).rational
  obtain ⟨l,_,f,a,⟨hf,he⟩,ha⟩ := dec.1
    (intVec ℝ z) (moved.mpr hz)
  have hl : 0 < l := by
    by_contra! hh
    have : l = 0 := by omega
    subst l
    simp [intVec,funext_iff] at he
    exact hn (funext he)
  let i : Fin l := ⟨0,hl⟩
  have ht := (dec.2 _ _ tu rfl).1 _ (hf i).1
  have hc (j) : (z j = 0 → f i j = 0) ∧ 0 ≤ z j * f i j := by
    have hj := (hf i).2 j
    unfold intVec at hj
    exact_mod_cast hj
  refine ⟨f i,⟨(hf i).1.1,moved.mp (hf i).1.2.1,ht⟩,fun j ↦ ?_,fun j ↦ (hc j).1⟩
  have := abs_le.mp (ht j)
  have hp := hs j
  have he := (hc j).1
  have hn := mul_nonneg_iff.mp (hc j).2
  omega

def Hits (T : Mat ℤ p n) (h : Vec ℤ n) (S : Finset (Fin n)) : Prop :=
  ∀ z, T *ᵥ z = 0 → Signs z h → z ≠ 0 → ∃ j ∈ S, z j ≠ 0

theorem Detection.hits (tu : TotallyUnimodular T) (hd : Detection T U D) (ha : Atom U h) :
    ∃ S, weight h S ≤ D + 1 ∧ Hits T h S := by
  obtain ⟨S, hs, he⟩ := hd h ha.mem 1 ha.budget
  rw [mul_one] at hs
  have hm (z) (hz : T *ᵥ z = 0) (hc : Signs z h) (hn : z ≠ 0) (hu : Miss z S) :
      Small T h ∧ Miss h S := by
    obtain ⟨c, ht, hv, hsub⟩ := extract_circuit tu hz hn hc
    have hmiss : Miss c S := fun j hj ↦ hsub j (hu j hj)
    have eq := ha.minimal _ (he c ht.2.1 hv hmiss) hv ht.1
    exact eq ▸ (show Small T c ∧ Miss c S from ⟨ht, hmiss⟩)
  by_cases hh : Small T h ∧ Miss h S
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp ha.ne
    have hb : weight h {j} ≤ 1 := by
      rw [weight, sum_singleton]
      have := abs_le.mp (hh.1.2.2 j)
      omega
    refine ⟨S ∪ {j}, (weight_union ..).trans (Nat.add_le_add hs hb), ?_⟩
    intro z hz hc hn
    by_contra! hno
    obtain ⟨c, ht, hv, hsub⟩ := extract_circuit tu hz hn hc
    have eq := ha.minimal _ (he c ht.2.1 hv fun i hi ↦ hsub i (hno _ (mem_union_left _ hi)))
      hv ht.1
    exact hj (eq ▸ hsub j (hno _ (by simp)))
  refine ⟨S, by omega, fun z hz hc hn ↦ ?_⟩
  by_contra! hno
  exact hh (hm _ hz hc hn hno)


section
variable {ι : Type} [Fintype ι] {v : ι → Vec ℤ n} {a : ι → ℝ}

def Conforms (x y : Vec ℝ n) := ∀ j, (y j = 0 → x j = 0) ∧ 0 ≤ x j * y j

abbrev realVec (z : Vec ℤ n) := intVec ℝ z

theorem signs (hs : Conforms (realVec z) (realVec h)) : Signs z h := by
  intro j
  obtain ⟨he, hp⟩ := hs j
  by_cases hj : h j = 0
  · have hz : z j = 0 := by simpa [realVec,intVec] using he (by simpa [realVec,intVec] using hj)
    simp [hz]
  unfold realVec intVec at hp
  have hp : 0 ≤ z j * h j := by exact_mod_cast hp
  rcases mul_nonneg_iff.mp hp with ha | ha <;> constructor <;> omega

theorem coordinate_mass (hv : ∀ i, Signs (v i) h)
    (he : ∑ i, a i • realVec (v i) = realVec h) (j : Fin n) :
    ∑ i, a i * |(v i j : ℝ)| = ((h j).natAbs : ℝ) := by
  have hx := congrFun he j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realVec,intVec] at hx
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rcases le_total 0 (h j) with hj | hj
  · rw [abs_of_nonneg (show 0 ≤ (h j : ℝ) by exact_mod_cast hj), ← hx]
    exact sum_congr rfl fun i _ ↦ by
      rw [abs_of_nonneg (show 0 ≤ (v i j : ℝ) by exact_mod_cast (hv i j).1 hj)]
  rw [abs_of_nonpos (show (h j : ℝ) ≤ 0 by exact_mod_cast hj), ← hx, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by
    rw [abs_of_nonpos (show (v i j : ℝ) ≤ 0 by exact_mod_cast (hv i j).2 hj), mul_neg]

theorem mass_from_hits {S : Finset (Fin n)} (hs : Hits T h S)
    (hv : ∀ i, T *ᵥ v i = 0 ∧ v i ≠ 0 ∧ Conforms (realVec (v i)) (realVec h))
    (ha : 0 ≤ a) (he : ∑ i, a i • realVec (v i) = realVec h) :
    ∑ i, a i ≤ (weight h S : ℝ) := by
  have hc (i) := signs (hv i).2.2
  rw [weight, Nat.cast_sum]
  simp_rw [← coordinate_mass hc he]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  obtain ⟨j, hj, hn⟩ := hs (v i) (hv i).1 (hc i) (hv i).2.1
  have hu : 1 ≤ |(v i j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact (le_mul_of_one_le_right (ha i) hu).trans
    (single_le_sum (f := fun j ↦ a i * |(v i j : ℝ)|) (fun j _ ↦ mul_nonneg (ha i) (abs_nonneg _)) hj)

theorem Detection.mass (tu : TotallyUnimodular T) (hd : Detection T U D)
    (ht : U ≤ moves T) (hh : Atom U h)
    (hv : ∀ i, v i ∈ U ∧ v i ≠ 0 ∧ Conforms (realVec (v i)) (realVec h))
    (ha : 0 ≤ a) (he : ∑ i, a i • realVec (v i) = realVec h) :
    ∑ i, a i ≤ ((D + 1 : ℕ) : ℝ) := by
  obtain ⟨S, hs, hu⟩ := hd.hits tu hh
  exact (mass_from_hits hu (fun i ↦ ⟨ht (hv i).1, (hv i).2⟩) ha he).trans (Nat.cast_le.mpr hs)

end

end GroupOptimization.GroupConstrainedIP.Stages
