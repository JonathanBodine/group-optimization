import TrimodularIP.RepresentativeCode.SignedLP

/-! # Reading primal and dual solutions of the signed LP -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open GroupConstrainedIP.Certificates
namespace SignedLP

variable {A : Mat ℤ m n} {h : Vec ℤ m} {x c : Vec ℚ m}
    {z : Vec ℝ (n+n)} {w : Vec ℝ (m+(m+m))}

theorem triple (w : Vec ℝ (m+(m+m))) (y z : Vec ℝ m) :
    w ⬝ᵥ Fin.append (y+z) (Fin.append (-y) (-z)) =
      top w ⬝ᵥ (y+z) - mid w ⬝ᵥ y - bot w ⬝ᵥ z := by
  rw [dotProduct,Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Pi.neg_apply,mul_neg,sum_neg_distrib,
    dotProduct,top,mid,bot]
  ring

theorem objective_form (h : Vec ℤ m) (c : Vec ℚ m) (y z : Vec ℝ m) :
    LP.toReal (scores h c) ⬝ᵥ Fin.append (y+z) (Fin.append (-y) (-z)) =
      realVec h ⬝ᵥ (y-z) - 30 * (LP.toReal c ⬝ᵥ (y+z)) := by
  have t : top (LP.toReal (scores h c)) = (-30:ℝ) • LP.toReal c := by
    ext; simp only [LP.toReal,ratVec,scores,top,Fin.append_left,Pi.smul_apply,smul_eq_mul,
      Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat]
  have u : mid (LP.toReal (scores h c)) = -realVec h := by
    ext; simp only [LP.toReal,ratVec,scores,mid,Fin.append_left,Fin.append_right,Pi.neg_apply,
      intVec,Rat.cast_neg,Rat.cast_intCast,realVec]
  have v : bot (LP.toReal (scores h c)) = realVec h := by
    ext; simp only [LP.toReal,ratVec,scores,bot,Fin.append_right,intVec,Rat.cast_intCast,realVec]
  rw [triple,t,u,v,smul_dotProduct,neg_dotProduct,dotProduct_sub,smul_eq_mul]
  ring

theorem dual_form (hw : (realMat (system A))ᵀ *ᵥ w =
      (realMat (system A))ᵀ *ᵥ LP.toReal (scores h c)) (y z : columns A) :
    top w ⬝ᵥ (y.val+z.val) - mid w ⬝ᵥ y.val - bot w ⬝ᵥ z.val =
      realVec h ⬝ᵥ (y.val-z.val) - 30 * (LP.toReal c ⬝ᵥ (y.val+z.val)) := by
  obtain ⟨u,hu⟩ : ∃ u, realMat A *ᵥ u = y.val := y.property
  obtain ⟨v,hv⟩ : ∃ v, realMat A *ᵥ v = z.val := z.property
  have e := congrArg (fun t ↦ t ⬝ᵥ Fin.append u v) hw
  simp only [mulVec_transpose,← dotProduct_mulVec,apply_system,
    show head (Fin.append u v) = u by ext; simp [head],
    show tail (Fin.append u v) = v by ext; simp only [tail,Fin.append_right],hu,hv] at e
  rw [← triple,← objective_form]
  exact e

def rowA (w : Vec ℚ (m+(m+m))) : Vec ℚ m := fun i ↦ (bot w i - mid w i)/2
def rowB (w : Vec ℚ (m+(m+m))) : Vec ℚ m := fun i ↦ (mid w i + bot w i)/2

theorem result {u : Vec ℚ (n+n)} {v : Vec ℚ (m+(m+m))}
    (hx : LP.toReal x ∈ columns A) (hc : 0 ≤ LP.toReal c)
    (hp : realMat (system A) *ᵥ LP.toReal u ≤ LP.toReal (rhs x))
    (hw : 0 ≤ LP.toReal v)
    (hd : (realMat (system A))ᵀ *ᵥ LP.toReal v =
      (realMat (system A))ᵀ *ᵥ LP.toReal (scores h c))
    (hs : ∀ i, LP.toReal v i * (LP.toReal (rhs x) i -
        (realMat (system A) *ᵥ LP.toReal u) i) = 0) :
    SignedSplit (columns A) (realVec h) (LP.toReal x)
      (LP.toReal (overQ A *ᵥ head u)) (LP.toReal (overQ A *ᵥ tail u))
      (LP.toReal (rowA v)) (LP.toReal (rowB v)) ∧
    (∀ q ∈ columns A, 0 ≤ q → 30 * (LP.toReal c ⬝ᵥ q) ≤ LP.toReal (rowB v) ⬝ᵥ q) ∧
    exteriorCost (LP.toReal (rowB v)) (LP.toReal x)
      (LP.toReal (overQ A *ᵥ head u)) (LP.toReal (overQ A *ᵥ tail u)) ≤
      30 * (LP.toReal c ⬝ᵥ LP.toReal x) := by
  let y := LP.toReal (overQ A *ᵥ head u)
  let z := LP.toReal (overQ A *ᵥ tail u)
  let l := top (LP.toReal v)
  let α := mid (LP.toReal v)
  let β := bot (LP.toReal v)
  let a := LP.toReal (rowA v)
  let b := LP.toReal (rowB v)
  have hy' : y ∈ columns A := ⟨_,LP.cast_mul A (head u)⟩
  have hz' : z ∈ columns A := ⟨_,LP.cast_mul A (tail u)⟩
  have hpr : realMat (system A) *ᵥ LP.toReal u = Fin.append (y+z) (Fin.append (-y) (-z)) := by
    rw [apply_system,← show LP.toReal (head u) = head (LP.toReal u) from rfl,
        ← show LP.toReal (tail u) = tail (LP.toReal u) from rfl,LP.cast_mul,LP.cast_mul]
    rfl
  rw [hpr] at hp hs
  have hy : 0 ≤ y := fun i ↦ by
    have hi := hp ((i.castAdd m).natAdd m)
    simpa only [Fin.append_left,Fin.append_right,Pi.neg_apply,rhs,LP.toReal,ratVec,
      Pi.zero_apply,Rat.cast_zero,neg_nonpos] using hi
  have hz : 0 ≤ z := fun i ↦ by
    have hi := hp ((i.natAdd m).natAdd m)
    simpa only [Fin.append_right,Pi.neg_apply,rhs,LP.toReal,ratVec,
      Pi.zero_apply,Rat.cast_zero,neg_nonpos] using hi
  have hsum : y + z ≤ LP.toReal x := fun i ↦ by
    simpa only [Fin.append_left,rhs,LP.toReal,ratVec] using hp (i.castAdd (m+m))
  have ha (i) : a i = (β i - α i) / 2 := by
    simp [a,rowA,β,α,mid,bot,LP.toReal,ratVec]
  have hb (i) : b i = (α i + β i) / 2 := by
    simp [b,rowB,β,α,mid,bot,LP.toReal,ratVec]
  have hα : 0 ≤ α := fun i ↦ hw _
  have hβ : 0 ≤ β := fun i ↦ hw _
  have hl : 0 ≤ l := fun i ↦ hw _
  have hb' : 0 ≤ b := fun i ↦ by
    change 0 ≤ b i
    rw [hb]
    exact div_nonneg (add_nonneg (hα i) (hβ i)) (by norm_num)
  have equations (q : Vec ℝ m) (hq : q ∈ columns A) :
      a ⬝ᵥ q = realVec h ⬝ᵥ q ∧ b ⬝ᵥ q = 30 * (LP.toReal c ⬝ᵥ q) + l ⬝ᵥ q := by
    have h₁ : l ⬝ᵥ q - α ⬝ᵥ q = realVec h ⬝ᵥ q - 30 * (LP.toReal c ⬝ᵥ q) := by
      simpa using dual_form hd ⟨q,hq⟩ 0
    have h₂ : l ⬝ᵥ q - β ⬝ᵥ q = -(realVec h ⬝ᵥ q) - 30 * (LP.toReal c ⬝ᵥ q) := by
      simpa [dotProduct_neg] using dual_form hd 0 ⟨q,hq⟩
    have he : a = (2:ℝ)⁻¹ • (β-α) := by ext i;rw [ha]; simp [div_eq_inv_mul]
    have hf : b = (2:ℝ)⁻¹ • (α+β) := by ext i;rw [hb]; simp [div_eq_inv_mul]
    rw [he,hf,smul_dotProduct,smul_dotProduct,sub_dotProduct,add_dotProduct]
    simp only [smul_eq_mul]
    constructor <;> linarith
  refine ⟨⟨hy',hz',hy,hz,hsum,hb',?_,fun q hq ↦ (equations q hq).1,?_,?_⟩,?_,?_⟩
  · intro i
    change |a i| ≤ b i
    rw [ha,hb,abs_le]
    constructor <;> linarith [show 0 ≤ α i from hα i,show 0 ≤ β i from hβ i]
  · intro i hi
    have he : α i * (0 - -y i) = 0 := by
      simpa only [α,mid,Fin.append_right,Fin.append_left,rhs,Pi.zero_apply,Pi.neg_apply,
        LP.toReal,ratVec,Rat.cast_zero] using hs ((i.castAdd m).natAdd m)
    have h0 : α i = 0 := (mul_eq_zero.mp he).resolve_right (by simpa using hi)
    change a i = b i
    rw [ha,hb,h0,sub_zero,zero_add]
  · intro i hi
    have he : β i * (0 - -z i) = 0 := by
      simpa only [β,bot,Fin.append_right,rhs,Pi.zero_apply,Pi.neg_apply,LP.toReal,ratVec,
        Rat.cast_zero] using hs ((i.natAdd m).natAdd m)
    have h0 : β i = 0 := (mul_eq_zero.mp he).resolve_right (by simpa using hi)
    change a i = -b i
    rw [ha,hb,h0,zero_sub,add_zero,neg_div]
  · intro q hq hn
    change _ ≤ b ⬝ᵥ q
    rw [(equations q hq).2]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ mul_nonneg (hl i) (hn i))
  let t := LP.toReal x - (y+z)
  have ht := (columns A).sub_mem hx ((columns A).add_mem hy' hz')
  have he : l ⬝ᵥ t = 0 := sum_eq_zero fun i _ ↦ by
    simpa only [l,top,t,Pi.sub_apply,rhs,Fin.append_left,LP.toReal,ratVec] using hs (i.castAdd (m+m))
  have htx : t ≤ LP.toReal x := fun i ↦ sub_le_self _ (add_nonneg (hy i) (hz i))
  calc
    exteriorCost b (LP.toReal x) y z ≤ b ⬝ᵥ t := by
      unfold exteriorCost
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : y i = 0 ∧ z i = 0
      · simp [hi,t]
      rw [ite_eq_right hi]
      exact mul_nonneg (hb' i) (sub_nonneg.mpr (hsum i))
    _ = 30 * (LP.toReal c ⬝ᵥ t) := by rw [(equations t ht).2,he,add_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (dotProduct_le_dotProduct_of_nonneg_left htx hc)
      (by norm_num)

end SignedLP
end GroupOptimization.TrimodularIP.RepresentativeCode
