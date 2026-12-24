import TrimodularIP.SearchCode.LP
import TrimodularIP.Algorithm.BitSearch
import TrimodularChallenges.UnitProgram

/-!
# Face LP shared by Lemmas 3.3 and 3.5

The LP has no threshold row. The empty pattern gives the original
relaxation, including every fixed equality.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.FaceLP

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open scoped Classical

variable {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n)
    (J : Finset (Fin m)) (b : Vec ℤ m)

def upper (i : Fin m) : ℤ := if i ∈ X.fixed then 0 else if i ∈ J then b i else 1
def lower (i : Fin m) : ℤ := if i ∈ J then b i else 0
def rows := stack X.Q (-X.Q)
def rhs := Fin.append (upper X J b - X.a) (X.a - lower J b)
def solve := SearchLP.exec (rows X) (rhs X J b) w

theorem row_top (d : Point n) (i : Fin m) :
    (realMat (rows X) *ᵥ d) (Fin.castAdd m i) = (realMat X.Q *ᵥ d) i := by
  simp only [mulVec,dotProduct,realMat,rows,Matrix.map_apply,stack_left]

theorem row_bottom (d : Point n) (i : Fin m) :
    (realMat (rows X) *ᵥ d) (Fin.natAdd m i) = -(realMat X.Q *ᵥ d) i := by
  simp only [mulVec,dotProduct,realMat,rows,Matrix.map_apply,stack_right,Int.coe_castRingHom,
    Matrix.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

theorem bounded (hf : Full X.Q) : SearchLP.bounded (rows X) := by
  intro d h
  apply mulVec_injective_iff.mpr hf
  rw [mulVec_zero]
  ext i
  have a := h (Fin.castAdd m i)
  have c := h (Fin.natAdd m i)
  rw [row_top,Pi.zero_apply] at a
  rw [row_bottom,Pi.zero_apply] at c
  exact a.antisymm (neg_nonpos.mp c)

theorem top (d : Point n) (i : Fin m) :
    (realVec (rhs X J b) - realMat (rows X) *ᵥ d) (Fin.castAdd m i) =
      (upper X J b i : ℝ) - X.slack d i := by
  rw [Pi.sub_apply,row_top,slack]
  simp only [realVec,rhs,Fin.append_left,Pi.sub_apply,Int.cast_sub]
  ring

theorem bottom (d : Point n) (i : Fin m) :
    (realVec (rhs X J b) - realMat (rows X) *ᵥ d) (Fin.natAdd m i) =
      X.slack d i - lower J b i := by
  rw [Pi.sub_apply,row_bottom,slack]
  simp only [realVec,rhs,Fin.append_right,Pi.sub_apply,Int.cast_sub]
  ring

theorem domain (hp : Pattern J b) (d : Point n) :
    realMat (rows X) *ᵥ d ≤ realVec (rhs X J b) ↔ X.Face J b d := by
  rw [← sub_nonneg]
  constructor
  · intro h
    have lo (i : Fin m) : (lower J b i : ℝ) ≤ X.slack d i := by
      rw [← sub_nonneg,← bottom X J b]
      exact h _
    have hi (i : Fin m) : X.slack d i ≤ (upper X J b i : ℝ) := by
      rw [← sub_nonneg,← top X J b]
      exact h _
    have nn (i) : 0 ≤ X.slack d i := by
      apply le_trans _ (lo i)
      by_cases hj : i ∈ J
      · rcases hp i hj with he|he <;> simp [lower,hj,he]
      simp [lower,hj]
    refine ⟨⟨fun i ↦ ⟨nn i,(hi i).trans ?_⟩,fun i hfix ↦ ?_⟩,fun i hj ↦ ?_⟩
    · by_cases hj : i ∈ J
      · rcases hp i hj with he|he <;> by_cases e : i ∈ X.fixed <;> simp [upper,hj,he,e]
      by_cases e : i ∈ X.fixed <;> simp [upper,hj,e]
    · exact le_antisymm ((hi i).trans (by simp [upper,hfix])) (nn i)
    · refine le_antisymm ((hi i).trans ?_) (le_trans ?_ (lo i))
      · rcases hp i hj with he|he <;> by_cases e : i ∈ X.fixed <;> simp [upper,hj,he,e]
      simp [lower,hj]
  · rintro ⟨hf,he⟩ j
    cases j using Fin.addCases with
    | left i =>
      rw [Pi.zero_apply,top,sub_nonneg]
      by_cases h : i ∈ X.fixed
      · simp [upper,h,hf.2 i h]
      by_cases hj : i ∈ J
      · simp [upper,h,hj,he i hj]
      simpa [upper,h,hj] using (hf.1 i).2
    | right i =>
      rw [Pi.zero_apply,bottom,sub_nonneg]
      by_cases hj : i ∈ J
      · simp [lower,hj,he i hj]
      simpa [lower,hj] using (hf.1 i).1

theorem reply (hf : Full X.Q) (hp : Pattern J b) :
    (∃ y : Fractions (m+m),
      solve X w J b = .pair (.pair (.bit false) (.bit false)) (.fractions y) ∧
      X.FaceAnswer w J b none) ∨
    ∃ (x : Fractions n) (y : Fractions (m+m)),
      solve X w J b = .pair (.pair (.bit true) (.bit true))
        (.pair (.fractions x) (.fractions y)) ∧
      X.FaceAnswer w J b (some (liftQ x.val)) ∧
      SearchLP.Optimal (rows X) (rhs X J b) w x.val y.val := by
  rcases SearchLP.solved (bounded X hf) (rhs X J b) w with ⟨y,e,h⟩ | ⟨x,y,e,h⟩
  · exact .inl ⟨y,e,fun d hd ↦ h d ((domain X J b hp d).mpr hd)⟩
  have f := (domain X J b hp _).mp h.feasible
  refine .inr ⟨x,y,e,⟨f,⟨f.1,?_⟩,fun d hd ↦ h.max d ((domain X J b hp d).mpr hd)⟩,h⟩
  intro d ha hb
  obtain ⟨a,c⟩ := f.segment hp ha hb
  exact h.vertex d ((domain X J b hp _).mpr a) ((domain X J b hp _).mpr c)

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {w : ∀ i, Vec ℤ (n i)}
    {J : ∀ i, Finset (Fin (m i))} {b : ∀ i, Vec ℤ (m i)}

theorem solveCode (h : SP E (fun i ↦ (X i).encoded (w i)))
    (hj : SP E (fun i ↦ .vec (m i) fun j ↦ .bit (decide (j ∈ J i))))
    (hb : SP E (fun i ↦ .integerVector (b i))) :
    SP E (fun i ↦ solve (X i) (w i) (J i) (b i)) := by
  have a : SP E (fun i ↦ .integerVector (upper (X i) (J i) (b i) - (X i).a)) := by
    refine hj.len.vector fun D l hi ↦ ?_
    have fix := (h.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hi
    have mem := (hj.pull l).get (i := fun i ↦ i.2) hi
    have v := fix.iteQ (.zeroQ D) (mem.iteQ ((hb.pull l).entry hi) (.oneQ D))
    exact (v.subQ ((h.snd.fst.pull l).entry hi)).congr fun i ↦ by simp [upper,apply_ite Int.cast]
  have c : SP E (fun i ↦ .integerVector ((X i).a - lower (J i) (b i))) := by
    refine hj.len.vector fun D l hi ↦ ?_
    have mem := (hj.pull l).get (i := fun i ↦ i.2) hi
    have v := mem.iteQ ((hb.pull l).entry hi) (.zeroQ D)
    exact (((h.snd.fst.pull l).entry hi).subQ v).congr fun i ↦ by simp [lower,apply_ite Int.cast]
  exact SearchLP.execCode (stackProgram h.fst (minus h.fst)) (appendProgram a c) h.snd.snd.snd

end
end GroupOptimization.TrimodularIP.UnitBox.FaceLP
