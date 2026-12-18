import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Polar

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

open LP Finset

def factor (v : Fractions n) : ℕ := ∏ j, v.den j
def clearVec (v : Fractions n) : Vec ℤ n := fun j ↦ v.num j * ↑(∏ i ∈ univ.erase j, v.den i)

theorem positive (v : Fractions n) : 0 < factor v := prod_pos fun i _ ↦ v.pos i
theorem posQ (v : Fractions n) : 0 < (factor v : ℚ) := by exact_mod_cast positive v

theorem cleared (v : Fractions n) : intVec ℚ (clearVec v) = (factor v : ℚ) • v.val := by
  funext j
  have h : (v.den j : ℚ) ≠ 0 := by exact_mod_cast (v.pos j).ne'
  have hf : factor v = v.den j * ∏ i ∈ univ.erase j, v.den i :=
    (mul_prod_erase _ _ (mem_univ j)).symm
  simp only [intVec,clearVec,Int.cast_mul,Int.cast_natCast,hf,Pi.smul_apply,smul_eq_mul,
    Fractions.val,Nat.cast_mul]
  field_simp

theorem recoverVertex (v : Fractions p)
    (h : Vertex A (intVec ℚ (clearVec v)) ((factor v : ℚ) • x)) : Vertex A v.val x := by
  rw [cleared] at h
  constructor
  · have f := h.1
    rwa [mulVec_smul,smul_le_smul_iff_of_pos_left (posQ v)] at f
  intro d hd
  apply h.2
  intro i hi
  rw [mulVec_smul, Pi.smul_apply,Pi.smul_apply,smul_right_inj (posQ v).ne'] at hi
  exact hd i hi

def package (a b : Bool) (z : Value) := Value.pair (.pair (.bit a) (.bit b)) z

def result (solve : LPSolver) (A : Mat ℤ p n) (b : Fractions p) (c : Fractions n) :=
  let u := clearVec b
  let v := clearVec c
  let r := call solve (overQ A) (intVec ℚ u) (intVec ℚ v)
  if r.tag = 0 then package false false (separate solve (dual A) u r.y)
  else if r.tag = 1 then package true true
    (.pair (repair solve A u v r.x (factor b)) (repair solve (dual A) (target p v) (-u) r.y (factor c)))
  else package true false
    (.pair (repair solve A u 0 r.x (factor b)) (separate solve A (-v) r.ray))

set_option maxHeartbeats 600000 in
theorem correct {solve : LPSolver} (ok : LPCorrect solve) (A : Mat ℤ p n)
    (b : Fractions p) (c : Fractions n) : LPReply A b.val c.val (result solve A b c) := by
  have h := call_valid ok (overQ A) (intVec ℚ (clearVec b)) (intVec ℚ (clearVec c))
  unfold result
  dsimp only
  rcases h with ⟨tag,hy,he,hb⟩|⟨tag,hx,hy,he,hv,hb⟩|⟨tag,hx,hd,hc⟩
  · rw [ite_eq_left tag]
    obtain ⟨y,e,hh,lt⟩ := separate_ok ok (dualZero.mpr ⟨hy,he⟩) hb
    rw [cleared,smul_dotProduct,smul_eq_mul] at lt
    exact .inl ⟨y,by rw [e];rfl,(dualZero.mp hh).1,(dualZero.mp hh).2,neg_of_mul_neg_right lt (posQ b).le⟩
  · rw [ite_eq_right (by omega),ite_eq_left tag]
    have eq := hv.trans hb.symm
    have hY := (dualQ _).mpr ⟨hy,he⟩
    have ⟨op,od⟩ := optima hx hY eq
    obtain ⟨X,e,xx,cx,ver⟩ := repair_ok ok op (positive b)
    obtain ⟨Y,e',yy,cy,_⟩ := repair_ok ok od (positive c)
    have hi := weak xx yy
    rw [vec_neg,neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at cy
    have equal := le_antisymm hi (cy.trans (eq.symm.le.trans cx))
    rw [cleared,mulVec_smul,smul_le_smul_iff_of_pos_left (posQ b)] at xx
    obtain ⟨ny,ey⟩ := (dualQ _).mp yy
    have nn : 0 ≤ Y.val := by
      intro i
      exact nonneg_of_mul_nonneg_right (ny i) (posQ c)
    rw [cleared,mulVec_smul,smul_right_inj (posQ c).ne'] at ey
    refine .inr (.inr ⟨X,Y,by rw [e,e'];rfl,xx,nn,ey,?_,fun h ↦ recoverVertex b (ver h)⟩)
    rw [cleared,cleared,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_left_comm] at equal
    exact mul_left_cancel₀ (posQ c).ne' (mul_left_cancel₀ (posQ b).ne' equal)
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  obtain ⟨X,e,xx,_⟩ := repair_ok ok (best_zero hx) (positive b)
  obtain ⟨d,e',dd,lt⟩ := separate_ok ok hd (c := -clearVec c)
    (by rw [vec_neg,neg_dotProduct];exact neg_neg_of_pos hc)
  rw [cleared,mulVec_smul,smul_le_smul_iff_of_pos_left (posQ b)] at xx
  rw [vec_neg,neg_dotProduct,neg_neg_iff_pos,cleared,smul_dotProduct,smul_eq_mul,
    mul_pos_iff_of_pos_left (posQ c)] at lt
  exact .inr (.inl ⟨X,d,by rw [e,e'];rfl,xx,dd,lt⟩)

end GroupOptimization.GroupConstrainedIP.Certificates
