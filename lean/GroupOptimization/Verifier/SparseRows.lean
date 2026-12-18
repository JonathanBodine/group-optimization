import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Answer

/-!
# Sparse linear equations with named variables

The variable list contains one slot for each occurrence of a symbol.
An assignment reads each symbol as the sum of its slots. Conversely
the first slot can hold the entire assigned value. This representation
avoids an ordering, renumbering or lookup oracle for names.
-/

namespace GroupOptimization.Verifier

open Polyhedra Matrix

abbrev Symbol := Bool × ℕ × ℕ

abbrev Form := List (Symbol × ℤ)

abbrev Row := Form × ℤ

abbrev Rows := List Row

abbrev Assignment := Symbol → ℤ

def value (w : Assignment) (r : Form) := (r.map fun t ↦ t.2 * w t.1).sum

def Holds (q : ℕ) (w : Assignment) (R : Rows) :=
  ∀ r ∈ R, value w r.1 = (q : ℤ) * r.2

def Consistent (R : Rows) := ∃ q, 0 < q ∧ ∃ w, Holds q w R

def symbols (R : Rows) := R.flatMap fun r ↦ r.1.map Prod.fst

def coeff (r : Form) (a : Symbol) :=
  (r.map fun t ↦ if a = t.1 then t.2 else 0).sum

def matrix (R : Rows) : Mat ℤ R.length (symbols R).length :=
  fun i j ↦ coeff (R.get i).1 ((symbols R).get j)

def rhs (R : Rows) (i : Fin R.length) := (R.get i).2

def collapse (s : List Symbol) (v : Vec ℤ s.length) (a : Symbol) :=
  ∑ j : Fin s.length, if s.get j = a then v j else 0

def distribute (s : List Symbol) (w : Assignment) (j : Fin s.length) :=
  if j.val = s.idxOf (s.get j) then w (s.get j) else 0

theorem collapse_distribute {a : Symbol} {s : List Symbol} (ha : a ∈ s) (w : Assignment) :
    collapse s (distribute s w) a = w a := by
  let k : Fin s.length := ⟨s.idxOf a,List.idxOf_lt_length_iff.mpr ha⟩
  have hk : s.get k = a := List.getElem_idxOf k.isLt
  rw [collapse, Finset.sum_eq_single k]
  · rw [ite_eq_left hk, distribute, hk, ite_eq_left (show k.val = s.idxOf a from rfl)]
  · intro j _ hj
    by_cases he : s.get j = a
    · have hn : j.val ≠ s.idxOf a := fun h ↦ hj (Fin.ext h)
      rw [ite_eq_left he, distribute, he, ite_eq_right hn]
    rw [ite_eq_right he]
  simp

theorem action_form (s : List Symbol) (v : Vec ℤ s.length) (r : Form) :
    (fun j ↦ coeff r (s.get j)) ⬝ᵥ v = value (collapse s v) r := by
  induction r with
  | nil => simp [coeff,value,dotProduct]
  | cons t r ih =>
    have he : (fun j ↦ coeff (t :: r) (s.get j)) =
        (fun j ↦ if s.get j = t.1 then t.2 else 0) + (fun j ↦ coeff r (s.get j)) := by
      ext j
      simp [coeff]
    rw [he, add_dotProduct, ih]
    simp [dotProduct, collapse, Finset.mul_sum, ite_mul, mul_ite, value]

theorem matrix_action (R : Rows) (v : Vec ℤ (symbols R).length) (i : Fin R.length) :
    (matrix R *ᵥ v) i = value (collapse (symbols R) v) (R.get i).1 :=
  action_form ..

theorem distribute_action (R : Rows) (w : Assignment) (i : Fin R.length) :
    (matrix R *ᵥ distribute (symbols R) w) i = value w (R.get i).1 := by
  rw [matrix_action]
  unfold value
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  exact congrArg (t.2 * ·) (collapse_distribute
    (List.mem_flatMap.mpr ⟨_,R.get_mem i,List.mem_map.mpr ⟨t,ht,rfl⟩⟩) w)

theorem matrix_iff (R : Rows) (q : ℕ) :
    (∃ w, Holds q w R) ↔ ∃ v, matrix R *ᵥ v = (q : ℤ) • rhs R := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨distribute (symbols R) w,?_⟩
    ext i
    rw [distribute_action]
    exact hw _ (R.get_mem i)
  rintro ⟨v,hv⟩
  refine ⟨collapse _ v,fun r hr ↦ ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  rw [← matrix_action, hv]
  rfl

theorem scaled_iff {m n : ℕ} (A : Mat ℤ m n) (b : Vec ℤ m) :
    (∃ q : ℕ, 0 < q ∧ ∃ v, A *ᵥ v = (q : ℤ) • b) ↔
      ∃ v, A.map (Int.castRingHom ℚ) *ᵥ v = intVec ℚ b := by
  have cast (v) : A.map (Int.castRingHom ℚ) *ᵥ intVec ℚ v = intVec ℚ (A *ᵥ v) :=
    funext fun i ↦ ((Int.castRingHom ℚ).map_mulVec A v i).symm
  constructor
  · rintro ⟨q,hq,v,hv⟩
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    refine ⟨(q : ℚ)⁻¹ • intVec ℚ v, ?_⟩
    rw [mulVec_smul, cast, hv]
    ext i
    simp only [intVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      inv_mul_cancel_left₀ hq']
  rintro ⟨v,hv⟩
  let f : IP.Fractions n :=
    ⟨fun j ↦ (v j).num,fun j ↦ (v j).den,fun j ↦ (v j).den_pos⟩
  have val : f.val = v := funext fun j ↦ Rat.num_div_den _
  refine ⟨_,GroupConstrainedIP.Certificates.positive f,GroupConstrainedIP.Certificates.clearVec f,?_⟩
  have hh := cast (GroupConstrainedIP.Certificates.clearVec f)
  rw [GroupConstrainedIP.Certificates.cleared, val, mulVec_smul, hv] at hh
  ext i
  have he := congrFun hh.symm i
  simp only [intVec, Pi.smul_apply, smul_eq_mul] at he ⊢
  exact_mod_cast he

theorem consistent_iff (R : Rows) : Consistent R ↔
    ∃ v, (matrix R).map (Int.castRingHom ℚ) *ᵥ v = intVec ℚ (rhs R) := by
  simp only [Consistent, matrix_iff, ← scaled_iff]

end GroupOptimization.Verifier
