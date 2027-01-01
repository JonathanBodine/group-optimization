import GeneralDeltaChallenges.Paper6Localization
import GroupOptimization.GroupConstrainedIP.Lemmas.RoundingDisplacements

/-! # Combining component answers using a single labelled TU system

Assign one possible group element to each component. Missing options are
pinned to zero. The constraint matrix has one unit column per option.
Every returned local point is a feasible witness, even when unbounded.
Rays can be added independently of the finally selected local labels. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.SumBox

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Finset

variable (I : SumBox)

abbrev count := I.b * I.L.m

abbrev Replies := Fin I.count → Answer I.N

abbrev row (k : Fin I.count) : Fin I.b := (finProdFinEquiv.symm k).1

abbrev tag (k : Fin I.count) : Fin I.L.m := (finProdFinEquiv.symm k).2

def request (k : Fin I.count) := I.part (I.row k) (I.L.e (I.tag k))

def Valid (a : I.Replies) := ∀ k, (I.request k).Correct (a k)

def point {n : ℕ} : Answer n → Vec ℤ n
  | .infeasible => 0
  | .optimal x | .unbounded x _ => x

def ray {n : ℕ} : Answer n → Vec ℤ n
  | .infeasible | .optimal _ => 0
  | .unbounded _ d => d

def pin {n : ℕ} : Answer n → ℤ
  | .infeasible => 0
  | .optimal _ | .unbounded _ _ => 1

abbrev assignment (a : I.Replies) : Center.Data where
  p := I.b
  n := I.count
  L := ⟨I.L.m,I.L.G,I.L.add,I.L.e,I.L.e ∘ I.tag,I.L.r⟩
  sys := ⟨(1 : Mat ℤ I.b I.b).submatrix id I.row,fun _ ↦ 1,fun _ ↦ some 0,
    fun k ↦ some (pin (a k))⟩
  c := ⟨fun k ↦ -(I.c ⬝ᵥ point (a k)),fun _ ↦ 1,fun _ ↦ Nat.zero_lt_one⟩

theorem assignmentTU (a : I.Replies) : TotallyUnimodular (I.assignment a).sys.T := by
  let M : Mat ℤ I.b 0 := 0
  have one := (fromCols_one_isTotallyUnimodular_iff M).mpr
    (emptyCols_isTotallyUnimodular M)
  exact one.submatrix id (Sum.inr ∘ I.row)

def read (a : I.Replies) (t : Vec ℤ I.count) : Vec ℤ I.N :=
  ∑ k, t k • point (a k)

def escape (a : I.Replies) : Vec ℤ I.N := ∑ k, ray (a k)

def finish (a : I.Replies) : Answer I.count → Answer I.N
  | .infeasible | .unbounded _ _ => .infeasible
  | .optimal t =>
    if 0 < I.c ⬝ᵥ I.escape a then .unbounded (I.read a t) (I.escape a)
    else .optimal (I.read a t)

def picked (f : Fin I.b → Fin I.L.m) : Vec ℤ I.count :=
  fun k ↦ if I.tag k = f (I.row k) then 1 else 0

variable {I}

theorem sumPairs {M : Type*} [AddCommMonoid M] (w : Fin I.count → M) :
    ∑ k, w k = ∑ i : Fin I.b, ∑ j : Fin I.L.m, w (finProdFinEquiv (i,j)) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := I.b) (n := I.L.m)) w,Fintype.sum_prod_type]

theorem sumPicked {M : Type*} [AddCommGroup M] (f : Fin I.b → Fin I.L.m)
    (w : Fin I.count → M) :
    ∑ k, I.picked f k • w k = ∑ i, w (finProdFinEquiv (i,f i)) := by
  rw [sumPairs (I := I)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [picked,row,tag,ite_smul]

theorem assignmentPrice (a : I.Replies) (t : Vec ℤ I.count) :
    evaluate (I.assignment a).problem.c t = -((I.c ⬝ᵥ I.read a t : ℤ) : ℚ) := by
  rw [read,dotProduct_sum]
  simp only [dotProduct_smul]
  simp [assignment,Center.Data.problem,Fractions.val,evaluate,zsmul_eq_mul]

theorem assignmentEq (a : I.Replies) (t : Vec ℤ I.count) (i : Fin I.b) :
    ((I.assignment a).sys.T *ᵥ t) i =
      ∑ j : Fin I.L.m, t (finProdFinEquiv (i,j)) := by
  simp only [assignment,mulVec,dotProduct,submatrix_apply,Matrix.one_apply,id_eq]
  rw [sumPairs (I := I)]
  rw [sum_comm]
  simp [row,ite_mul]

private theorem uniqueOne {s : ℕ} (t : Fin s → ℤ) (h : ∀ i, 0 ≤ t i)
    (he : ∑ i, t i = 1) : ∃ j, ∀ i, t i = if i = j then 1 else 0 := by
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  have one : t j = 1 := by
    have lo := h j
    have up := single_le_sum (fun i _ ↦ h i) (mem_univ j)
    omega
  refine ⟨j,fun i ↦ ?_⟩
  split
  · next eq => exact eq.symm ▸ one
  next neq =>
    have zero : ∑ k ∈ univ.erase j, t k = 0 := by
      have := sum_erase_add _ t (mem_univ j)
      omega
    exact (sum_eq_zero_iff_of_nonneg (fun k _ ↦ h k)).mp zero i (mem_erase.mpr ⟨neq,mem_univ _⟩)

theorem assignmentFeasible (a : I.Replies) (t : Vec ℤ I.count) :
    (I.assignment a).problem.Feasible t ↔
      ∃ f : Fin I.b → Fin I.L.m, t = I.picked f ∧
        (∀ i, pin (a (finProdFinEquiv (i,f i))) = 1) ∧ ∑ i, I.L.e (f i) = I.L.r := by
  have label (f : Fin I.b → Fin I.L.m) :
      evaluate (I.assignment a).problem.γ (I.picked f) = ∑ i, I.L.e (f i) := by
    change evaluate (I.L.e ∘ I.tag) (I.picked f) = _
    rw [evaluate,sumPicked]
    simp [tag]
  constructor
  · rintro ⟨⟨he,hl,hu⟩,hr⟩
    choose f hf using fun i : Fin I.b ↦ uniqueOne
      (fun j : Fin I.L.m ↦ t (finProdFinEquiv (i,j))) (fun j ↦ hl _ 0 rfl)
      ((assignmentEq a t i).symm.trans (congrFun he i))
    have ht : t = I.picked f := by
      funext k
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
      simpa [picked,tag,row] using hf i j
    rw [ht,label] at hr
    refine ⟨f,ht,fun i ↦ ?_,hr⟩
    have up := hu (finProdFinEquiv (i,f i)) _ rfl
    change t _ ≤ pin _ at up
    rw [hf i (f i),ite_eq_left rfl] at up
    have le : ∀ x : Answer I.N, pin x ≤ 1 := fun x ↦ by cases x <;> simp [pin]
    exact le_antisymm (le _) up
  rintro ⟨f,rfl,hf,hr⟩
  refine ⟨⟨?_,?_,?_⟩,by rw [label]; exact hr⟩
  · funext i
    change ((I.assignment a).sys.T *ᵥ I.picked f) i = 1
    rw [assignmentEq a (I.picked f) i]
    simp [picked,tag,row]
  · intro k b hb
    have : 0 = b := Option.some.inj hb
    change b ≤ I.picked f k
    rw [← this,picked]; split <;> omega
  intro k b hb
  have : pin (a k) = b := Option.some.inj hb
  change I.picked f k ≤ b
  rw [← this,picked]
  split
  · next eq =>
      have hk : finProdFinEquiv (I.row k,f (I.row k)) = k := by
        rw [← eq]; exact finProdFinEquiv.apply_symm_apply k
      have u := hf (I.row k)
      rw [hk] at u
      exact u.ge
  cases a k <;> simp [pin]

end GroupOptimization.GeneralDeltaIP.Paper.S6.SumBox
