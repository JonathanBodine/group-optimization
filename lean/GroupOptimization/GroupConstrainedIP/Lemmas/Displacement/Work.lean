import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.Shift

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Displacement
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

open Center

def cost (c : Fractions n) (t : Bool) : Fractions n := if t then c else whole 0

@[simp] theorem cost_yes (c : Fractions n) : cost c true = c := rfl
@[simp] theorem cost_no (c : Fractions n) : (cost c false).val = 0 := by
  ext;simp [cost,whole_val,intVec]

def work (I : Data) (t : Bool) : Instance I.p I.n I.L.G :=
  ⟨I.sys,(cost I.c t).val,I.L.γ,I.L.r⟩

def shifted (I : Data) (t : Bool) (x : Vec ℤ I.n) : Data :=
  ⟨I.p,I.n,{I.L with r := I.L.r - evaluate I.L.γ x},((work I t).center x).toSystem,cost I.c t⟩

def ray (I : Data) (t : Bool) (d : Vec ℤ I.n) :=
  t = false → I.sys.Recession d ∧ evaluate I.L.γ d = 0 ∧ evaluate I.c.val d < 0

def ready (I : Data) (t : Bool) (x d : Vec ℤ I.n) :=
  WorkingCost I (cost I.c t) ∧ (work I t).Baseline x ∧ ray I t d

def merge (t : Bool) (x d : Vec ℤ n) : Answer n → Answer n
  | .optimal u => if t then .optimal (x+u) else .unbounded (x+u) d
  | _ => .infeasible

theorem recovery (I : Data) (ht : TotallyUnimodular I.sys.T) {t : Bool} {x d : Vec ℤ I.n}
    (h : ready I t x d) (a) (ha : (shifted I t x).problem.Correct a) :
    I.problem.Correct (merge t x d a) := by
  change ((work I t).center x).Correct a at ha
  cases a with
  | infeasible =>
    intro y hy
    obtain ⟨u,hu,_⟩ := (work I t).translated ht h.2.1 (y := y) hy
    exact ha u hu
  | optimal u =>
    have best := (work I t).lift_opt ht h.2.1 ha
    cases t
    · obtain ⟨hr,he,lt⟩ := h.2.2 rfl
      exact ⟨best.1,⟨hr,he⟩,lt⟩
    exact best
  | unbounded u r =>
    have eq := (work I t).no_ray r (x := x) ha.2.1.1
    have lt := ha.2.2
    simp [eq,evaluate] at lt

theorem intFeasible (I : Data) (x : Vec ℤ I.n) :
    I.problem.Relaxed (intVec ℚ x) ↔ I.sys.Contains x := by
  have e : intVec ℚ (I.sys.T *ᵥ x) = overQ I.sys.T *ᵥ intVec ℚ x := castVec _ _
  have inj : Function.Injective (@intVec I.p ℚ _) := by
    intro z y h
    ext j;exact Int.cast_injective (α := ℚ) (congrFun h j)
  simp only [Instance.Relaxed,Data.problem,← e,inj.eq_iff,IP.System.Contains,Within,intVec,Int.cast_le]

theorem multiplied (I : Data) (D : Fractions I.n)
    (h : overQ (mat I.problem) *ᵥ D.val ≤ 0) (hc : 0 < -I.c.val ⬝ᵥ D.val) :
    I.problem.RelaxedRay D.val ∧ ray I false (step I.L.m D) := by
  obtain ⟨e,hl,hu⟩ := homogeneous _ h
  rw [neg_dotProduct,neg_pos] at hc
  refine ⟨⟨e,hl,hu,hc⟩,fun _ ↦ ?_⟩
  have hf : (Certificates.factor D : ℚ) = ∏ j, (D.den j : ℚ) := by simp [Certificates.factor]
  let r : ℚ := I.L.m * (Certificates.factor D : ℚ)
  have hp : 0 < r := mul_pos (by exact_mod_cast (I.L.e.symm 0).pos) (posQ D)
  have eq : intVec ℚ (step I.L.m D) = r • D.val := funext fun j ↦ by
    simpa [intVec,r,hf] using stepCoord I.L.m D j
  have ht : I.sys.T *ᵥ step I.L.m D = 0 := by
    have hT : intVec ℚ (I.sys.T *ᵥ step I.L.m D) = 0 := by
      rw [castVec,eq,mulVec_smul,show overQ I.sys.T *ᵥ D.val = 0 from e,smul_zero]
    ext j
    exact Int.cast_eq_zero (α := ℚ) |>.mp (congrFun hT j)
  refine ⟨⟨ht,fun j l h ↦ ?_,fun j u h ↦ ?_⟩,?_,?_⟩
  · have g := mul_nonneg hp.le (hl j l h)
    rw [← show (step I.L.m D j : ℚ) = r * D.val j from congrFun eq j] at g
    exact_mod_cast g
  · have g := mul_nonpos_of_nonneg_of_nonpos hp.le (hu j u h)
    rw [← show (step I.L.m D j : ℚ) = r * D.val j from congrFun eq j] at g
    exact_mod_cast g
  · change Distance.label I.L.γ (I.L.m • clearVec D) = 0
    have hm : I.L.m = Fintype.card I.L.G := (Fintype.card_fin _).symm.trans (Fintype.card_congr I.L.e)
    rw [map_nsmul,hm,card_nsmul_eq_zero]
  rw [evaluate_eq_dot]
  change I.c.val ⬝ᵥ intVec ℚ (step I.L.m D) < 0
  rw [eq,dotProduct_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg hp hc

end GroupOptimization.GroupConstrainedIP.Displacement
