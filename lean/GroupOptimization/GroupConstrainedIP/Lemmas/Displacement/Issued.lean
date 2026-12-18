import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.RecoverInput

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Displacement
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

open Center

def raw (s : LPSolver) (I : Data) := status s I.sys.T I.sys.b I.sys.lower I.sys.upper I.c
def saved (I : Data) (t : Bool) (x y : Value) :=
  if t then point I.n x else step I.L.m (decode I.n y)
def issue (I : Data) : Value → Value
  | .pair (.pair (.bit a) (.bit t)) (.pair x y) =>
    if a then query I t (point I.n x) (saved I t x y) else .bit false
  | _ => .bit false

def success (I : Data) (z : Value) :=
  (z = .bit false ∧ I.problem.Correct .infeasible) ∨
    ∃ t x d, z = query I t x d ∧ ready I t x d

theorem validRaw (ok : LPCorrect s) (I : Data) :
    LPReply (mat I.problem) (intVec ℚ (target I.problem)) (opposite I.c).val (raw s I) := by
  rw [← whole_val]
  exact correct ok (mat I.problem) (whole (target I.problem)) (opposite I.c)

theorem successful (ok : LPCorrect s) (I : Data) (ht : TotallyUnimodular I.sys.T) :
    success I (issue I (raw s I)) := by
  have h := validRaw ok I
  rw [opposite_val] at h
  rcases h with ⟨v,e,hy⟩|⟨v,d,e,hv,hd,hc⟩|⟨v,d,e,hv,hy,he,hc,_⟩
  · rw [e]
    exact .inl ⟨rfl,fun x hx ↦ noPoint hy ⟨_,(relaxed I.problem).mpr ((intFeasible I x).mpr hx.1)⟩⟩
  · have eq := integralReply (w := I.c) (b := I.sys.b) (l := I.sys.lower) (u := I.sys.upper)
      (t := false) (y := .fractions d) ok ht (v := v) e
    have hx := (relaxed I.problem).mp hv
    obtain ⟨hr,ray⟩ := multiplied I d hd hc
    rw [e]
    refine .inr ⟨false,point I.n (.fractions v),step I.L.m d,?_,
      .inr ⟨cost_no _,⟨_,hx⟩,d.val,hr⟩,⟨(intFeasible I _).mp (by rw [eq];exact hx),?_⟩,ray⟩
    · simp only [issue,ite_true,saved,Bool.false_eq_true,ite_false,decode_exact]
    intro z _
    simp [work,cost_no,evaluate]
  have eq := integralReply (w := I.c) (b := I.sys.b) (l := I.sys.lower) (u := I.sys.upper)
    (t := true) (y := .fractions d) ok ht (v := v) e
  have hx := (relaxed I.problem).mp hv
  have best (z) (hz : I.problem.Relaxed z) : I.c.val ⬝ᵥ v.val ≤ I.c.val ⬝ᵥ z := by
    have hh := LP.optimal (A := mat I.problem) hy he hc rfl
      (real_feasible (A := mat I.problem) ((relaxed _).mpr hz))
    rwa [cast_dot,cast_dot,Rat.cast_le,neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at hh
  rw [e]
  let x := point I.n (.fractions v)
  refine .inr ⟨true,x,x,rfl,.inl ⟨rfl,v.val,hx,best⟩,
    ⟨(intFeasible I _).mp (by exact eq.symm ▸ hx),?_⟩,fun e ↦ by cases e⟩
  intro y hy
  change evaluate I.c.val x ≤ evaluate I.c.val y
  rw [evaluate_eq_dot,evaluate_eq_dot]
  exact (congrArg (I.c.val ⬝ᵥ ·) eq).trans_le (best _ ((intFeasible I y).mpr hy))

def trivialQuery (I : Data) :=
  if ∀ j, I.sys.b j = 0 then Value.pair (memory true I.c.num I.c.num) I.input else .bit false

theorem short (I : Data) (hn : I.n = 0) : success I (trivialQuery I) := by
  have uniq {K : Type} (x y : Vec K I.n) : x = y :=
    funext fun i ↦ by have := i.isLt;omega
  unfold trivialQuery
  split
  next hb =>
    have eq : I.sys.b = 0 := funext hb
    have h : I.problem.Relaxed (intVec ℚ I.c.num) := by
      rw [intFeasible]
      refine ⟨?_,fun i ↦ by have := i.isLt;omega,fun i ↦ by have := i.isLt;omega⟩
      rw [uniq I.c.num 0,mulVec_zero,eq]
    have hz : evaluate I.L.γ I.c.num = 0 := by rw [uniq I.c.num 0];simp [evaluate]
    have e : shifted I true I.c.num = I := by
      rcases I with ⟨p,n,L,⟨T,b,l,u⟩,c⟩
      change b = (0 : Vec ℤ p) at eq
      dsimp only at hz
      rw [eq]
      simp only [shifted,work,Instance.center,hz,sub_zero,cost_yes]
      congr 2 <;> exact uniq _ _
    refine .inr ⟨true,I.c.num,I.c.num,by rw [query,e],.inl ⟨rfl,_,h,?_⟩,
      ⟨(intFeasible I _).mp h,fun y _ ↦ by rw [uniq y I.c.num]⟩,fun h ↦ by cases h⟩
    intro y _
    rw [uniq y (intVec ℚ I.c.num)]
  next hb =>
    refine .inl ⟨rfl,fun x hx ↦ hb ?_⟩
    have e : I.sys.T *ᵥ x = I.sys.b := hx.1.1
    rw [uniq x 0,mulVec_zero] at e
    exact fun i ↦ congrFun e.symm i

end GroupOptimization.GroupConstrainedIP.Displacement
