import TrimodularIP.Algorithm.Projection
import GroupOptimization.LP.Padding

/-!
# The finite matrix used for the distance query in Lemma 3.1

We store the free coordinate t first, then the original LP variables.
Rows are ordered as the original inequalities, the upper deviations
and the lower deviations. We check all solver statuses, including feasibility
in dimension zero, before reading a candidate answer.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin.Shadow

open Matrix Finset GroupSFM.Machine
variable {m n k : ℕ}

/-- The original feasibility call needs no distance variable. -/
def test (P : Shadow k) (s : LPSolver) := LP.call s P.A P.b 0

theorem infeasible {A : Matrix (Fin m) (Fin n) ℚ} {b d : Query m}
    (hd : 0 ≤ d) (ht : Aᵀ *ᵥ d = 0) (hb : b ⬝ᵥ d < 0)
    {x : Query n} (hx : A *ᵥ x ≤ b) : False := by
  have h := dotProduct_le_dotProduct_of_nonneg_left hx hd
  rw [dotProduct_mulVec, ← mulVec_transpose, ht, zero_dotProduct, dotProduct_comm] at h
  exact hb.not_ge h

variable (P : Shadow k) {s : LPSolver}

theorem test_iff (ok : LPCorrect s) : (P.test s).tag ≠ 0 ↔ P.points.Nonempty := by
  rw [P.rational_iff]
  rcases LP.call_valid ok P.A P.b 0 with ⟨h,d,e,b⟩ | ⟨h,x,_⟩ | ⟨h,x,_⟩
  · exact ⟨fun no ↦ (no h).elim,fun ⟨_,hx⟩ ↦ (infeasible d e b hx).elim⟩
  · exact ⟨fun _ ↦ ⟨_,x⟩,fun _ ↦ h ▸ (by decide : (1 : ℕ) ≠ 0)⟩
  · exact ⟨fun _ ↦ ⟨_,x⟩,fun _ ↦ h ▸ (by decide : (2 : ℕ) ≠ 0)⟩

def distA : Matrix (Fin (P.m + (k+k))) (Fin (P.n+1)) ℚ :=
  Matrix.of <| Fin.append (fun i ↦ Fin.cons 0 (P.A i))
    (Fin.append (fun i ↦ Fin.cons (-1) (Pi.single (P.coord i) 1))
      (fun i ↦ Fin.cons (-1) (Pi.single (P.coord i) (-1))))

def distB (y : Query k) : Query (P.m + (k+k)) := Fin.append P.b (Fin.append y (-y))

def distC : Query (P.n+1) := Fin.cons (-1) 0

def initial (d : Query (m+n)) : Query m := fun i ↦ d (Fin.castAdd n i)

def finalPart (d : Query (m+n)) : Query n := fun i ↦ d (Fin.natAdd m i)

theorem cons_dot (t : ℚ) (a : Query n) (x : Query (n+1)) :
    Fin.cons t a ⬝ᵥ x = t*x 0 + a ⬝ᵥ Fin.tail x := by
  simp [dotProduct,Fin.sum_univ_succ,Fin.tail]

theorem append_dot (d : Query (m+n)) (a : Query m) (b : Query n) :
    d ⬝ᵥ Fin.append a b = initial d ⬝ᵥ a + finalPart d ⬝ᵥ b := by
  simp [dotProduct,Fin.sum_univ_add,initial,finalPart]

theorem cost (x : Query (P.n+1)) : P.distC ⬝ᵥ x = -x 0 := by
  simp [distC,cons_dot]

theorem values (x : Query (P.n+1)) :
    P.distA *ᵥ x = Fin.append (P.A *ᵥ Fin.tail x)
      (Fin.append (fun i ↦ P.displayed (Fin.tail x) i - x 0)
        (fun i ↦ -P.displayed (Fin.tail x) i - x 0)) := by
  ext i
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j) i
  all_goals simp only [distA,mulVec,Matrix.of_apply,Fin.append_left,Fin.append_right]
  all_goals simp [cons_dot,displayed,single_dotProduct,sub_eq_add_neg,add_comm]

theorem read_feasible {x : Query (P.n+1)} {y : Query k}
    (h : P.distA *ᵥ x ≤ P.distB y) :
    P.A *ᵥ Fin.tail x ≤ P.b ∧ ∀ i, |P.displayed (Fin.tail x) i - y i| ≤ x 0 := by
  rw [P.values,distB] at h
  refine ⟨fun i ↦ ?_,fun i ↦ abs_le.mpr ?_⟩
  · simpa using h (Fin.castAdd (k+k) i)
  have a := h (Fin.natAdd P.m (Fin.castAdd k i))
  have b := h (Fin.natAdd P.m (Fin.natAdd k i))
  simp only [Fin.append_left,Fin.append_right,Pi.neg_apply] at a b
  constructor <;> linarith

theorem dist_feasible (hne : P.points.Nonempty) (y : Query k) :
    ∃ x, P.distA *ᵥ x ≤ P.distB y := by
  obtain ⟨v,hv⟩ := P.rational_iff.mp hne
  let t := ∑ i, |P.displayed v i - y i|
  have h (i : Fin k) : |P.displayed v i - y i| ≤ t :=
    single_le_sum (f := fun j ↦ |P.displayed v j - y j|)
      (fun j _ ↦ abs_nonneg _) (mem_univ i)
  refine ⟨Fin.cons t v,?_⟩
  rw [P.values, distB, Fin.tail_cons, Fin.cons_zero]
  intro i
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j) i
  · simpa using hv i
  · simp only [Fin.append_right,Fin.append_left]
    linarith [(abs_le.mp (h i)).2]
  · simp only [Fin.append_right,Pi.neg_apply]
    linarith [(abs_le.mp (h i)).1]

theorem no_ray (hk : 0 < k) {v : Query (P.n+1)}
    (h : P.distA *ᵥ v ≤ 0) (hc : 0 < P.distC ⬝ᵥ v) : False := by
  rw [P.values] at h
  rw [P.cost] at hc
  let i : Fin k := ⟨0,hk⟩
  have a := h (Fin.natAdd P.m (Fin.castAdd k i))
  have b := h (Fin.natAdd P.m (Fin.natAdd k i))
  simp only [Fin.append_left,Fin.append_right,Pi.zero_apply] at a b
  linarith

def distance (s : LPSolver) (y : Query k) := LP.call s P.distA (P.distB y) P.distC

/-- The value read by the program. Only the nonempty, positive-dimensional
branch uses this call. -/
def project (s : LPSolver) (y : Query k) : Projection k :=
  let r := P.distance s y
  if r.x 0 ≤ eps k then .near (P.displayed (Fin.tail r.x))
  else .far (initial (finalPart r.y) - finalPart (finalPart r.y))

theorem valid_projection (hk : 0 < k) (hne : P.points.Nonempty)
    (y : Query k) (r : LP.Answer (P.m + (k+k)) (P.n+1))
    (valid : LP.Valid P.distA (P.distB y) P.distC r) :
    Projection.ValidFor P.points y (if r.x 0 ≤ eps k then .near (P.displayed (Fin.tail r.x))
      else .far (initial (finalPart r.y) - finalPart (finalPart r.y))) := by
  rcases valid with ⟨_,hd,he,hb⟩ | ⟨_,hx,hd,he,hc,hb⟩ | ⟨_,_,hr,ht⟩
  · obtain ⟨_,hx⟩ := P.dist_feasible hne y
    exact (infeasible hd he hb hx).elim
  · let μ : Query P.m := initial r.y
    let a : Query k := initial (finalPart r.y)
    let b : Query k := finalPart (finalPart r.y)
    have dual (x : Query (P.n+1)) :
        μ ⬝ᵥ (P.A *ᵥ Fin.tail x) +
          (a ⬝ᵥ (fun i ↦ P.displayed (Fin.tail x) i - x 0) +
            b ⬝ᵥ (fun i ↦ -P.displayed (Fin.tail x) i - x 0)) = -x 0 := by
      have h : r.y ⬝ᵥ (P.distA *ᵥ x) = -x 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, he, P.cost]
      rw [P.values, append_dot, append_dot] at h
      exact h
    have norm : ∑ i, (a i + b i) = 1 := by
      have h := dual (Fin.cons 1 0)
      simp [displayed,dotProduct,sum_neg_distrib] at h
      rw [sum_add_distrib]
      linarith
    have ident (z : Query P.n) : μ ⬝ᵥ (P.A *ᵥ z) + (a - b) ⬝ᵥ P.displayed z = 0 := by
      rw [sub_dotProduct,sub_eq_add_neg]
      simpa [dotProduct,sum_neg_distrib] using dual (Fin.cons 0 z)
    have opt : -r.x 0 = μ ⬝ᵥ P.b + (a - b) ⬝ᵥ y := by
      rw [P.cost] at hc
      rw [dotProduct_comm,distB,append_dot,append_dot,dotProduct_neg] at hb
      rw [sub_dotProduct,sub_eq_add_neg]
      exact hc.trans hb.symm
    have f := P.read_feasible hx
    let c : P.Certificate y := ⟨_,_,μ,a,b,f.1,f.2,fun i ↦ hd (Fin.castAdd (k+k) i),
      fun i ↦ hd (Fin.natAdd P.m (Fin.castAdd k i)),
      fun i ↦ hd (Fin.natAdd P.m (Fin.natAdd k i)),norm,ident,opt⟩
    exact c.valid
  exact (P.no_ray hk hr ht).elim

theorem project_valid (ok : LPCorrect s) (hk : 0 < k) (hne : P.points.Nonempty)
    (y : Query k) : Projection.ValidFor P.points y (P.project s y) :=
  P.valid_projection hk hne y (P.distance s y) (LP.call_valid ok ..)

end GroupOptimization.TrimodularIP.Margin.Shadow
