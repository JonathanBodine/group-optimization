import GeneralDeltaIP.FlowPrivate.TU

/-! # Conformal changes of physical words, their traces, and their costs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


open Ports Finset PortSign

variable {n r : ℕ} {D : Board (Fin n) r} {G : Type} [AddCommGroup G]

def reading (D : Board (Fin n) r) : (Fin n → ℤ) →+ Triple where
  toFun := trace D
  map_zero' := by ext i; fin_cases i <;> simp [trace]
  map_add' x y := by ext i; fin_cases i <;> simp [trace,dotProduct_add] <;> abel

def val (γ : Fin n → G) : (Fin n → ℤ) →+ G where
  toFun := Gain.label γ
  map_zero' := by simp [Gain.label]
  map_add' x y := by simp [Gain.label,add_smul,sum_add_distrib]

def price (c : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun := (c ⬝ᵥ ·)
  map_zero' := dotProduct_zero _
  map_add' := dotProduct_add c

theorem lattice (D : Board (Fin n) r) (x) : trace D x ∈ W := by
  simp [trace,W]

private def id3 (r : ℕ) : Fin 3 → Fin (r+3) := ![0,Fin.succ 0,Fin.succ (Fin.succ 0)]

private theorem read (x : Fin n → ℤ) (i : Fin 3) :
    (rows D *ᵥ x) (id3 r i) = reading D x i := by
  fin_cases i
  · rfl
  · exact sub_dotProduct D.b D.a x
  · exact neg_dotProduct _ _

private theorem decompose (valid : D.Valid) {x : Fin n → ℤ} (zero : D.T *ᵥ x = 0) :
    ∃ (d : ℕ) (f : Fin d → Fin n → ℤ), (∑ i, f i) = x ∧
    ∀ i, D.T *ᵥ f i = 0 ∧ Within (f i) x ∧
      reading D (f i) ∈ UnitTransferOrZero ∧ Polyhedra.ConformalTo (reading D (f i)) (reading D x) := by
  let M := rows D
  let z := Sum.elim x (-(M *ᵥ x))
  have eq : (M.fromCols 1) *ᵥ z = 0 := by
    rw [fromCols_mulVec,one_mulVec]
    exact add_neg_cancel _
  obtain ⟨L,sum,ok⟩ := liftSteps (rows_tu valid).fromCols_one z eq
  let f := fun i j ↦ L.get i (.inl j)
  refine ⟨L.length,f,?_,fun i ↦ ?_⟩
  · have e : ∑ i, L.get i = z := by rw [← Fin.sum_ofFn,List.ofFn_get,sum]
    ext j
    simpa only [Finset.sum_apply,f,z,Sum.elim_inl] using congrFun e (.inl j)
  obtain ⟨h,small,sgn⟩ := ok _ (L.get_mem i)
  rw [fromCols_mulVec,one_mulVec] at h
  have id (l) : L.get i (.inr l) = -(M *ᵥ f i) l :=
    congrFun (eq_neg_of_add_eq_zero_right h) l
  have atKey (l) : L.get i (.inr (id3 r l)) = -reading D (f i) l := by
    rw [id,show M = rows D from rfl,read]
  refine ⟨?_,fun j ↦ sgn (.inl j),⟨lattice _ _,fun l ↦ ?_⟩,fun l ↦ ?_⟩
  · ext j
    have t := sgn (.inr j.succ.succ.succ)
    rw [id] at t
    change min 0 (-(D.T *ᵥ x) j) ≤ -(D.T *ᵥ f i) j ∧
      -(D.T *ᵥ f i) j ≤ max 0 (-(D.T *ᵥ x) j) at t
    rw [zero] at t
    simp at t
    simp; omega
  · simpa only [atKey,abs_neg] using small (.inr (id3 r l))
  have t := sgn (.inr (id3 r l))
  have a : z (.inr (id3 r l)) = -reading D x l := congrArg Neg.neg (read x l)
  rw [atKey,a] at t
  exact ⟨by omega,mul_nonneg_iff.mpr (by omega)⟩

theorem stepExchange : StepExchange := by
  intro n r G _ D b I γ c T x valid ok i j
  obtain ⟨li,ei,ti,gi,ci⟩ := ok.row i
  obtain ⟨lj,ej,tj,gj,cj⟩ := ok.row j
  obtain ⟨d,f,total,prop⟩ := decompose valid (x := x j - x i) (by rw [mulVec_sub,ej,ei,sub_self])
  change reading D (x i) = _ at ti
  change reading D (x j) = _ at tj
  change val γ (x i) = _ at gi
  change val γ (x j) = _ at gj
  change price c (x i) = _ at ci
  change price c (x j) = _ at cj
  refine ⟨d,fun l ↦ reading D (f l),fun l ↦ val γ (f l),fun l ↦ price c (f l),?_,?_,?_,?_,?_⟩
  · rw [← map_sum,total,map_sub,tj,ti]
  · rw [← map_sum,total,map_sub,gj,gi]
  · rw [← map_sum,total,map_sub,cj,ci]
  · intro l
    rw [← tj,← ti,← map_sub]
    exact (prop l).2.2
  intro S
  let u := ∑ l ∈ S, f l
  have good : I.Contains (x i + u) := by
    have bound := conformal_subsum (c := f) (fun l _ ↦ (prop l).2.1) (subset_univ S)
    rw [total] at bound
    intro k
    have e := bound k
    have a := li k
    have b := lj k
    simp only [Pi.sub_apply] at e
    rw [Pi.add_apply]
    unfold u
    omega
  have eq : D.T *ᵥ (x i + u) = b := by
    rw [mulVec_add,ei]
    unfold u
    rw [mulVec_sum]
    simp [(fun l ↦ (prop l).1)]
  obtain ⟨l,ql,hl,cl⟩ := ok.best _ good eq
  change T.q l = reading D _ at ql
  change T.h l = val γ _ at hl
  change T.c l ≤ price c _ at cl
  simp only [map_add,ti,gi,ci,u,map_sum] at ql hl cl
  exact ⟨T.c l,⟨l,ql,hl,rfl⟩,cl⟩

end GroupOptimization.GeneralDeltaIP.FlowPrivate
