import GeneralDeltaIP.AstraWalks.Bands

/-! # Amortized edge cost of the threshold sweep -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

structure Stage (V : Type) where
  fixed : Finset V
  flip : Finset V

def Stage.sign (s : Stage V) (v : V) := decide (v ∈ s.flip)
def Stage.free [Fintype I] (s : Stage V) (f : I → Dart V) :=
  univ.filter fun i ↦ (f i).tail.1 ∉ s.fixed ∧ (f i).head.1 ∉ s.fixed

namespace Price

variable (P : Price f)

def advance (v : V) (s : Stage V) (B : Finset V) : Stage V :=
  ⟨s.fixed ∪ B, s.flip ∪ ((B \ s.fixed).filter (fun x ↦ P.height v x < 0))⟩

def Legal (s : Stage V) := s.flip ⊆ s.fixed

theorem keeps {s : Stage V} (v : V) (B : Finset V) (ok : Legal s) : Legal (P.advance v s B) := by
  intro i m
  rcases mem_union.mp m with x|x
  · exact mem_union_left _ (ok x)
  exact mem_union_right _ (mem_sdiff.mp (mem_filter.mp x).1).1

theorem saved {s : Stage V} (v : V) (B : Finset V) {x : V} (m : x ∈ s.fixed) :
    (P.advance v s B).sign x = s.sign x := by simp [Stage.sign,advance,m]

private theorem compare_end {s : Stage V} (v : V) (B : Finset V) (x : State V)
    (ok : Legal s) (fresh : x.1 ∉ s.fixed) (inside : x.1 ∈ B) (big : P.p < P.score v x.1) :
    (recolor (P.advance v s B).sign x = true ∧ P.p < atEnd (P.height v) x) ∨
    (recolor (P.advance v s B).sign x = false ∧ atEnd (P.height v) x < -P.p) := by
  have out : x.1 ∉ s.flip := fun m ↦ fresh (ok m)
  unfold score at big
  have pos := P.pos
  rw [abs_eq_max_neg] at big
  cases h : x.2 <;>
    simp [recolor,Stage.sign,advance,out,fresh,inside,atEnd,sgn,h] <;> omega

variable [Fintype I]

def spent (s : Stage V) :=
  univ.filter fun i ↦ P.cost i < P.p ∧ i ∉ s.free f ∧
    ¬ ((f i).tail.1 ∈ s.fixed ∧ (f i).head.1 ∈ s.fixed ∧
      recolor s.sign (f i).tail = recolor s.sign (f i).head)

theorem charge {s : Stage V} {v : V} {B : Finset V} (ok : Legal s)
    (big : ∀ x ∈ B, P.p < P.score v x) :
    P.spent (P.advance v s B) ⊆ P.spent s ∪ boundary f (s.free f) B := by
  intro i m
  obtain ⟨_,light,used,no⟩ := mem_filter.mp m
  by_cases free : i ∈ s.free f
  · refine mem_union_right _ (mem_filter.mpr ⟨free,?_⟩)
    intro same
    obtain ⟨a,b⟩ := (mem_filter.mp free).2
    have x : (f i).tail.1 ∈ B := by
      by_contra n
      exact used (by simp [Stage.free,advance,a,b,n,← same])
    have y := same.mp x
    apply no
    refine ⟨mem_union_right _ x,mem_union_right _ y,?_⟩
    have u := P.compare_end v B (f i).tail ok a x (big _ x)
    have t := P.compare_end v B (f i).head ok b y (big _ y)
    have d := abs_le.mp (P.bound v i)
    have pos := P.pos
    rcases u with ⟨r,u⟩|⟨r,u⟩ <;> rcases t with ⟨l,t⟩|⟨l,t⟩ <;>
      first | exact r.trans l.symm | omega
  refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,light,free,?_⟩)
  rintro ⟨x,y,h⟩
  apply no
  refine ⟨mem_union_left _ x,mem_union_left _ y,?_⟩
  unfold recolor
  rw [P.saved v B x,P.saved v B y]
  exact h

theorem account (s : Stage V) (v : V) (B : Finset V) :
    P.weight ((P.advance v s B).free f) + P.weight (incidentTo f (s.free f) B) =
      P.weight (s.free f) := by
  have eq : (P.advance v s B).free f = s.free f \ incidentTo f (s.free f) B := by
    ext i
    simp only [incidentTo,Stage.free,advance,mem_filter,mem_union,mem_sdiff,mem_univ]
    tauto
  rw [eq]
  exact sum_sdiff (filter_subset _ _)

variable {k : ℕ} [Fintype V]

def Bound (s : Stage V) (k : ℕ) :=
  (P.spent s).card * P.p + 8*k*P.weight (s.free f) ≤ 8*k*P.weight univ

omit [Fintype V] in
theorem next {s : Stage V} {v : V} {B : Finset V}
    (cost : P.weight univ ≤ 8*k*P.p) (ok : Legal s) (b : P.Bound s k)
    (g : P.Good (s.free f) v B) : P.Bound (P.advance v s B) k := by
  have size := (card_le_card (P.charge ok g.2.1)).trans (card_union_le ..)
  have pay : (boundary f (s.free f) B).card * P.p ≤ 8*k*P.weight (incidentTo f (s.free f) B) := by
    rcases g.2.2.2 with z|h
    · rw [z,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ P.nn i)
    exact g.2.2.1.trans (cost.trans (mul_le_mul_of_nonneg_left h (by positivity)))
  have u := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr size) P.pos.le
  rw [Nat.cast_add,add_mul] at u
  have eq := congrArg (fun t ↦ (8 : ℤ)*k*t) (P.account s v B)
  rw [mul_add] at eq
  unfold Bound at b ⊢
  omega

omit [Fintype V] in
theorem heavy (cost : P.weight univ ≤ 8*k*P.p) :
    (univ.filter fun i ↦ P.p ≤ P.cost i).card ≤ 8*k := by
  let U := univ.filter fun i ↦ P.p ≤ P.cost i
  have low : U.card * P.p ≤ P.weight U := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ m ↦ (mem_filter.mp m).2
  have h := le_of_mul_le_mul_right (low.trans ((P.all_le _ _ (subset_univ _)).trans cost)) P.pos
  exact_mod_cast h

theorem finish {s : Stage V} (cost : P.weight univ ≤ 8*k*P.p)
    (done : s.fixed = univ) (b : P.Bound s k) :
    (unsatisfied f s.sign).card ≤ balanceCost k := by
  have le : (P.spent s).card * P.p ≤ 8*k*P.weight univ :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ P.nn i))).trans b
  have count : ((P.spent s).card : ℤ) ≤ 64*(k:ℤ)^2 := by
    apply le_of_mul_le_mul_right _ P.pos
    exact le.trans ((mul_le_mul_of_nonneg_left cost (by positivity : (0:ℤ) ≤ 8*k)).trans
      (by ring_nf; exact le_rfl))
  have small : (P.spent s).card ≤ 64*k^2 := by exact_mod_cast count
  refine (card_le_card ?_).trans ((card_union_le ..).trans (Nat.add_le_add (P.heavy cost) small))
  intro i hi
  have ne := (mem_filter.mp hi).2
  by_cases big : P.p ≤ P.cost i
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,big⟩)
  exact mem_union_right _ (by simp [spent,Stage.free,done,ne,lt_of_not_ge big])

end Price
end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
