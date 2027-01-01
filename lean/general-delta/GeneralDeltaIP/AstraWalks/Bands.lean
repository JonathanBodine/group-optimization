import GeneralDeltaIP.AstraWalks.Prices

/-! # Rounding signed potentials by two intervals of thresholds

The lower interval supplies a cheap boundary. Either the chosen part
has enough incident mass to pay for it, or the upper interval supplies
a zero boundary. No connectedness or shortest-path convention is needed.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

namespace Price

variable (P : Price f)

def score (v x : V) := |P.height v x|

def ball [Fintype V] (v : V) (t : ℤ) := univ.filter fun x ↦ t ≤ P.score v x

def boundary (f : I → Dart V) (F : Finset I) (B : Finset V) :=
  F.filter fun i ↦ ¬ ((f i).tail.1 ∈ B ↔ (f i).head.1 ∈ B)

def incidentTo (f : I → Dart V) (F : Finset I) (B : Finset V) :=
  F.filter fun i ↦ (f i).tail.1 ∈ B ∨ (f i).head.1 ∈ B

def weight (F : Finset I) := ∑ i ∈ F, P.cost i

theorem range_bound (v : V) (i : I) :
    |P.score v (f i).tail.1 - P.score v (f i).head.1| ≤ P.cost i := by
  have e (x : State V) : |atEnd (P.height v) x| = P.score v x.1 := by
    unfold score atEnd
    rw [abs_mul,show |sgn x.2| = 1 by cases x.2 <;> simp [sgn],one_mul]
  rw [← e,← e]
  exact (abs_abs_sub_abs_le_abs_sub ..).trans (P.bound v i)

variable [Fintype V]

@[simp] theorem mem_ball {v x : V} {t : ℤ} : x ∈ P.ball v t ↔ t ≤ P.score v x := by simp [ball]

theorem layers (v : V) (F : Finset I) (A : Finset ℤ) :
    (∑ t ∈ A, ((boundary f F (P.ball v t)).card : ℤ)) ≤ P.weight F := by
  let q (t : ℤ) (i : I) := ¬ ((f i).tail.1 ∈ P.ball v t ↔ (f i).head.1 ∈ P.ball v t)
  have eq (t : ℤ) : ((boundary f F (P.ball v t)).card : ℤ) =
      ∑ i ∈ F, if q t i then (1 : ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [eq]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  let a := P.score v (f i).tail.1
  let b := P.score v (f i).head.1
  have sub : A.filter (fun t ↦ q t i) ⊆ Ioc (min a b) (max a b) := by
    intro t ht
    have h := (mem_filter.mp ht).2
    simp only [q,mem_ball] at h
    change ¬ (t ≤ a ↔ t ≤ b) at h
    exact mem_Ioc.mpr (by omega)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have count := card_le_card sub
  rw [Int.card_Ioc] at count
  have e : |a-b| ≤ P.cost i := P.range_bound v i
  rw [abs_le] at e
  omega

omit [Fintype V] in
theorem above (v : V) : 3*P.p ≤ P.score v v :=
  (show 3*P.p ≤ 4*P.p by have := P.pos; omega).trans ((P.root v).trans (le_abs_self _))

omit [Fintype V] in
theorem all_le (F : Finset I) (G : Finset I) (h : F ⊆ G) : P.weight F ≤ P.weight G :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ ↦ P.nn i)

theorem enough (v : V) (F : Finset I) (t : ℤ) (lo : t ≤ 2*P.p)
    (no : ∀ z ∈ Ioc (2*P.p) (3*P.p), (boundary f F (P.ball v z)).card ≠ 0) :
    P.p ≤ P.weight (incidentTo f F (P.ball v t)) := by
  let A := Ioc (2*P.p) (3*P.p)
  let E := incidentTo f F (P.ball v t)
  have h (z) (m : z ∈ A) : 1 ≤ ((boundary f E (P.ball v z)).card : ℤ) := by
    obtain ⟨i,u⟩ := card_pos.mp (Nat.pos_of_ne_zero (no z m))
    obtain ⟨a,b⟩ := mem_filter.mp u
    have e : i ∈ E := by
      refine mem_filter.mpr ⟨a,?_⟩
      have lt := (mem_Ioc.mp m).1
      simp only [mem_ball] at b ⊢
      omega
    have pos : 0 < (boundary f E (P.ball v z)).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨e,b⟩⟩
    omega
  have u := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one] at u
  have eq : (A.card : ℤ) = P.p := by unfold A; rw [Int.card_Ioc]; have := P.pos; omega
  rw [eq] at u
  exact u.trans (P.layers v E A)

variable [Fintype I]

def Good (F : Finset I) (v : V) (B : Finset V) :=
  v ∈ B ∧ (∀ x ∈ B, P.p < P.score v x) ∧
  (boundary f F B).card * P.p ≤ P.weight univ ∧
  ((boundary f F B).card = 0 ∨ P.p ≤ P.weight (incidentTo f F B))

theorem threshold (v : V) (F : Finset I) : ∃ t, P.Good F v (P.ball v t) := by
  have pos := P.pos
  have init (t) (u : P.p < t) (h : t ≤ 3*P.p) :
      v ∈ P.ball v t ∧ ∀ x ∈ P.ball v t, P.p < P.score v x :=
    ⟨(P.mem_ball).mpr (h.trans (P.above _)),fun _ m ↦ u.trans_le (P.mem_ball.mp m)⟩
  by_cases easy : ∃ z ∈ Ioc (2*P.p) (3*P.p), (boundary f F (P.ball v z)).card = 0
  · obtain ⟨t,m,z⟩ := easy
    obtain ⟨a,b⟩ := mem_Ioc.mp m
    refine ⟨t,(init t (by omega) b).1,(init t (by omega) b).2,?_,.inl z⟩
    rw [z,Nat.cast_zero,zero_mul]
    exact sum_nonneg fun i _ ↦ P.nn i
  let A := Ioc P.p (2*P.p)
  have eq : (A.card : ℤ) = P.p := by unfold A; rw [Int.card_Ioc]; omega
  obtain ⟨t,u,least⟩ := A.exists_min_image (fun t ↦ (boundary f F (P.ball v t)).card)
    (card_pos.mp (by omega))
  obtain ⟨a,b⟩ := mem_Ioc.mp u
  obtain ⟨x,y⟩ := init t a (by omega)
  push Not at easy
  refine ⟨t,x,y,?_,.inr (P.enough v F t b easy)⟩
  have count := sum_le_sum (s := A) (f := fun _ ↦ ((boundary f F (P.ball v t)).card : ℤ))
    (g := fun z ↦ ((boundary f F (P.ball v z)).card : ℤ))
    (fun z m ↦ Int.ofNat_le.mpr (least z m))
  rw [sum_const,nsmul_eq_mul,eq,mul_comm] at count
  exact count.trans ((P.layers v F A).trans (P.all_le _ _ (subset_univ _)))

theorem breakpoint (v : V) (F : Finset I) : ∃ y, P.Good F v (P.ball v (P.score v y)) := by
  obtain ⟨t,ok⟩ := P.threshold v F
  obtain ⟨y,a,b⟩ := (P.ball v t).exists_min_image (P.score v) ⟨v,ok.1⟩
  have same : P.ball v (P.score v y) = P.ball v t := by
    ext x
    rw [mem_ball]
    exact ⟨fun m ↦ P.mem_ball.mpr ((P.mem_ball.mp a).trans m),b x⟩
  exact ⟨y,same.symm ▸ ok⟩

end Price
end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
