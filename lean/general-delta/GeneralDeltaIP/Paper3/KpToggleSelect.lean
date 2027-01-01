import GeneralDeltaIP.Paper3.KpToggleBase

/-!
# Simultaneously choosing noninterfering switches by a counting argument
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


open Finset

variable {A I J : Type} [Fintype A] {s d : A → J} {k m : ℕ}

def degree (d : A → J) (j : J) := (univ.filter fun a ↦ d a = j).card

def heavy (s d : A → J) (k : ℕ) :=
  univ.filter fun a ↦ 2 * k < degree d (s a)

/-- There are at most half a pool's worth of high-indegree homes. -/
theorem heavy_bound (inj : Injective s) (size : Fintype.card A ≤ k * m) :
    2 * (heavy s d k).card ≤ m := by
  let T := heavy s d k
  have bound : T.card * (2*k+1) ≤ k*m := by
    calc
      _ = (T.image s).card * (2*k+1) := by rw [card_image_of_injective _ inj]
      _ = ∑ _j ∈ T.image s, (2*k+1) := (sum_const_nat (fun _ _ ↦ rfl)).symm
      _ ≤ ∑ j ∈ T.image s, degree d j := by
        apply sum_le_sum
        intro j hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp ha).2
      _ = (univ.filter fun a ↦ d a ∈ T.image s).card :=
        sum_card_fiberwise_eq_card_filter univ (T.image s) d
      _ ≤ Fintype.card A := card_le_univ _
      _ ≤ _ := size
  change 2 * T.card ≤ m
  by_contra! gt
  have z := Nat.mul_le_mul_left k gt.le
  nlinarith

/-- All incident switches for a given private home. -/
def incident (s d : A → J) (x : A) :=
  (univ.filter fun a ↦ s a = d x) ∪ (univ.filter fun a ↦ d a = s x)

theorem incident_bound (inj : Injective s) (x : A) :
    (incident s d x).card ≤ 1 + degree d (s x) := by
  refine (card_union_le _ _).trans (Nat.add_le_add_right (card_le_one.mpr ?_) _)
  intro a ha b hb
  exact inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

def independent (s d : A → J) (k : ℕ) (S : Finset A) :=
  (∀ a ∈ S, degree d (s a) ≤ 2*k) ∧ (∀ a ∈ S, ∀ b ∈ S, s a ≠ d b)

theorem next_switch (inj : Injective s) (ne : ∀ x, s x ≠ d x) (size : Fintype.card A ≤ k*m)
    (margin : 2 * (k * (1 + 2*k)) < m) {S : Finset A}
    (small : S.card ≤ k) (good : independent s d k S) {T : Finset A} (pool : m ≤ T.card) :
    ∃ a ∈ T, independent s d k (insert a S) := by
  let B := S.biUnion (incident s d)
  have bound : B.card ≤ k * (1 + 2*k) := by
    calc
      _ ≤ ∑ a ∈ S, (incident s d a).card := card_biUnion_le
      _ ≤ S.card • (1+2*k) := sum_le_card_nsmul _ _ _ fun a ha ↦
        (incident_bound inj a).trans (Nat.add_le_add_left (good.1 a ha) _)
      _ ≤ _ := Nat.mul_le_mul_right _ small
  have room : (heavy s d k ∪ B).card < T.card := by
    have h := heavy_bound (d := d) inj size
    have le := card_union_le (heavy s d k) B
    omega
  obtain ⟨a,ha,safe⟩ := exists_mem_notMem_of_card_lt_card room
  have low : degree d (s a) ≤ 2*k :=
    not_lt.mp fun h ↦ safe (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have avoid (b) (hb : b ∈ S) : a ∉ incident s d b :=
    fun h ↦ safe (mem_union_right _ (mem_biUnion.mpr ⟨b,hb,h⟩))
  refine ⟨a,ha,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact low
    exact good.1 _ h
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|h <;> rcases mem_insert.mp hy with rfl|l
  · exact ne _
  · exact fun e ↦ avoid _ l (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  · exact fun e ↦ avoid _ h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e.symm⟩))
  exact good.2 _ h _ l

/-- Each request has a pool of m candidates. Choose a noninterfering family
hitting every pool, with no random choices or independence assumptions. -/
theorem pick [Fintype I] (inj : Injective s) (ne : ∀ x, s x ≠ d x)
    (size : Fintype.card A ≤ k*m) (num : Fintype.card I ≤ k)
    (margin : 2 * (k * (1 + 2*k)) < m) (pool : I → Finset A)
    (large : ∀ i, m ≤ (pool i).card) :
    ∃ S, independent s d k S ∧ ∀ i, ∃ a ∈ pool i, a ∈ S := by
  have aux (P : Finset I) :
      ∃ S : Finset A, independent s d k S ∧ S.card ≤ P.card ∧ ∀ i ∈ P, ∃ a ∈ pool i, a ∈ S := by
    induction P using Finset.induction_on with
    | empty => exact ⟨∅,by simp [independent]⟩
    | @insert i P hi ih =>
      obtain ⟨S,good,small,hit⟩ := ih
      obtain ⟨a,ha,ok⟩ := next_switch inj ne size margin
        (small.trans ((card_le_univ _).trans num)) good (large i)
      refine ⟨insert a S,ok,?_,?_⟩
      · rw [card_insert_of_notMem hi]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right small _)
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact ⟨a,ha,mem_insert_self _ _⟩
      obtain ⟨b,hb,mem⟩ := hit j h
      exact ⟨b,hb,mem_insert_of_mem mem⟩
  obtain ⟨S,good,_,hit⟩ := aux univ
  exact ⟨S,good,fun i ↦ hit i (mem_univ i)⟩

theorem select [Fintype I] {s d : I × Fin m → J} (inj : Injective s) (ne : ∀ x, s x ≠ d x)
    (num : Fintype.card I ≤ k) (margin : 2 * (k * (1 + 2*k)) < m) :
    ∃ S : Finset (I × Fin m), (∀ a ∈ S, ∀ b ∈ S, s a ≠ d b) ∧ ∀ i, ∃ j, (i,j) ∈ S := by
  let pool (i : I) := univ.image (fun j : Fin m ↦ (i,j))
  have large (i) : m ≤ (pool i).card := by
    unfold pool
    rw [card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj e).2)]
    simp
  have size : Fintype.card (I × Fin m) ≤ k*m := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ num
  obtain ⟨S,good,hit⟩ := pick inj ne size num margin pool large
  refine ⟨S,good.2,fun i ↦ ?_⟩
  obtain ⟨a,ha,mem⟩ := hit i
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact ⟨j,mem⟩

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
