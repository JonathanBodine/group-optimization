module

public import GroupOptimization.FirstAppendices.Enumeration

/-!
# Undirected cut gadgets for closure rewards

A list of edges allows repeated endpoints. Each capacity is a
natural number and is charged exactly once if its two endpoints
are separated, in either order. All gadgets use only the vertices
already in the instance.
-/

@[expose] public section

namespace GroupOptimization.Undirected

open Finset GroupSFM

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V}

/-- Proposition A.2. An undirected edge has two endpoints and a nonnegative integer capacity. -/
structure Edge (V : Type*) where
  u : V
  v : V
  capacity : ℕ

/-- Proposition A.2. An edge contributes its capacity exactly when its endpoints separate. -/
def price (A : Finset V) (e : Edge V) : ℤ :=
  if (e.u ∈ A ↔ e.v ∈ A) then 0 else e.capacity

/-- Proposition A.2. The cut capacity is the sum over all edges. -/
def value (edges : List (Edge V)) (A : Finset V) : ℤ := (edges.map (price A)).sum

/-- Proposition A.2. The source side contains s and excludes t. -/
def sides (s t : V) := pin univ {s} {t}

@[simp]
theorem mem_sides {A : Finset V} : A ∈ sides s t ↔ s ∈ A ∧ t ∉ A := by
  simp [sides]

theorem ring (s t : V) : GroupOptimization.Positive.UnionInterClosed (sides s t) :=
  pin_ring ⟨fun _ _ _ _ ↦ mem_univ _,fun _ _ _ _ ↦ mem_univ _⟩ _ _

theorem submodular (edges : List (Edge V)) :
    SubmodularOn (sides s t) (value edges) := by
  intro X Y _ _
  unfold value
  rw [← List.sum_map_add,← List.sum_map_add]
  apply List.sum_le_sum
  rintro ⟨u,v,c⟩ _
  by_cases hx : u ∈ X <;> by_cases hy : u ∈ Y <;>
    by_cases h : v ∈ X <;> by_cases k : v ∈ Y <;>
    simp [price,hx,hy,h,k]

/-- Shifted negative twice the reward on every source side. -/
def Encodes (s t : V) (f : Finset V → ℤ) : Prop :=
  ∃ (edges : List (Edge V)) (k : ℤ), ∀ A ∈ sides s t, value edges A = k - 2 * f A

theorem Encodes.congr {f g : Finset V → ℤ} (hf : Encodes s t f)
    (h : ∀ A ∈ sides s t, f A = g A) : Encodes s t g := by
  obtain ⟨edges,k,hf⟩ := hf
  exact ⟨edges,k,fun A ha ↦ by rw [← h A ha,hf A ha]⟩

theorem Encodes.add {f g : Finset V → ℤ} (hf : Encodes s t f) (hg : Encodes s t g) :
    Encodes s t (fun A ↦ f A + g A) := by
  obtain ⟨a,c,hf⟩ := hf
  obtain ⟨b,d,hg⟩ := hg
  refine ⟨a ++ b,c + d,fun A ha ↦ ?_⟩
  rw [show value (a ++ b) A = value a A + value b A by simp [value],hf A ha,hg A ha]
  dsimp only
  omega

theorem Encodes.sum {I : Type*} (U : Finset I) (f : I → Finset V → ℤ)
    (h : ∀ i ∈ U, Encodes s t (f i)) : Encodes s t (fun A ↦ ∑ i ∈ U, f i A) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨[],0,by simp [value]⟩
  | @insert i U hi ih =>
    exact ((h _ (mem_insert_self ..)).add (ih (fun _ h' ↦ h _ (mem_insert_of_mem h')))).congr
      fun A _ ↦ (sum_insert (f := fun i ↦ f i A) hi).symm

theorem gain (s t u : V) (c : ℕ) :
    Encodes s t (fun A ↦ if u ∈ A then (c : ℤ) else 0) := by
  refine ⟨[⟨s,u,2*c⟩],2*c,fun A ha ↦ ?_⟩
  obtain ⟨hs,_⟩ := mem_sides.mp ha
  by_cases hu : u ∈ A <;> simp [value,price,hs,hu]

theorem loss (s t u : V) :
    Encodes s t (fun A ↦ if u ∈ A then (-1 : ℤ) else 0) := by
  refine ⟨[⟨u,t,2⟩],0,fun A ha ↦ ?_⟩
  obtain ⟨_,ht⟩ := mem_sides.mp ha
  by_cases hu : u ∈ A <;> simp [value,price,ht,hu]

def Broken (A : Finset V) (r : V × V) := r.1 ∈ A ∧ r.2 ∉ A

instance (A : Finset V) (r : V × V) : Decidable (Broken A r) := by
  unfold Broken
  infer_instance

/-- The three undirected edges charge c plus twice the directed
violation cost. This avoids collecting signed terminal terms. -/
theorem implication (s t v w : V) (c : ℕ) :
    Encodes s t (fun A ↦ if Broken A (v,w) then -(c : ℤ) else 0) := by
  refine ⟨[⟨v,w,c⟩,⟨v,t,c⟩,⟨s,w,c⟩],c,fun A ha ↦ ?_⟩
  obtain ⟨hs,ht⟩ := mem_sides.mp ha
  by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;>
    simp [value,price,hs,ht,hv,hw,Broken]
  omega

def fine (R : Finset (V × V)) (c : ℕ) (A : Finset V) : ℤ :=
  ∑ r ∈ R, if Broken A r then -(c : ℤ) else 0

theorem enforce (s t : V) (R : Finset (V × V)) (c : ℕ) : Encodes s t (fine R c) :=
  Encodes.sum R (fun r A ↦ if Broken A r then -(c : ℤ) else 0)
    fun r _ ↦ implication s t r.1 r.2 c

omit [Fintype V] in
theorem fine_zero {A : Finset V} {R : Finset (V × V)} (c : ℕ)
    (h : ∀ r ∈ R, ¬ Broken A r) : fine R c A = 0 := by
  exact sum_eq_zero fun _ hr ↦ ite_eq_right (h _ hr)

omit [Fintype V] in
theorem fine_le {A : Finset V} {R : Finset (V × V)} (c : ℕ) {r : V × V}
    (hr : r ∈ R) (h : Broken A r) : fine R c A ≤ -(c : ℤ) := by
  let f (a : V × V) := if Broken A a then -(c : ℤ) else 0
  change ∑ a ∈ R, f a ≤ _
  rw [← add_sum_erase R f hr,show f r = -(c : ℤ) from ite_eq_left h]
  exact add_le_of_nonpos_right (sum_nonpos (fun a _ ↦ by unfold f; split <;> omega))

/-- Realize the original objective on every valid side, and make
every invalid one worse than a valid zero-reward side. -/
theorem realize {f : Finset V → ℤ} (h : Encodes s t f) (R : V × V → Prop)
    (b : ℕ) (hb : ∀ A, f A < b) :
    ∃ (edges : List (Edge V)) (k : ℤ), ∀ A, s ∈ A → t ∉ A →
      ((∀ r, R r → ¬ Broken A r) → value edges A = k - 2 * f A) ∧
      (value edges A ≤ k → ∀ r, R r → ¬ Broken A r) := by
  classical
  let U := univ.filter R
  obtain ⟨edges,k,he⟩ := h.add (enforce s t U b)
  refine ⟨edges,k,fun A hs ht ↦ ?_⟩
  rw [he A (mem_sides.mpr ⟨hs,ht⟩)]
  dsimp only
  constructor
  · intro ha
    rw [fine_zero (R := U) b (fun _ hr ↦ ha _ (mem_filter.mp hr).2),add_zero]
  · intro hl r hr hx
    have hm := fine_le b (R := U) (mem_filter.mpr ⟨mem_univ _,hr⟩) hx
    have := hb A
    omega

end GroupOptimization.Undirected
