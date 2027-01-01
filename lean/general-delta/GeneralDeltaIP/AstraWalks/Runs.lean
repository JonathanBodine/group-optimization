import GeneralDeltaIP.AstraWalks.Reading
import GeneralDeltaIP.AstraWalks.Adjacent

/-! # Reading part of a track in either direction -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {i j k : ℕ} {r : Bool}

theorem weak.refl (r : Bool) (i : ℕ) : weak r i i := by cases r <;> exact le_rfl

theorem weak.trans (p : weak r i j) (q : weak r j k) : weak r i k := by
  cases r
  · exact le_trans p q
  exact le_trans q p

def low (X : Finset ℕ) := if h : X.Nonempty then X.min' h else 0
def high (X : Finset ℕ) := if h : X.Nonempty then X.max' h else 0

def start (X : Finset ℕ) (r : Bool) := if r then high X else low X
def finish (X : Finset ℕ) (r : Bool) := if r then low X else high X

theorem first_last {X : Finset ℕ} (h : X.Nonempty) : low X ∈ X ∧ high X ∈ X := by
  simp [low,high,h,min'_mem,max'_mem]

theorem tips_mem {X : Finset ℕ} (h : X.Nonempty) (r : Bool) : start X r ∈ X ∧ finish X r ∈ X := by
  cases r
  · exact first_last h
  exact (first_last h).symm

theorem sandwich {X : Finset ℕ} (h : i ∈ X) : low X ≤ i ∧ i ≤ high X := by
  have ne : X.Nonempty := ⟨_,h⟩
  simp only [low,high,dite_eq_left ne]
  exact ⟨min'_le _ _ h,le_max' _ _ h⟩

theorem limits {X : Finset ℕ} (h : i ∈ X) (r : Bool) : weak r (start X r) i ∧ weak r i (finish X r) := by
  cases r
  · exact sandwich h
  exact (sandwich h).symm

namespace Tour

variable {S : Finset I} (T : Tour f S)

def run (i j : ℕ) := T.slab (min i j) (max i j)
def potential (r : Bool) (i : ℕ) := atom (orient r (T.x i))

theorem run_ne (p : prior r i j) : (T.run i j).Nonempty :=
  T.slab_ne (by cases r <;> simp [prior] at p <;> omega)

theorem run_inside {X : Finset ℕ} (h : Interval X) (u : i ∈ X) (v : j ∈ X) :
    T.run i j ⊆ T.innerEdges X := T.slab_le (h.span u v)

theorem run_sum (a : i < S.card) (b : j < S.card) (h : weak r i j) :
    ∑ e ∈ T.run i j, (f e).val = T.potential r i - T.potential r j := by
  cases r
  · change i ≤ j at h
    rw [run,min_eq_left h,max_eq_right h]
    exact T.telescope h b.le
  change j ≤ i at h
  rw [run,min_eq_right h,max_eq_left h,T.telescope h a.le]
  simp [potential,orient,opposite,sub_eq_add_neg,add_comm]

theorem split_run (a : i < S.card) (b : j < S.card) (c : k < S.card)
    (p : weak r i j) (q : weak r j k) :
    Disjoint (T.run i j) (T.run j k) ∧ T.run i j ∪ T.run j k ⊆ T.run i k := by
  have cover {x y z : ℕ} (u : x ≤ y) (v : y ≤ z) :
      T.run x y ∪ T.run y z ⊆ T.run x z := by
    simp only [run,min_eq_left u,max_eq_right u,min_eq_left v,max_eq_right v,
      min_eq_left (u.trans v),max_eq_right (u.trans v),slab]
    exact union_subset (image_mono T.edge (Ico_subset_Ico_right v))
      (image_mono T.edge (Ico_subset_Ico_left u))
  cases r
  · change i ≤ j at p
    change j ≤ k at q
    refine ⟨?_,cover p q⟩
    simp only [run,min_eq_left p,max_eq_right p,min_eq_left q,max_eq_right q]
    exact T.slab_disjoint le_rfl c.le b.le
  change j ≤ i at p
  change k ≤ j at q
  refine ⟨?_,?_⟩
  · simp only [run,min_eq_right p,max_eq_left p,min_eq_right q,max_eq_left q]
    exact (T.slab_disjoint le_rfl a.le b.le).symm
  rw [union_comm]
  simpa only [run,min_comm,max_comm] using cover q p

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
