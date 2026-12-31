import GeneralDeltaChallenges.MarkFan

/-! # Ordering three arm endpoints by their position on the line -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Mark.Fans

open Finset Function
open scoped Classical

variable {V : Type} {D H W : Set V} {m d : ℕ} {f : ↥D → Fin m} {u v : V}

def foot (f : ↥D → Fin m) (v : V) := if h : v ∈ D then (f ⟨v,h⟩).val else m

theorem foot_lt : foot f v < m ↔ v ∈ D := by
  unfold foot
  split <;> simp_all

theorem foot_le (f : ↥D → Fin m) (v : V) : foot f v ≤ m := by
  unfold foot
  split <;> omega

theorem equal (inj : Injective f) (hu : u ∈ D) (eq : foot f u = foot f v) : u = v := by
  have hv : v ∈ D := foot_lt.mp (eq ▸ (foot_lt.mpr hu : foot f u < m))
  rw [foot,foot,dite_eq_left hu,dite_eq_left hv] at eq
  exact congrArg Subtype.val (inj (Fin.ext eq))

theorem sort (g : Fin 3 → ℕ) (inj : Injective g) :
    ∃ π : Equiv.Perm (Fin 3), StrictMono (fun j ↦ g (π j)) := by
  let T := univ.image g
  have size : T.card = 3 := by simp [T,card_image_of_injective _ inj]
  let a := T.orderEmbOfFin size
  have all (i) : ∃ j, g j = a i := by
    obtain ⟨j,_,h⟩ := mem_image.mp (T.orderEmbOfFin_mem size i)
    exact ⟨j,h⟩
  choose p hp using all
  have one : Injective p := by
    intro i j eq
    apply a.injective
    rw [← hp,← hp,eq]
  refine ⟨Equiv.ofBijective p ⟨one,Finite.injective_iff_surjective.mp one⟩,?_⟩
  change StrictMono (fun j ↦ g (p j))
  simpa only [hp] using a.strictMono

theorem arrange [Fintype V] {y : Fin 3 → V} (inj : Injective f) (one : Injective y)
    (cover : Set.range y = H ∪ W) (size : H.ncard = d) (sub : H ⊆ D)
    (small : W.Subsingleton) (away : Disjoint W D) (deg : d = 2 ∨ d = 3) :
    ∃ π : Equiv.Perm (Fin 3), StrictMono (fun j ↦ foot f (y (π j))) ∧
      ∀ j, j.val < d ↔ y (π j) ∈ D := by
  have hit (j) : y j ∈ H ∪ W := cover ▸ Set.mem_range_self j
  have pin (j) (off : y j ∉ D) := (hit j).resolve_left (fun h ↦ off (sub h))
  have uniq : Injective (fun j ↦ foot f (y j)) := by
    intro i j eq
    apply one
    by_cases hi : y i ∈ D
    · exact equal inj hi eq
    by_cases hj : y j ∈ D
    · exact (equal inj hj eq.symm).symm
    exact small (pin i hi) (pin j hj)
  obtain ⟨π,ord⟩ := sort _ uniq
  refine ⟨π,ord,?_⟩
  have first (j : Fin 3) (lt : j < 2) : y (π j) ∈ D :=
    foot_lt.mp ((ord lt).trans_le (foot_le f _))
  have all : (∀ j, y (π j) ∈ D) ↔ d = 3 := by
    have card : (Set.range y).ncard = 3 := by
      rw [Set.ncard_range_of_injective one,Nat.card_fin]
    have low : H ⊆ Set.range y := cover.symm ▸ Set.subset_union_left
    constructor
    · intro mem
      have high : Set.range y ⊆ H := by
        rintro _ ⟨j,rfl⟩
        obtain ⟨i,rfl⟩ := π.surjective j
        exact (hit _).resolve_right (fun h ↦ Set.disjoint_left.mp away h (mem i))
      rw [Set.Subset.antisymm high low] at card
      omega
    intro eq j
    have same := Set.eq_of_subset_of_ncard_le low (by omega)
    exact sub (same.symm ▸ Set.mem_range_self (π j))
  intro j
  constructor
  · intro lt
    rcases deg with rfl|h
    · exact first j lt
    exact all.mpr h j
  intro mem
  by_contra bad
  have last : j = 2 := by omega
  have := all.mp (fun i ↦ if h : i = j then h.symm ▸ mem else first i (by omega))
  omega

end GroupOptimization.GeneralDeltaIP.Mark.Fans
