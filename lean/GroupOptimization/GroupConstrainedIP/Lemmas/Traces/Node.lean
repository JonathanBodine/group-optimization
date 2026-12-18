import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Projection
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Signs

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Traces
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine StarRefinement Assembly Signed Circuits
open scoped Classical

variable {n b k : ℕ} (S : SignedTree n b k) (u : Fin b)

abbrev Cols := ↥(scope S {u})

def slotRow {e : ℕ} (y : Slot e) (i : Fin 3) : Fin e → ℤ :=
  match y with
  | .empty => 0
  | .single j => ![Pi.single j 1, - Pi.single j 1, 0] i
  | .triple f => Pi.single (f i) 1 - Pi.single (f (i - 1)) 1

def rows : Matrix (Cols S u) (Fin (S.cols u)) ℤ :=
  fun a ↦ match a.val with
  | .inl x => match S.pos u x with
    | none => 0
    | some i => Pi.single i 1
  | .inr (j,i) => slotRow (S.slot u j) i

variable {R : Type} [CommRing R]

theorem pos_value (y : Fin (S.cols u) → R) (a : Fin n) (ha : Sum.inl a ∈ scope S {u})
    (i) (hi : S.pos u a = some i) :
    (castM R (rows S u) *ᵥ y) ⟨.inl a,ha⟩ = y i := by
  simp [castM,rows,mulVec,dotProduct,hi,Pi.single_apply,ite_mul]

theorem slot_value (y : Fin (S.cols u) → R) (j i)
    (ha : Sum.inr (j,i) ∈ scope S {u}) :
    (castM R (rows S u) *ᵥ y) ⟨.inr (j,i),ha⟩ = (S.slot u j).trace y i := by
  simp only [castM,rows,mulVec,dotProduct,map_apply]
  cases S.slot u j with
  | empty => simp [Slot.trace,slotRow]
  | single t =>
    fin_cases i <;> simp [Slot.trace,slotRow,Pi.single_apply,ite_mul]
  | triple f =>
    simp [Slot.trace,slotRow,Pi.single_apply,ite_mul,sub_mul,Finset.sum_sub_distrib]

theorem position (a) : Sum.inl a ∈ scope S {u} ↔ (S.pos u a).isSome := by
  simp [scope]

theorem marker (j i) : Sum.inr (j,i) ∈ scope S {u} ↔ S.incident u j := by
  simp [scope]

theorem projects (x : Coordinates n k → R) :
    Joint S {u} x ↔ ∃ y, Kernel (S.display u) y ∧
      castM R (rows S u) *ᵥ y = fun a ↦ x a.val := by
  constructor
  · intro h
    obtain ⟨y,hy,hp,ht⟩ := h u (by simp)
    refine ⟨y,hy,?_⟩
    funext a
    rcases a with ⟨a|⟨j,i⟩,ha⟩
    · obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp ((position S u a).mp ha)
      exact (pos_value S u y a ha t h).trans (hp a t h)
    exact (slot_value S u y j i ha).trans (ht j ((marker S u j i).mp ha) i)
  · rintro ⟨y,hy,e⟩ v hv
    obtain rfl := Finset.mem_singleton.mp hv
    refine ⟨y,hy,?_,?_⟩
    · intro a i hi
      have ha := (position S v a).mpr (by simp [hi])
      exact (pos_value S v y a ha i hi).symm.trans (congrFun e _)
    intro j hj i
    have ha := (marker S v j i).mpr hj
    exact (slot_value S v y j i ha).symm.trans (congrFun e _)

theorem rows_bound (s : Finset (Fin (S.cols u))) (w : Fin (S.cols u) → ℤ)
    (h : ∀ i, |w i| = if i ∈ s then 1 else 0)
    (t : ∀ j, UniformSign S u w j) (a : Cols S u) :
    |(rows S u *ᵥ w) a| ≤ 1 := by
  have bw (i) : |w i| ≤ 1 := by rw [h]; split <;> decide
  rw [← cast_int (rows S u)]
  rcases a with ⟨a|⟨j,i⟩,ha⟩
  · obtain ⟨o,h'⟩ := Option.isSome_iff_exists.mp ((position S u a).mp ha)
    rw [pos_value S u w a ha o h']
    exact bw _
  rw [slot_value]
  have tt := t j
  unfold UniformSign at tt
  cases z : S.slot u j with
  | empty => simp [Slot.trace]
  | single l => fin_cases i <;> simp [Slot.trace,bw]
  | triple f =>
    rw [z] at tt
    change |w (f i) - w (f (i - 1))| ≤ 1
    by_cases e : w (f i) = 0
    · simpa [e] using bw (f (i-1))
    by_cases e' : w (f (i-1)) = 0
    · simpa [e'] using bw (f i)
    have he := tt (f i) ⟨i,rfl⟩ (f (i-1)) ⟨i-1,rfl⟩ e e'
    simp [he]

end GroupOptimization.GroupConstrainedIP.Traces
