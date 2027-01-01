import GeneralDeltaIP.AstraWalks.Runs

/-! # Extending disjoint edge sets and exchanging endpoints on ordered tracks -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails.Tour
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I J : Type} {f : I → Dart V} {S : Finset I} {T : Tour f S}

structure Frame (T : Tour f S) (J : Type) where
  track : J → Finset ℕ
  read : J → Bool
  basic : ∀ i, (track i).Nonempty ∧ track i ⊆ range S.card ∧ Interval (track i)
  sep : Pairwise fun i j ↦ Disjoint (track i) (track j)

namespace Frame

variable (D : Frame T J)

def beginAt (i : J) := start (D.track i) (D.read i)
def endAt (i : J) := finish (D.track i) (D.read i)
def Valid (x : J → ℕ) := ∀ i, x i ∈ D.track i

theorem left : D.Valid D.beginAt := fun i ↦ (tips_mem (D.basic i).1 _).1
theorem right : D.Valid D.endAt := fun i ↦ (tips_mem (D.basic i).1 _).2

def Route (π : Equiv.Perm J) (x : J → ℕ) :=
  ∃ A : J → Finset I, (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
    (∀ i, ∑ e ∈ A i, (f e).val =
      T.potential (D.read i) (D.beginAt i) - T.potential (D.read (π i)) (x (π i))) ∧
    ∀ i e, e ∈ A i → ∃ j, e ∈ T.run (D.beginAt j) (x j)

variable {D} {x y : J → ℕ} {π : Equiv.Perm J}

theorem Valid.lt (v : D.Valid x) (i : J) : x i < S.card := mem_range.mp ((D.basic i).2.1 (v i))

theorem sep_runs (u : D.Valid x) (v : D.Valid y) {i j}
    (ne : i ≠ j) {a b : ℕ} (m : a ∈ D.track j) (n : b ∈ D.track j) :
    Disjoint (T.run (x i) (y i)) (T.run a b) :=
  Disjoint.mono (T.run_inside (D.basic i).2.2 (u i) (v i))
    (T.run_inside (D.basic j).2.2 m n)
    (T.inner_disjoint (D.basic i).2.1 (D.basic j).2.1 (D.sep ne))

theorem straight (v : D.Valid x) : D.Route (Equiv.refl _) x := by
  exact ⟨fun i ↦ T.run (D.beginAt i) (x i),
    fun _ j h ↦ sep_runs D.left v h (D.left j) (v j),
    fun i ↦ T.run_sum (D.left.lt i) (v.lt i) (limits (v i) (D.read i)).1,
    fun i _ h ↦ ⟨i,h⟩⟩

theorem Route.extend (p : D.Route π x) (u : D.Valid x) (v : D.Valid y)
    (lt : ∀ i, weak (D.read i) (x i) (y i)) : D.Route π y := by
  obtain ⟨A,d,tot,inside⟩ := p
  have sp (i) := T.split_run (D.left.lt i) (u.lt i) (v.lt i)
    (limits (u i) (D.read i)).1 (lt i)
  let B i := T.run (x (π i)) (y (π i))
  have sep (i j) : Disjoint (A i) (B j) := by
    refine disjoint_left.mpr fun e a b ↦ ?_
    obtain ⟨k,m⟩ := inside _ _ a
    by_cases h : k = π j
    · subst k; exact disjoint_left.mp (sp _).1 m b
    exact disjoint_left.mp (sep_runs D.left u h (u _) (v _)) m b
  refine ⟨fun i ↦ A i ∪ B i,?_,?_,?_⟩
  · intro i j ne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨d ne,sep i j⟩,
      disjoint_union_right.mpr ⟨(sep j i).symm,sep_runs u v (π.injective.ne ne) (u _) (v _)⟩⟩
  · intro i
    rw [sum_union (sep _ _),tot]
    unfold B
    rw [T.run_sum (u.lt _) (v.lt _) (lt _)]
    abel
  intro i e m
  rcases mem_union.mp m with a|a
  · obtain ⟨k,m⟩ := inside _ _ a
    exact ⟨k,(sp k).2 (mem_union_left _ m)⟩
  exact ⟨π i,(sp _).2 (mem_union_right _ a)⟩

theorem Route.exchange [DecidableEq J] (p : D.Route π x) (i j : J)
    (e : T.potential (D.read i) (x i) = T.potential (D.read j) (x j)) :
    D.Route (π.trans (Equiv.swap i j)) x := by
  obtain ⟨A,d,tot,inside⟩ := p
  refine ⟨A,d,fun k ↦ ?_,inside⟩
  rw [tot,Equiv.trans_apply]
  by_cases hi : π k = i
  · rw [hi,Equiv.swap_apply_left,e]
  by_cases hj : π k = j
  · rw [hj,Equiv.swap_apply_right,e]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

end Frame
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails.Tour
