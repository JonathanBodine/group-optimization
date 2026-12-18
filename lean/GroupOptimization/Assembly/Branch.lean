import GroupOptimization.Assembly.Rooted

/-!
# Subtree partition and descent
-/

namespace GroupOptimization.Assembly.Rooted

open Finset

variable {b k : ℕ} (T : Rooted b k)

def down (u : Fin b) :=
  univ.filter fun v ↦ ∀ i, T.child i = u → v ∈ T.branch i

@[simp] theorem mem_down {u v} :
    v ∈ T.down u ↔ ∀ i, T.child i = u → v ∈ T.branch i := by simp [down]

theorem root_down : T.down T.root = univ := by ext; simp [T.not_root]

theorem child_down (i) : T.down (T.child i) = T.branch i := by
  ext v
  rw [mem_down]
  exact ⟨fun h ↦ h _ rfl,fun h j e ↦ (T.injective e).symm ▸ h⟩

@[simp] theorem self_down (u) : u ∈ T.down u := by
  rw [mem_down]
  rintro i rfl
  exact T.inside i

theorem subtree (i) : T.branch i ⊆ T.down (T.parent i) :=
  fun _ hi ↦ T.mem_down.mpr fun _ he ↦ T.nested he hi

theorem smaller (i) : (T.down (T.child i)).card < (T.down (T.parent i)).card := by
  rw [child_down]
  exact card_lt_card ⟨T.subtree _, fun h ↦ T.outside _ (h (T.self_down _))⟩

theorem crosses (i) : T.parent i ∉ T.down (T.child i) := by
  rw [child_down]
  exact T.outside _

theorem down_cut {u} {j} (hj : T.child j ≠ u) :
    T.parent j ∈ T.down u ↔ T.child j ∈ T.down u := by
  rw [mem_down,mem_down]
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ T.cut i j (by rintro rfl; contradiction)

theorem root_mem {u} : T.root ∈ T.down u ↔ u = T.root := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨i,rfl⟩ := T.incoming hn
    exact T.start i (by rwa [T.child_down] at h)
  · rintro rfl
    exact T.self_down _

/-- Every strict descendant lies below an edge leaving the node. -/
theorem split {u v} (hv : v ∈ T.down u) (hne : v ≠ u) :
    ∃ j, T.parent j = u ∧ v ∈ T.branch j := by
  let P w := w ∈ T.down u → w ≠ u → ∃ j, T.parent j = u ∧ w ∈ T.branch j
  have start : P T.root := fun hr hn ↦ (hn (T.root_mem.mp hr).symm).elim
  apply T.connected P start _ v hv hne
  intro i
  constructor
  · intro h hc ne
    by_cases eq : T.parent i = u
    · exact ⟨i,eq,T.inside i⟩
    obtain ⟨j,hj,he⟩ := h ((T.down_cut ne).mpr hc) eq
    exact ⟨j,hj,(T.cut j i (by rintro rfl; contradiction)).mp he⟩
  · intro h hp ne
    have hc : T.child i ≠ u := by
      rintro rfl
      exact T.crosses i hp
    obtain ⟨j,hj,he⟩ := h ((T.down_cut hc).mp hp) hc
    exact ⟨j,hj,(T.cut j i (by rintro rfl; contradiction)).mpr he⟩

end GroupOptimization.Assembly.Rooted
