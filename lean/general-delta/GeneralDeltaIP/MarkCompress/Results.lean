import GeneralDeltaChallenges.MarkCompare
import GeneralDeltaIP.MarkRead.Results
import GeneralDeltaIP.BlockLift.Determine

/-! # Deleting redundant coordinates in the marked wings

Lift a cut of the retained labels by assigning each hidden coordinate to
a shore that determines it. Such a shore always exists because a hidden
coordinate reads either zero or a retained triangle entry. Both projected
ranks on the lifted cut are therefore bounded by those on the original cut.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Block Finset
open scoped Classical

namespace Compression

variable {ι C : Type} {V : Submodule (ZMod 2) (ι → ZMod 2)} {X : Set ι}
    {e : C → Fin 3 → ι} {r : C → Fin 3 → ↥X}

theorem lift_cut [Fintype ι]
    (cover : ∀ i ∉ X, (∀ x ∈ V, x i = 0) ∨ ∃ j : X, ∀ x ∈ V, x i = x j.val)
    (S : Set X) : ∃ T : Set ι, (∀ j : X, j.val ∈ T ↔ j ∈ S) ∧
      cutOrder V T ≤ cutOrder (project V X) S := by
  let left (i : ι) := ∀ x ∈ V, (∀ j ∈ S, x j.val = 0) → x i = 0
  let T := {i | if h : i ∈ X then (⟨i,h⟩ : X) ∈ S else left i}
  have keep (j : X) : j.val ∈ T ↔ j ∈ S := by simp [T]
  have hidden (i : ι) (hi : i ∉ X) : i ∈ T ↔ left i := by simp [T,hi]
  have first : Determines V S T := by
    intro x hx zero i hi
    by_cases h : i ∈ X
    · exact zero ⟨i,h⟩ ((keep _).mp hi)
    exact (hidden i h).mp hi x hx zero
  have second : Determines V Sᶜ Tᶜ := by
    intro x hx zero i hi
    by_cases h : i ∈ X
    · exact zero ⟨i,h⟩ fun mem ↦ hi ((keep _).mpr mem)
    rcases cover i h with dead | ⟨j,eq⟩
    · exact dead x hx
    rw [eq x hx]
    exact zero j fun mem ↦ hi ((hidden i h).mpr fun y hy hz ↦ (eq y hy).trans (hz j mem))
  refine ⟨T,keep,?_⟩
  have := first.rank
  have := second.rank
  have := finrank_project_le V X
  have := cutOrder_add_finrank V T
  have := cutOrder_add_finrank (project V X) S
  omega

theorem sides (eq : ∀ c j, (r c j).val = e c j) (M : Finset C) {T : Set ι} {S : Set X}
    (keep : ∀ j : X, j.val ∈ T ↔ j ∈ S) : side e M T = side r M S := by
  ext c
  have mem (j : Fin 3) : e c j ∈ T ↔ r c j ∈ S := by rw [← eq,keep]
  rw [side,side,mem_filter,mem_filter]
  simp only [votes,mem]

theorem triangle {a : Fin 3 → ι} {b : Fin 3 → ↥X}
    (h : Triangle V a) (eq : ∀ j, (b j).val = a j) : Triangle (project V X) b := by
  constructor
  · intro i j same
    exact h.1 ((eq i).symm.trans ((congrArg Subtype.val same).trans (eq j)))
  intro x y z
  rw [← h.2]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,vals⟩
    exact ⟨w,hw,by simpa [eq] using vals⟩
  rintro ⟨w,hw,vals⟩
  exact ⟨_,mem_project.mpr ⟨w,hw,rfl⟩,by simpa [eq] using vals⟩

end Compression

theorem compress : Compress := by
  intro ι C _ V p M e reads links
  let X := {i | p i ∉ M ∨ ∃ c j, i = e c j}
  let r : ↥M → Fin 3 → ↥X := fun c j ↦ ⟨e c j,Or.inr ⟨c,j,rfl⟩⟩
  have eq : ∀ c j, (r c j).val = e c j := fun _ _ ↦ rfl
  refine ⟨X,r,⟨eq,fun _ ↦ Iff.rfl⟩,?_,fun c ↦
    Compression.triangle (reads c).2.1 (eq c),?_⟩
  · intro c _ d _ ne i j same
    have left : p (r c i).val = c.val := (reads c).1 i
    have right : p (r d j).val = d.val := (reads d).1 j
    rw [same,right] at left
    exact ne (Subtype.ext left.symm)
  have cover (i : ι) (hi : i ∉ X) :
      (∀ x ∈ V, x i = 0) ∨ ∃ j : X, ∀ x ∈ V, x i = x j.val := by
    let c : ↥M := ⟨p i,by_contra fun h ↦ hi (Or.inl h)⟩
    rcases Representatives.formulas (reads c) i rfl with dead | ⟨j,hj⟩
    · exact Or.inl dead
    exact Or.inr ⟨r c j,hj⟩
  intro S
  obtain ⟨T,keep,le⟩ := Compression.lift_cut cover S
  have bound := links T
  have other : ∀ j : X, j.val ∈ Tᶜ ↔ j ∈ Sᶜ := fun j ↦ not_congr (keep j)
  rw [Compression.sides eq _ keep,Compression.sides eq _ other] at bound
  exact bound.trans (Nat.add_le_add_right le _)

end GroupOptimization.GeneralDeltaIP.Mark
