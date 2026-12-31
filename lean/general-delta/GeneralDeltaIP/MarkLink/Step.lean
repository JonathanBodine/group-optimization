import GeneralDeltaChallenges.MarkLink
import GeneralDeltaIP.Saturation.Extension
import GeneralDeltaIP.TangleClosure.Cut

/-! # A deletion or contraction preserving the minimum cut (97f21b1fef5f38c4)

Allow overlapping shores A and C in the linking inequality. Thus a failed
deletion and a failed contraction give two covers. Their opposite uncrossings
both cover the old ground set, since the contracted label is in both shores
of the second cover. The two strict deficits together exceed the possible
one-dimensional increase of the pinned rank.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Linking

open Binary Module

variable {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))

theorem mono {S T : Set ι} (h : S ⊆ T) : rk B S ≤ rk B T := by
  have ker : LinearMap.ker (restrictCoords (ZMod 2) T) ≤
      LinearMap.ker (restrictCoords (ZMod 2) S) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx) ⟨i,h i.property⟩)
  have := Submodule.finrank_mono (inf_le_inf_left B ker)
  have := finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) S)
  have := finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) T)
  unfold rk project
  omega

/-- Q and Z are the terminals, M the remaining free labels, and H the
labels already contracted. -/
def Bound (Q Z M H : Set ι) (k : ℕ) : Prop :=
  ∀ A C : Set ι, Q ⊆ A → Z ⊆ C → H ⊆ A → H ⊆ C → M ⊆ A ∪ C →
    k + rk B H + rk B (Q ∪ Z ∪ (M ∪ H)) ≤ rk B A + rk B C

variable {B} {Q Z M H : Set ι} {k : ℕ}

theorem Bound.step {e : ι} (h : Bound B Q Z (insert e M) H k) :
    Bound B Q Z M H k ∨ Bound B Q Z M (insert e H) k := by
  by_contra fail
  unfold Bound at fail
  push Not at fail
  obtain ⟨⟨A,C,qa,zc,ha,hc,ac,del⟩,⟨D,F,qd,zf,hd,hf,df,con⟩⟩ := fail
  have cover : insert e M ⊆ (A ∩ D) ∪ (C ∪ F) := by
    rintro x (rfl | hx)
    · exact .inr (.inr (hf (Set.mem_insert _ _)))
    rcases ac hx with a | c
    · rcases df hx with d | f
      · exact .inl ⟨a,d⟩
      · exact .inr (.inr f)
    exact .inr (.inl c)
  have other : insert e M ⊆ (A ∪ D) ∪ (C ∩ F) := by
    rintro x (rfl | hx)
    · exact .inl (.inr (hd (Set.mem_insert _ _)))
    rcases ac hx with a | c
    · exact .inl (.inl a)
    rcases df hx with d | f
    · exact .inl (.inr d)
    exact .inr ⟨c,f⟩
  have a := h _ _ (Set.subset_inter qa qd) (zc.trans Set.subset_union_left)
    (Set.subset_inter ha ((Set.subset_insert _ _).trans hd)) (hc.trans Set.subset_union_left) cover
  have b := h _ _ (qa.trans Set.subset_union_left) (Set.subset_inter zc zf)
    (ha.trans Set.subset_union_left) (Set.subset_inter hc ((Set.subset_insert _ _).trans hf)) other
  have eq : M ∪ insert e H = insert e M ∪ H := by ext; simp; tauto
  rw [eq] at con
  have total := mono B (show Q ∪ Z ∪ (M ∪ H) ⊆ Q ∪ Z ∪ (insert e M ∪ H) from
    Set.union_subset_union_right _ (Set.union_subset_union_left _ (Set.subset_insert e M)))
  have pin : rk B (insert e H) ≤ rk B H + 1 := Saturation.finrank_project_insert_le B H e
  have left : rk B (A ∪ D) + rk B (A ∩ D) ≤ rk B A + rk B D :=
    finrank_project_submodular B A D
  have right : rk B (C ∪ F) + rk B (C ∩ F) ≤ rk B C + rk B F :=
    finrank_project_submodular B C F
  omega

end GroupOptimization.GeneralDeltaIP.Mark.Linking
