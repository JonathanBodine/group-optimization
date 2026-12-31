import GeneralDeltaIP.FlowPartition.Child

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

namespace Side

variable (D : Side J)

omit [AddCommGroup G] in
theorem origin {i k v a} (h : D.path i k = some (v,a)) :
    J.A i k = some (v,a) ∧ v ∈ D.S := by
  unfold path at h
  split at h
  · next m => exact ⟨h,(slot h).mp m⟩
  contradiction

omit [AddCommGroup G] in
theorem drop (pack : pack J.A r) (bad : ¬ balance J.A D.Sᶜ)
    {m : ℕ} (B : Fin m → Finset (Fin J.n)) (sep : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (un : ∀ i, ¬balance D.path (B i)) : m+1 ≤ r := by
  let C : Fin (m+1) → Finset (Fin J.n) := Fin.cons D.Sᶜ (fun i ↦ B i ∩ D.S)
  apply pack C
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · simp [C,disjoint_left];tauto
    · simp [C,disjoint_left]
    · next i j =>
        simp only [C,Fin.cons_succ]
        exact (sep (fun h : i = j ↦ ne (congrArg Fin.succ h))).mono inter_subset_left inter_subset_left
  intro i
  cases i using Fin.cases
  · exact bad
  next i =>
    rintro ⟨c,hc⟩
    apply un i
    refine ⟨c,?_⟩
    intro j k l v a w b h g p q
    obtain ⟨h,hv⟩ := D.origin h
    obtain ⟨g,hw⟩ := D.origin g
    exact hc _ _ _ _ _ _ _ h g (mem_inter.mpr ⟨p,hv⟩) (mem_inter.mpr ⟨q,hw⟩)

theorem valid (ok : Valid J.A J.T r) (bad : ¬ balance J.A D.Sᶜ) :
    Valid D.path D.menu (r-1) := by
  constructor
  · intro i
    exact card_pos.mpr ⟨D.w i,mem_filter.mpr ⟨mem_univ _,fun _ ↦ rfl,fun _ _ ↦ rfl⟩⟩
  · exact fun i ↦ D.exchange i (ok.exchange i)
  · exact fun i k l v a b h g ↦ ok.separate i k l v a b (D.origin h).1 (D.origin g).1
  · intro i k h j
    apply sub_eq_zero.mpr
    by_cases mem : k ∈ slots (J.A i) D.S
    · rw [path,ite_eq_left mem] at h
      exact (ok.missing i k h _).trans (ok.missing i k h _).symm
    exact (D.holds i j).2 k mem
  intro m B sep un
  have := D.drop ok.packed bad B sep un
  omega

omit [AddCommGroup G] in
theorem pos (ok : pack J.A r) (bad : ¬ balance J.A D.Sᶜ) : 0 < r :=
  ok (fun _ : Fin 1 ↦ D.Sᶜ) (fun _ _ ne ↦ (ne (Subsingleton.elim _ _)).elim) fun _ ↦ bad

end Side
end Partition

end GroupOptimization.GeneralDeltaIP.Flow.Tables
