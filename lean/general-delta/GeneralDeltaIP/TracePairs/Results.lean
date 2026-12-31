import GeneralDeltaIP.TracePairs.Trace

/-! # From a port matching to physically disjoint routes

A trace from a source costs either two sources and produces a route,
or one source and one exposed defect. Recursion keeps only the sites
outside the trace.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset DirectedPaths
open scoped Classical

namespace PortTrace

variable {V I : Type} [Fintype V] {f : I → Dart V} {D : Digraph (State V)}
  {S X : Finset (State V)} {R : Finset V}

def Within (D : Digraph (State V)) (S X : Finset (State V)) (R : Finset V) : Prop :=
  ∃ (n : ℕ) (P : Fin n → List (State V)), (S ∩ both R).card ≤ 2*n + (X ∩ both R).card ∧
    (∀ i, RegularPath D S (P i) ∧ used (P i) ⊆ R) ∧
    Pairwise (fun i j ↦ Disjoint (used (P i)) (used (P j)))

theorem missing (x : State V) : x ∉ available S \ X ↔ mate x ∈ S ∨ x ∈ X := by
  have img : x ∈ S.image mate ↔ mate x ∈ S := by
    constructor
    · rintro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rwa [mate_twice]
    exact fun h ↦ mem_image.mpr ⟨_, h, mate_twice x⟩
  simp only [available, mem_sdiff, mem_univ, true_and, img]
  tauto

theorem within (display : Displays f D)
    (pairs : Pairs (Edge D) ((available S \ X) ∩ both R)) : Within D S X R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases (S ∩ both R).eq_empty_or_nonempty with empty | ⟨x, hx⟩
    · exact ⟨0, Fin.elim0, by simp [empty], fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    obtain ⟨source, hx⟩ := mem_inter.mp hx
    have free : mate x ∉ (available S \ X) ∩ both R :=
      fun h ↦ (missing (S := S) (X := X) (mate x)).mpr
        (Or.inl (by rwa [mate_twice])) (mem_inter.mp h).1
    obtain ⟨z, L, t⟩ := trace display inter_subset_right pairs (in_both.mp hx) free
    let U := used (x :: L)
    have xu : x.1 ∈ U := by simp [U, used]
    have zu : z.1 ∈ U := by
      rw [← t.last]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getLast_mem _, rfl⟩)
    have smaller : R \ U ⊂ R :=
      ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h (in_both.mp hx))).2 xu⟩
    have rest : Pairs (Edge D) ((available S \ X) ∩ both (R \ U)) := by
      have eq : (available S \ X) ∩ both (R \ U) = ((available S \ X) ∩ both R) \ both U := by
        ext u
        simp [and_assoc]
      rw [eq]
      exact t.rest
    obtain ⟨n, P, count, paths, apart⟩ := ih _ smaller rest
    have sub (i) : used (P i) ⊆ R := (paths i).2.trans sdiff_subset
    have xs : X ∩ both (R \ U) ⊆ X ∩ both R :=
      inter_subset_inter_left (fun _ h ↦ in_both.mpr (mem_sdiff.mp (in_both.mp h)).1)
    have ends (u) (hu : u ∈ S ∩ both R) :
        u = x ∨ u = mate z ∨ u ∈ S ∩ both (R \ U) := by
      obtain ⟨hS, hR⟩ := mem_inter.mp hu
      by_cases mem : u.1 ∈ U
      · have miss : mate u ∉ (available S \ X) ∩ both R :=
          fun h ↦ (missing (S := S) (X := X) (mate u)).mpr
            (Or.inl (by rwa [mate_twice])) (mem_inter.mp h).1
        rcases t.ends (mate u) (in_both.mpr mem) miss with eq | eq
        · exact Or.inl (by simpa [mate_twice] using congrArg mate eq)
        exact Or.inr (Or.inl (by simpa [mate_twice] using congrArg mate eq))
      exact Or.inr (Or.inr (mem_inter.mpr ⟨hS, in_both.mpr (mem_sdiff.mpr ⟨in_both.mp hR, mem⟩)⟩))
    by_cases goal : mate z ∈ S
    · have le : S ∩ both R ⊆ insert x (insert (mate z) (S ∩ both (R \ U))) := by
        intro u hu
        simpa only [mem_insert] using ends u hu
      have size := (card_le_card le).trans (card_insert_le _ _)
      have inner := card_insert_le (mate z) (S ∩ both (R \ U))
      have cost := card_le_card xs
      refine ⟨n+1, Fin.cons (x :: L) P, by omega, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          exact ⟨⟨t.chain, t.nodup, ⟨by simp, source, by rwa [t.last]⟩⟩, t.inside⟩
        | succ i => simpa using And.intro (paths i).1 (sub i)
      have dis (i) : Disjoint U (used (P i)) :=
        disjoint_left.mpr fun _ hu hi ↦ (mem_sdiff.mp ((paths i).2 hi)).2 hu
      intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · simpa [U] using dis _
      · simpa [U] using (dis _).symm
      · simpa using apart (fun e ↦ ne (congrArg Fin.succ e))
    have lost : z ∈ X ∩ both R := by
      have hr : z ∈ both R := in_both.mpr (t.inside zu)
      have miss : z ∉ available S \ X := fun h ↦ t.exposed (mem_inter.mpr ⟨h, hr⟩)
      exact mem_inter.mpr ⟨((missing _).mp miss).resolve_left goal, hr⟩
    have strict : X ∩ both (R \ U) ⊂ X ∩ both R :=
      ⟨xs, fun h ↦ (mem_sdiff.mp (in_both.mp (mem_inter.mp (h lost)).2)).2 zu⟩
    have cost := card_lt_card strict
    have le : S ∩ both R ⊆ insert x (S ∩ both (R \ U)) := by
      intro u hu
      rcases ends u hu with e | rfl | old
      · exact mem_insert.mpr (Or.inl e)
      · exact (goal (mem_inter.mp hu).1).elim
      exact mem_insert.mpr (Or.inr old)
    have size := (card_le_card le).trans (card_insert_le _ _)
    exact ⟨n, P, by omega, fun i ↦ ⟨(paths i).1, sub i⟩, apart⟩

end PortTrace

theorem tracePairs : TracePairs := by
  intro V I _ f D display S X _ _ pairs
  have all : both (univ : Finset V) = univ := by ext; simp
  obtain ⟨n, P, count, paths, apart⟩ :=
    PortTrace.within (R := univ) (S := S) (X := X) display (by simpa [all] using pairs)
  exact ⟨n, P, by simpa [all] using count, fun i ↦ (paths i).1, apart⟩

end GroupOptimization.GeneralDeltaIP.Flow
