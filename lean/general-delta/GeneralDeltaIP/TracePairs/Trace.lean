import GeneralDeltaChallenges.RegularPaths
import GeneralDeltaIP.RobustMarks.Remove

/-! # Tracing the matching from an exposed port

At each visited site the incoming port is absent from the remaining
matching. A matched exit therefore takes a genuine step to a fresh
site. The unmatched ports on the whole trace are precisely its ends.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PortTrace

open Finset DirectedPaths
open scoped Classical

variable {V I : Type} {D : Digraph (State V)} {f : I → Dart V}
  {R : Finset V} {A : Finset (State V)} {x y : State V}

theorem remove {σ : State V → State V}
    (rule : ∀ u ∈ A, σ u ∈ A ∧ Edge D u (σ u) ∧ σ (σ u) = u)
    (hx : x ∈ A) : Pairs (Edge D) ((A.erase x).erase (σ x)) := by
  refine ⟨σ, fun u hu ↦ ?_⟩
  obtain ⟨ne, rest⟩ := mem_erase.mp hu
  obtain ⟨nx, mem⟩ := mem_erase.mp rest
  obtain ⟨inside, edge, eq⟩ := rule u mem
  refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, inside⟩⟩, edge, eq⟩
  · intro h
    exact nx (eq.symm.trans ((congrArg σ h).trans (rule x hx).2.2))
  intro h
  exact ne (eq.symm.trans (congrArg σ h))

structure Trace (D : Digraph (State V)) (A : Finset (State V)) (R : Finset V)
    (x z : State V) (L : List (State V)) : Prop where
  chain : (x :: L).IsChain D.Adj
  nodup : ((x :: L).map Prod.fst).Nodup
  last : (x :: L).getLast (by simp) = z
  inside : used (x :: L) ⊆ R
  fresh : z ≠ mate x
  exposed : z ∉ A
  ends : ∀ u ∈ both (used (x :: L)), u ∉ A → u = mate x ∨ u = z
  rest : Pairs (Edge D) (A \ both (used (x :: L)))

theorem trace (display : Displays f D) (sub : A ⊆ both R) (pairs : Pairs (Edge D) A)
    (hx : x.1 ∈ R) (free : mate x ∉ A) : ∃ z L, Trace D A R x z L := by
  induction R using Finset.strongInductionOn generalizing A x with
  | _ R ih =>
    by_cases mem : x ∈ A
    · obtain ⟨σ, rule⟩ := pairs
      obtain ⟨covered, edge, inv⟩ := rule x mem
      rcases edge with eq | step
      · exact (free (eq ▸ covered)).elim
      let y := mate (σ x)
      have ne : y.1 ≠ x.1 := by
        obtain ⟨i, goes⟩ := display.1 step
        change (f i).Goes x y at goes
        rcases goes with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
          exact (f i).diff.symm
        rw [a, b]
        exact (f i).diff
      let B := (A.erase x).erase (σ x)
      have bound : B ⊆ both (R.erase x.1) := by
        intro u hu
        obtain ⟨nu, hA⟩ := mem_erase.mp (mem_erase.mp hu).2
        refine in_both.mpr (mem_erase.mpr ⟨?_, in_both.mp (sub hA)⟩)
        exact fun eq ↦ (mate_cases eq).elim nu (fun e ↦ free (e ▸ hA))
      have hB : Pairs (Edge D) B := remove rule mem
      have hy : y.1 ∈ R.erase x.1 :=
        mem_erase.mpr ⟨ne, (in_both (x := σ x)).mp (sub covered)⟩
      obtain ⟨z, L, t⟩ := ih _ (erase_ssubset hx) bound hB hy
        (by simp [B, y, mate_twice])
      have drop : x.1 ∉ used (y :: L) :=
        fun h ↦ (mem_erase.mp (t.inside h)).1 rfl
      have mz : z.1 ∈ used (y :: L) := by
        rw [← t.last]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getLast_mem _, rfl⟩)
      have nz : z.1 ≠ x.1 := (mem_erase.mp (t.inside mz)).1
      have same : used (x :: y :: L) = insert x.1 (used (y :: L)) := by simp [used]
      refine ⟨z, y :: L, ⟨List.isChain_cons_cons.mpr ⟨step, t.chain⟩, ?_,
        by simpa using t.last, ?_, fun e ↦ nz (by rw [e]; rfl), ?_, ?_, ?_⟩⟩
      · exact List.nodup_cons.mpr ⟨by simpa [used] using drop, t.nodup⟩
      · rw [same]
        exact insert_subset hx (t.inside.trans (erase_subset _ _))
      · intro hz
        apply t.exposed
        exact mem_erase.mpr ⟨by simpa [y, mate_twice] using t.fresh,
          mem_erase.mpr ⟨fun e ↦ nz (congrArg Prod.fst e), hz⟩⟩
      · intro u hu out
        rw [in_both, same, mem_insert] at hu
        rcases hu with eq | old
        · exact Or.inl ((mate_cases eq).resolve_left (fun e ↦ out (e.symm ▸ mem)))
        have miss : u ∉ B := fun h ↦ out (mem_erase.mp (mem_erase.mp h).2).2
        rcases t.ends _ (in_both.mpr old) miss with eq | eq
        · rw [show mate y = σ x from mate_twice _] at eq
          exact (out (eq.symm ▸ covered)).elim
        exact Or.inr eq
      have eq : A \ both (used (x :: y :: L)) = B \ both (used (y :: L)) := by
        ext u
        simp only [same, B, mem_sdiff, in_both, mem_insert, mem_erase, not_or]
        constructor
        · rintro ⟨hu, nx, old⟩
          have hn : u ≠ σ x := fun e ↦ old (by rw [e]; simp [used, y, mate])
          exact ⟨⟨hn, fun e ↦ nx (congrArg Prod.fst e), hu⟩, old⟩
        rintro ⟨⟨_, nx, hu⟩, old⟩
        exact ⟨hu, fun e ↦ (mate_cases e).elim nx (fun a ↦ free (a ▸ hu)), old⟩
      rw [eq]
      exact t.rest
    refine ⟨x, [], ⟨by simp, by simp, rfl, by simpa [used] using hx,
      (mate_distinct x).symm, mem, ?_, ?_⟩⟩
    · intro u hu _
      exact (mate_cases (by simpa [used] using hu : u.1 = x.1)).symm
    have eq : A \ both (used [x]) = A := by
      apply sdiff_eq_self_of_disjoint
      refine disjoint_left.mpr fun u hu hx' ↦ ?_
      exact (mate_cases (by simpa [used] using hx' : u.1 = x.1)).elim
        (fun e ↦ mem (e ▸ hu)) (fun e ↦ free (e ▸ hu))
    rwa [eq]

end GroupOptimization.GeneralDeltaIP.Flow.PortTrace
