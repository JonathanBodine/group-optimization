import GeneralDeltaIP.MarkedSegments.Split

/-! # Disjoint intervals of a physically simple trail -/

namespace GroupOptimization.GeneralDeltaIP.Flow.MarkedSegments

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {A R : Finset V}
    {M K : List (State V)} {n : ℕ}

private theorem restrict (walk : Trail f R M) (sub : K <:+: M) : Trail f R K :=
  ⟨walk.1.infix sub, (sub.sublist.map Prod.fst).nodup walk.2.1,
    fun x hx ↦ walk.2.2 x (sub.subset hx)⟩

private theorem separate {U W : List (State V)} (walk : Trail f R (U ++ K ++ W)) :
    Disjoint (used K) (used W) := by
  have nd := walk.2.1
  rw [List.map_append, List.map_append, List.nodup_append'] at nd
  exact disjoint_left.mpr fun _ hk hw ↦
    nd.2.2 (List.mem_append_right _ (List.mem_toFinset.mp hk)) (List.mem_toFinset.mp hw)

theorem intervals (t : ℕ) (pos : 0 < n) (walk : Trail f R M)
    (size : t*n ≤ (marks A M).length) :
    ∃ L : Fin t → List (State V),
      (∀ i, Block A n (L i) ∧ Trail f R (L i) ∧ ∀ x ∈ L i, x ∈ M) ∧
      Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j)) := by
  induction t generalizing M with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨U, K, W, rfl, block, count⟩ := split (A := A) (M := M) pos (by omega)
    have front : K <:+: U ++ K ++ W := ⟨U, W, by simp⟩
    have tail : W <:+: U ++ K ++ W := ⟨U ++ K, [], by simp⟩
    obtain ⟨L, ok, dis⟩ := ih (restrict walk tail) (by omega)
    have apart (i) : Disjoint (used K) (used (L i)) := by
      apply (separate walk).mono_right
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, (ok i).2.2 x hx, rfl⟩)
    refine ⟨Fin.cons K L, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨block, restrict walk front, fun _ hx ↦ front.subset hx⟩
      | succ i =>
        exact ⟨(ok i).1, (ok i).2.1, fun x hx ↦ tail.subset ((ok i).2.2 x hx)⟩
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · exact apart _
    · exact (apart _).symm
    exact dis (fun eq ↦ ne (congrArg Fin.succ eq))

end GroupOptimization.GeneralDeltaIP.Flow.MarkedSegments
