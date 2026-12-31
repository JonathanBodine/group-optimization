import GeneralDeltaChallenges.ReadingWire
import GeneralDeltaIP.Mirror.Basic

/-! # Packing the signed readings

A stable set of sites contains either both signs of a variable or
neither. A balancing assignment on the projected variables would make
the truth value of a literal constant along every walk inside the set.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Finset
open Stable.Clause (Literal)
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {P : Drawing A}
    {S : Finset (Site m)} {u v : Site m}

private def vars (S : Finset (Site m)) : Finset (Fin m) :=
  univ.filter fun i ↦ some (i,true) ∈ S

private theorem variable_mem (stable : P.wire.graph.Stable S) (i : Literal (Fin m))
    (mem : some i ∈ S) : i.1 ∈ vars S := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases i with ⟨i,_|_⟩
  · exact stable _ mem
  exact mem

private theorem endpoints (arc : P.wire.Arc u v) :
    ∃ i j, u = some (flip i) ∧ v = some j ∧ (physical A).ban i j := by
  obtain ⟨hu,hv,e,go⟩ := arc
  have a : P.first e ≠ none := by
    intro eq
    rcases go with ⟨_,rfl⟩|⟨rfl,_⟩
    · apply hv
      change rev (P.first e) = P.first e
      rw [eq]; rfl
    apply hu
    change rev (rev (P.first e)) = rev (P.first e)
    rw [eq]; rfl
  have b : P.second e ≠ none := by
    intro eq
    rcases go with ⟨rfl,_⟩|⟨_,rfl⟩
    · apply hu
      change rev (rev (P.second e)) = rev (P.second e)
      rw [eq]; rfl
    apply hv
    change rev (rev (rev (P.second e))) = rev (rev (P.second e))
    rw [eq]; rfl
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp a
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp b
  have form := P.row e
  rw [hi,hj] at form
  have pair : (physical A).ban i j := by
    have extract {x} (h : Form (some i) (some j) x) : i.1 ≠ j.1 ∧ x = unit i + unit j := by
      cases h with | two _ _ ne => exact ⟨ne,rfl⟩
    obtain ⟨ne,eq⟩ := extract form
    exact ⟨ne,(e,true),eq⟩
  rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨j,i,congrArg rev hj,hi,(physical A).symm pair⟩
  exact ⟨i,j,congrArg rev hi,(P.wire.inv (P.second e)).trans hj,pair⟩

private def truth (c : Fin m → Bool) : Site m → Bool
  | none => false
  | some i => c i.1 == i.2

private theorem arc_truth (stable : P.wire.graph.Stable S) (c : Fin m → Bool)
    (ok : ∀ i j, i.1 ∈ vars S → j.1 ∈ vars S → (physical A).ban i j →
      (c i.1 == i.2) ≠ (c j.1 == j.2))
    (hu : u ∈ S) (hv : v ∈ S) (arc : P.wire.Arc u v) : truth c u = truth c v := by
  obtain ⟨i,j,rfl,rfl,ban⟩ := endpoints arc
  have diff := ok i j (variable_mem stable (flip i) hu) (variable_mem stable j hv) ban
  have swap : ∀ a b d : Bool, (a == b) ≠ d → (a == !b) = d := by decide
  exact swap _ _ _ diff

private theorem unbalanced (stable : P.wire.graph.Stable S) (bad : P.wire.graph.Bad S) :
    ¬ Stable.Clause.Balanced (physical A) (vars S) := by
  rintro ⟨c,ok⟩
  have same {r u v} (p : P.wire.graph.Walk S r u v) : truth c u = truth c v := by
    induction p with
    | here => rfl
    | step hu edge tail ih =>
      apply Eq.trans _ ih
      rcases edge with arc | arc
      · exact arc_truth stable c ok hu tail.left arc
      exact (arc_truth stable c ok tail.left hu arc).symm
  obtain ⟨_,v,free,_,_,p⟩ := bad
  have eq := same p
  rcases v with _|⟨i,b⟩
  · exact free rfl
  change (c i == b) = (c i == !b) at eq
  cases b <;> cases h : c i <;> simp [h] at eq

theorem packing : Packing := by
  intro N m q A P bound family good dis
  let e := (family.equivFinOfCardEq rfl).symm
  apply bound (fun i ↦ vars (e i).val)
  · intro i j ne
    have diff : (e i).val ≠ (e j).val := fun h ↦ ne (e.injective (Subtype.ext h))
    have apart := dis _ (e i).property _ (e j).property diff
    exact disjoint_left.mpr fun _ hi hj ↦
      disjoint_left.mp apart (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro i
  have h := good _ (e i).property
  exact unbalanced h.2.1 h.2.2

end GroupOptimization.GeneralDeltaIP.Gain.Reading
