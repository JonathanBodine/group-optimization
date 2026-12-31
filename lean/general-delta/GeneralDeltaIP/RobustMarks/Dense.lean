import GeneralDeltaIP.RobustMarks.Remove

/-!
# A dense trail from negative packing alone

Every member is self-mate and strongly connected. Start a new path
inside any member still untouched. The path spends one unit of
negative packing. This avoids keeping a common starting point through
successive extensions, or even requiring pairwise intersection.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {L : List (State V)} {B : Finset (Finset (State V))}

theorem Eludes.widen {A : Finset (Finset (State V))} (h : Eludes A t) (le : A ⊆ B) :
    Eludes B t := by
  intro X hx
  obtain ⟨S,inA,free⟩ := h X hx
  exact ⟨S,le inA,free⟩

private theorem both_mono (h : H ⊆ R) : both H ⊆ both R :=
  fun _ m ↦ in_both.mpr (h (in_both.mp m))

theorem dense_of_negative (neg : NegativeTrail) : DenseTrail := by
  intro V I _ f R B p t
  induction p generalizing B R with
  | zero =>
    intro cluster pack high
    obtain ⟨S,mem,_⟩ := high ∅ (by simp)
    obtain ⟨L,path,bad⟩ := neg f S (cluster.strong S mem) (cluster.stable S mem)
    exact (pack.zero (both_stable _ _) (Gain.Mirror.Bad.mono bad (both_mono
      (path.used_sub.trans (cluster.inside S mem))))).elim
  | succ p ih =>
    intro cluster pack high
    obtain ⟨S,mem,_⟩ := high ∅ (by simp)
    obtain ⟨L,path,bad⟩ := neg f S (cluster.strong S mem) (cluster.stable S mem)
    have trail := path.enlarge (cluster.inside S mem)
    by_cases big : Eludes (touched B L) t
    · exact ⟨L,trail,big⟩
    have free := pack.sdiff (both_mono trail.used_sub) (both_stable f _) bad
    have smaller : (lift (Set.range f)).Pack (both (R \ used L)) p := by
      let _ : DecidableEq (State V) := fun _ _ ↦ Classical.propDecidable _
      apply free.mono
      intro x h
      rw [in_both,mem_sdiff] at h
      exact mem_sdiff.mpr ⟨in_both.mpr h.1,fun m ↦ h.2 (in_both.mp m)⟩
    rw [Nat.succ_mul (p+1),add_comm] at high
    obtain ⟨K,hK,h⟩ := ih _ _ (cluster.avoid L) smaller (high.rest big)
    exact ⟨K,hK.enlarge sdiff_subset,h.widen (fun _ m ↦
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩)⟩

end GroupOptimization.GeneralDeltaIP.Flow
