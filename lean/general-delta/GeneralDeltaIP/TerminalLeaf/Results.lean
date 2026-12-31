import GeneralDeltaChallenges.TerminalAssign
import GeneralDeltaIP.TerminalLeaf.Basic
import GeneralDeltaIP.GroupLaws.Basic

/-! # Assigning source bits to produce odd neighbors

Decide the edge incident with a private neighbor first. Pass its
contribution to the initial parity vector in the smaller problem.
The private neighbor then stays odd, outside the smaller neighborhood.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Finset Function
open scoped Classical

variable {V : Type} [Fintype V]

private noncomputable def entries (U : Set V) := univ.filter (· ∈ U)

private theorem in_entries {U : Set V} {i : V} : i ∈ entries U ↔ i ∈ U := by
  simp [entries]

private theorem contributions (U : Set V) (g : V → V) :
    collapse g (U.indicator (fun _ ↦ 1)) =
      ∑ i ∈ entries U, (Pi.single (g i) 1 : Bits V) := by
  have eq : U.indicator (fun _ ↦ (1 : ZMod 2)) =
      ∑ i ∈ entries U, (Pi.single i 1 : Bits V) := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ U
    · rw [sum_eq_single_of_mem i (in_entries.mpr hi),Pi.single_eq_same,Set.indicator_of_mem hi]
      exact fun j _ ne ↦ Pi.single_eq_of_ne ne.symm _
    rw [Set.indicator_of_notMem hi]
    exact (sum_eq_zero fun j hj ↦ Pi.single_eq_of_ne
      (fun eq : i = j ↦ hi (eq.symm ▸ in_entries.mp hj)) _).symm
  rw [eq,map_sum]
  exact sum_congr rfl fun i _ ↦ collapse_single g i 1

private theorem set_choice (U : Set V) (g : V → V) {u : V} (out : u ∉ U) (w : V) :
    collapse (update g u w) ((insert u U).indicator (fun _ ↦ 1)) =
      Pi.single w 1 + collapse g (U.indicator (fun _ ↦ 1)) := by
  have ins : entries (insert u U) = insert u (entries U) := by ext; simp [in_entries]
  rw [contributions,contributions,ins,sum_insert (mt in_entries.mp out),update_self]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have ne : i ≠ u := fun eq ↦ out (eq ▸ in_entries.mp hi)
  rw [update_of_ne ne]

theorem assignOdd : AssignOdd := by
  intro V _ U N z slack two
  induction U using WellFounded.induction (measure (@Set.ncard V)).wf generalizing z with
  | h U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨id,by simp,by simp⟩
    obtain ⟨u,hu,v,hv,unique⟩ := leaf U N slack ne two
    let T := U \ {u}
    have sub : T ⊆ U := Set.sdiff_subset
    have out : u ∉ T := fun h ↦ h.2 rfl
    have eq : insert u T = U := by
      ext i
      by_cases hi : i = u <;> simp [T,hi,hu]
    have avoid : v ∉ hood N T := by
      rintro ⟨i,hi,hvi⟩
      exact hi.2 (unique i hi.1 hvi)
    have choice : ∃ w ∈ N u, (z + Pi.single w 1 : Bits V) v ≠ 0 := by
      by_cases zero : z v = 0
      · exact ⟨v,hv,by simp [zero]⟩
      have other : ¬ N u ⊆ {v} := by
        intro le
        have := Set.ncard_le_ncard le
        rw [two u hu,Set.ncard_singleton] at this
        omega
      obtain ⟨w,hw,hwv⟩ := Set.not_subset.mp other
      exact ⟨w,hw,by rw [Pi.add_apply,Pi.single_eq_of_ne (Ne.symm (show w ≠ v from hwv)),add_zero]; exact zero⟩
    obtain ⟨w,hw,hit⟩ := choice
    let y : Bits V := z + Pi.single w 1
    have small : T.ncard < U.ncard := Set.ncard_lt_ncard ⟨sub,fun le ↦ out (le hu)⟩
    obtain ⟨g,ok,count⟩ := ih T small y (fun X h ↦ slack X (h.trans sub)) (fun i h ↦ two i (sub h))
    let r := y + collapse g (T.indicator (fun _ ↦ 1))
    have odd : r v ≠ 0 := by
      have zero : collapse g (T.indicator (fun _ ↦ 1)) v = 0 := by
        rw [contributions,Finset.sum_apply]
        refine sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne ?_ _
        have mem := in_entries.mp hi
        exact fun e ↦ avoid ⟨i,mem,e.symm ▸ ok i mem⟩
      rw [show r = y + _ from rfl,Pi.add_apply,zero,add_zero]
      exact hit
    have result : z + collapse (update g u w) (U.indicator (fun _ ↦ 1)) = r := by
      rw [← eq,set_choice T g out,← add_assoc]
    refine ⟨update g u w,?_,?_⟩
    · intro i hi
      by_cases e : i = u
      · subst i
        rwa [update_self]
      rw [update_of_ne e]
      exact ok i ⟨hi,e⟩
    rw [result]
    have inc : insert v (hood N T ∩ support r) ⊆ hood N U ∩ support r := by
      refine Set.insert_subset ⟨⟨u,hu,hv⟩,odd⟩ ?_
      rintro i ⟨⟨a,ha,hi⟩,nz⟩
      exact ⟨⟨a,sub ha,hi⟩,nz⟩
    have le := Set.ncard_le_ncard inc
    rw [Set.ncard_insert_of_notMem (show v ∉ hood N T ∩ support r from fun h ↦ avoid h.1)] at le
    have size := Set.ncard_insert_of_notMem out
    rw [eq] at size
    exact size.trans_le ((Nat.add_le_add_right count 1).trans le)

end GroupOptimization.GeneralDeltaIP.Terminal
