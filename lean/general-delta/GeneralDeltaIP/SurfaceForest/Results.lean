import GeneralDeltaChallenges.SurfaceBand
import GeneralDeltaIP.RepairChart.Results

/-! # Extending an independent set of contractions and changing unused edges -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Relations PairRepair

theorem forest : Forest := by
  intro E V _ a b P S g idn sub free
  let U := LinearMap.range (word a b P)
  have val (x : Bits V) (e : E) (he : e ∈ P) :
      word a b P x e = Clique.cuts a b x e := Set.indicator_of_mem he _
  have surj : onto U S := by
    intro z
    obtain ⟨x,hx⟩ := free z
    exact ⟨_,⟨x,rfl⟩,fun e he ↦ (val x e (sub he)).trans (hx e he)⟩
  have detect : sees U (S ∪ P) := by
    rintro _ ⟨x,rfl⟩ zero
    funext e
    by_cases he : e ∈ P
    · exact zero e (.inr he)
    exact Set.indicator_of_notMem he (Clique.cuts a b x)
  obtain ⟨C,hC,_,see,full⟩ := thinList U S P surj detect
  have inside := Set.union_subset sub hC
  refine ⟨S ∪ C,inside,Set.subset_union_left,⟨fun e he ↦ idn.pin e (inside he),?_⟩,?_⟩
  · intro x flat
    have zero : word a b P x = 0 := by
      apply see _ ⟨x,rfl⟩
      intro e he
      rw [val x e (inside he)]
      change x (a e) + x (b e) = 0
      rw [flat e he,CharTwo.add_self_eq_zero]
    apply idn.preserve x
    intro e he
    have eq : x (a e) + x (b e) = 0 := (val x e he).symm.trans (congrFun zero e)
    exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero (x (b e))).symm)
  intro z
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := full z
  exact ⟨x,fun e he ↦ (val x e (inside he)).symm.trans (hx e he)⟩

theorem change : Change := by
  rintro E V _ m n a b a' b' H p y C ⟨F,fin,c,d,q,r,data,seams⟩ agree
  have same (x : Bits V) : word a' b' H x = word a b H x := by
    funext e
    change H.indicator (Clique.cuts a' b' x) e = H.indicator (Clique.cuts a b x) e
    by_cases he : e ∈ H
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
      change x (a' e) + x (b' e) = x (a e) + x (b e)
      rw [(agree e he).1,(agree e he).2]
    simp [he]
  refine ⟨F,fin,c,d,q,r,⟨?_,?_⟩,seams⟩
  · intro z s t
    rw [← data.law]
    simp only [balanced,same]
  intro x f flat
  have hit (e : E) (he : e ∈ H) :
      Angular.incident a b x e ↔ Angular.incident a' b' x e := by
    rw [Angular.incident,Angular.incident,(agree e he).1,(agree e he).2]
  obtain ⟨z,edges,roots⟩ := data.localFaces x f
    (fun e he hx ↦ flat e he ((hit e he).mp hx))
  exact ⟨z,fun e he hx ↦ edges e he ((hit e he).mpr hx),roots⟩

end GroupOptimization.GeneralDeltaIP.Surface
