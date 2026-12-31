import GeneralDeltaIP.ClausePricing.Transport
import GeneralDeltaIP.ReindexGraph.Results

/-! # Completeness and objective preservation of the decoded assignment -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n : ℕ} (C : System (Fin n)) (L : Labelling.{0} n) (w : Fin n → ℤ)

def numbered (C : System (Fin n)) := indexGraph (points n) (graph C)

def domain (C : System (Fin n)) := indexSet (points n) (active C)

def recover (a : Reply (Fin (points n).n)) : Reply (Fin n) :=
  let S := pushSet (points n) a.chosen
  ⟨a.ok ∧ Complete S,univ.filter fun i ↦ read S i = true⟩

theorem goodSet (S : Finset (Fin (points n).n)) :
    Labelled.accepts (numbered C) (domain C) (labels L) S ↔
      let Y := pushSet (points n) S
      Y ⊆ active C ∧ Independent (graph C) Y ∧ (∑ x ∈ Y, label L.γ x) = L.r := by
  have sub : S ⊆ domain C ↔ pushSet (points n) S ⊆ active C := by
    constructor
    · intro inc x hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_indexSet.mp (inc hj)
    exact fun h _ hi ↦ mem_indexSet.mpr (h (in_pushSet.mpr hi))
  simp only [Labelled.accepts, sub, pushIndependent, pushSum]
  rfl

private theorem lift_set {V : Type} (K : Numbering V) (Y : Finset V) :
    pushSet K (indexSet K Y) = Y := by
  ext x
  obtain ⟨i,rfl⟩ := K.e.surjective x
  rw [in_pushSet, mem_indexSet]

theorem correct {a : Reply (Fin (points n).n)}
    (opt : Labelled.optimal (numbered C) (domain C) (labels L) (prices w) a) :
    answer C w L (recover a) := by
  let Y := pushSet (points n) a.chosen
  have eq : (fun i ↦ decide (i ∈ (recover a).chosen)) = read Y := by
    funext i
    simp [recover,Y]
  unfold answer
  rw [eq]
  constructor
  · rintro ⟨ok,full⟩
    obtain ⟨inc,ind,sum⟩ := (goodSet C L _).mp (opt.1 ok)
    obtain ⟨lab,all,_⟩ := bonus C w L.γ _ ind
    refine ⟨(equivalence C _).mpr ?_,lab.symm.trans sum⟩
    rw [← all full]
    exact ⟨inc,ind⟩
  rintro b ⟨fit,hb⟩
  have slot := (equivalence C b).mp fit
  have test : Labelled.accepts (numbered C) (domain C) (labels L) (indexSet (points n) (select b)) := by
    rw [goodSet]
    simp only [lift_set]
    refine ⟨slot.1,slot.2,?_⟩
    rw [(bonus C w L.γ _ slot.2).1,read_select,hb]
  obtain ⟨ok,le⟩ := opt.2 _ test
  have ind := ((goodSet C L _).mp (opt.1 ok)).2.1
  have cost : ∑ x ∈ select b, reward w x ≤ ∑ x ∈ Y, reward w x := by
    have h := pushSum (L := points n) (reward w) (indexSet (points n) (select b))
    rw [lift_set] at h
    rw [h, show Y = pushSet (points n) a.chosen from rfl, pushSum]
    exact le
  obtain ⟨full,better⟩ := (bonus C w L.γ _ ind).2.2 b cost
  exact ⟨⟨ok,full⟩,better⟩

end GroupOptimization.GeneralDeltaIP.Stable.Clause
