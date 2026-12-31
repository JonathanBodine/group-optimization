import GeneralDeltaChallenges.MatesTag

/-! # First positions of runs and their keys -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem startCount_of_index (coords : Coordinates) : StartCount := by
  intro n b M B
  obtain ⟨inj,_,order,_⟩ := coords (n := n)
  have compare (u v : Label n) (hv : starts M v) (eq : B.key u = B.key v)
      (lt : index u < index v) : False := by
    obtain ⟨side,_⟩ := B.same _ _ eq
    have eqU : (u.1,v.2) = u := by rw [← side]
    have lower : u.1 < v.1 := (order _ _ v.2).mp (by rw [eqU]; exact lt)
    apply hv.2
    let j : Fin n := ⟨v.1.val - 1,by omega⟩
    have succ : j.succ = v.1 := Fin.ext (show v.1.val - 1 + 1 = v.1.val by omega)
    let w := (j.castSucc,v.2)
    have left : index u ≤ index w := by
      have le : u.1 ≤ j.castSucc := by change u.1.val ≤ v.1.val-1; omega
      by_contra! rev
      have bad : j.castSucc < u.1 := (order _ _ v.2).mp (by rw [eqU]; exact rev)
      exact le.not_gt bad
    have right : index w < index v := by
      have lt' : j.castSucc < v.1 := by change v.1.val-1 < v.1.val; omega
      simpa only [Prod.mk.eta] using (order _ _ v.2).mpr lt'
    have le : B.key u ≤ B.key w := by
      rcases lt_or_eq_of_le left with e | e
      · exact B.mono _ _ e
      · exact le_of_eq (congrArg B.key (inj e))
    have same : B.key w = B.key v := le_antisymm (B.mono _ _ right) (eq ▸ le)
    exact ⟨j,succ,(B.same _ _ same).2.mpr hv.1⟩
  have unique : Set.InjOn B.key (heads M) := by
    intro u hu v hv eq
    rcases lt_trichotomy (index u) (index v) with lt | e | gt
    · exact (compare u v hv eq lt).elim
    · exact inj e
    · exact (compare v u hu eq.symm gt).elim
  refine ⟨unique,?_⟩
  have le := Fintype.card_le_of_injective (fun i : heads M ↦ B.key i.val)
    (fun i j eq ↦ Subtype.ext (unique i.property j.property eq))
  simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.card_fin] using le

end GroupOptimization.GeneralDeltaIP.Mates
