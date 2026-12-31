import GeneralDeltaIP.CliqueDoubledCycle.Pin
import GeneralDeltaIP.SignedNormalize.Basic

/-! # Uniform gains along a cycle of doubled and connecting edges -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Function Relations
open scoped Classical

theorem doubleToCycle : DoubleToCycle := by
  intro k m pos even
  let W := Bits (Fin k)
  obtain ⟨n,select⟩ :=
    Signed.Normalizing.select (W × W × W × W × W) (Fin m ⊕ Fin 3)
  refine ⟨n,?_,?_⟩
  · obtain ⟨A,_⟩ := select (fun _ _ ↦ 0)
    have le := Fintype.card_le_of_injective A A.injective
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at le
    omega
  intro E _ U doubled
  obtain ⟨h,list,distinct⟩ := doubled
  let color (i j : Fin n) :=
    (h (.inl (i,i)),h (.inr i),h (.inl (j,j)),h (.inl (i,j)),h (.inl (j,i)))
  obtain ⟨l,r,⟨a,d,b,c,e⟩,dis,same⟩ := select color
  let A : Fin m ↪ Fin n := ⟨fun i ↦ l (.inl i),l.injective.comp Sum.inl_injective⟩
  let B : Fin m ↪ Fin n := ⟨fun i ↦ r (.inl i),r.injective.comp Sum.inl_injective⟩
  have values (i j : Fin m) :
      h (.inl (A i,A i)) = a ∧ h (.inr (A i)) = d ∧ h (.inl (B j,B j)) = b ∧
      h (.inl (A i,B j)) = c ∧ h (.inl (B j,A i)) = e := by
    simpa only [color,Prod.mk.injEq] using! same (.inl i) (.inl j)
  have ne : a ≠ d := by
    let i : Fin m := ⟨0,pos⟩
    rw [← (values i i).1,← (values i i).2.1]
    exact distinct _
  exact Doubling.pin pos even A B (fun i j ↦ dis (.inl i) (.inl j)) list a d b c e ne
    (fun i ↦ (values i i).1) (fun i ↦ (values i i).2.1) (fun i ↦ (values i i).2.2.1)
    (fun i j ↦ (values i j).2.2.2.1) (fun i j ↦ (values i j).2.2.2.2)

end GroupOptimization.GeneralDeltaIP.Clique
