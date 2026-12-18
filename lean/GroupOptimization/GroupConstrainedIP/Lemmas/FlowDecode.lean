import GroupOptimization.GroupConstrainedIP.Lemmas.FlowAccounting
import GroupOptimization.GroupConstrainedIP.Lemmas.FlowReserve

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Decoding

open Graphic GainGraphs NetworkOpt Finset Ports
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k f m : ℕ} {P : TableGraph G n e k}
  {a : ℚ} {I : Finset (Fin k)} {D : PricedGraph G n f} {H : AddSubgroup G}

private lemma count_one (S : Finset (Fin f)) (g : Fin f → Fin 3)
    (h : Set.InjOn g (S : Set (Fin f))) (v : Fin 3) :
    let c := ∑ i ∈ S, if g i = v then (1 : ℤ) else 0
    0 ≤ c ∧ c ≤ 1 := by
  have le : (S.filter fun i ↦ g i = v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi',hi⟩ := mem_filter.mp hi
    obtain ⟨hj',hj⟩ := mem_filter.mp hj
    exact h hi' hj' (hi.trans hj.symm)
  simp [le]

namespace Origins

variable (O : Origins P a I D) (C : CyclePacking D.D)

omit [AddCommGroup G] [Fintype G] in
theorem cappedTrace (j : Fin k) (v : Fin 3) : ((O.trace C j) v).natAbs ≤ 1 := by
  have hs := count_one _ _ (O.sources C j) v
  have ht := count_one _ _ (O.sinks C j) v
  simp only [trace,Finset.sum_apply,Turn.q,unitNet,sum_sub_distrib]
  dsimp only at hs ht
  omega

theorem compress (cap : Capped P m) (res : Reserve P a I H m) (ha : 0 < a) (j : Fin k) :
    ∃ h c, (P.table j).offers (O.trace C j) h c ∧ O.gains C j - h ∈ H ∧
      c ≤ O.fees C j ∧ (j ∈ I → h = 0 ∧ c = 0 ∧ O.trace C j = 0) := by
  obtain ⟨R,hr,_,_,off⟩ := cap
  obtain ⟨hg,hm,hv,_,_,_,_,_,hz,_⟩ := hr
  have zero : (P.table j).offers 0 0 0 :=
    (off j _ _ _).mpr ⟨(hz j).1,fun _ ↦ by simp⟩
  by_cases hj : j ∈ I
  · have he : O.picked C j = ∅ := eq_empty_iff_forall_notMem.mpr
      fun i hi ↦ (O.stepData (mem_filter.mp hi).2).1 hj
    exact ⟨0,0,by simpa [trace,gains,fees,he] using zero⟩
  have nonneg : ∀ ⦃q h c⦄, (R.table j).offers q h c → 0 ≤ c := by
    rintro q h c ⟨i,he⟩
    simpa [he] using (hz j).2 i
  have out : ∀ ⦃h c⦄, (R.table j).offers 0 h c → c < 3*a → h ∈ H :=
    fun _ _ h hc ↦ res.outside hj ((off _ _ _ _).mpr ⟨h,fun _ ↦ by simp⟩) hc
  obtain ⟨h,c,hq,hh,hc⟩ := Turn.compress (hv.2 j) (hz j).1 nonneg out ha
    (fun i hi ↦ ((off j _ _ _).mp (O.stepData (mem_filter.mp hi).2).2.1).1)
    (fun i hi ↦ (O.stepData (mem_filter.mp hi).2).2.2.1) (O.sources C j) (O.sinks C j)
  refine ⟨h,c,(off _ _ _ _).mpr ⟨hq,fun v ↦ ?_⟩,hh,hc,fun h ↦ (hj h).elim⟩
  exact (O.cappedTrace C j v).trans (by omega)

theorem decode (cap : Capped P m) (res : Reserve P a I H m) (ha : 0 < a)
    (hz : C.totalGain - P.target ∈ H) (hgraph : Origins P a I D) :
    ∃ X, ResidualFlow P X ∧ totalLabel P X = P.target ∧
      P.cost X ≤ ((Toll.uses C).map D.price.val).sum + 3*m*a := by
  let B := hgraph
  choose h c hq hh hc hr using B.compress C cap res ha
  have hsum : ∑ j, (B.gains C j - h j) ∈ H := H.sum_mem (fun j _ ↦ hh j)
  have hd : P.target - (IP.evaluate P.D.gain (B.flow C) + ∑ j, h j) ∈ H := by
    rw [sum_sub_distrib] at hsum
    rw [← B.total C] at hz
    convert H.sub_mem hsum hz using 1
    abel
  obtain ⟨u,b,hb,he,hp⟩ := res.bring _ hd
  let X : TableAssignment G e k := ⟨B.flow C,B.trace C,
    fun j ↦ h j + if j ∈ I then u j else 0,
    fun j ↦ c j + if j ∈ I then b j else 0⟩
  obtain ⟨R,hr',⟨_,_,hl,_,_⟩,hu,_⟩ := cap
  have hi : 0 ≤ P.hi := fun i ↦ by
    rw [hu, cappedUpper]
    exact le_min (hr'.2.2.2.2.2.1 i) (by simp)
  refine ⟨X,⟨⟨rfl,B.balance C⟩,?_,fun i ↦ (B.bounds C hi i).2,?_⟩,?_,?_⟩
  · rw [hl,hr'.2.2.2.2.1]
    exact fun i ↦ (B.bounds C hi i).1
  · intro j
    by_cases hj : j ∈ I
    · obtain ⟨h₁,h₂,h₃⟩ := hr j hj
      simpa [X,hj,h₁,h₂,h₃] using hb j hj
    · simpa [X,hj] using hq j
  · simp [totalLabel,X,sum_add_distrib,he,← add_assoc]
  · simp only [TableGraph.cost,X,sum_add_distrib,← B.value C,← add_assoc]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    exact add_le_add (add_le_add le_rfl (sum_le_sum fun j _ ↦ hc j)) hp

end Origins

theorem packing {κ : ℕ} {z : ℚ} (data : TestData P m κ z I H D) (C : CyclePacking D.D)
    (hz : C.totalGain - P.target ∈ H) :
    ∃ X, ResidualFlow P X ∧ totalLabel P X = P.target ∧
      P.cost X ≤ ((Toll.uses C).map D.price.val).sum + 3*m*(z / α m κ) := by
  obtain ⟨cap,_,⟨c,hc,_,i,_,rfl⟩,hr,hg⟩ := data
  have ha : 0 < 2^i*c / α m κ := by unfold α; positivity
  obtain ⟨O⟩ := origins hg
  apply Origins.decode C cap _ ha hz O
  obtain ⟨R,hR,_,_,off⟩ := cap
  exact reserve hr ha hR.2.1 fun j ↦ (off j _ _ _).mpr
    ⟨(hR.2.2.2.2.2.2.2.2.1 j).1,fun _ ↦ by simp⟩

end GroupOptimization.GroupConstrainedIP.Decoding
