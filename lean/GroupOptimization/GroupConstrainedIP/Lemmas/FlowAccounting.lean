import GroupOptimization.GroupConstrainedIP.Lemmas.FlowCompression

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Decoding

open Finset Graphic GainGraphs NetworkOpt Ports ResiduePatterns Packed
open scoped Classical

variable {G : Type} {n e k f : ℕ} {P : TableGraph G n e k}
  {a : ℚ} {I : Finset (Fin k)} {D : PricedGraph G n f}

/-- An origin for each test arc. Vertex disjointness makes any choices of
origins consistent, even if the test graph has parallel copies. -/
structure Origins (P : TableGraph G n e k) (a : ℚ) (I : Finset (Fin k))
    (D : PricedGraph G n f) where
  base : Fin f → Option (Fin e)
  step : Fin f → Option (Fin k)
  turn : Fin f → Turn G
  spec : ∀ i, (∃ r, base i = some r ∧ step i = none ∧ 0 < P.hi r ∧
      testArc D i = testArc P.toPricedGraph r) ∨
    ∃ j, base i = none ∧ step i = some j ∧ j ∉ I ∧
      (P.table j).offers (turn i).q (turn i).h (turn i).c ∧ (turn i).c < a ∧
      testArc D i = ⟨P.terminals j (turn i).src, P.terminals j (turn i).dst,
        (turn i).h, (turn i).c⟩

variable [AddCommGroup G]

theorem origins (h : TestGraph P a I D) : Nonempty (Origins P a I D) := by
  have find (i : Fin f) : ∃ (b : Option (Fin e)) (s : Option (Fin k)) (t : Turn G),
      (∃ r, b = some r ∧ s = none ∧ 0 < P.hi r ∧ testArc D i = testArc P.toPricedGraph r) ∨
      ∃ j, b = none ∧ s = some j ∧ j ∉ I ∧
      (P.table j).offers t.q t.h t.c ∧ t.c < a ∧
      testArc D i = ⟨P.terminals j t.src, P.terminals j t.dst, t.h, t.c⟩ := by
    have hm : testArc D i ∈ univ.val.map (testArc D) :=
      Multiset.mem_map.mpr ⟨i, mem_val.mpr (mem_univ _), rfl⟩
    unfold TestGraph at h
    rw [h] at hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · obtain ⟨r,hr,eq⟩ := Multiset.mem_map.mp hm
      exact ⟨some r,none,Turn.blank,.inl ⟨r,rfl,rfl,(mem_filter.mp (mem_val.mp hr)).2,eq.symm⟩⟩
    · obtain ⟨j,hj,hm⟩ := Multiset.mem_bind.mp hm
      obtain ⟨r,_,hm⟩ := Multiset.mem_bind.mp hm
      obtain ⟨⟨x,y⟩,hxy,eq⟩ := Multiset.mem_map.mp hm
      obtain ⟨_,hc,_,ht⟩ := mem_filter.mp (mem_val.mp hxy)
      let w := (P.table j).row r
      refine ⟨none,some j,⟨x,y,w.h,w.c⟩,.inr ⟨j,rfl,rfl,mem_compl.mp (mem_val.mp hj),
        ⟨r,?_⟩,hc,eq.symm⟩⟩
      change w = ⟨transfer x y,w.h,w.c⟩
      rw [← show w.q = transfer x y from ht]
  choose b s t spec using find
  exact ⟨⟨b,s,t,spec⟩⟩

namespace Origins

variable (O : Origins P a I D) (C : CyclePacking D.D)

omit [AddCommGroup G] in
theorem baseData {i r} (h : O.base i = some r) :
    0 < P.hi r ∧ D.D.tail i = P.D.tail r := by
  rcases O.spec i with ⟨r',hr,_,hp,he⟩ | ⟨_,hn,_⟩
  · obtain rfl := Option.some.inj (hr.symm.trans h)
    exact ⟨hp,congrArg TestArc.tail he⟩
  · simp [hn] at h

omit [AddCommGroup G] in
theorem stepData {i j} (h : O.step i = some j) :
    j ∉ I ∧ (P.table j).offers (O.turn i).q (O.turn i).h (O.turn i).c ∧
    (O.turn i).c < a ∧ D.D.tail i = P.terminals j (O.turn i).src ∧
    D.D.head i = P.terminals j (O.turn i).dst := by
  rcases O.spec i with ⟨_,_,hn,_⟩ | ⟨j',_,hj,hn,ho,hc,he⟩
  · simp [hn] at h
  · obtain rfl := Option.some.inj (hj.symm.trans h)
    exact ⟨hn,ho,hc,congrArg TestArc.tail he,congrArg TestArc.head he⟩

def flow (r : Fin e) : ℤ := ∑ i ∈ selected C, if O.base i = some r then 1 else 0

def picked (j : Fin k) := (selected C).filter fun i ↦ O.step i = some j

omit [AddCommGroup G] in
theorem bounds (h : 0 ≤ P.hi) (r : Fin e) : 0 ≤ O.flow C r ∧ O.flow C r ≤ P.hi r := by
  unfold flow
  rw [← sum_filter]
  rcases ((selected C).filter fun i ↦ O.base i = some r).eq_empty_or_nonempty with eq | ne
  · simpa [eq] using h r
  obtain ⟨i,hi⟩ := ne
  obtain ⟨hi',hb⟩ := mem_filter.mp hi
  have one : (selected C).filter (fun i ↦ O.base i = some r) = {i} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hi,fun j hj ↦ ?_⟩
    obtain ⟨hj',hb'⟩ := mem_filter.mp hj
    exact tails C hj' hi' ((O.baseData hb').2.trans (O.baseData hb).2.symm)
  rw [one,sum_singleton]
  exact ⟨by decide,(O.baseData hb).1⟩

omit [AddCommGroup G] in
theorem sources (j : Fin k) :
    Set.InjOn (fun i ↦ (O.turn i).src) (O.picked C j : Set (Fin f)) := by
  intro i hi r hr he
  dsimp only at he
  obtain ⟨hi',hs⟩ := mem_filter.mp hi
  obtain ⟨hr',ht⟩ := mem_filter.mp hr
  apply tails C hi' hr'
  change D.D.tail i = D.D.tail r
  rw [(O.stepData hs).2.2.2.1,(O.stepData ht).2.2.2.1,he]

omit [AddCommGroup G] in
theorem sinks (j : Fin k) :
    Set.InjOn (fun i ↦ (O.turn i).dst) (O.picked C j : Set (Fin f)) := by
  intro i hi r hr he
  dsimp only at he
  obtain ⟨hi',hs⟩ := mem_filter.mp hi
  obtain ⟨hr',ht⟩ := mem_filter.mp hr
  apply heads C hi' hr'
  change D.D.head i = D.D.head r
  rw [(O.stepData hs).2.2.2.2,(O.stepData ht).2.2.2.2,he]

omit [AddCommGroup G] in
theorem account {A : Type} [AddCommGroup A] (g : TestArc G n → A) :
    IP.evaluate (fun r ↦ g (testArc P.toPricedGraph r)) (O.flow C) +
      (∑ j, ∑ i ∈ O.picked C j,
        g ⟨P.terminals j (O.turn i).src, P.terminals j (O.turn i).dst,
          (O.turn i).h, (O.turn i).c⟩) = ∑ i ∈ selected C, g (testArc D i) := by
  simp only [IP.evaluate,flow,Finset.sum_smul,picked,sum_filter]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin k))),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases O.spec i with ⟨r,hr,hj,_,he⟩ | ⟨j,hr,hj,_,_,_,he⟩
  · simp [hr,hj,he,ite_smul]
  · simp [hr,hj,he]

def trace (j : Fin k) := ∑ i ∈ O.picked C j, (O.turn i).q
def gains (j : Fin k) := ∑ i ∈ O.picked C j, (O.turn i).h
def fees (j : Fin k) := ∑ i ∈ O.picked C j, (O.turn i).c

theorem total : IP.evaluate P.D.gain (O.flow C) + ∑ j, O.gains C j = C.totalGain :=
  (O.account C TestArc.label).trans (Packed.labels C)

omit [AddCommGroup G] in
theorem value : IP.evaluate P.price.val (O.flow C) + ∑ j, O.fees C j =
    ((Toll.uses C).map D.price.val).sum :=
  (O.account C TestArc.cost).trans (Packed.unroll C _)

omit [AddCommGroup G] in
theorem balance : FlowBalance P 0 (O.flow C) (O.trace C) := by
  have eq := (O.account C (fun t ↦ unitNet t.tail t.head)).trans (Packed.balance C)
  change boundary P.D.tail P.D.head (O.flow C) +
    ∑ j, send (P.terminals j) (O.trace C j) = 0
  rw [← eq]
  congr 1
  · ext v
    simp [unitNet,boundary_apply,send_apply,IP.evaluate,testArc,zsmul_eq_mul,mul_sub,sum_sub_distrib]
  · simp only [trace,map_sum,Turn.q,FlowCycles.Inventory.send_unitNet]

end Origins
end GroupOptimization.GroupConstrainedIP.Decoding
