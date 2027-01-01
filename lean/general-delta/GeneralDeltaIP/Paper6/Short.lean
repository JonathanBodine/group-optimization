import GeneralDeltaChallenges.Paper6Short
import GroupOptimization.Graphic.RationalWalks

/-! # Short internal arcs of an emitted piece

Join a path out from the center and one back, with or without the
arc under test. The strict length bound is essential for this test.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open GainGraphs Finset
open scoped Classical

variable {n e : ℕ} {G : Type} [AddCommGroup G]
  {D : GainMultidigraph (Fin n) (Fin e) G} {w : Fin e → ℚ}

omit [AddCommGroup G] in
private theorem restore {x y : Fin n} {L : List (Fin e)}
    (h : Follows (forgetGains D) x L y) : Follows D x L y := by
  induction L generalizing x with
  | nil => exact h
  | cons a L ih => exact ⟨h.1,ih h.2⟩

private theorem subcost (hw : 0 ≤ w) {L M : List (Fin e)} (h : L.Sublist M) :
    (L.map w).sum ≤ (M.map w).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [List.map_cons,List.sum_cons]
    exact ih.trans (le_add_of_nonneg_left (hw a))
  | cons_cons a _ ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact add_le_add le_rfl ih

private theorem closed_zero (hw : 0 ≤ w) (bound : CycleBound D w)
    {x : Fin n} {L : List (Fin e)} (h : Follows D x L x) (cheap : (L.map w).sum < 1) :
    (L.map D.gain).sum = 0 := by
  by_contra nz
  have out : RationalWalks.Outside D ⊥ L := ⟨⟨x,h⟩,by simpa using nz⟩
  obtain ⟨C,_,hg,sub⟩ := RationalWalks.extract_correct out
  exact cheap.not_ge ((bound C (by simpa using hg)).trans (subcost hw sub))

theorem shortPotentials : ShortPotentials := by
  intro n e G _ D w A hw bound radius
  obtain ⟨x,_,routes⟩ := radius
  have paths (v : A) : ∃ p q : List (Fin e),
      Follows D x p v ∧ Follows D v q x ∧
      (p.map w).sum ≤ 1/4 ∧ (q.map w).sum ≤ 1/4 := by
    obtain ⟨p,q,ps,pf,qs,qf,pl,ql⟩ := routes v v.property
    exact ⟨p.arcs,q.arcs,restore (ps ▸ pf ▸ p.follows),restore (qs ▸ qf ▸ q.follows),pl,ql⟩
  choose p q cert using paths
  refine ⟨fun v ↦ if h : v ∈ A then ((p ⟨v,h⟩).map D.gain).sum else 0,?_⟩
  intro j ht hh hj
  simp only [dite_eq_left hh,dite_eq_left ht]
  let a : A := ⟨D.tail j,ht⟩
  let b : A := ⟨D.head j,hh⟩
  obtain ⟨pa,_,la,_⟩ := cert a
  obtain ⟨pb,qb,lb,lq⟩ := cert b
  have first := closed_zero hw bound (L := p a ++ j :: q b)
    ((follows_append ..).mpr ⟨_,pa,⟨rfl,qb⟩⟩) (by
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      linarith)
  have second := closed_zero hw bound (L := p b ++ q b)
    ((follows_append ..).mpr ⟨_,pb,qb⟩) (by
      simp only [List.map_append,List.sum_append]
      linarith)
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at first second
  exact eq_sub_iff_add_eq.mpr (add_right_cancel
    (show _ + ((q b).map D.gain).sum = _ from by rw [second,add_comm (D.gain j),add_assoc,first]))

namespace Parallel

/-- A zero-length digon and a parallel unit-length arc of gain one. -/
def graph : GainMultidigraph (Fin 2) (Fin 3) (ZMod 2) :=
  ⟨⟨![0,1,0],![1,0,1]⟩, ![0,0,1]⟩

def len : Fin 3 → ℚ := ![0,0,1]

theorem costs (L : List (Fin 3)) : 0 ≤ (L.map len).sum ∧
    ((L.map len).sum < 1 → (L.map graph.gain).sum = 0) := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons,List.sum_cons]
    fin_cases j
    · change 0 ≤ 0 + _ ∧ (0 + _ < 1 → (0 : ZMod 2) + _ = 0)
      simpa only [zero_add] using ih
    · change 0 ≤ 0 + _ ∧ (0 + _ < 1 → (0 : ZMod 2) + _ = 0)
      simpa only [zero_add] using ih
    · change 0 ≤ 1 + _ ∧ (1 + _ < 1 → _)
      constructor
      · linarith [ih.1]
      intro h
      linarith [ih.1]

end Parallel

open Parallel in
theorem unrestrictedFails : UnrestrictedFails := by
  refine ⟨graph,len,by decide,?_,?_,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num [len]
  · intro C nz
    exact le_of_not_gt fun h ↦ nz ((costs C.arcs).2 h)
  · refine ⟨0,mem_univ _,?_⟩
    intro v _
    fin_cases v
    · exact ⟨⟨0,0,[],rfl⟩,⟨0,0,[],rfl⟩,rfl,rfl,rfl,rfl,by norm_num,by norm_num⟩
    · exact ⟨⟨0,1,[0],⟨rfl,rfl⟩⟩,⟨1,0,[1],⟨rfl,rfl⟩⟩,rfl,rfl,rfl,rfl,
        by norm_num [len],by norm_num [len]⟩
  · rintro ⟨p,h⟩
    have a : (0 : ZMod 2) = p 1 - p 0 := h 0 (mem_univ _) (mem_univ _) trivial
    have b : (1 : ZMod 2) = p 1 - p 0 := h 2 (mem_univ _) (mem_univ _) trivial
    exact one_ne_zero (b.trans a.symm)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders
