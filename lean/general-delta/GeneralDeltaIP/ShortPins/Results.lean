import GeneralDeltaChallenges.WireContraction
import GeneralDeltaIP.Mirror.Packing

/-!
# Lowering the packing bound by pinning a short walk

Record one coordinate per step of a walk from a literal to its
opposite. Every quotient killing those coordinates collapses the
entire walk into a fixed point. The discarded vertices therefore
contain a negative walk, including in the case of a single loop.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

namespace Wiring

variable {V U : Type} [Fintype V] {N k : ℕ} {D : Wiring V N} {u v : V}

omit [Fintype V] in
private theorem witness (edge : D.graph.adj u v) :
    ∃ i : Fin N, ∀ {U : Type} (F : Finset (Fin N))
      (E : Wiring U F.card) (π : V → U), D.QuotientMap F E π → i ∉ F → π u = π v := by
  have aux {x y} (a : D.Arc x y) :
      ∃ i : Fin N, ∀ {U : Type} (F : Finset (Fin N))
        (E : Wiring U F.card) (π : V → U), D.QuotientMap F E π → i ∉ F → π x = π y := by
    obtain ⟨_,_,i,e⟩ := a
    refine ⟨i,?_⟩
    intro U F E π f miss
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact f.pin i miss
    rw [f.rev,f.rev,f.pin i miss]
  rcases edge with e|e
  · exact aux e
  obtain ⟨i,h⟩ := aux e
  exact ⟨i,fun F E π f miss ↦ (h F E π f miss).symm⟩

private theorem collapse (p : D.graph.Walk univ k u v) :
    ∃ S : Finset (Fin N), S.card ≤ k ∧ ∀ {U : Type} (F : Finset (Fin N))
      (E : Wiring U F.card) (π : V → U), D.QuotientMap F E π → Disjoint S F →
      π u = π v ∧ (E.rev (π u) = π u →
        D.graph.Walk (univ \ E.graph.survives π) k u v) := by
  induction p with
  | here hv =>
    refine ⟨∅,by simp,?_⟩
    intro U F E π f dis
    exact ⟨rfl, fun eq ↦ .here (mem_sdiff.mpr ⟨hv,fun hm ↦ (mem_filter.mp hm).2 eq⟩)⟩
  | @step k x y z hx e tail ih =>
    obtain ⟨S,size,hit⟩ := ih
    obtain ⟨i,mark⟩ := witness e
    refine ⟨insert i S,(card_insert_le _ _).trans (Nat.succ_le_succ size),?_⟩
    intro U F E π f dis
    obtain ⟨hi,rest⟩ := disjoint_insert_left.mp dis
    obtain ⟨eq,walk⟩ := hit F E π f rest
    have xy := mark F E π f hi
    refine ⟨xy.trans eq,fun fix ↦ .step ?_ e (walk (by rwa [← xy]))⟩
    exact mem_sdiff.mpr ⟨hx,fun hm ↦ (mem_filter.mp hm).2 fix⟩

theorem discarded {F : Finset (Fin N)} {E : Wiring U F.card} {π : V → U}
    (f : D.QuotientMap F E π) : D.graph.Stable (univ \ E.graph.survives π) := by
  intro x hx
  have fix : E.rev (π x) = π x := by
    by_contra ne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,ne⟩)
  refine mem_sdiff.mpr ⟨mem_univ _,fun hm ↦ (mem_filter.mp hm).2 ?_⟩
  change E.rev (π (D.rev x)) = π (D.rev x)
  rw [f.rev,fix,fix]

end Wiring

theorem shortPins : ShortPins := by
  rintro V _ N K D ⟨v,nv,k,le,path⟩
  obtain ⟨S,size,kill⟩ := Wiring.collapse path
  refine ⟨S,size.trans le,?_⟩
  intro U F E π f dis q pack
  obtain ⟨eq,walk⟩ := kill F E π f dis
  have bad : D.graph.Bad (univ \ E.graph.survives π) :=
    ⟨k,v,nv,k,le_rfl,walk ((f.rev v).symm.trans eq.symm)⟩
  have low := pack.sdiff (subset_univ _) (Wiring.discarded f) bad
  exact low.mono (by intro i hi; simp [hi])

end GroupOptimization.GeneralDeltaIP.Gain
