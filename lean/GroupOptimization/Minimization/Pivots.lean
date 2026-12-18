import GroupOptimization.Minimization.Distances

/-!
# Deterministic pivot selection

The tests for a pivot use only the padded active slots. A successful triple is
certified as a SchrijverSFM pivot. The greatest-index rule resolves any remaining ties
among valid triples without relying on a choice operation.
-/

namespace GroupOptimization.GroupSFM

open Machine SchrijverSFM
open scoped Classical
open private exists_pivot from GroupOptimization.Algorithms.SubmodularMin

namespace Schrijver

variable {n : ℕ}

/-- Source vertex, target vertex and selected active slot. -/
structure Triple (n : ℕ) where
  s : Fin n
  t : Fin n
  i : Fin (n+1)

variable {R : Fin n → Fin n → Fin (n+1) → Prop}

noncomputable def triple (h : ∃ s t i, R s t i) : Triple n :=
  ⟨pick h, pick (pick_spec h), pick (pick_spec (pick_spec h))⟩

theorem triple_spec (h : ∃ s t i, R s t i) :
    R (triple h).s (triple h).t (triple h).i :=
  pick_spec (pick_spec (pick_spec h))

def Target (x : Fin n → ℚ) (d : Fin n → ℕ) (t : Fin n) : Prop :=
  x t < 0 ∧ d t < n ∧
    ∀ v, x v < 0 → d v < n → d v < d t ∨ (d v = d t ∧ v ≤ t)

def Predecessor (P : State n) (d : Fin n → ℕ) (s t : Fin n) : Prop :=
  Arc P.mix s t ∧ d s + 1 = d t ∧
    ∀ u, Arc P.mix u t → d u + 1 = d t → u ≤ s

def Longest (P : State n) (s t : Fin n) (i : Fin (n+1)) : Prop :=
  P.wt i ≠ 0 ∧ P.ord i s < P.ord i t ∧
    ∀ j, P.wt j ≠ 0 → (interval (P.ord j) s t).card ≤ (interval (P.ord i) s t).card

def Test (P : State n) (f : ValueFunction n) (s t : Fin n) (i : Fin (n+1)) : Prop :=
  Target (point f P.mix) (distance f P.mix) t ∧
    Predecessor P (distance f P.mix) s t ∧ Longest P s t i

variable {P : State n} {f : ValueFunction n}

theorem test_iff (hp : P.Valid) (s t : Fin n) (i : Fin (n+1)) :
    Test P f s t i ↔ Pivot f P.mix s t (P.ord i) ∧ P.wt i ≠ 0 := by
  constructor
  · rintro ⟨⟨a,b,c⟩, ⟨d,e,h⟩, hi, lt, longest⟩
    refine ⟨⟨a,b,c,d,e,h,(Pack.support hp.nonneg _).mpr ⟨i,hi,rfl⟩,lt,?_⟩, hi⟩
    intro o ho
    obtain ⟨j, hj, rfl⟩ := (Pack.support hp.nonneg _).mp ho
    exact longest j hj
  · rintro ⟨⟨a,b,c,d,e,h,_,lt,longest⟩, hi⟩
    exact ⟨⟨a,b,c⟩, ⟨d,e,h⟩, hi, lt, fun j hj ↦
      longest _ ((Pack.support hp.nonneg _).mpr ⟨j,hj,rfl⟩)⟩

theorem pivot_exists (hp : P.Valid) (hn : ¬ Terminal f P.mix) : ∃ s t i, Test P f s t i := by
  obtain ⟨s,t,o,h⟩ := exists_pivot hn
  obtain ⟨i, hi, rfl⟩ := (Pack.support hp.nonneg o).mp h.2.2.2.2.2.2.1
  exact ⟨s,t,i,(test_iff hp _ _ _).mpr ⟨h, hi⟩⟩

end Schrijver

namespace Machine

open Schrijver

def Value.triple {n} (v : Triple n) := pair (.idx v.s.val) (.pair (.idx v.t.val) (.idx v.i.val))

universe w

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ}

theorem Run.triple {R : ∀ u, Fin (n u) → Fin (n u) → Fin (n u + 1) → Prop}
    (hn : SP E (fun u ↦ .idx (n u))) (ex : ∀ u, ∃ s t j, R u s t j)
    (test : ∀ {Ω' : Type w} {D : Env Ω'} {π : Ω' → Ω}, Lift D E π →
      ∀ {s t : ∀ i, Fin (n (π i))} {j : ∀ i, Fin (n (π i) + 1)},
      SP D (fun i ↦ .idx (s i).val) → SP D (fun i ↦ .idx (t i).val) →
      SP D (fun i ↦ .idx (j i).val) →
      SP D (fun i ↦ .bit (decide (R (π i) (s i) (t i) (j i))))) :
    SP E (fun u ↦ .triple (Schrijver.triple (ex u))) := by
  have hk := hn.add (.one E)
  have hs := hn.selectIndex ex ?_
  swap
  · intro D l hs
    refine (hn.pull l).any (R := fun i t ↦ ∃ j, R i.1 i.2 t j) fun F r ht ↦ ?_
    refine (hk.pull (r.trans l)).any (R := fun i j ↦ R i.1.1 i.1.2 i.2 j) fun H m hj ↦ ?_
    exact test (m.trans (r.trans l)) (hs.pull (m.trans r)) (ht.pull m) hj
  have ht := hn.selectIndex (fun u ↦ pick_spec (ex u)) ?_
  swap
  · intro D l ht
    refine (hk.pull l).any (R := fun i j ↦ R i.1 (pick (ex i.1)) i.2 j) fun F r hj ↦ ?_
    exact test (r.trans l) (hs.pull (r.trans l)) (ht.pull r) hj
  have hj := hk.selectIndex (fun u ↦ pick_spec (pick_spec (ex u))) fun _ l hj ↦
    test l (hs.pull l) (ht.pull l) hj
  exact hs.both (ht.both hj)

end Machine

end GroupOptimization.GroupSFM
