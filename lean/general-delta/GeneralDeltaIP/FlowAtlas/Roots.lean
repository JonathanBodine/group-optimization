import GeneralDeltaChallenges.FlowAtlas
import GeneralDeltaIP.FlowRoots.Basic
import GeneralDeltaIP.FarmLP.Numbering

/-! # Enumerating the menu entries that realize unit transfers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

def widths (J : Instance G) (j : Fin J.s) := (J.T j).size

def all (J : Instance G) :=
  (blocks (widths J)).prod ((Numbering.fin 3).prod (.fin 3))

def keep (J : Instance G) := univ.filter fun k : Fin (all J).n ↦
  let z := (all J).e k
  z.2.1 ≠ z.2.2 ∧ J.move z.1.1 z.1.2 = rootKey z.2.1 z.2.2

def row (J : Instance G) (k : Fin (keep J).card) :=
  (all J).e ((keep J).orderEmbOfFin rfl k)

omit [AddCommGroup G] in
theorem row_ok (J : Instance G) (k : Fin (keep J).card) :
    (row J k).2.1 ≠ (row J k).2.2 ∧
    J.move (row J k).1.1 (row J k).1.2 = rootKey (row J k).2.1 (row J k).2.2 :=
  (mem_filter.mp ((keep J).orderEmbOfFin_mem rfl k)).2

theorem realize (h : J.Ready r) (k : Fin (keep J).card) :
    ∃ d : Dart (Fin J.n), J.A (row J k).1.1 (row J k).2.1 = some d.tail ∧
      J.A (row J k).1.1 (row J k).2.2 = some d.head := by
  obtain ⟨ne,eq⟩ := row_ok J k
  have live (a) (ha : rootKey (row J k).2.1 (row J k).2.2 a ≠ 0) :
      ∃ v, J.A (row J k).1.1 a = some v := by
    cases e : J.A (row J k).1.1 a with
    | some v => exact ⟨_,rfl⟩
    | none =>
      rw [← eq] at ha
      exact (ha (sub_eq_zero.mpr ((h.valid.missing _ _ e _).trans
        (h.valid.missing _ _ e _).symm))).elim
  obtain ⟨v,hv⟩ := live (row J k).2.1 (by simp [rootKey,ne])
  obtain ⟨w,hw⟩ := live (row J k).2.2 (by simp [rootKey,ne.symm])
  have d : v.1 ≠ w.1 := by
    intro he
    exact ne (h.valid.separate _ _ _ _ v.2 w.2 hv (by rw [he]; exact hw))
  exact ⟨⟨v,w,d⟩,hv,hw⟩

def roots (h : J.Ready r) : J.Roots (Fin (keep J).card) where
  table k := (row J k).1.1
  item k := (row J k).1.2
  plus k := (row J k).2.1
  minus k := (row J k).2.2
  dart k := (realize h k).choose
  key k := (row_ok J k).2
  atPlus k := (realize h k).choose_spec.1
  atMinus k := (realize h k).choose_spec.2

theorem full (h : J.Ready r) : (roots h).Full := by
  intro i j a b ne eq
  let z := (all J).e.symm (⟨i,j⟩,a,b)
  have mem : z ∈ keep J := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    dsimp only [z]
    rw [Equiv.apply_symm_apply]
    exact ⟨ne,eq⟩
  obtain ⟨k,hk⟩ := ((keep J).range_orderEmbOfFin rfl).ge mem
  have read : row J k = (⟨i,j⟩,a,b) := by
    unfold row
    rw [hk]
    exact Equiv.apply_symm_apply .. 
  refine ⟨k,?_⟩
  exact ⟨congrArg (fun y ↦ y.1.1) read,congrArg (fun y ↦ y.1.2.val) read,
    congrArg (fun y ↦ y.2.1) read,congrArg (fun y ↦ y.2.2) read⟩

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
