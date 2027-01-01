import GeneralDeltaIP.Paper6.ArityPlan

/-! # No change of physical columns and no private anchor rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Draw
open Input (physical anchor)
namespace Plan

variable {k v : ℕ} {e : Labels m n ≃ Fin k} (R : Plan B e v)

abbrev width (i : Fin n) : ℕ := (R.S (e (physical m i))).card

def label (i : Fin n) (j : Fin (R.width i)) : Fin n := (R.inside i j).choose

theorem location (i : Fin n) (j : Fin (R.width i)) :
    Shore.label R.S (e (physical m i)) j = e (physical m (R.label i j)) :=
  (R.inside i j).choose_spec

theorem partition : Bijective (fun t : Σ i, Fin (R.width i) ↦ R.label t.1 t.2) := by
  constructor
  · rintro ⟨i,j⟩ ⟨a,b⟩ eq
    change R.label i j = R.label a b at eq
    have hj := Shore.label_mem R.S (e (physical m i)) j
    have hb := Shore.label_mem R.S (e (physical m a)) b
    rw [R.location,eq] at hj
    rw [R.location] at hb
    have ia : i = a := Sum.inl.inj (e.injective ((R.result.partition _).unique hj hb))
    subst a
    have same : Shore.label R.S (e (physical m i)) j =
        Shore.label R.S (e (physical m i)) b := by rw [R.location,R.location,eq]
    have jb : j = b := ((R.S (e (physical m i))).orderEmbOfFin rfl).injective same
    subst b
    rfl
  intro j
  obtain ⟨b,hb,_⟩ := R.result.partition (e (physical m j))
  obtain ⟨i,rfl⟩ := e.surjective b
  cases i with
  | inl i =>
    obtain ⟨a,ha⟩ := Shore.label_surj R.S (e (physical m i)) _ hb
    refine ⟨⟨i,a⟩,?_⟩
    exact Sum.inl.inj (e.injective ((R.location i a).symm.trans ha))
  | inr i =>
    change e (physical m j) ∈ R.S (e (anchor n i)) at hb
    rw [R.singleton,mem_singleton] at hb
    exact False.elim (Sum.inl_ne_inr (e.injective hb))

theorem anchor_off (b : Link m) :
    Cap.rowSpace (R.D (e (anchor n b))).T = ⊥ := by
  let X := R.S (e (anchor n b))
  have back : Input.back e X = {anchor n b} := by
    ext i
    simp [Input.back,X,R.singleton]
  change spanRows ℚ _ = _
  rw [(R.result.valid _).2.1,← Submodule.finrank_eq_zero,
    ← finrank_modTwo,R.ready.bits]
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,off,rfl⟩ := mem_sectionSpace.mp hy
  have sub : support x ⊆ {anchor n b} := by
    rw [← back]
    exact fun i hi ↦ by_contra fun other ↦ hi (congrFun off ⟨i,other⟩)
  have one : One (Set.range (anchor n)) (support x) :=
    fun _ h _ h' ↦ (Set.mem_singleton_iff.mp (sub h.2)).trans
      (Set.mem_singleton_iff.mp (sub h'.2)).symm
  have zero : x = 0 := by
    ext i
    by_contra ne
    have eq : i = anchor n b := sub ne
    exact ne ((B.complete R.large).redundant x hx one i ⟨b,eq.symm⟩)
  simp [zero]

end Plan

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
