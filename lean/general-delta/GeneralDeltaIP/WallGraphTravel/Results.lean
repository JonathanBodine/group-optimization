import GeneralDeltaChallenges.WallGraphPaths

/-! # Simple walks in a tied vertex set -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Relations Function
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {S : Set V} {x u v : V}

private def Reach (a b : M → V) (X : Set M) (S : Set V) (x u : V) :=
  ∃ (n : ℕ) (p : Fin (n+1) → V),
    Walk a b X p ∧ p 0 = x ∧ p (Fin.last n) = u ∧ Set.range p ⊆ S

private theorem advance (path : Reach a b X S x u) (hv : v ∈ S)
    (adj : Adj a b X u v) : Reach a b X S x v := by
  obtain ⟨n,p,⟨inj,edges⟩,first,rfl,sub⟩ := path
  by_cases visited : v ∈ Set.range p
  · obtain ⟨j,rfl⟩ := visited
    let q := fun i : Fin (j.val+1) ↦ (⟨i.val,by omega⟩ : Fin (n+1))
    have mono : Injective q := fun _ _ eq ↦ Fin.ext (congrArg (fun i : Fin (n+1) ↦ i.val) eq)
    refine ⟨j.val,p ∘ q,⟨inj.comp mono,?_⟩,first,rfl,?_⟩
    · exact fun k ↦ edges ⟨k.val,by omega⟩
    rintro _ ⟨k,rfl⟩
    exact sub ⟨q k,rfl⟩
  let q : Fin (n+1+1) → V := Fin.snoc p v
  have old (k : Fin (n+1)) : q k.castSucc = p k := Fin.snoc_castSucc ..
  have last : q (Fin.last (n+1)) = v := Fin.snoc_last ..
  refine ⟨n+1,q,⟨?_,?_⟩,(old 0).trans first,last,?_⟩
  · intro i j eq
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j => exact (visited ⟨j,(old j).symm.trans (eq.symm.trans last)⟩).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact (visited ⟨i,(old i).symm.trans (eq.trans last)⟩).elim
      | cast j => exact congrArg Fin.castSucc (inj ((old i).symm.trans (eq.trans (old j))))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      change Adj a b X (q (Fin.last n).castSucc) (q (Fin.last (n+1)))
      rwa [old,last]
    | cast i =>
      change Adj a b X (q i.castSucc.castSucc) (q i.succ.castSucc)
      rw [old,old]
      exact edges i
  rintro _ ⟨i,rfl⟩
  cases i using Fin.lastCases with
  | last => rwa [last]
  | cast i => exact sub ⟨i,(old i).symm⟩

theorem travel : Travel := by
  intro M V a b X S tied x hx y hy
  have here : Reach a b X S x x := by
    refine ⟨0,fun _ ↦ x,⟨fun _ _ _ ↦ by omega,fun i ↦ Fin.elim0 i⟩,rfl,rfl,?_⟩
    rintro _ ⟨_,rfl⟩
    exact hx
  let w : Bits V := fun u ↦ if Reach a b X S x u then 1 else 0
  have constant (u) (hu : u ∈ S) (v) (hv : v ∈ S) (adj : Adj a b X u v) : w u = w v := by
    have rev : Adj a b X v u := by
      obtain ⟨e,he,h⟩ := adj
      exact ⟨e,he,h.symm⟩
    have iff : Reach a b X S x u ↔ Reach a b X S x v :=
      ⟨fun path ↦ advance path hv adj,fun path ↦ advance path hu rev⟩
    simp only [w,iff]
  have same := tied w constant x hx y hy
  by_contra miss
  change ¬ Reach a b X S x y at miss
  simp [w,here,miss] at same

theorem traceWalk : Trace := by
  intro M V a b X n p walk i j _ w step
  have same (k : Fin (n+1)) (hk : k ∈ Set.Icc i j) : w (p i) = w (p k) := by
    induction k using Fin.induction with
    | zero => rw [show i = 0 from le_antisymm hk.1 (Fin.zero_le _)]
    | succ k ih =>
      by_cases eq : i = k.succ
      · rw [eq]
      have prev : k.castSucc ∈ Set.Icc i j := by
        obtain ⟨lo,hi⟩ := hk
        have succ := Fin.val_succ k
        have cast := Fin.val_castSucc k
        exact ⟨by omega,by omega⟩
      exact (ih prev).trans (step _ ⟨_,prev,rfl⟩ _ ⟨_,hk,rfl⟩ (walk.2 k))
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact (same u hu).symm.trans (same v hv)

end GroupOptimization.GeneralDeltaIP.WallGraph
