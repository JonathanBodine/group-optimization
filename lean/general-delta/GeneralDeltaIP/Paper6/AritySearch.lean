import GeneralDeltaIP.Paper6.ArityJob

/-! # Soundness and completeness of the two searches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {r n : ℕ} {U : Rows E} {K D : Set E} {p q : E → E}
  {C : Chart F r n} {e : E ≃ Fin n} {b : Bool}

def entries (e : E ≃ Fin n) := (List.finRange n).map e.symm

def jobs (C : Chart F r n) (e : E ≃ Fin n) (b : Bool) (p : E → E) : List (Job E n) :=
  let L := entries e
  (L ×ˢ (L ×ˢ (L ×ˢ L))) ×ˢ (reduce C (family e p) (limit b)).val

def search (C : Chart F r n) (e : E ≃ Fin n) (K : Set E) (b : Bool) (q p : E → E) :=
  (jobs C e b p).find? fun j ↦ j.accepts e K b q p

theorem mem_entries (e : E ≃ Fin n) (x : E) : x ∈ entries e :=
  List.mem_map.mpr ⟨e x,by simp,e.symm_apply_apply x⟩

theorem made {j : Job E n} : j ∈ jobs C e b p ↔
    j.2 ∈ (reduce C (family e p) (limit b)).val := by
  rcases j with ⟨⟨x,y,z,a⟩,Q⟩
  simp only [jobs,List.mem_product,mem_entries,true_and]

theorem budgets (std : Standard C) (e : E ≃ Fin n) (p : E → E) (b : Bool) :
    let d := limit b
    let T := reduce C (family e p) d
    (jobs C e b p).length ≤ n^4 * (1 + 2*r*n)^d ∧
    T.work ≤ (1 + 2*r*n)^d * ((1 + 3*r*n)*d + 2*r*n) := by
  obtain ⟨_,count,work,_⟩ := pivotClosure C std (family e p) (limit b)
  refine ⟨?_,work⟩
  simp only [jobs,List.length_product,entries,List.length_map,List.length_finRange]
  rw [show n*(n*(n*n)) = n^4 by ring]
  exact Nat.mul_le_mul_left _ count

variable [Fintype E]

theorem found (std : Standard C) {j : Job E n} (ok : search C e K b q p = some j) :
    Move (host C e) K b q p (j.result e) j.1.1 :=
  j.valid std (made.mp (List.mem_of_find?_eq_some ok)) (List.find?_some (p := fun i : Job E n ↦ i.accepts e K b q p) ok)

theorem failed (std : Standard C) (no : search C e K b q p = none)
    (w : Whole p D) (small : cutOrder (host C e) D ≤ limit b)
    (x y z a : E) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (diff : p x ≠ p y)
    (lo : b = false → ∀ i ∈ K ∩ D, i = a)
    (hi : b = true → Disjoint K D ∧ q x ≠ q y ∧ q x ≠ q z ∧ q y ≠ q z) :
    False := by
  have xl : ({x,y,z} : Set E) ⊆ D := Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz))
  have xr : (if b then K else K \ {a}) ⊆ Dᶜ := by
    intro i mem hd
    split at mem
    · next hb => exact Set.disjoint_left.mp (hi hb).1 mem hd
    next hb => exact mem.2 (lo (by simpa using hb) i ⟨mem.1,hd⟩)
  obtain ⟨Q,hQ,accept⟩ := complete std (tests_all xl xr w small)
  let j : Job E n := ((x,y,z,a),Q)
  have yes : j.accepts e K b q p = true :=
    j.hit.mpr ⟨⟨diff,fun h ↦ (hi h).2⟩,accept⟩
  exact (List.find?_eq_none.mp no j (made.mpr hQ)) yes

theorem stuck (std : Standard C) (no : search C e K false id q = none)
    (w : Whole q D) (small : cutOrder (host C e) D ≤ 1) (lo : One K D) :
    Uniform q D := by
  intro x hx y hy
  by_contra diff
  obtain ⟨a,prop⟩ : ∃ a, ∀ i ∈ K ∩ D, i = a := by
    by_cases h : (K ∩ D).Nonempty
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ hi ↦ lo hi ha⟩
    exact ⟨x,fun i hi ↦ (h ⟨i,hi⟩).elim⟩
  exact failed std no w small x y x a hx hy hx diff (fun _ ↦ prop) (by simp)

theorem stuck_two (std : Standard C) (no : search C e K true q p = none)
    (coarse : ∀ ⦃x y⦄, q x = q y → p x = p y)
    (w : Whole p D) (small : cutOrder (host C e) D ≤ 2) (out : Disjoint K D)
    (hi : Triple q D) : Uniform p D := by
  intro x hx y hy
  by_contra diff
  have xy : q x ≠ q y := fun eq ↦ diff (coarse eq)
  obtain ⟨z,hz,xz,yz⟩ : ∃ z ∈ D, q x ≠ q z ∧ q y ≠ q z := by
    obtain ⟨a,ha,c,hc,d,hd,pac,pad,pcd⟩ := hi
    by_contra! h
    have ha' := h a ha
    have hc' := h c hc
    have hd' := h d hd
    by_cases xa : q x = q a
    · have yc := hc' (fun eq ↦ pac (xa.symm.trans eq))
      exact pcd (yc.symm.trans (hd' (fun eq ↦ pad (xa.symm.trans eq))))
    have ya := ha' xa
    have xc : q x = q c := by_contra fun ne ↦ pac (ya.symm.trans (hc' ne))
    exact pad (ya.symm.trans (hd' (fun eq ↦ pcd (xc.symm.trans eq))))
  exact failed std no w small x y z x hx hy hz diff (by simp) (fun _ ↦ ⟨out,xy,xz,yz⟩)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
