module

public import GroupOptimization.WallBridge.Model
public import GroupOptimization.EP.QuotientWallBridge
public import GroupOptimization.Digraph.WallSubdivision

/-!
# Traversing horizontal and vertical strips in an elementary wall

A segment starts on an outgoing nail and ends on an incoming nail.
Consecutive segments through a common interior crossing use its split arc.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Zigzag

open LinkageWall FenceClosure

variable {q : ℕ} {A : Set (WallVert q)}

abbrev Site (q : ℕ) := Fin q × Fin (2*q)

abbrev Across (A : Set (WallVert q)) (a b : Site q) : Prop :=
  Transit (CylindricalWall q) A (outNail a) (inNail b)

theorem pair {a b c : Site q} (p : Across A a b) (h : ∀ v : WallVert q, v.1 = b → v ∈ A)
    (r : Across A b c) : Across A a c := by
  by_cases hs : 0 < b.1.val ∧ b.1.val + 1 < q
  · have edge : (CylindricalWall q).Adj (inNail b) (outNail b) :=
      Or.inl ⟨rfl,by simp [inNail,outNail,lastHalf,hs]⟩
    exact (p.join (h _ rfl) (.edge edge)).join (h _ rfl) r
  have he : inNail b = outNail b := by
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    exact Fin.ext (by simp [inNail,outNail,lastHalf,hs])
  unfold Across at p r
  rw [he] at p
  exact p.join (h _ rfl) r

theorem single {a b : Site q} (e : (CylindricalGrid q).Adj a b) : Across A a b :=
  .edge (Or.inr ⟨e,rfl,rfl⟩)

private theorem steps (R : ℕ → ℕ → Prop) {a b : ℕ} (h : a < b)
    (first : ∀ i, a ≤ i → i < b → R i (i+1))
    (join : ∀ i, a < i → i < b → R a i → R i (i+1) → R a (i+1)) : R a b := by
  have l : a + 1 ≤ b := h
  clear h
  induction b,l using Nat.le_induction with
  | base => exact first a le_rfl (by omega)
  | succ i hi ih =>
    exact join i hi (by omega)
      (ih (fun t ht hb ↦ first t ht (Nat.lt_succ_of_lt hb))
        (fun t ht hb ↦ join t ht (Nat.lt_succ_of_lt hb))) (first i (by omega) (by omega))

theorem down {r s : Fin q} (h : r.val < s.val) {j : Fin (2*q)} (he : j.val % 2 = 0)
    (ha : ∀ v : WallVert q, v.1.2 = j → r.val < v.1.1.val → v.1.1.val < s.val → v ∈ A) :
    Across A (r,j) (s,j) := by
  let f (i : ℕ) : Fin q := ⟨i % q,Nat.mod_lt _ (by omega)⟩
  have eq (i : ℕ) (hi : i ≤ s.val) : (f i).val = i :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt hi s.isLt)
  have hr : f r.val = r := Fin.ext (eq _ h.le)
  have hs : f s.val = s := Fin.ext (eq _ le_rfl)
  rw [← hr,← hs]
  apply steps (fun i l ↦ Across A (f i,j) (f l,j)) h
  · intro i _ hi
    exact single (Or.inr ⟨rfl,Or.inl ⟨he,by dsimp; rw [eq i hi.le,eq _ hi]⟩⟩)
  intro i hr' hs' p t
  refine pair p (fun v hv ↦ ha v (congrArg Prod.snd hv) ?_ ?_) t <;>
    rw [hv] <;> dsimp <;> rw [eq _ hs'.le] <;> assumption

theorem up {r s : Fin q} (h : s.val < r.val) {j : Fin (2*q)} (he : j.val % 2 = 1)
    (ha : ∀ v : WallVert q, v.1.2 = j → s.val < v.1.1.val → v.1.1.val < r.val → v ∈ A) :
    Across A (r,j) (s,j) := by
  let f (i : ℕ) : Fin q := ⟨i % q,Nat.mod_lt _ (by omega)⟩
  have eq (i : ℕ) (hi : i ≤ r.val) : (f i).val = i :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt hi r.isLt)
  have hr : f r.val = r := Fin.ext (eq _ le_rfl)
  have hs : f s.val = s := Fin.ext (eq _ h.le)
  rw [← hr,← hs]
  apply steps (fun i l ↦ Across A (f l,j) (f i,j)) h
  · intro i _ hi
    exact single (Or.inr ⟨rfl,Or.inr ⟨he,by dsimp; rw [eq i hi.le,eq _ hi]⟩⟩)
  intro i hs' hr' p t
  refine pair t (fun v hv ↦ ha v (congrArg Prod.snd hv) ?_ ?_) p <;>
    rw [hv] <;> dsimp <;> rw [eq _ hr'.le] <;> assumption

/-- The final endpoint can wrap to column zero. -/
theorem right {r : Fin q} {j t : Fin (2*q)} {b : ℕ} (h : j.val < b)
    (hb : b ≤ 2*q) (ht : t.val = b % (2*q))
    (ha : ∀ v : WallVert q, v.1.1 = r → j.val < v.1.2.val → v.1.2.val < b → v ∈ A) :
    Across A (r,j) (r,t) := by
  let f (i : ℕ) : Fin (2*q) := ⟨i % (2*q),Nat.mod_lt _ (by omega)⟩
  have eq (i : ℕ) (hi : i < b) : (f i).val = i := Nat.mod_eq_of_lt (hi.trans_le hb)
  have hj : f j.val = j := Fin.ext (eq _ h)
  have he : f b = t := Fin.ext ht.symm
  rw [← hj,← he]
  apply steps (fun i l ↦ Across A (r,f i) (r,f l)) h
  · intro i _ hi
    exact single (Or.inl ⟨rfl,by dsimp; rw [eq i hi]⟩)
  intro i hj' hb' p t
  refine pair p (fun v hv ↦ ha v (congrArg Prod.fst hv) ?_ ?_) t <;>
    rw [hv] <;> dsimp <;> rw [eq _ hb'] <;> assumption

end GroupOptimization.WallBridge.Zigzag
