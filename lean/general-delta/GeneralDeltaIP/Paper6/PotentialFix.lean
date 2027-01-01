import GeneralDeltaIP.Paper6.PotentialGuesses

/-! # Fixing an exceptional row while retaining the old indexing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open ResiduePatterns

namespace Sparse

def index {m : ℕ} (v : Fin (m+1)) (j : Fin m) :=
  if h : v.val < m then (⟨v.val,h⟩ : Fin m) else j

@[simp] theorem index_last {m : ℕ} (j : Fin m) : index (Fin.last m) j = j := by simp [index]

@[simp] theorem index_row {m : ℕ} (i j : Fin m) : index i.castSucc j = i := by simp [index]

def lock (T : Rows) (v : Fin (T.m+1)) : Rows :=
  ⟨T.m,T.q ∘ index v,T.c ∘ index v,fun j ↦ T.valid (index v j)⟩

theorem same (T : Rows) : lock T (Fin.last T.m) = T := by
  cases T
  simp [lock,Function.comp_def]

theorem lock_scalar (T : Rows) (h : T.Scalar) (v : Fin (T.m+1)) : (lock T v).Scalar := by
  induction v using Fin.lastCases with
  | last => rw [same]; exact h
  | cast i =>
    intro _
    let q := T.q i
    let c := fun _ : Triple ↦ T.c i
    have e (x) (a : Tables.Box q q x) : x = q := a.2.2.antisymm a.2.1
    have point (j) : (lock T i.castSucc).menu.q j = q := congrArg T.q (index_row i j)
    have cost (j) : (lock T i.castSucc).menu.c j = T.c i := congrArg T.c (index_row i j)
    refine ⟨q,q,c,⟨?_,?_,?_⟩,?_⟩
    · intro j
      rw [point]
      exact ⟨T.valid i,le_rfl,le_rfl⟩
    · intro x b
      exact ⟨i,(point i).trans (e x b).symm,cost i⟩
    · intro j
      exact (cost j).symm.le
    intro x a b ha _ ne u w
    have ab : a+b = 0 := by
      have z := (e _ w).trans (e _ u).symm
      rw [add_assoc] at z
      exact add_left_cancel (z.trans (add_zero x).symm)
    exfalso
    rcases ne with ne|ne
    · subst b
      apply ha.1
      ext j
      have h := congrFun ab j
      simp only [Pi.add_apply,Pi.zero_apply] at h ⊢
      omega
    have neg : b = -a := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    rw [neg,dotProduct_neg] at ne
    have nn : 0 ≤ a ⬝ᵥ a := sum_nonneg fun _ _ ↦ mul_self_nonneg _
    omega

theorem best_last (T : Rows) (h : 0 < T.m) (q : Triple) :
    (lock T (Fin.last T.m)).best h q = T.best h q := by
  have eq (U V : Rows) (h : 0 < U.m) (k : 0 < V.m) (e : U = V) :
      (U.best h q).val = (V.best k q).val := by subst V; rfl
  exact Fin.ext (eq (lock T (Fin.last T.m)) T h h (same T))

end Sparse

namespace Component

variable (J : Component)

def widths (i : Fin J.s) := (J.T i).m
abbrev Guess := Sparse.Choice J.widths

def restrict (v : J.Guess) : Component :=
  { J with T := fun i ↦ Sparse.lock (J.T i) (v i) }

def restore (v : J.Guess) (x : (J.restrict v).Point) : J.Point :=
  (x.1,fun i ↦ Sparse.index (v i) (x.2 i))

theorem forces {r : ℕ} (h : J.Valid r) (v : J.Guess) : (J.restrict v).Valid r :=
  ⟨fun i ↦ Sparse.lock_scalar _ (h.scalar i) _,h.consistent,h.packed⟩

theorem restore_ok (v : J.Guess) (x : (J.restrict v).Point) :
    J.feasible (J.restore v x) ↔ (J.restrict v).feasible x := Iff.rfl

theorem restore_gain (v : J.Guess) (x : (J.restrict v).Point) :
    J.gain (J.restore v x) = (J.restrict v).gain x := rfl

theorem restore_label {d : ℕ} {H : Type} [AddCommGroup H] {f : J.Point → H}
    (hf : J.Labels d f) (v : J.Guess) : (J.restrict v).Labels d (f ∘ J.restore v) := by
  obtain ⟨a,c,b,t,p,e⟩ := hf
  refine ⟨a,c,b,fun i ↦ t i ∘ J.restore v,?_,fun x ↦ e _⟩
  intro i
  obtain ⟨R,k,r⟩ := p i
  exact ⟨R,k,fun _ _ same ↦ r _ _ fun j h ↦ congrArg (Sparse.index (v j)) (same j h)⟩

theorem sat (x : J.Point) (S : Finset (Fin J.s)) :
    J.restore (Sparse.spec J.widths S x.2) x = x := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  change Sparse.index (Sparse.spec J.widths S x.2 i) (x.2 i) = x.2 i
  unfold Sparse.spec
  by_cases h : i ∈ S
  · rw [ite_eq_left h]; exact Sparse.index_row _ _
  rw [ite_eq_right h]; exact Sparse.index_last _

theorem vary_eq (h : J.Live) (x : J.Point) (S : Finset (Fin J.s)) :
    let v := Sparse.spec J.widths S x.2
    J.restore v ((J.restrict v).standard h x.1) = (x.1,vary (J.standard h x.1).2 x.2 S) := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  let v := Sparse.spec J.widths S x.2
  change Sparse.index (v i) ((Sparse.lock (J.T i) (v i)).best (h i) (J.key i x.1)) =
    if i ∈ S then x.2 i else (J.T i).best (h i) _
  by_cases p : i ∈ S
  · have e : v i = (x.2 i).castSucc := ite_eq_left p
    rw [e,ite_eq_left p]
    exact Sparse.index_row _ _
  have e : v i = Fin.last (J.T i).m := ite_eq_right p
  rw [e,ite_eq_right p]
  exact (Sparse.index_last _).trans (Sparse.best_last _ _ _)

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
