import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Frontiers
import GroupOptimization.RAM.IntegerControl
import GroupOptimization.RAM.Division
import GroupOptimization.Cographic.Remainders

namespace GroupOptimization.GroupSFM.Machine

universe w

variable {Ω Ω' : Type w} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
  {A : Ω → Type} {e : ∀ u, A u → Value} {x : ∀ u, List (A u)}

theorem Lift.silent (l : Lift D E π) (hs : ∀ u, E.oracle u = silent) :
    ∀ u, D.oracle u = silent := fun u ↦ (l.oracle u).trans (hs _)

/-- Run through a stored list from right to left. The accumulator
may use integer computation. -/
theorem ISP.scan {g : ∀ u, List (A u) → Value}
    (h : SP E (fun u ↦ .list (e u) (x u))) (hs : ∀ u, E.oracle u = silent)
    (init : SP E (fun u ↦ g u []))
    (store : Storage E (fun u ↦ (x u).length)
      (fun u j ↦ g u ((x u).drop ((x u).length - j))) (fun _ _ _ ↦ True))
    (step : ∀ D : Env (Scan x), Lift D E Sigma.fst →
      ∀ (a : ∀ i : Scan x, A i.1) (xs : ∀ i : Scan x, List (A i.1)),
      SP D (fun i ↦ e i.1 (a i)) → SP D (fun i ↦ g i.1 (xs i)) →
      ISP D (fun i ↦ g i.1 (a i :: xs i))) :
    ISP E (fun u ↦ g u (x u)) := by
  refine ((h.len.integer hs).fold ?_ store ?_).congr fun u ↦ by simp
  · exact (init.integer hs).congr fun _ ↦ by simp
  · intro F l hi ht
    let j := fun i : Scan x ↦
      (⟨(x i.1).length - (i.2.val + 1), by
        have : i.2.val < (x i.1).length := i.2.isLt
        omega⟩ : Fin (x i.1).length)
    have hj := (h.len.pull l).sub (hi.add (.one F))
    have ha := (h.pull l).listGet (i := j) hj
    refine (step F l _ _ ha ht).congr fun i ↦ ?_
    have he := List.drop_eq_getElem_cons (l := x i.1) (j i).isLt
    rw [show (j i).val + 1 = (x i.1).length - i.2.val from by dsimp [j]; omega] at he
    exact congrArg (g i.1) he.symm

/-- A charged implementation of one comparison for any available
pair of encoded arguments. -/
def Comparison (E : Env Ω) (e : ∀ u, A u → Value) (same : ∀ u, A u → A u → Bool) : Prop :=
  ∀ ⦃Ω' : Type w⦄ ⦃D : Env Ω'⦄ ⦃π : Ω' → Ω⦄, Lift D E π →
    ∀ a b : ∀ i : Ω', A (π i),
    SP D (fun i ↦ e (π i) (a i)) → SP D (fun i ↦ e (π i) (b i)) →
    ISP D (fun i ↦ .bit (same (π i) (a i) (b i)))

namespace Comparison

variable {same : ∀ u, A u → A u → Bool}

theorem pull (h : Comparison E e same) (l : Lift D E π) :
    Comparison D (fun u ↦ e (π u)) (fun u ↦ same (π u)) :=
  @fun _ _ _ r ↦ h (r.trans l)

end Comparison
end GroupOptimization.GroupSFM.Machine

/-!
# Filtering a charged list

All stored suffixes are sublists of the input. The comparison
program may use integer quotient and remainder operations.
-/

namespace GroupOptimization.GroupSFM.Machine.ISP

variable {Ω : Type*} {E : Env Ω} {A : Ω → Type} {e : ∀ u, A u → Value}
  {x : ∀ u, List (A u)}

theorem filter {f : ∀ u, A u → Bool}
    (h : SP E (fun u ↦ .list (e u) (x u))) (hs : ∀ u, E.oracle u = silent)
    (step : ∀ D : Env (Scan x), Lift D E Sigma.fst →
      ∀ a : ∀ i : Scan x, A i.1, SP D (fun i ↦ e i.1 (a i)) →
      ISP D (fun i ↦ .bit (f i.1 (a i)))) :
    ISP E (fun u ↦ .list (e u) ((x u).filter (f u))) := by
  have sub (i : Scan x) :=
    (List.filter_sublist (p := f i.1)).trans
      (List.drop_sublist ((x i.1).length - i.2.val) (x i.1))
  refine ISP.scan (g := fun u xs ↦ .list (e u) (xs.filter (f u))) h hs
    (Run.nil E e) ⟨?_, ?_⟩ ?_
  · have hn := h.len.idx_time
    refine ((((hn.mul h.words).add hn).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    refine (Value.list_words (w := (Value.list (e i.1) (x i.1)).words)
      (fun a ha ↦ (Value.list_mem ((sub i).subset ha)).1)).trans ?_
    have := (sub i).length_le
    gcongr
  · refine (((h.integer hs).width.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦ ?_
    exact Value.list_width fun a ha ↦ (Value.list_mem ((sub i).subset ha)).2
  · intro F l a xs ha ht
    refine (step F l a ha).share (l.silent hs) fun D r hf ↦ ?_
    have hv := hf.holds.ite ((ht.cons ha).pull r) (ht.pull r)
    exact (hv.integer (r.silent (l.silent hs))).congr fun i ↦ by
      rw [List.filter_cons]
      split <;> rfl

end GroupOptimization.GroupSFM.Machine.ISP
/-!
# Storage for selection from explicit lists

The two nested scans of the bounded-rank table retain only entries
of an available list. In particular the widths of these entries are
unaffected by the arithmetic used to compare costs.
-/

namespace GroupOptimization

open GroupSFM.Machine

namespace IP.Representatives

variable {α β : Type} [DecidableEq β] (key : α → β) (cost : α → ℚ)

theorem offer_length (x : α) (xs : List α) :
    (offer key cost x xs).length ≤ xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [offer]
    split <;> simp only [List.length_cons] <;> omega

theorem compact_length (xs : List α) : (compact key cost xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [compact,List.length_cons]
    exact (offer_length ..).trans (Nat.succ_le_succ ih)

end IP.Representatives

namespace GroupSFM.Machine.Storage

variable {Ω : Type*} {E : Env Ω} {A : Ω → Type} {e : ∀ u, A u → Value}
  {xs : ∀ u, List (A u)} {ys : ∀ u, ℕ → List (A u)} {n : Ω → ℕ}

theorem selecting (h : SP E (fun u ↦ .list (e u) (xs u))) (hs : ∀ u, E.oracle u = silent)
    (hl : ∀ u j, (ys u j).length ≤ (xs u).length) (hv : ∀ u j, ys u j ⊆ xs u) :
    Storage E n (fun u j ↦ .list (e u) (ys u j)) (fun _ _ _ ↦ True) := by
  constructor
  · have hn := h.len.idx_time
    refine ((((hn.mul h.words).add hn).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    refine (Value.list_words (w := (Value.list (e i.1) (xs i.1)).words)
      (fun a ha ↦ (Value.list_mem (hv i.1 i.2.val ha)).1)).trans ?_
    have := hl i.1 i.2.val
    gcongr
  · refine (((h.integer hs).width.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦ ?_
    exact Value.list_width fun a ha ↦ (Value.list_mem (hv i.1 i.2.val ha)).2

theorem paired {f g : Ω → ℕ → Value}
    (hf : Storage E n f (fun _ _ _ ↦ True)) (hg : Storage E n g (fun _ _ _ ↦ True)) :
    Storage E n (fun u j ↦ .pair (f u j) (g u j)) (fun _ _ _ ↦ True) :=
  ⟨(hf.words.add hg.words).add (.const 1),hf.width.max hg.width⟩

end GroupSFM.Machine.Storage
end GroupOptimization
/-!
# Inserting and comparing representatives by charged nested scans

The inner scan keeps the unmodified suffix as well as the result
of offering one new point to that suffix. On a tie the older point
survives. The outer scan implements the exact list order of compact.
-/

namespace GroupOptimization.GroupSFM.Machine.ISP

open IP.Representatives

universe w

variable {Ω : Type w} {E : Env Ω} {A B : Ω → Type} [∀ u, DecidableEq (B u)]
  {e : ∀ u, A u → Value} {key : ∀ u, A u → B u} {cost : ∀ u, A u → ℚ}
  {xs : ∀ u, List (A u)} {a : ∀ u, A u}

theorem offerPoint (hs : ∀ u, E.oracle u = silent)
    (hq : Comparison E e (fun u x y ↦ decide (key u x = key u y)))
    (hc : Comparison E e (fun u x y ↦ decide (cost u x < cost u y)))
    (ha : SP E (fun u ↦ e u (a u))) (hx : SP E (fun u ↦ .list (e u) (xs u))) :
    ISP E (fun u ↦ .list (e u) (offer (key u) (cost u) (a u) (xs u))) := by
  let g := fun u ys ↦ Value.pair (.list (e u) ys)
    (.list (e u) (offer (key u) (cost u) (a u) ys))
  have h : ISP E (fun u ↦ g u (xs u)) := by
    refine ISP.scan (g := g) hx hs ((Run.nil E e).both (ha.singleton (a := a) (e := e)))
      (Storage.paired ?_ ?_) ?_
    · exact Storage.selecting hx hs
        (fun _ _ ↦ (List.drop_sublist ..).length_le) (fun _ _ ↦ (List.drop_sublist ..).subset)
    · refine Storage.selecting (hx.cons ha) hs ?_ ?_
      · intro _ _
        exact (offer_length ..).trans (Nat.succ_le_succ (List.drop_sublist ..).length_le)
      · intro _ _
        exact List.Subset.trans (offer_sub ..) (List.cons_subset_cons _ (List.drop_sublist ..).subset)
    · intro D l y ys hy h
      have ht := h.fst.cons hy
      have hh := h.fst.cons (ha.pull l)
      have hn := h.snd.cons hy
      have he := hq l _ y (ha.pull l) hy
      have hd := hc l _ y (ha.pull l) hy
      refine (he.pair hd).share (l.silent hs) fun F k hv ↦ ?_
      have hz := hv.snd.ite (hh.pull k) (ht.pull k)
      have hm := hv.fst.ite hz (hn.pull k)
      refine (((ht.pull k).both hm).integer ((k.trans l).silent hs)).congr fun i ↦ ?_
      unfold g
      rw [offer]
      split_ifs <;> rfl
  exact h.post hs fun D _ _ he _ ↦ ((Run.arg D).congr fun u ↦ congrFun he u).snd

theorem compactPoints (hs : ∀ u, E.oracle u = silent)
    (hq : Comparison E e (fun u x y ↦ decide (key u x = key u y)))
    (hc : Comparison E e (fun u x y ↦ decide (cost u x < cost u y)))
    (hx : SP E (fun u ↦ .list (e u) (xs u))) :
    ISP E (fun u ↦ .list (e u) (compact (key u) (cost u) (xs u))) := by
  refine ISP.scan (g := fun u ys ↦ .list (e u) (compact (key u) (cost u) ys)) hx hs
    (Run.nil E e) (Storage.selecting hx hs ?_ ?_) ?_
  · exact fun _ _ ↦ (compact_length ..).trans (List.drop_sublist ..).length_le
  · exact fun _ _ ↦ List.Subset.trans (compact_sub ..) (List.drop_sublist ..).subset
  · intro D l a ys ha hy
    exact offerPoint (l.silent hs) (hq.pull l) (hc.pull l) ha hy

end GroupOptimization.GroupSFM.Machine.ISP
