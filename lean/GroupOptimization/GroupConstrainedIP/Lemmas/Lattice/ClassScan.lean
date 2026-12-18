import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.Classes

noncomputable section
namespace GroupOptimization.GroupSFM.Machine

universe w

variable {Ω Ω' : Type w} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
  {A : Ω → Type} {e : ∀ u, A u → Value} {x : ∀ u, List (A u)}

/-- Tabulate the tests, then take their disjunction. -/
theorem ISP.any {f : ∀ u, A u → Bool}
    (h : SP E (fun u ↦ .list (e u) (x u))) (hs : ∀ u, E.oracle u = silent)
    (step : ∀ D : Env (Scan x), Lift D E Sigma.fst →
      ∀ a : ∀ i : Scan x, A i.1, SP D (fun i ↦ e i.1 (a i)) →
      ISP D (fun i ↦ .bit (f i.1 (a i)))) :
    ISP E (fun u ↦ .bit ((x u).any (f u))) := by
  have hf := (h.len.integer hs).vec (x := fun u i ↦ .bit (f u ((x u).get i)))
    fun D l hi ↦ step D l _ ((h.pull l).listGet (i := fun i ↦ i.2) hi)
  refine hf.share hs fun F l hv ↦ ?_
  have he := hv.len.any (R := fun u i ↦ f u ((x u).get i) = true)
    fun _ r hi ↦ ((hv.pull r).get hi).holds
  refine (he.integer (l.silent hs)).congr fun u ↦ ?_
  apply congrArg Value.bit
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, List.get_mem _ i, hi⟩
  · rintro ⟨a, ha, ht⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i, ht⟩

namespace Comparison

variable {same : ∀ u, A u → A u → Bool}

open IP.Search

private theorem length_le {α : Type} (s : α → α → Bool) (L : List α) :
    (unique s L).length ≤ L.length := by
  induction L with
  | nil => simp [unique]
  | cons a L ih =>
    rw [unique]
    split <;> simp only [List.length_cons] <;> omega

/-- Keep the last occurrence of each equivalence class. -/
theorem uniqueList (hc : Comparison E e same) (hs : ∀ u, E.oracle u = silent)
    (h : SP E (fun u ↦ .list (e u) (x u))) :
    ISP E (fun u ↦ .list (e u) (unique (same u) (x u))) := by
  have bound (i : Scan x) :=
    List.drop_sublist ((x i.1).length - i.2.val) (x i.1)
  refine ISP.scan (g := fun u xs ↦ .list (e u) (unique (same u) xs)) h hs
    (Run.nil E e) ⟨?_, ?_⟩ ?_
  · have hn := h.len.idx_time
    refine ((((hn.mul h.words).add hn).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    refine (Value.list_words (w := (Value.list (e i.1) (x i.1)).words)
      (fun a ha ↦ (Value.list_mem ((bound i).subset (unique_subset _ _ ha))).1)).trans ?_
    have := (length_le (same i.1) _).trans (bound i).length_le
    gcongr
  · refine (((h.integer hs).width.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦ ?_
    exact Value.list_width fun a ha ↦
      (Value.list_mem ((bound i).subset (unique_subset _ _ ha))).2
  · intro F l a xs ha ht
    have hp := ISP.any (f := fun i ↦ same i.1 (a i)) ht (l.silent hs)
      fun _ r b hb ↦ hc (r.trans l) _ b (ha.pull r) hb
    refine hp.share (l.silent hs) fun U r hf ↦ ?_
    have hn := ht.cons ha
    exact ((hf.holds.ite (ht.pull r) (hn.pull r)).integer (r.silent (l.silent hs))).congr
      fun _ ↦ by rw [unique]; split <;> rfl

end Comparison
end GroupOptimization.GroupSFM.Machine

/-!
# Charged search for finite group representatives

One breadth-first expansion constructs all coordinate successors and
removes duplicates by the supplied comparison program. The outer loop
uses a bound on the group order in unary. No complexity claim relies
on enumerating the ambient lattice or an abstract group.
-/

namespace GroupOptimization.GroupSFM.Machine

open Polyhedra IP.Search

def Value.feasiblePoint {n : ℕ} (a : Option (Vec ℤ n)) :=
  pair (.bit a.isSome) (.heights (a.getD 0))

variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ}
  {x : ∀ u, List (Vec ℤ (n u))} {same : ∀ u, Vec ℤ (n u) → Vec ℤ (n u) → Bool}

theorem Run.singleHeight {j : ∀ u, Fin (n u)} (hn : SP E (fun u ↦ .idx (n u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .heights (Pi.single (j u) 1)) := by
  refine hn.vector fun D l hi ↦ ?_
  exact ((hi.eqFin (hj.pull l)).iteQ (oneQ D) (zeroQ D)).congr fun _ ↦ by
    simp [Pi.single_apply]

theorem Run.expandSearch (hn : SP E (fun u ↦ .idx (n u)))
    (h : SP E (fun u ↦ .list Value.heights (x u))) :
    SP E (fun u ↦ .list Value.heights (IP.Search.expand (x u))) := by
  refine h.append ((h.product hn.finRange).listMap (B := fun u ↦ Vec ℤ (n u))
    (f := fun _ a ↦ a.1 + Pi.single a.2 1) (d := fun _ ↦ Value.heights) ?_)
  exact fun _ l ha ↦ ha.fst.addHeights ((hn.pull l).singleHeight ha.snd)

private theorem height_width {r : ℕ} {a : Vec ℤ r} {b : ℕ}
    (h : ∀ j, 0 ≤ a j ∧ a j ≤ (b : ℤ)) :
    (Value.heights a).width ≤ b + 2 := by
  refine Finset.sup_le fun i _ ↦ ?_
  simp only [Value.width, RationalTape.ratSize, Rat.num_intCast, Rat.den_intCast]
  have := Nat.size_le_self (a i).natAbs
  have : (1 : ℕ).size = 1 := by decide
  have := h i
  omega

theorem Comparison.representatives
    (hc : Comparison E (fun _ ↦ Value.heights) same)
    (hs : ∀ u, E.oracle u = silent) (hn : SP E (fun u ↦ .idx (n u)))
    (hk : SP E (fun u ↦ .idx (k u)))
    (size : ∀ u j, (reps (same u) j).length ≤ k u + 1) :
    ISP E (fun u ↦ .list Value.heights (reps (same u) (k u))) := by
  refine (hk.integer hs).fold (s := fun u j ↦ .list Value.heights (reps (same u) j))
    ?_ ⟨?_, ?_⟩ ?_
  · exact (hn.zeroHeights.singleton (e := fun _ ↦ Value.heights)
      (a := fun u ↦ (0 : Vec ℤ (n u)))).integer hs
  · have ht := hk.idx_time.add (.const 1)
    have hw := (hn.idx_time.add hn.idx_time).add (.const 1)
    refine ((((ht.mul hw).add ht).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    refine (Value.list_words (w := n i.1 + n i.1 + 1) ?_).trans ?_
    · intro a _
      simp [Value.heights, Value.rats, Value.words]
    · have := size i.1 i.2.val
      gcongr
  · refine (Small.of_time ((hk.idx_time.add (.const 2)).pull Sigma.fst)).mono fun i ↦ ?_
    refine Value.list_width fun a ha ↦ height_width fun j ↦ ?_
    have h := reps_bound _ ha j
    have := i.2.isLt
    omega
  · intro D l _ hr
    exact Comparison.uniqueList (hc.pull l) (l.silent hs) ((hn.pull l).expandSearch hr)

/-- Return the first matching vector, or report failure. The default
zero vector is included only in the failure case. -/
theorem ISP.firstVector {f : ∀ u, Vec ℤ (n u) → Bool}
    (h : SP E (fun u ↦ .list Value.heights (x u))) (hs : ∀ u, E.oracle u = silent)
    (hn : SP E (fun u ↦ .idx (n u)))
    (step : ∀ D : Env (Scan x), Lift D E Sigma.fst →
      ∀ a : ∀ i : Scan x, Vec ℤ (n i.1), SP D (fun i ↦ .heights (a i)) →
      ISP D (fun i ↦ .bit (f i.1 (a i)))) :
    ISP E (fun u ↦ .feasiblePoint ((x u).find? (f u))) := by
  refine ISP.scan (g := fun u xs ↦ .feasiblePoint (xs.find? (f u))) h hs
    ((Run.no E).both hn.zeroHeights) ⟨?_, ?_⟩ ?_
  · refine (((hn.idx_time.add hn.idx_time).add (.const 3)).pull Sigma.fst).mono fun i ↦ ?_
    simp [Value.feasiblePoint, Value.heights, Value.rats, Value.words, Nat.add_comm,
      Nat.add_assoc, Nat.add_left_comm]
  · have hw := ((h.integer hs).width.max (hn.zeroHeights.integer hs).width).pull (fun i : Scan x ↦ i.1)
    refine (hw.restrict fun _ _ t ↦ t.1).mono fun i ↦ ?_
    simp only [Value.feasiblePoint, Value.width, Nat.zero_max]
    cases he : ((x i.1).drop ((x i.1).length - i.2.val)).find? (f i.1) with
    | none => exact le_max_right _ _
    | some a =>
      have ha := (List.drop_sublist _ _).subset (List.mem_of_find?_eq_some he)
      exact (Value.list_mem (enc := Value.heights) ha).2.trans (le_max_left _ _)
  · intro D l a xs ha ht
    refine (step D l a ha).share (l.silent hs) fun F r hf ↦ ?_
    have hv := (Run.yes F).both (ha.pull r)
    exact ((hf.holds.ite hv (ht.pull r)).integer (r.silent (l.silent hs))).congr fun i ↦ by
      rw [List.find?_cons]
      cases f i.1 (a i) <;> rfl

end GroupOptimization.GroupSFM.Machine

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra IP

variable {Ω : Type*} {E : Env Ω} {n m : Ω → ℕ}
  {L : ∀ u, Labelling.{0} (n u)} {x : ∀ u, Vec ℤ (n u)}

theorem inputOrder (h : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ .idx (Fintype.card (L u).G)) :=
  h.fst.len.congr fun u ↦ congrArg Value.idx
    ((Fintype.card_fin _).symm.trans (Fintype.card_congr (L u).e))

theorem boundedLabel (h : SP E (fun u ↦ (L u).input))
    (hx : SP E (fun u ↦ .heights (x u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .element (L u).e (boundedEvaluate (L u).γ (x u))) :=
  (h.evaluateZ hx hs).congr fun _ ↦ by rw [boundedEvaluate_eq]; rfl

theorem labelComparison (h : SP E (fun u ↦ (L u).input)) (hs : ∀ u, E.oracle u = silent) :
    Comparison E (A := fun u ↦ Vec ℤ (n u)) (fun _ ↦ Value.heights)
      (fun u x y ↦ decide (boundedEvaluate (L u).γ x = boundedEvaluate (L u).γ y)) := by
  intro _ F _ l a b ha hb
  have h₁ := (h.pull l).boundedLabel ha (l.silent hs)
  have h₂ := (h.pull l).boundedLabel hb (l.silent hs)
  refine (h₁.pair h₂).share (l.silent hs) fun _ r hv ↦ ?_
  exact (hv.fst.elementEq hv.snd).integer (r.silent (l.silent hs))

/-- Either a witness for the required original label or a rejection
flag, in the precise representation of IP.preimage. -/
theorem labelPreimage (h : SP E (fun u ↦ (L u).input)) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .feasiblePoint (IP.preimage (L u).γ (L u).r)) := by
  have hp := Comparison.representatives
    (same := fun u x y ↦ decide (boundedEvaluate (L u).γ x = boundedEvaluate (L u).γ y))
    (h.labelComparison hs) hs
    h.snd.fst.len (h.inputOrder.sub (.one E)) (by
      intro u j
      refine (Search.reps_length _ (labelHom (L u).γ) ?_ j).trans ?_
      · simp [boundedEvaluate_eq]
      rw [Nat.card_eq_fintype_card]
      omega)
  refine hp.share hs fun D l hr ↦ ?_
  refine ISP.firstVector (f := fun u x ↦ decide (boundedEvaluate (L u).γ x = (L u).r))
    hr (l.silent hs) (h.snd.fst.len.pull l) fun _ r a ha ↦ ?_
  have he := (h.pull (r.trans l)).boundedLabel ha ((r.trans l).silent hs)
  refine he.share ((r.trans l).silent hs) fun _ t hv ↦ ?_
  exact (hv.elementEq (h.snd.snd.pull (t.trans (r.trans l)))).integer
    ((t.trans (r.trans l)).silent hs)

end GroupOptimization.GroupSFM.Machine.Run
