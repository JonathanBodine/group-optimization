import GroupOptimization.DeltaModularIP.SignedSumTrees.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section GraphNumbering

variable {Ω : Type} {E : Env Ω} {A : Ω → Type}
  {f : ∀ u, A u → ℕ} {xs : ∀ u, List (A u)} {z : ∀ u, A u}

private theorem graphicApproximation_aux_mem (inj : ∀ u, Function.Injective (f u))
    (h : SP E (fun u ↦ .list (fun a ↦ .idx (f u a)) (xs u)))
    (hz : SP E (fun u ↦ .idx (f u (z u)))) :
    SP E (fun u ↦ .bit (decide (z u ∈ xs u))) := by
  refine (h.len.any (R := fun u i ↦ (xs u).get i = z u) ?_).iff ?_
  · intro D l i
    exact (((h.pull l).listGet (i := fun j ↦ j.2) i).eq (hz.pull l)).iff fun j ↦ (inj j.1).eq_iff
  · exact fun u ↦ List.mem_iff_get.symm

variable [∀ u, BEq (A u)] [∀ u, LawfulBEq (A u)]

private theorem graphicApproximation_aux_idx (inj : ∀ u, Function.Injective (f u))
    (h : SP E (fun u ↦ .list (fun a ↦ .idx (f u a)) (xs u)))
    (hz : SP E (fun u ↦ .idx (f u (z u)))) :
    SP E (fun u ↦ .idx ((xs u).idxOf (z u))) := by
  refine h.scan (g := fun u ys ↦ .idx (ys.idxOf (z u))) (Run.zero E) ⟨?_,.const 0⟩ ?_
  · apply ((h.len.idx_time.pull Sigma.fst).add (.const 1)).mono
    intro i
    simp only [Value.words]
    exact Nat.add_le_add_right (List.idxOf_le_length.trans (by rw [List.length_drop]; exact Nat.sub_le ..)) _
  · intro D l a ys ha hy
    have eq := (ha.eq (hz.pull l)).iff (B := fun i ↦ a i = z i.1) fun i ↦ (inj i.1).eq_iff
    refine (eq.ite (Run.zero D) (hy.add (Run.one D))).congr fun i ↦ ?_
    by_cases hi : a i = z i.1
    · simp [hi]
    · simp [hi,List.idxOf_cons_ne]

private theorem graphicApproximation_aux_snoc {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (x : α) : (l ++ [x]).eraseDups =
      if x ∈ l.eraseDups then l.eraseDups else l.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  by_cases hx : x ∈ l <;> simp [List.removeAll,List.eraseDups_cons,List.mem_eraseDups,hx]

private theorem graphicApproximation_aux_size {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [graphicApproximation_aux_snoc]
    split <;> simp <;> omega

private theorem graphicApproximation_aux_distinct (inj : ∀ u, Function.Injective (f u))
    (h : SP E (fun u ↦ .list (fun a ↦ .idx (f u a)) (xs u))) :
    SP E (fun u ↦ .list (fun a ↦ .idx (f u a)) (xs u).eraseDups) := by
  let s := fun u j ↦ Value.list (fun a ↦ .idx (f u a)) ((xs u).take j).eraseDups
  have start : SP E (fun u ↦ s u 0) :=
    Run.nil E (fun u a ↦ .idx (f u a))
  have store : Storage E (fun u ↦ (xs u).length) s (fun _ _ _ ↦ True) := by
    constructor
    · apply ((((h.len.idx_time.mul h.words).add h.len.idx_time).add (.const 1)).pull Sigma.fst).mono
      intro i
      let l := (xs i.1).take i.2.val
      have len := (graphicApproximation_aux_size l).trans (List.length_take_le _ _)
      refine (Value.list_words (xs := l.eraseDups) (enc := fun a ↦ .idx (f i.1 a))
        (w := (Value.list (fun a ↦ .idx (f i.1 a)) (xs i.1)).words) ?_).trans ?_
      · intro a ha
        exact (Value.list_mem (enc := fun a ↦ .idx (f i.1 a))
          (List.mem_of_mem_take (List.mem_eraseDups.mp ha))).1
      · gcongr <;> exact len.trans i.2.isLt.le
    · exact (GroupSFM.Machine.Small.const 0).mono fun i ↦ Value.list_width fun _ _ ↦ le_rfl
  refine (h.len.fold start store ?_).congr fun u ↦ by simp [s]
  intro D l j hs
  let y := fun i : Scan xs ↦ (xs i.1).get i.2
  let L := fun i : Scan xs ↦ ((xs i.1).take i.2.val).eraseDups
  have hy := (h.pull l).listGet (i := fun i ↦ i.2) j
  have test := graphicApproximation_aux_mem (E := D) (xs := L) (f := fun i ↦ f i.1)
    (z := y) (fun i ↦ inj i.1) hs hy
  have one := Run.singleton (e := fun i a ↦ .idx (f i.1 a)) (a := y) hy
  refine (test.ite hs (hs.append one)).congr fun i ↦ ?_
  simp only [s,List.take_succ_eq_append_getElem i.2.isLt,graphicApproximation_aux_snoc,L,y,
    List.get_eq_getElem]
  simp only [List.elem_iff]
  split <;> rfl

private theorem graphicApproximation_aux_list {n v : Ω → ℕ} {a : ∀ u, Fin (n u) → Fin (v u)}
    (h : SP E (fun u ↦ .vec (n u) fun i ↦ .idx (a u i).val)) :
    SP E (fun u ↦ .list (fun j : Fin (v u) ↦ .idx j.val) (List.ofFn (a u))) := by
  refine h.congr fun u ↦ Value.vec_eq List.length_ofFn.symm ?_
  intro i j he
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  congr 3
  exact Fin.ext he

theorem graphicApproximation_aux_graph {n v : Ω → ℕ}
    {a c : ∀ u, Fin (n u) → Fin (v u)}
    (h : SP E (fun u ↦ graphInput (a u) (c u))) :
    SP E (fun u ↦ indexedGraph (a u) (c u)) := by
  unfold graphInput at h
  let L := fun u ↦ (List.ofFn (a u) ++ List.ofFn (c u)).eraseDups
  have ids := graphicApproximation_aux_distinct (f := fun u (x : Fin (v u)) ↦ x.val)
    (fun _ ↦ Fin.val_injective) ((graphicApproximation_aux_list (a := a) h.snd.fst).append
      (graphicApproximation_aux_list (a := c) h.snd.snd))
  have size : SP E (fun u ↦ .idx (max (min (v u) 1) (L u).length)) := by
    have pos := (h.fst.lt (Run.one E)).ite h.fst (Run.one E)
    have small : SP E (fun u ↦ .idx (min (v u) 1)) := pos.congr fun u ↦ by
      split <;> simp [Nat.min_def] <;> omega
    refine ((small.lt ids.len).ite ids.len small).congr fun u ↦ ?_
    change (if min (v u) 1 < (L u).length then Value.idx (L u).length else _) = _
    split <;> congr 1 <;> omega
  have vec (g : ∀ u, Fin (n u) → Fin (v u))
      (hg : SP E (fun u ↦ .vec (n u) fun i ↦ .idx (g u i).val)) :
      SP E (fun u ↦ .vec (n u) fun i ↦ .idx ((L u).idxOf (g u i))) := by
    refine hg.len.vec fun D l hi ↦ ?_
    exact graphicApproximation_aux_idx (E := D) (xs := fun i ↦ L i.1)
      (f := fun i (x : Fin (v i.1)) ↦ x.val) (z := fun i ↦ g i.1 i.2)
      (fun _ ↦ Fin.val_injective) (ids.pull l) ((hg.pull l).get (i := fun i ↦ i.2) hi)
  exact size.both ((vec a h.snd.fst).both (vec c h.snd.snd))

end GraphNumbering
end GroupOptimization.DeltaModularIP
end
