import GeneralDeltaIP.FlowScalar.Read
import TrimodularIP.Program

/-! # Computing the three slot counts and selecting the cheapest matching entry -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar.Layout

open Finset GroupSFM GroupSFM.Machine FlowPrivate ResiduePatterns
open scoped Classical

variable {Ω : Type} {E : Env Ω} {g : Ω → ℕ} {G : Ω → Type}
  {e : ∀ i, Fin (g i) ≃ G i} {T : ∀ i, Menu (G i)} {L : Ω → Layout}
  {r a : Ω → ℕ}

theorem Read.blockCode (h : Read E L) (x : SP E (fun i ↦ .idx (r i))) :
    SP E (fun i ↦ .idx ((L i).block (r i)).val) := by
  have in1 := x.lt (h.d 0)
  have in2 := x.lt ((h.d 0).add (h.d 1))
  exact (in1.iteIdx (Run.const E 0)
    (in2.iteIdx (Run.const E 1) (Run.const E 2))).congr fun i ↦ by
    unfold block
    split_ifs <;> rfl

private theorem count_key (L : Layout) {S} (h : Slots L.p L.m S) (j : Fin 3) :
    L.key S j = L.l j + ((∑ k : Fin (L.p+L.m),
      if k.val ∈ S ∧ L.block k = j then 1 else 0 : ℕ) : ℤ) := by
  have same : (range (L.p+L.m)).filter (fun k ↦ k ∈ S ∧ L.block k = j) = L.bucket S j := by
    ext k
    rw [bucket,mem_filter,mem_filter]
    exact ⟨And.right,fun a ↦ ⟨h.1 a.1,a⟩⟩
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ∈ S ∧ L.block k = j then (1:ℕ) else 0),
    ← sum_filter,same]
  simp [key]

theorem Read.keyCode (h : Read E L) (row : SP E (fun i ↦ .idx (r i)))
    (col : SP E (fun i ↦ .idx (a i))) (hr : ∀ i, r i ≤ (L i).p) (ha : ∀ i, a i ≤ (L i).m) :
    SP E (fun i ↦ .integerVector ((L i).key (rect (L i).p (r i) (a i)))) := by
  refine Run.fixedVector fun j ↦ ?_
  have u := h.p.sub row
  have v := u.add col
  have w := h.p.add col
  have num := (h.p.add h.m).sumIdx
    (x := fun i k ↦ if k.val ∈ rect (L i).p (r i) (a i) ∧ (L i).block k = j then 1 else 0)
    fun D l k ↦ by
      have mem := (k.lt (u.pull l)).disj (((v.pull l).le k).conj (k.lt (w.pull l)))
      have block := ((h.pull l).blockCode k).eqFin (j := fun _ ↦ j) (Run.const D j.val)
      exact ((mem.conj block).iteIdx (Run.one D) (Run.const D 0)).congr fun i ↦ by simp [rect]
  exact ((h.l j).addQ num.castQ).congr fun i ↦ by
    simp [count_key _ (rect_slots (hr i) (ha i))]

private theorem sameCode {x y : Ω → Triple}
    (left : SP E (fun i ↦ .integerVector (x i))) (right : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  refine (left.len.all (R := fun i j ↦ x i j = y i j) ?_).iff fun _ ↦ funext_iff.symm
  exact fun _ l j ↦ (((left.pull l).entry j).eqQ ((right.pull l).entry j)).iff
    fun _ ↦ by norm_cast

theorem costCode {x : Ω → Triple} (f : ∀ i, (L i).Fits (T i))
    (data : SP E (fun i ↦ (T i).input (e i))) (key : SP E (fun i ↦ .integerVector (x i)))
    (ok : ∀ i, (L i).inside (x i)) : SP E (fun i ↦ .rat ((L i).C (x i))) := by
  let best := fun i j ↦ (T i).q j = x i ∧
    ∀ k, (T i).q k = x i → (T i).c j ≤ (T i).c k
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j,hj,eq⟩ := (f i).attains _ (ok i)
    exact ⟨j,hj,fun k hk ↦ by rw [eq,← hk]; exact (f i).minimum k⟩
  have index := data.len.selectIndex (R := best) ex ?_
  · refine (data.get index).snd.snd.congr fun i ↦ ?_
    obtain ⟨hj,win⟩ := pick_spec (ex i)
    obtain ⟨k,hk,eq⟩ := (f i).attains _ (ok i)
    have le := (f i).minimum (pick (ex i))
    rw [hj] at le
    exact congrArg (fun z : ℤ ↦ Value.rat z) (((win k hk).trans_eq eq).antisymm le)
  intro _ l j
  have first := (data.pull l).get (i := fun i ↦ i.2) j
  refine ((sameCode first.fst (key.pull l)).conj (Q := fun _ _ ↦ True) ?_).iff fun _ ↦ Iff.rfl
  refine (data.len.pull l).all (R := fun i k ↦ (T i.1).q k = x i.1 →
    (T i.1).c i.2 ≤ (T i.1).c k) fun _ r k ↦ ?_
  have second := (data.pull (r.trans l)).get (i := fun i ↦ i.2) k
  exact (sameCode second.fst (key.pull (r.trans l))).imp
    (((first.snd.snd.pull r).leQ second.snd.snd).iff fun _ ↦ Int.cast_le)

theorem rectCode (h : Read E L) (f : ∀ i, (L i).Fits (T i))
    (data : SP E (fun i ↦ (T i).input (e i)))
    (row : SP E (fun i ↦ .idx (r i))) (col : SP E (fun i ↦ .idx (a i)))
    (hr : ∀ i, r i ≤ (L i).p) (ha : ∀ i, a i ≤ (L i).m) :
    SP E (fun i ↦ .rat ((L i).val (rect (L i).p (r i) (a i)))) :=
  costCode f data (h.keyCode row col hr ha) fun i ↦ (f i).admits (rect_slots (hr i) (ha i))

end GroupOptimization.GeneralDeltaIP.FlowScalar.Layout
