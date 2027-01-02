import GroupOptimization.DeltaModularIP.Shared.BinaryCode.BinaryDual
import GroupOptimization.DeltaModularIP.Shared.Stable.WalkCode

/-! # Choosing between two options with unary and pair restrictions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TwoChoice

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable
open scoped Classical

variable {n m : ℕ} {H : Node (Fin n) → Node (Fin n) → Prop}
    {x y : Node (Fin n)} {u : Fin n → Bool}

def opposite (x : Node (Fin n)) := (x.1,!x.2)

def avoids (H : Node (Fin n) → Node (Fin n) → Prop) (u : Fin n → Bool) :=
  ∀ i j, ¬ H (i,u i) (j,u j)

def arrows (H : Node (Fin n) → Node (Fin n) → Prop) :
    Finset (Node (Fin n) × Node (Fin n)) :=
  {p | H p.1 (opposite p.2) ∨ H (opposite p.2) p.1}

def literals (n : ℕ) := (Numbering.fin n).node

def past (H : Node (Fin n) → Node (Fin n) → Prop) (x : Node (Fin n)) :
    Finset (Fin (literals n).n) :=
  {i | CanReach (arrows H) ((literals n).e i) x}

def wins (A B : Finset (Fin m)) :=
  ∃ i ∈ A, i ∉ B ∧ ∀ j ∈ B, j < i → j ∈ A

def pick (H : Node (Fin n) → Node (Fin n) → Prop) (i : Fin n) :=
  decide (wins (past H (i,true)) (past H (i,false)))

def bits (u : Fin n → Bool) := Value.vec n fun i ↦ .bit (u i)

def table (H : Node (Fin n) → Node (Fin n) → Prop) (a b : Bool) :=
  Value.vec n fun i ↦ .vec n fun j ↦ .bit (decide (H (i,a) (j,b)))

end GroupOptimization.DeltaModularIP.Shared.TwoChoice

end

/-! # Choosing literals by lexicographic comparison of their predecessors -/

namespace GroupOptimization.DeltaModularIP.Shared.TwoChoice

open Finset Stable
open scoped Classical

variable {m n : ℕ} {A B C D : Finset (Fin m)}
    {H : Node (Fin n) → Node (Fin n) → Prop} {x y : Node (Fin n)}
    {u : Fin n → Bool}

private theorem total (ne : A ≠ B) : wins A B ∨ wins B A := by
  let S := A \ B ∪ B \ A
  have nonempty : S.Nonempty := by
    by_contra h
    apply ne
    ext i
    exact ⟨fun ha ↦ by_contra fun hb ↦ h ⟨i,mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha,hb⟩))⟩,
      fun hb ↦ by_contra fun ha ↦ h ⟨i,mem_union.mpr (.inr (mem_sdiff.mpr ⟨hb,ha⟩))⟩⟩
  let i := S.min' nonempty
  have first (j) (lt : j < i) : j ∉ S := fun hj ↦ lt.not_ge (S.min'_le j hj)
  rcases mem_union.mp (S.min'_mem nonempty) with h | h
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    exact Or.inl ⟨i,ha,hb,fun j hj lt ↦ by_contra fun hja ↦
      first j lt (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hj,hja⟩)))⟩
  obtain ⟨hb,ha⟩ := mem_sdiff.mp h
  exact Or.inr ⟨i,hb,ha,fun j hj lt ↦ by_contra fun hjb ↦
    first j lt (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hj,hjb⟩)))⟩

private theorem asymmetric (h : wins A B) : ¬ wins B A := by
  obtain ⟨i,hi,ni,fi⟩ := h
  rintro ⟨j,hj,nj,fj⟩
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact ni (fj i hi lt)
  · exact ni hj
  exact nj (fi j hj gt)

private theorem grow (h : wins A B) (left : A ⊆ C) (right : D ⊆ B) : wins C D := by
  obtain ⟨i,hi,ni,first⟩ := h
  exact ⟨i,left hi,fun hh ↦ ni (right hh),fun j hj lt ↦ left (first j (right hj) lt)⟩

private theorem past_mono (edge : (x,y) ∈ arrows H) : past H x ⊆ past H y := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,.tail (mem_filter.mp hi).2 edge⟩

private theorem forced (sat : avoids H u) (path : CanReach (arrows H) x y)
    (start : x.2 = u x.1) : y.2 = u y.1 := by
  induction path with
  | refl => exact start
  | @tail a b _ edge ih =>
    by_contra ne
    have pos : a = (a.1,u a.1) := Prod.ext rfl ih
    have neg : opposite b = (b.1,u b.1) := by
      refine Prod.ext rfl ?_
      change (!b.2) = u b.1
      exact (by decide : ∀ x y : Bool, x ≠ y → (!x) = y) _ _ ne
    have clash : H a (opposite b) ∨ H (opposite b) a := (mem_filter.mp edge).2
    rw [neg,pos] at clash
    exact clash.elim (sat _ _) (sat _ _)

private theorem distinct (sat : avoids H u) (i : Fin n) :
    past H (i,true) ≠ past H (i,false) := by
  intro eq
  have same : past H (i,u i) = past H (i,!(u i)) := by
    cases u i
    · exact eq.symm
    exact eq
  obtain ⟨j,hj⟩ := (literals n).e.surjective (i,u i)
  have mem : j ∈ past H (i,u i) := mem_filter.mpr ⟨mem_univ _,by rw [hj]; exact .refl⟩
  rw [same] at mem
  have path := (mem_filter.mp mem).2
  rw [hj] at path
  have bad : (!(u i)) = u i := forced sat path rfl
  simp at bad

private theorem picked (sat : avoids H u) (i : Fin n) :
    wins (past H (i,pick H i)) (past H (opposite (i,pick H i))) := by
  by_cases h : wins (past H (i,true)) (past H (i,false))
  · rw [pick,decide_eq_true h]
    exact h
  rw [pick,decide_eq_false h]
  exact (total (distinct sat i)).resolve_left h

theorem correct :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {n : ℕ} (H : Node (Fin n) → Node (Fin n) → Prop),
      (∃ u, avoids H u) ↔ avoids H (pick H) := by
  intro n H
  refine ⟨?_,fun h ↦ ⟨_,h⟩⟩
  rintro ⟨u,sat⟩ i j clash
  let x := (i,pick H i)
  let y := (j,pick H j)
  have inv (a : Node (Fin n)) : opposite (opposite a) = a := by simp [opposite]
  have xy : (x,opposite y) ∈ arrows H := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inl (by change H x (opposite (opposite y)); rw [inv]; exact clash)⟩
  have yx : (y,opposite x) ∈ arrows H := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inr (by change H (opposite (opposite x)) y; rw [inv]; exact clash)⟩
  exact asymmetric (picked sat j) (grow (picked sat i) (past_mono xy) (past_mono yx))

end GroupOptimization.DeltaModularIP.Shared.TwoChoice

/-! # Evaluating the four conflict tables and building the implication graph -/

namespace GroupOptimization.DeltaModularIP.Shared.TwoChoice

open GroupSFM GroupSFM.Machine Stable
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {H : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop}

theorem cellCode {j k : ∀ i, Fin (n i)} {a b : Ω → Bool}
    (data : ∀ u v, SP E (fun i ↦ table (H i) u v))
    (x : SP E (fun i ↦ .idx (j i).val)) (y : SP E (fun i ↦ .idx (k i).val))
    (u : SP E (fun i ↦ .bit (a i))) (v : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ .bit (decide (H i (j i,a i) (k i,b i)))) := by
  have first : SP E (fun i ↦ .bit (decide (a i = true))) := u.congr fun _ ↦ by simp
  have last : SP E (fun i ↦ .bit (decide (b i = true))) := v.congr fun _ ↦ by simp
  have read (p q : Bool) := ((data p q).get (i := j) x).get (i := k) y
  refine (first.ite (last.ite (read true true) (read true false))
    (last.ite (read false true) (read false false))).congr fun i ↦ ?_
  cases a i <;> cases b i <;> simp

private theorem arrowCode {s t : ∀ i, Node (Fin (n i))}
    (data : ∀ a b, SP E (fun i ↦ table (H i) a b))
    (x : SP E (fun i ↦ (literals (n i)).key (s i)))
    (y : SP E (fun i ↦ (literals (n i)).key (t i))) :
    SP E (fun i ↦ .bit (decide ((s i,t i) ∈ arrows (H i)))) := by
  have size : SP E (fun i ↦ .idx (n i)) := (data false false).len
  obtain ⟨p,u⟩ := WalkLP.nodeParts (u := s) size x
  obtain ⟨q,v⟩ := WalkLP.nodeParts (u := t) size y
  have left : SP E (fun i ↦ .bit (s i).2) := by
    refine (u.eqFin (WalkLP.side true)).congr fun i ↦ ?_
    simp [Numbering.binary.e.symm.injective.eq_iff]
  have right : SP E (fun i ↦ .bit (!(t i).2)) := by
    refine (v.eqFin (WalkLP.side false)).congr fun i ↦ ?_
    simp [Numbering.binary.e.symm.injective.eq_iff]
  refine ((cellCode data p q left right).disj (cellCode data q p right left)).iff fun i ↦ ?_
  rw [arrows,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

theorem arrowsCode :
    open Finset Matrix Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
      {H : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop},
      (∀ a b, SP E (fun i ↦ table (H i) a b)) →
      SP E (fun i ↦ (literals (n i)).edges (arrows (H i))) := by
  intro Ω E n H data
  have size : SP E (fun i ↦ .idx (literals (n i)).n) :=
    WalkLP.statesCount (n := n) (data false false).len
  refine size.vec fun _ l x ↦ (size.pull l).vec fun D r y ↦ ?_
  refine (arrowCode (E := D) (H := fun i ↦ H i.1.1)
    (s := fun i ↦ (literals (n i.1.1)).e i.1.2) (t := fun i ↦ (literals (n i.1.1)).e i.2)
    (fun a b ↦ (data a b).pull (r.trans l)) ?_ ?_).congr
      fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  · exact (x.pull r).congr fun _ ↦ by simp only [Numbering.key,Equiv.symm_apply_apply]
  exact y.congr fun _ ↦ by simp only [Numbering.key,Equiv.symm_apply_apply]

end GroupOptimization.DeltaModularIP.Shared.TwoChoice

/-! # Comparing sets of predecessors in the implication graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TwoChoice

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable
open scoped Classical

theorem winsCode :
    ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
      {A B : ∀ i, Finset (Fin (m i))},
      SP E (fun i ↦ .mask (A i)) → SP E (fun i ↦ .mask (B i)) →
      SP E (fun i ↦ .bit (decide (wins (A i) (B i)))) := by
  intro Ω E n A B a b
  refine (a.len.any (R := fun i j ↦ j ∈ A i ∧ j ∉ B i ∧
    ∀ k ∈ B i, k < j → k ∈ A i) ?_).iff fun _ ↦ Iff.rfl
  intro D l j
  have rest : SP D (fun i : Steps n ↦ .bit (decide (∀ k ∈ B i.1, k < i.2 → k ∈ A i.1))) := by
    refine (a.len.pull l).all (R := fun (i : Steps n) k ↦ k ∈ B i.1 → k < i.2 → k ∈ A i.1) fun _ t k ↦ ?_
    exact ((b.pull (t.trans l)).mem k).imp
      (((k.lt (j.pull t)).iff (B := fun i ↦ i.2 < i.1.2) (fun _ ↦ Iff.rfl)).imp
        ((a.pull (t.trans l)).mem k))
  exact ((a.pull l).mem j).conj (((b.pull l).mem j).neg.conj rest)

theorem pastCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {H : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop}
    {x : ∀ i, Node (Fin (n i))}
    (arcs : SP E (fun i ↦ (literals (n i)).edges (arrows (H i))))
    (key : SP E (fun i ↦ (literals (n i)).key (x i))) :
    SP E (fun i ↦ .mask (past (H i) (x i))) := by
  refine arcs.len.mask fun _ l j ↦ ?_
  have first : SP _ (fun i : Steps (fun i ↦ (literals (n i)).n) ↦
      (literals (n i.1)).key ((literals (n i.1)).e i.2)) :=
    j.congr fun i ↦ by simp [Numbering.key]
  exact (Numbering.canReachCode (arcs.pull l) first (key.pull l)).iff fun _ ↦ by simp [past]

end GroupOptimization.DeltaModularIP.Shared.TwoChoice

end

/-! # A uniform algorithm for unary and pair constraints with two choices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TwoChoice

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable
open scoped Classical

theorem program :
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
      {H : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop},
      (∀ a b, SP E (fun i ↦ table (H i) a b)) →
      SP E (fun i ↦ bits (pick (H i))) ∧ SP E (fun i ↦ .bit (decide (∃ u, avoids (H i) u))) := by
  intro Ω E n H data
  have arcs := arrowsCode data
  have len := (data false false).len
  have ans : SP E (fun i ↦ bits (pick (H i))) := by
    refine len.vec fun _ l j ↦ ?_
    have side (b : Bool) := pastCode
      (H := fun i : Steps n ↦ H i.1) (x := fun i ↦ (i.2,b))
      (arcs.pull l) (WalkLP.nodeKey j b)
    exact winsCode (side true) (side false)
  refine ⟨ans, (len.all (R := fun i j ↦ ∀ k, ¬ H i (j,pick (H i) j) (k,pick (H i) k)) ?_).iff
    (fun i ↦ (correct (H i)).symm)⟩
  intro _ l j
  have x := (ans.pull l).get (i := fun i ↦ i.2) j
  refine (len.pull l).all (R := fun (i : Steps n) k ↦
    ¬ H i.1 (i.2,pick (H i.1) i.2) (k,pick (H i.1) k)) fun _ q k ↦ ?_
  have y := (ans.pull (q.trans l)).get (i := fun i ↦ i.2) k
  exact (cellCode (H := fun i ↦ H i.1.1) (j := fun i ↦ i.1.2) (k := fun i ↦ i.2)
    (fun a b ↦ (data a b).pull (q.trans l)) (j.pull q) k (x.pull q) y).neg

end GroupOptimization.DeltaModularIP.Shared.TwoChoice

end
