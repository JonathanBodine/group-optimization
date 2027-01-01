import GeneralDeltaIP.Paper3.WallProgramCrop
import GeneralDeltaIP.WallGraphSector.Results

/-! # A physical routing lemma with local certificates

Strengthen the corridor and drawing constructions from WallGraphCorridors,
WallGraphDraw and WallGraphEdges. Each path stays in the two incident
bags, and its selected edges force equality between the two centers
for every locally constant potential.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

namespace Wiring

variable {M V E H : Type} {a b : M → V} {X Y : Set M} {l r : E → H} {R : H → Set V}

open private across from GeneralDeltaIP.WallGraphCorridors.Results

theorem localCorridors [Fintype E] (thin : Interior.ThinGraph l r) (model : Model a b X l r R) :
    ∃ o C, (∀ h, o h ∈ R h) ∧ (∀ i, C i ⊆ R (l i) ∪ R (r i)) ∧ Corridor a b X l r o C := by
  choose u hu v hv edge using model.crosses
  let I (h : H) := {i | l i = h ∨ r i = h}
  let p (h : H) (i : I h) := if l i.val = h then u i.val else v i.val
  have inside (h : H) (i : I h) : p h i ∈ R h := by
    obtain ⟨i,hi⟩ := i
    change (if l i = h then u i else v i) ∈ R h
    split
    · next eq => rw [← eq]; exact hu _
    next ne => exact (hi.resolve_left ne) ▸ hv i
  have degree (h : H) : Nat.card ↥(I h) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact thin.2 h
  choose o A fan using fun h ↦
    arms a b X (R h) (p h) (model.tied h) (model.live h) (inside h) (degree h)
  let C (i : E) := A (l i) ⟨i,.inl rfl⟩ ∪ A (r i) ⟨i,.inr rfl⟩
  have part (i : E) (x : V) (hx : x ∈ C i) :
      ∃ h, ∃ hi : i ∈ I h, x ∈ A h ⟨i,hi⟩ := by
    rcases hx with left|right
    · exact ⟨l i,.inl rfl,left⟩
    exact ⟨r i,.inr rfl,right⟩
  refine ⟨o,C,fun h ↦ (fan h).1,?_,?_,?_,?_,?_⟩
  · intro i x hx
    rcases hx with h|h
    · exact Or.inl (((fan (l i)).2.1 ⟨i,.inl rfl⟩).1 h)
    exact Or.inr (((fan (r i)).2.1 ⟨i,.inr rfl⟩).1 h)
  · intro h k eq
    exact model.apart h k (o h) (fan h).1 (eq.symm ▸ (fan k).1)
  · intro i
    obtain ⟨_,ol,ul,tl⟩ := (fan (l i)).2.1 ⟨i,.inl rfl⟩
    obtain ⟨_,orr,vr,tr⟩ := (fan (r i)).2.1 ⟨i,.inr rfl⟩
    refine ⟨.inl ol,.inr orr,across tl tr ?_ ?_ (edge i)⟩
    · simpa [p] using ul
    simpa [p,thin.1 i] using vr
  · intro i h hit
    obtain ⟨k,hk,mem⟩ := part i (o h) hit
    have eq := model.apart k h (o h) (((fan k).2.1 ⟨i,hk⟩).1 mem) (fan h).1
    subst k
    exact hk
  intro i j ne x xi xj
  obtain ⟨h,hi,first⟩ := part i x xi
  obtain ⟨k,hj,second⟩ := part j x xj
  have eq := model.apart h k x (((fan h).2.1 ⟨i,hi⟩).1 first) (((fan k).2.1 ⟨j,hj⟩).1 second)
  subst k
  exact ⟨h,((fan h).2.2 ⟨i,hi⟩ ⟨j,hj⟩
    (fun e ↦ ne (congrArg Subtype.val e)) x first second).symm⟩


open Subdivision

def Connects (a b : M → V) (X : Set M) (A : Set V) (u v : V) : Prop :=
  ∀ w : Bits V, (∀ x ∈ A, ∀ y ∈ A, Adj a b X x y → w x = w y) → w u = w v

theorem capture [Fintype E] (dist : BoxGrid.Distinct l r) (thin : Interior.ThinGraph l r)
    (model : Model a b X l r R) :
    ∃ (T : Mapping a b X l r) (o : H → V), (∀ h, o h ∈ R h) ∧
      ∀ i, Connects a b (Set.range T.steps) (R (l i) ∪ R (r i)) (o (l i)) (o (r i)) := by
  obtain ⟨o,C,base,inside,corridors⟩ := localCorridors thin model
  obtain ⟨inj,joined,limits,meet⟩ := corridors
  have each (i : E) : ∃ d : ℕ, ∃ p : Fin (d+1+1) → V, Walk a b X p ∧
      p 0 = o (l i) ∧ p (Fin.last (d+1)) = o (r i) ∧ Set.range p ⊆ C i := by
    obtain ⟨left,right,tie⟩ := joined i
    obtain ⟨n,p,walk,first,last,sub⟩ := travel a b X _ tie _ left _ right
    cases n with
    | zero =>
      exact (dist.1 i (inj (first.symm.trans last))).elim
    | succ d => exact ⟨d,p,walk,first,last,sub⟩
  choose d p walk first last sub using each
  let mid := fun i (j : Fin (d i)) ↦ p i j.castSucc.succ
  have inner (i) (j : Fin (d i)) : mid i j ∈ C i :=
    sub i (Set.mem_range_self _)
  have fresh (i) (j : Fin (d i)) (h) : mid i j ≠ o h := by
    intro eq
    have hit : o h ∈ C i := eq ▸ inner i j
    rcases limits i h hit with rfl|rfl
    · have num := (walk i).1 (eq.trans (first i).symm)
      simp at num
    have num := (walk i).1 (eq.trans (last i).symm)
    have := congrArg Fin.val num
    simp only [Fin.val_succ,Fin.val_castSucc,Fin.val_last] at this
    omega
  let q : Nodes H d → V := Sum.elim o fun i ↦ mid i.1 i.2
  have qi : Injective q := by
    rintro (h|⟨i,j⟩) (g|⟨k,z⟩) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (fresh k z h eq.symm).elim
    · exact (fresh i j g eq).elim
    change mid i j = mid k z at eq
    by_cases h : i = k
    · subst k
      have num := (walk i).1 eq
      have val := congrArg Fin.val num
      have same : j = z := Fin.ext (by simpa using val)
      rw [same]
    obtain ⟨y,hy⟩ := meet i k h _ (inner i j) (eq.symm ▸ inner k z)
    exact (fresh i j y hy.symm).elim
  have adj : ∀ i, Adj a b X (q (source l d i)) (q (target r d i)) := by
    rintro ⟨i,j⟩
    have src : q (source l d ⟨i,j⟩) = p i j.castSucc := by
      cases j using Fin.cases
      · exact (first i).symm
      rfl
    have tgt : q (target r d ⟨i,j⟩) = p i j.succ := by
      cases j using Fin.lastCases
      · rw [target,Fin.lastCases_last,Fin.succ_last]
        exact (last i).symm
      simp only [target,Fin.lastCases_castSucc]
      rfl
    rw [src,tgt]
    exact (walk i).2 j
  choose f part joins using adj
  have fi : Injective f := by
    intro i j eq
    have hj := joins j
    rw [← eq] at hj
    apply (simpleSteps l r d dist).2
    rcases joins i with ⟨u,v⟩|⟨u,v⟩ <;> rcases hj with ⟨w,x⟩|⟨w,x⟩
    · exact .inl ⟨qi (u.symm.trans w),qi (v.symm.trans x)⟩
    · exact .inr ⟨qi (u.symm.trans w),qi (v.symm.trans x)⟩
    · exact .inr ⟨qi (v.symm.trans x),qi (u.symm.trans w)⟩
    exact .inl ⟨qi (v.symm.trans x),qi (u.symm.trans w)⟩
  refine ⟨⟨d,q,f,qi,fi,part,joins⟩,o,base,?_⟩
  intro i w step
  have onPath (j : Fin (d i+1+1)) : p i j ∈ R (l i) ∪ R (r i) :=
    inside i (sub i (Set.mem_range_self _))
  have flat (j : Fin (d i+1+1)) : w (p i j) = w (p i 0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have src : q (source l d ⟨i,j⟩) = p i j.castSucc := by
        cases j using Fin.cases
        · exact (first i).symm
        rfl
      have tgt : q (target r d ⟨i,j⟩) = p i j.succ := by
        cases j using Fin.lastCases
        · rw [target,Fin.lastCases_last,Fin.succ_last]
          exact (last i).symm
        simp only [target,Fin.lastCases_castSucc]
        rfl
      have hit := joins ⟨i,j⟩
      rw [src,tgt] at hit
      exact (step _ (onPath j.castSucc) _ (onPath j.succ)
        ⟨f ⟨i,j⟩,Set.mem_range_self _,hit⟩).symm.trans ih
  rw [← first i,← last i]
  exact (flat _).symm

end Wiring

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
