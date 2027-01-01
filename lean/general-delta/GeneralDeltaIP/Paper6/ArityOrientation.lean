import GeneralDeltaIP.Paper6.ArityClique

/-! # Every low cut places all but at most one clique label on one shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E : Type} {U : Space E} {K D : Set E} {m : ℕ} {t : Edge m → E}

namespace Complete

variable (h : Complete U m t)
include h

theorem live : ∀ j ∈ Set.range t, Live U j := by
  rintro _ ⟨e,rfl⟩
  obtain ⟨x,hx,eq⟩ := h.all (Pi.single (Edge.src e) 1)
  exact ⟨x,hx,by simp [eq,Edge.voltage,Pi.single_eq_of_ne (Edge.lt e).ne']⟩

theorem third (v w : Node m) : ∃ z : Node m, z ≠ v ∧ z ≠ w := by
  by_contra! none
  have sub : (Set.univ : Set (Node m)) ⊆ {v,w} := by
    intro z _
    by_cases eq : z = v
    · exact .inl eq
    exact .inr (none z eq)
  have small : ({v,w} : Set (Node m)).ncard ≤ 2 := by
    by_cases eq : v = w <;> simp [eq]
  have le := (Set.ncard_le_ncard sub).trans small
  simp [Node] at le
  have := h.large
  omega

theorem redundant : Redundant U (Set.range t) := by
  intro x hx one j hj
  by_contra nz
  obtain ⟨e,rfl⟩ := hj
  obtain ⟨a,eq⟩ := h.view x hx
  have forced (y z : Node m) (hit : a y ≠ a z) : z = Edge.src e ∨ z = Edge.dst e := by
    rcases lt_or_gt_of_ne (show y ≠ z from fun same ↦ hit (congrArg _ same)) with lt|gt
    · let f : Edge m := ⟨(y,z),lt⟩
      have ok : x (t f) ≠ 0 := (eq f).trans_ne (sub_ne_zero.mpr hit)
      have same : f = e := h.inj (one ⟨⟨f,rfl⟩,ok⟩ ⟨⟨e,rfl⟩,nz⟩)
      exact Or.inr (congrArg Edge.dst same)
    let f : Edge m := ⟨(z,y),gt⟩
    have ok : x (t f) ≠ 0 := (eq f).trans_ne (sub_ne_zero.mpr hit.symm)
    have same : f = e := h.inj (one ⟨⟨f,rfl⟩,ok⟩ ⟨⟨e,rfl⟩,nz⟩)
    exact Or.inl (congrArg Edge.src same)
  obtain ⟨z,p,q⟩ := h.third (Edge.src e) (Edge.dst e)
  have same (y) : a y = a z := by_contra fun ne ↦ (forced y z ne).elim p q
  exact nz ((eq e).trans (sub_eq_zero.mpr ((same _).trans (same _).symm)))

def Vanish (U : Space E) (t : Edge m → E) (D : Set E) :=
  ∀ x ∈ U, support x ⊆ D → ∀ e, x (t e) = 0

theorem side (D : Set E) : Vanish U t D ∨ Vanish U t Dᶜ := by
  by_contra fail
  obtain ⟨l,r⟩ := not_or.mp fail
  unfold Vanish at l r
  push Not at l r
  obtain ⟨x,hx,sx,e,ne⟩ := l
  obtain ⟨y,hy,sy,f,nf⟩ := r
  obtain ⟨a,ax⟩ := h.view x hx
  obtain ⟨b,by'⟩ := h.view y hy
  obtain ⟨i,ai,bi⟩ := Edge.sep ((ax e).symm.trans_ne ne) ((by' f).symm.trans_ne nf)
  exact sy ((by' i).trans_ne bi) (sx ((ax i).trans_ne ai))

theorem one [Fintype E] (van : Vanish U t D) (small : cutOrder U D ≤ 1) :
    One (Set.range t) D := by
  rintro _ ⟨⟨e,rfl⟩,he⟩ _ ⟨⟨f,rfl⟩,hf⟩
  obtain ⟨P⟩ := Wing.chart_exists U D
  have keep : ∀ a, ∃ x ∈ P.space, ∀ i, x (t i) = Edge.voltage a i := by
    intro a
    obtain ⟨x,hx,eq⟩ := h.all a
    obtain ⟨z,hz,sub,pin⟩ := (P.basis x).exists
    refine ⟨x-z,Wing.mem_center_iff.mpr ⟨U.sub_mem hx hz,
      fun i hi ↦ sub_eq_zero.mpr (pin _ ⟨P.inside hi,hi⟩).symm⟩,
      fun i ↦ by simp [van z hz sub i,eq]⟩
  have full (i) : Live P.space (t i) := by
    obtain ⟨x,hx,eq⟩ := keep (Pi.single (Edge.src i) 1)
    exact ⟨x,hx,by simp [eq,Edge.voltage,Pi.single_eq_of_ne (Edge.lt i).ne']⟩
  apply congrArg t
  apply Edge.simple
  intro a
  obtain ⟨x,hx,eq⟩ := keep a
  rw [← eq,← eq]
  exact ((full e).tests he (P.rank.trans_le small)).agree hf (full f) x hx

theorem anchors [Fintype E] : Anchors U (Set.range t) := by
  refine ⟨(Edge.many h.large).trans (Nat.card_le_card_of_injective (Set.rangeFactorization t)
    (fun _ _ eq ↦ h.inj (congrArg Subtype.val eq))),?_⟩
  intro D small
  exact (h.side D).imp (fun v ↦ h.one v small) (fun v ↦ h.one v (by rwa [cutOrder_compl]))

end Complete

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
