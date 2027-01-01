import GeneralDeltaIP.TorsoCore.Results
import GeneralDeltaChallenges.Paper3WallRural

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Flap

open Binary Relations WallGraph Torso Function
open scoped Classical

/-! ## The physical flaps and their exact boundaries -/

variable {E V : Type} {a b : E → V} {H : Set E} {A Z T S K : Set V}
    {t : E → Set V} {x y : V} {e : E}

def meets (a b : E → V) (e : E) (x : V) := a e = x ∨ b e = x

theorem touch : x ∈ vertices a b H ↔ ∃ e ∈ H, meets a b e x := by
  constructor
  · rintro (⟨e,h,rfl⟩|⟨e,h,rfl⟩)
    · exact ⟨e,h,.inl rfl⟩
    exact ⟨e,h,.inr rfl⟩
  rintro ⟨e,h,l|r⟩
  · exact .inl ⟨e,h,l⟩
  exact .inr ⟨e,h,r⟩

structure Coloring (a b : E → V) (H : Set E) (A Z : Set V) (t : E → Set V) : Prop where
  ends : vertices a b H ⊆ A
  direct : ∀ e ∈ H, a e ∈ Z → b e ∈ Z → t e = {a e,b e}
  off : ∀ e ∈ H, ∀ T, Region a b H A Z T → (a e ∈ T ∨ b e ∈ T) → t e = fringe a b H Z T

theorem regionAt (h : x ∈ A \ Z) (a b : E → V) (H : Set E) :
    ∃ T, Region a b H A Z T ∧ x ∈ T := by
  obtain ⟨T,r,sub⟩ := (Torso.maximal a b H A Z).1 {x}
    (Set.singleton_subset_iff.mpr h) (Set.singleton_nonempty _)
    (by rintro _ _ _ rfl _ rfl; rfl)
  exact ⟨T,r,sub rfl⟩

theorem inRegion (R : Region a b H A Z T) (he : e ∈ H) (side : a e ∈ T ∨ b e ∈ T)
    (h : x ∈ A \ Z) (inc : meets a b e x) : x ∈ T := by
  rcases inc with rfl|rfl <;> rcases side with ha|hb
  · exact ha
  · exact R.full _ hb _ h ⟨e,he,.inr ⟨rfl,rfl⟩⟩
  · exact R.full _ ha _ h ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  exact hb

theorem color (sub : vertices a b H ⊆ A) (Z : Set V) :
    ∃ t, Coloring a b H A Z t := by
  have assign (e : E) : ∃ S : Set V, e ∈ H →
      (a e ∈ Z → b e ∈ Z → S = {a e,b e}) ∧
      ∀ T, Region a b H A Z T → (a e ∈ T ∨ b e ∈ T) → S = fringe a b H Z T := by
    by_cases he : e ∈ H
    · by_cases both : a e ∈ Z ∧ b e ∈ Z
      · refine ⟨_,fun _ ↦ ⟨fun _ _ ↦ rfl,?_⟩⟩
        rintro T R (l|r)
        · exact ((R.inside l).2 both.1).elim
        exact ((R.inside r).2 both.2).elim
      obtain ⟨x,hx,inc⟩ : ∃ x ∈ A \ Z, meets a b e x := by
        by_cases left : a e ∈ Z
        · exact ⟨_,⟨sub (.inr ⟨e,he,rfl⟩),fun h ↦ both ⟨left,h⟩⟩,.inr rfl⟩
        exact ⟨_,⟨sub (.inl ⟨e,he,rfl⟩),left⟩,.inl rfl⟩
      obtain ⟨T,R,xt⟩ := regionAt hx a b H
      refine ⟨fringe a b H Z T,fun _ ↦ ⟨fun l r ↦ (both ⟨l,r⟩).elim,?_⟩⟩
      intro U Q side
      rw [(Torso.maximal a b H A Z).2 T U R Q ⟨x,xt,inRegion Q he side hx inc⟩]
    exact ⟨∅,fun h ↦ (he h).elim⟩
  choose tag spec using assign
  exact ⟨tag,sub,fun e he ↦ (spec e he).1,fun e he ↦ (spec e he).2⟩

theorem Coloring.ofOutside (h : Coloring a b H A Z t) (he : e ∈ H)
    (inc : meets a b e x) (R : Region a b H A Z T) (hx : x ∈ T) :
    t e = fringe a b H Z T :=
  h.off _ he _ R (by rcases inc with rfl|rfl; exact .inl hx; exact .inr hx)

theorem Coloring.side (h : Coloring a b H A Z t) (he : e ∈ H) :
    (a e ∈ Z ∧ b e ∈ Z ∧ t e = {a e,b e}) ∨
    ∃ T, Region a b H A Z T ∧ (a e ∈ T ∨ b e ∈ T) ∧ t e = fringe a b H Z T := by
  by_cases l : a e ∈ Z
  · by_cases r : b e ∈ Z
    · exact .inl ⟨l,r,h.direct _ he l r⟩
    obtain ⟨T,R,hx⟩ := regionAt (show b e ∈ A \ Z from ⟨h.ends (.inr ⟨e,he,rfl⟩),r⟩) a b H
    exact .inr ⟨T,R,.inr hx,h.off _ he _ R (.inr hx)⟩
  obtain ⟨T,R,hx⟩ := regionAt (show a e ∈ A \ Z from ⟨h.ends (.inl ⟨e,he,rfl⟩),l⟩) a b H
  exact .inr ⟨T,R,.inl hx,h.off _ he _ R (.inl hx)⟩

theorem Coloring.retained (h : Coloring a b H A Z t) (he : e ∈ H) (hx : x ∈ Z)
    (inc : meets a b e x) : x ∈ t e := by
  rcases h.side he with ⟨_,_,eq⟩|⟨T,R,side,eq⟩
  · rw [eq]; rcases inc with rfl|rfl; exact .inl rfl; exact .inr rfl
  rw [eq]
  refine ⟨hx,?_⟩
  rcases inc with rfl|rfl <;> rcases side with l|r
  · exact ((R.inside l).2 hx).elim
  · exact ⟨_,r,e,he,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨_,l,e,he,.inl ⟨rfl,rfl⟩⟩
  exact ((R.inside r).2 hx).elim

theorem Coloring.internalEdge (h : Coloring a b H A Z t) (R : Region a b H A Z T)
    (hx : x ∈ T) (edge : Adj a b H x y) :
    Adj a b (H ∩ t ⁻¹' {fringe a b H Z T}) x y := by
  obtain ⟨e,he,ends⟩ := edge
  exact ⟨e,⟨he,h.ofOutside he (ends.imp And.left And.right) R hx⟩,ends⟩

theorem Coloring.internal (h : Coloring a b H A Z t) (hs : S ∈ t '' H) :
    Internal a b (H ∩ t ⁻¹' {S}) S := by
  obtain ⟨e,he,rfl⟩ := hs
  rcases h.side he with ⟨_,_,eq⟩|⟨T,R,_,eq⟩
  · have edge : Adj a b (H ∩ t ⁻¹' {t e}) (a e) (b e) := ⟨e,⟨he,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    intro x hx y hy
    refine ⟨∅,Set.empty_disjoint _,?_⟩
    rw [eq] at hx hy
    have single (v : V) : Tied a b (H ∩ t ⁻¹' {t e}) {v} := by
      rintro _ _ _ rfl _ rfl; rfl
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · simpa using single (a e)
    · simpa using (single _).adjoin rfl edge.flip
    · simpa using (single _).adjoin rfl edge
    simpa using single (b e)
  rw [eq]
  rintro x ⟨_,u,hu,ex⟩ y ⟨_,v,hv,ey⟩
  have conn : Tied a b (H ∩ t ⁻¹' {fringe a b H Z T}) T := by
    intro w same
    exact R.tied w (fun i hi j hj edge ↦ same i hi j hj (h.internalEdge R hi edge))
  exact ⟨T,Set.disjoint_left.mpr (fun _ hi hj ↦ (R.inside hi).2 hj.1),
    (conn.adjoin hv (h.internalEdge R hv ey)).adjoin (.inr hu) (h.internalEdge R hu ex)⟩

theorem Coloring.data (h : Coloring a b H A Z t) (small : Small a b H A Z)
    (hs : S ∈ t '' H) :
    S ⊆ Z ∧ S.ncard ≤ 3 ∧ S ⊆ vertices a b (H ∩ t ⁻¹' {S}) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x,y) ∈ roads a b H A Z := by
  obtain ⟨e,he,rfl⟩ := hs
  rcases h.side he with ⟨l,r,eq⟩|⟨T,R,_,eq⟩
  · rw [eq]
    refine ⟨Set.insert_subset l (Set.singleton_subset_iff.mpr r),?_,?_,?_⟩
    · exact (Set.ncard_insert_le _ _).trans (by simp)
    · exact Set.insert_subset (.inl ⟨e,⟨he,eq⟩,rfl⟩)
        (Set.singleton_subset_iff.mpr (.inr ⟨e,⟨he,eq⟩,rfl⟩))
    rintro x (rfl|rfl) y (rfl|rfl) ne
    · exact (ne rfl).elim
    · exact ⟨l,r,ne,.inl ⟨e,he,.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨r,l,ne,.inl ⟨e,he,.inr ⟨rfl,rfl⟩⟩⟩
    exact (ne rfl).elim
  rw [eq]
  refine ⟨fun _ h ↦ h.1,small T R.inside R.tied,?_,
    fun x hx y hy ne ↦ ⟨hx.1,hy.1,ne,.inr ⟨T,R,hx,hy⟩⟩⟩
  rintro x ⟨_,u,hu,ex⟩
  obtain ⟨i,hi,l|r⟩ := h.internalEdge R hu ex
  · exact .inr ⟨i,hi,l.2⟩
  exact .inl ⟨i,hi,r.1⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
