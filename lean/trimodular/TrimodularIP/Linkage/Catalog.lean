import TrimodularIP.Linkage.Listing

/-! # Consequences if two covers do not suffice -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {q : Fin n → ℤ}

structure Catalog (h : LocalData D F γ I) (J : Finset ι) (r : Fin n → ℤ) : Prop where
  excludes : Excludes D F γ
  sub : J ⊆ I
  ray : PositionRay D r
  zero : realVec r ∈ kernel D I
  cases : CrossingCase D F I J (realVec r)
  start : ∃ S k, ListEntry h J (realVec r) S k
  no : ¬ TwoCovers h J

def AvoidAll (D : Matrix ι (Fin n) ℤ) (I J : Finset ι) (d : Fin n → ℝ) :=
  ∀ i ∈ J, ∀ x ∈ Lifts D I i, Avoids D d x

namespace Catalog

variable (C : Catalog h J r)
include C

theorem entries (hi : i ∈ J) (hj : j ∈ J) :
    ∃ S k, ListEntry h J (realVec r) S k ∧ i ∈ S ∧ j ∈ S := by
  have one : ∃ S k, ListEntry h J (realVec r) S k ∧ i ∈ S := by
    obtain ⟨S,k,L⟩ := C.start
    by_cases hi' : i ∈ S
    · exact ⟨_,_,L,hi'⟩
    obtain ⟨a,ha,_⟩ := L.pair
    have hf := L.negative_partner C.ray C.zero L.first C.sub C.excludes ha hi hi'
    obtain ⟨T,l,L',_,hit⟩ := listed h C.excludes C.ray C.zero C.sub C.cases (L.sub ha) hi
      (by rintro rfl; contradiction) hf
    exact ⟨_,_,L',hit⟩
  obtain ⟨S,k,L,hi'⟩ := one
  by_cases hj' : j ∈ S
  · exact ⟨_,_,L,hi',hj'⟩
  exact listed h C.excludes C.ray C.zero C.sub C.cases hi hj (by rintro rfl; contradiction)
    (L.negative_partner C.ray C.zero L.first C.sub C.excludes hi' hj hj')

theorem noMulti : NoMulti D I J := by
  intro q hq ht
  by_contra! hn
  obtain ⟨T,hT,hm⟩ := markedTriple h C.excludes hq hn
  obtain ⟨i,j,a,_,_,_,rfl⟩ := card_eq_three.mp hm.1
  have hsub := hT.trans ht
  obtain ⟨S,k,L,hi,hj⟩ := C.entries (hsub (show i ∈ _ by simp)) (hsub (show j ∈ _ by simp))
  exact L.clear _ hi _ hj _ (hsub (show a ∈ _ by simp)) hm

theorem avoid (L : ListEntry h J (realVec r) S k) (hr : PositionRay D q)
    (he : realVec q ∈ kernel D I) (hk : centered F k (realVec q) = -1) :
    AvoidAll D I J (realVec q) := by
  have linked (a b) (ha : a ∈ S) (hb : b ∈ J) (hb' : b ∉ S) :
      ∃ l, centered F l (realVec q) = -1 ∧ Universal D I (centered F l) a ∧
        Universal D I (centered F l) b := by
    have hf := L.negative_partner hr he hk C.sub C.excludes ha hb hb'
    obtain ⟨P,hp,hf',hpos⟩ := (certificates h C.excludes (L.cover.1 ha) (C.sub hb)
      (show a ≠ b by rintro rfl; contradiction)).resolve_left hf.1
    have h₁ := hpos a (by simp)
    have h₂ := hpos b (by simp)
    obtain ⟨l,m,rfl,hl,_⟩ := hf.2 _ hp hf' h₁ h₂
    exact ⟨l,hl,diff_universal h h₁,diff_universal h h₂⟩
  rintro i hi _ ⟨t,ht,rfl⟩
  have ex : ∃ l, centered F l (realVec q) = -1 ∧ Universal D I (centered F l) i := by
    by_cases hi' : i ∈ S
    · exact ⟨_,hk,L.universal hi'⟩
    obtain ⟨a,ha,_⟩ := L.pair
    obtain ⟨l,hl,_,hu⟩ := linked _ _ ha hi hi'
    exact ⟨_,hl,hu⟩
  obtain ⟨l,hl,hu⟩ := ex
  have hd := Set.disjoint_left.mp (disjoint_lift h (C.sub hi) ht hu hr he hl)
  intro j hj
  simp only [position_apply,← realVec_mulVec,realVec_apply,ne_eq,Int.cast_eq_zero] at hj ⊢
  by_contra hn
  exact hd (a := j) hn hj

theorem avoids : AvoidAll D I J (realVec r) := by
  obtain ⟨S,k,L⟩ := C.start
  exact C.avoid L C.ray C.zero L.first

end Catalog

end GroupOptimization.TrimodularIP.Linkage
