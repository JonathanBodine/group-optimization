import GeneralDeltaIP.AstraDisk.Protect
import GeneralDeltaIP.AstraDisk.GoodRegion

/-! # Retaining all physical coefficients and every nonexceptional reading off the corner -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Module Cap Saturation Replication
open Subdivision Tracks Wall Perimeter PortCut PotentialTable TableRegion TableEdit
open scoped Classical

namespace Patch

variable {F H I V : Type} {r x y n t k h b a : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Tracks.Mark D)} {q : F → H} {z : F → H × Bool}
    {B C X : Set (Site r)} {o : Site r}

lemma localEdit [Fintype F] (k : ℕ) (o : Site r) (faith : Faithful T)
    (test : RankTest T (owner D) X (owner D ⁻¹' B) k)
    (part : Local D T q B a) (win : X ⊆ window r) (clear : Disjoint X B) :
    ∃ T' z, ∃ C : Set (Site r), Faithful T' ∧ EvenMarks T' ∧
      Change T T' (insert (.inl o) (owner D ⁻¹' B)) (k+1) ∧
      distance T T' ≤ k+1 ∧ C.ncard ≤ k + count a k ∧ Keeps T T' q z (.inl o) ∧
      Separates T' z (owner D) (X \ C) (owner D ⁻¹' B) (.inl o) := by
  obtain ⟨C,L,R,cut⟩ := findCut T (owner D) X (owner D ⁻¹' B) k (spans faith)
    (Set.disjoint_left.mpr fun _ u v ↦ Set.disjoint_left.mp clear u v) test
  obtain ⟨I,inst,p,f,_,id,rfl⟩ := pivots T faith
  let d := rectified (Sum.inl ∘ p) f L R
  obtain ⟨_,few,dis,cover,_,_,budget⟩ := show Isolates _ _ _ _ _ _ _ _ from cut
  have price : loss f d ≤ k := eraseCost _ _ L R k id
    (by rintro _ ⟨i,rfl⟩; exact cover ⟨p i,rfl⟩) budget
  have size := errorSites id part win clear
    (fun i e v ↦ ((eraseEntries _ _ _ _ id dis).2 i e v).1) price
  obtain ⟨T',z,m,ev,c,h,old,sep⟩ := protect id part.1 cut rfl price o
  exact ⟨T',z,_,m,ev,c,h,(Set.ncard_union_le _ _).trans (Nat.add_le_add few size),old,sep⟩

def factor (a h : ℕ) := scale a (joint a h + count a (joint a h))

lemma select [Fintype F] (faith : Faithful T) (few : B.ncard ≤ a)
    (part : Local D T q B a) (test : PathTest D T h) (tall : 10 ≤ r)
    (big : factor a h ≤ r) :
    ∃ T', ∃ z : F → H × Bool, ∃ o x y n, Faithful T' ∧ EvenMarks T' ∧
      Change T T' (insert (.inl o) (owner D ⁻¹' B)) (joint a h + 1) ∧
      distance T T' ≤ joint a h + 1 ∧ (∀ e, (z e).1 = q e) ∧
      r ≤ factor a h * n ∧ Disjoint (square r x y n) B ∧
      Good D T' z (square r x y n)ᶜ o a x y n := by
  obtain ⟨o,c,r₁,away⟩ := corner r tall
  obtain ⟨x,y,n,pos,space,inside,clear,again⟩ := twoSquares r a _ big B few
  have group := groupTest r a h x y n D T B (spans faith) few pos space inside clear test
  let X := square r (x+n) (y+n) (2*n)
  have inner : X ⊆ square r x y (4*n) := by
    intro P hp
    simp only [X,square,Set.mem_ofPred_eq] at hp ⊢
    omega
  have apart : Disjoint X B := by
    refine Set.disjoint_left.mpr fun P hp bp ↦ clear P bp P (inner hp) ?_
    unfold far within close
    omega
  obtain ⟨T',z,C,k,ev,change,dist,small,keeps,sep⟩ :=
    localEdit _ o faith group part (inner.trans inside) apart
  obtain ⟨l,d,s,hs,size,fits,subset,disj⟩ := again C small
  have sub : square r l d s ⊆ X \ C :=
    fun _ hu ↦ ⟨subset hu,Set.disjoint_left.mp disj hu⟩
  have win := subset.trans (inner.trans inside)
  have exc := apart.mono_left subset
  have active := patch part ⟨c,r₁,away⟩ win exc keeps
    (fun j v ne act ↦ ⟨fun hv ↦ (sep j v ne act).1 (sub hv),(sep j v ne act).2⟩)
  exact ⟨T',z,o,l,d,s,k,ev,change,dist,keeps.2.1,size,exc,
    good k ev keeps.1 ⟨c,r₁,away⟩ hs fits win active⟩

end Patch

end GroupOptimization.GeneralDeltaIP.Astra.Disk
