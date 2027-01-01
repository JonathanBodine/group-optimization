import GeneralDeltaIP.AstraDisk.Trial

/-! # A path test in an arbitrary square, including near the wall boundary -/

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

open PathExchange Switch Detour

lemma transfer {A : Set (Tracks.Mark D)} {l : Link r}
    (fit : x+t ≤ 2*r+1) (height : y+t ≤ r+1)
    (left : lo r l ∉ square r x y t) (right : hi r l ∉ square r x y t)
    (win : A ⊆ owner D ⁻¹' inner r x y t)
    (apart : Apart (owner D) (far (radius h)) A) (many : 1 < A.ncard) :
    10 ≤ r ∧ ∃ S : Set (Tracks.Mark (shorten D l)), nodes (Site r) D l '' S = A ∧
      Sum.inl (lo r l) ∉ S ∧ Sum.inl (hi r l) ∉ S ∧
      Mobile (source (lo r) (shorten D l)) (target (hi r) (shorten D l)) S h := by
  have depth : 4*guarding h 0 ≤ t := by
    by_contra small
    apply many.not_ge
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro u hu v hv
    apply apart u hu v hv
    have a : owner D u ∈ inner r x y t := win hu
    have b : owner D v ∈ inner r x y t := win hv
    simp only [inner,Set.mem_ofPred_eq,far,within,radius,close] at a b ⊢
    omega
  have big : 10 ≤ guarding h 0 := by unfold guarding margin; omega
  have pos (v) (hv : v ∈ A) : owner D v ∈ square r x y t := by
    have k : owner D v ∈ inner r x y t := win hv
    simp only [inner,square,Set.mem_ofPred_eq] at k ⊢
    omega
  let S := nodes (Site r) D l ⁻¹' A
  have bij := (labels (V := Site r) D l).1
  have deep (v) (hv : v ∈ S) : inside (owner (shorten D l) v) (guarding h 0) := by
    rw [← owners r D l v]
    have k : owner D (nodes (Site r) D l v) ∈ inner r x y t := win hv
    simp only [inner,Set.mem_ofPred_eq,inside] at k ⊢
    omega
  have sep : Apart (owner (shorten D l)) (far (guarding h 0)) S := by
    intro u hu v hv near
    rw [← owners r D l u,← owners r D l v] at near
    have eq : nodes (Site r) D l u = nodes (Site r) D l v :=
      apart _ hu _ hv (by unfold far within close radius; unfold far within close at near; omega)
    exact Sum.inl.inj (bij.1 (a₁ := .inl u) (a₂ := .inl v) eq)
  refine ⟨by omega,S,?_,fun hv ↦ left (pos _ hv),fun hv ↦ right (pos _ hv),?_⟩
  · apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    intro x hx
    obtain ⟨v|i,rfl⟩ := bij.2 x
    · exact ⟨v,hx,rfl⟩
    exact (left (pos _ hx)).elim
  intro R J _ _ small x g inj sub
  obtain ⟨t,route⟩ := wallGuard r h 0 _ S (by omega) deep sep small x g inj sub
  refine ⟨t,fun b ↦ ?_⟩
  obtain ⟨t',star,_,hold,hit⟩ := route b
  exact ⟨t',star,hold,hit⟩

lemma trialBound (d p b : ℕ) : ∃ k, TrialBound d p b k := by
  obtain ⟨h,k,bound⟩ := pathCount d p b
  refine ⟨Fintype.card (Shade (radius h)) * (k+1),?_⟩
  intro F _ r D L T hyp faith ev dist x y t fit height l loff hoff A inj win tr
  let Y := fun j ↦ {v ∈ A | shade (radius h) (owner D v) = j}
  have proper := colors r (radius h)
  have cover : A ⊆ ⋃ j, Y j := fun v hv ↦ Set.mem_iUnion.mpr ⟨_,hv,rfl⟩
  refine (Set.ncard_le_ncard cover).trans (family Y ?_)
  intro j
  have sub : Y j ⊆ A := fun _ v ↦ v.1
  by_cases small : (Y j).ncard ≤ 1
  · omega
  have apart : Apart (owner D) (far (radius h)) (Y j) :=
    fun u hu v hv near ↦ inj hu.1 hv.1 (proper.unique (proper.self _) near (hu.2.trans hv.2.symm))
  obtain ⟨tall,S,eq,hl,hr,moves⟩ := transfer fit height loff hoff (sub.trans win) apart (by omega)
  have test := thin faith tr sub
  rw [← eq] at test ⊢
  exact le_trans Set.ncard_image_le (Nat.le_succ_of_le
    (bound (lo r) (hi r) D l L T S hyp.1 hyp.2.1 hyp.2.2
      (wallBypass r l tall) (wallBalance r D l T tall ev) dist hl hr moves test))

end Patch

end GroupOptimization.GeneralDeltaIP.Astra.Disk
