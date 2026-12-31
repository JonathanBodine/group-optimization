import GeneralDeltaChallenges.GridSelection
import GeneralDeltaIP.GridShrink.Results
import GeneralDeltaIP.GridBundle.Basic
import Mathlib.Combinatorics.Pigeonhole

/-! # Selecting strands fully linked to a common terminal set -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Finset
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X A B : Set E}

theorem Connects.restrict_full (link : Connects U X A A.ncard) (dis : Disjoint X A)
    (sub : B ⊆ A) : Connects U X B B.ncard := by
  intro S xs off
  have low := link (S \ (A \ B))
    (fun _ hx ↦ ⟨xs hx,fun hit ↦ Set.disjoint_left.mp dis hx hit.1⟩)
    (Set.disjoint_left.mpr fun _ hs ha ↦ hs.2 ⟨ha,Set.disjoint_left.mp off hs.1⟩)
  have high := (cutOrder_diff_le U S (A \ B)).trans
    (Nat.add_le_add_left (Many.order_le U _) _)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  rw [Set.inter_eq_right.mpr sub] at count
  omega

namespace Beginning

theorem large {g : ℕ → ℕ} {a : ℕ} (mono : Monotone g) (control : Minimum.Controlled U g)
    (x : g a < X.ncard) (y : g a < A.ncard) : Connects U X A a := by
  intro S sub dis
  by_contra! small
  have limit := (control S).trans (mono small.le)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at limit
  have l := x.trans_le (Set.ncard_le_ncard sub)
  have r := y.trans_le (Set.ncard_le_ncard (show A ⊆ Sᶜ from
    fun _ ha hs ↦ Set.disjoint_left.mp dis hs ha))
  exact limit.not_gt (lt_min l r)

/-- There are at most two to the power of the reserve size possible targets. -/
theorem common {P : Set (Set E)} {d a : ℕ} (off : Disjoint (⋃₀ P) A)
    (enough : 2^A.ncard * d ≤ P.ncard) (pos : 1 ≤ d)
    (links : ∀ C ∈ P, Connects U A C a) :
    ∃ Q ⊆ P, ∃ B : Set E, Q.ncard = d ∧ B.ncard = a ∧ CommonLinks U Q B := by
  have choices (C : Set E) : ∃ B ⊆ A, C ∈ P → B.ncard = a ∧ Connects U C B a := by
    by_cases c : C ∈ P
    · obtain ⟨B,ba,size,ok⟩ := shrink U A C a
        (off.symm.mono_right (Set.subset_sUnion_of_mem c)) (links C c)
      exact ⟨B,ba,fun _ ↦ ⟨size,ok.symm⟩⟩
    exact ⟨∅,Set.empty_subset _,fun h ↦ (c h).elim⟩
  choose B inside good using choices
  let color := fun C ↦ (B C).toFinset
  have many : A.toFinset.powerset.card * d ≤ P.toFinset.card := by
    rw [card_powerset]
    simpa only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using enough
  obtain ⟨T,ht,high⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun C _ ↦ mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr (inside C)))
    (powerset_nonempty _) many
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq high
  have qp : (Q : Set (Set E)) ⊆ P := fun _ hc ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hc)).1
  have ta : (T : Set E) ⊆ A := fun _ hi ↦ Set.mem_toFinset.mp (mem_powerset.mp ht hi)
  have ok (C : Set E) (hc : C ∈ Q) : (T : Set E).ncard = a ∧ Connects U C T a := by
    have eq : (B C).toFinset = T := (mem_filter.mp (sub hc)).2
    rw [← eq,Set.coe_toFinset]
    exact good C (qp hc)
  obtain ⟨C,hc⟩ := card_pos.mp (show 0 < Q.card by omega)
  have size := (ok C hc).1
  refine ⟨Q,qp,T,by rw [Set.ncard_coe_finset,num],size,off.mono (Set.sUnion_mono qp) ta,?_⟩
  intro D hd
  rw [size]
  exact (ok D hd).2

end Beginning

theorem beginSelection : BeginSelection := by
  intro g a d mono apos dpos
  let h := max a (g a + 1)
  have gt : g a < h := le_max_right a (g a + 1)
  refine ⟨2^h * d + 1,h,by omega,by omega,?_⟩
  intro E _ U P control bundle count long
  obtain ⟨R,r⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
  obtain ⟨A,ar,size⟩ := Set.exists_subset_card_eq (long R r)
  have off := (bundle.toPieces.rest r).symm.mono_right ar
  have many : 2^A.ncard * d ≤ (P \ {R}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem r,size,count]
    omega
  have links (C : Set E) (c : C ∈ P \ {R}) : Connects U A C a :=
    Beginning.large mono control (by omega) (gt.trans_le (long _ c.1))
  obtain ⟨Q,sub,rest⟩ := Beginning.common off many dpos links
  exact ⟨Q,sub.trans Set.sdiff_subset,rest⟩

end GroupOptimization.GeneralDeltaIP.Grid
