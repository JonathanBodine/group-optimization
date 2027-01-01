import GeneralDeltaIP.Paper3.KpChargePartition
import GeneralDeltaIP.SignedIntact.Results

/-!
# Where physical responses live and how each star meets its own territory
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i : E} {w : Bits E} {a : M}


open Signed

variable {T : E → Set M}

omit [Fintype E] [Fintype M] in
theorem leaves (sub : ∀ i, T i ⊆ R) : Leaves (stars T) (body T R) := by
  rintro (x|i) hx (y|j) b edge
  · exact False.elim edge
  · exact (hx (sub j edge.1)).elim
  · refine ⟨sub i edge.1,?_⟩
    rintro (z|k) d e
    · exact congrArg Sum.inl ((Set.not_nontrivial_iff.mp hx) edge.1 e.1)
    exact False.elim e
  exact False.elim edge

theorem lives (c : ∀ i, Choice X t f g R Y i) (w : Bits E) :
    support (response c w) ⊆ body (sees X t f R) R := by
  rintro (a|i) nz
  · change a ∈ R
    by_contra out
    apply nz
    simp only [response,LinearMap.sum_apply,LinearMap.comp_apply,Finset.sum_apply]
    exact Finset.sum_eq_zero (fun j _ ↦ ordinary_off (c j) (fun h ↦ out h.2))
  rcases (c i).graph with h|h
  · exact h.1
  exact (nz ((center_read c w i).trans (h.1 _))).elim

theorem column (vis : Visible X t f g R Y) (c : ∀ i, Choice X t f g R Y i) (e : E) :
    wt (response c (Pi.single e 1)) ≤ 4 := by
  have sub : support (Pi.single e 1 : Bits E) ⊆ t ⁻¹' {t e} := single_support rfl
  rw [response_local c sub]
  have bound : (Sum.inl '' sees X t f R (t e) : Set (M ⊕ E)).ncard ≤ 3 :=
    (Set.ncard_image_le (f := Sum.inl)).trans (vis.small _)
  refine (Set.ncard_le_ncard ((c (t e)).support _)).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [Set.ncard_singleton]
  omega

variable {m : ℕ} {P : Fin m → Set (M ⊕ E)} {r : M ⊕ E → Fin m}

/-- A star with at most three neighbors cannot form a singleton territory
of a complete model on at least five vertices. -/
theorem station (part : Partition (stars T) (body T R) P r) (many : 5 ≤ m)
    (small : (T i).ncard ≤ 3) (nt : (T i).Nontrivial) :
    ∃ a ∈ T i, r (.inl a) = r (.inr i) := by
  let k := r (.inr i)
  let U : Set (M ⊕ E) := Sum.inl '' T i
  have low : U.ncard ≤ 3 := (Set.ncard_image_le (f := Sum.inl)).trans small
  by_contra! miss
  have lone (x) (hx : x ∈ P k) : x = .inr i := by
    change x ∈ ({Sum.inr i} : Set (M ⊕ E))
    apply Toggle.traverse (part.full.2.2.1 k _ (part.owner (.inr i) nt) _ hx) (Set.mem_singleton _)
    rintro u (rfl : u = Sum.inr i) (a|j) ha b edge
    · exact (miss a edge.1 (part.branch _ _ ha)).elim
    exact False.elim edge
  let J := {j | ¬Disjoint (P j) U}
  have le : J.ncard ≤ 3 := (Signed.touched _ part.full.2.1 U).trans low
  have cover : Set.univ ⊆ insert k J := by
    intro j _
    by_cases eq : j = k
    · exact .inl eq
    obtain ⟨b,x,hx,y,hy,edge⟩ := part.full.2.2.2 k j (Ne.symm eq)
    rw [lone x hx] at edge
    right
    apply Set.not_disjoint_iff.mpr
    refine ⟨y,hy,?_⟩
    cases y with
    | inl a => exact ⟨a,edge.1,rfl⟩
    | inr j => exact False.elim edge
  have count := (Set.ncard_le_ncard cover).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_univ,Nat.card_fin] at count
  omega

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
