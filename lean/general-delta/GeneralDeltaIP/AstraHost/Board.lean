import GeneralDeltaChallenges.AstraHostBoard
import GeneralDeltaIP.AstraHost.Standard

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

open Function BinaryMatroids findingSeparation_aux_search
open private SignedSums.rank_with_units from GroupOptimization.TU.SignedFactorization

variable {m n d : ℕ}

theorem Dir.symm {I : Type} {a b : I → ℤ} (h : Dir a b) : Dir b a := by
  rcases h with rfl|rfl
  · exact .inl rfl
  exact .inr (neg_neg _).symm

theorem Dir.trans {I : Type} {a b c : I → ℤ} (h : Dir a b) (g : Dir b c) : Dir a c := by
  rcases h with rfl|rfl
  · exact g
  rcases g with rfl|rfl
  · exact .inr rfl
  exact .inl (neg_neg _)

theorem Dir.map {I J : Type} [Fintype I] {a b : I → ℤ} (h : Dir a b) (P : Matrix J I ℤ) :
    Dir (P *ᵥ a) (P *ᵥ b) := by
  rcases h with rfl|rfl
  · exact .inl rfl
  exact .inr (mulVec_neg _ _)

theorem Dir.sub_iff {I J : Type} {A : Matrix I J ℤ} {i j : J} {v : I → ℤ}
    (h : Dir (A.col i - A.col j) v) (S : Submodule ℚ (I → ℚ)) :
    (overQ A).col i - (overQ A).col j ∈ S ↔ (fun l ↦ (v l : ℚ)) ∈ S := by
  have e : (overQ A).col i - (overQ A).col j = (fun l ↦ (((A.col i - A.col j) l : ℤ) : ℚ)) := by
    ext l
    simp [overQ]
  rw [e]
  rcases h with h|h <;> rw [h]
  have n : (fun l ↦ (((-v) l : ℤ) : ℚ)) = -(fun l ↦ (v l : ℚ)) := by ext; simp
  rw [n,Submodule.neg_mem_iff]

theorem rank_units {A : Matrix (Fin d) (Fin n) ℤ} (e : UnitColumns A) : (overQ A).rank = d := by
  obtain ⟨I,h⟩ := e
  apply SignedSums.rank_with_units _ I
  exact (congrArg overQ h).trans (by simp [overQ])

theorem member {A : Matrix (Fin d) (Fin n) ℚ} {X : Finset (Fin n)} {j : Fin n} (hj : j ∈ X) :
    A.col j ∈ spanAt A X := Submodule.subset_span ⟨j,hj,rfl⟩

namespace Board

variable (B : Board m)

theorem rank : (overQ B.H).rank = B.d := rank_units B.units

theorem dim (Y : Finset (Fin B.n)) : finrank ℚ (B.joint Y) = Host.order (overQ B.H) Y := by
  have r := findingSeparation_aux_rational_rep B.tu
  rw [order_rep (findingSeparation_aux_ground B.H) r]
  have h := SignedSums.finrank_intersection r (X := (Y : Set _)) (by simp)
  rw [findingSeparation_aux_other] at h
  exact h

theorem anchor_side (Y : Finset (Fin B.n)) : B.holds Y ∨ B.holds Yᶜ := by
  let W := (overQ B.W).col
  let S := fun X ↦ spanAt (overQ B.H) X
  have z : W 0 = 0 := by
    ext i
    change (B.W.col 0 i : ℚ) = 0
    rw [B.root,Pi.zero_apply,Int.cast_zero]
  have pick (i j : Fin (m+1)) : W i - W j ∈ S Y ∨ W i - W j ∈ S Yᶜ := by
    by_cases e : i = j
    · exact .inl (by simp [e])
    obtain ⟨l,hl⟩ := B.anchor i j e
    by_cases h : l ∈ Y
    · exact .inl ((hl.sub_iff _).mpr (member h))
    exact .inr ((hl.sub_iff _).mpr (member (Finset.mem_compl.mpr h)))
  have either (i) : W i ∈ S Y ∨ W i ∈ S Yᶜ := by simpa [z] using pick i 0
  by_cases h : B.holds Y
  · exact .inl h
  unfold holds at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine .inr fun j ↦ ?_
  rcases either j with hj|hj
  · have a := (either i).resolve_left hi
    have b := (pick i j).resolve_left (fun e ↦ hi (by simpa using (S Y).add_mem e hj))
    simpa using (S Yᶜ).sub_mem a b
  exact hj

theorem anchor_unique (Y : Finset (Fin B.n)) (h : finrank ℚ (B.joint Y) ≤ 2) : B.anchors Y := by
  have no (a : B.holds Y) (b : B.holds Yᶜ) : False := by
    have sub : Submodule.span ℚ (Set.range ((overQ B.W).col ∘ Fin.succ)) ≤ B.joint Y := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨a _,b _⟩
    have hm := Submodule.finrank_mono sub
    rw [finrank_span_eq_card B.indep,Fintype.card_fin] at hm
    have := B.large
    omega
  refine ⟨⟨no,fun h ↦ (B.anchor_side Y).resolve_right h⟩,fun a i j l h g ↦ ?_⟩
  exact ⟨(h.sub_iff _).mp ((spanAt (overQ B.H) Y).sub_mem (a i) (a j)),member g⟩

theorem split_iff (Y : Finset (Fin B.n)) (k : ℕ) :
    Sep (overQ B.H) k Y ↔ Split (columnMatroid B.H) k Y := by
  have g := findingSeparation_aux_ground B.H
  have r := findingSeparation_aux_rational_rep B.tu
  rw [Sep,order_rep g r,rk_rep g r,rk_rep g r,findingSeparation_aux_search.Split,findingSeparation_aux_other]
  have side (X : Finset (Fin B.n)) :
      Side (columnMatroid B.H) k X ↔ k < BinaryMatroids.rank (columnMatroid B.H) X := by
    refine ⟨fun h ↦ ?_,Side.findingSeparation_aux_of_rank⟩
    by_cases p : 0 < k
    · exact h.2 p
    obtain ⟨j,hj⟩ := h.1
    rw [← rk_rep g r,show k = 0 by omega]
    apply Module.finrank_pos_iff.mpr
    have nz : (overQ B.H).col j ≠ 0 := by
      intro e
      apply B.nz j
      ext i
      simpa [overQ] using congrFun e i
    exact ⟨⟨_,member hj⟩,0,fun e ↦ nz (congrArg Subtype.val e)⟩
  rw [side,side,g]
  simp

end Board

namespace Shore

variable (S : Shore m)

theorem split : Split (columnMatroid S.H) S.k S.Y :=
  (S.toBoard.split_iff _ _).mp S.cut

theorem early : findingSeparation_aux_search.Earlier (columnMatroid S.H) S.k := by
  intro j hj X h
  apply S.earlier j hj X.toFinset
  exact (S.toBoard.split_iff _ _).mpr (by simpa using h)

theorem dim : finrank ℚ (S.joint S.Y) = S.k := (S.toBoard.dim _).trans S.cut.2.2

theorem anchors : S.toBoard.anchors S.Y := S.toBoard.anchor_unique _ (S.dim.trans_le S.small)

end Shore

end GroupOptimization.GeneralDeltaIP.Astra.Host
