import GeneralDeltaIP.AstraHost.Origin
import GeneralDeltaIP.TerminalResult.Full
import GeneralDeltaIP.TerminalResult.Core

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical
open Terminal Relations Function BinaryMatroids findingSeparation_aux_search

/-! # The public subspace after binary reduction -/

variable {d n m : ℕ}

theorem red_ne {v : Fin d → ℤ} {A : Mat ℤ d n} {j : Fin n} (h : Dir v (A.col j)) :
    (fun i ↦ (v i : (ZMod 2))) = (red A).col j := by
  rcases h with e|e <;> ext i <;> simp [e,red,ZMod.neg_eq_self_mod_two]

theorem public_map {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Module.Finite (ZMod 2) K]
    (v : Fin m → K) (li : LinearIndependent (ZMod 2) v) (large : 3 ≤ m) :
    ∃ t : K →ₗ[(ZMod 2)] Bits (Fin (m+1)), Public (lin (Set.range v)) t ∧
      ∀ i, t (v i) = pair i.succ 0 := by
  let Q := lin (Set.range v)
  let L := li.linearCombinationEquiv
  let f := Finsupp.linearCombination (ZMod 2) (fun i : Fin m ↦ pair i.succ 0)
  obtain ⟨t,e⟩ := LinearMap.exists_extend (f.comp L.symm.toLinearMap)
  have read (i : Fin m) : t (v i) = pair i.succ 0 := by
    let x := Finsupp.single i (1 : (ZMod 2))
    have eq : (L x).val = v i := by
      change Finsupp.linearCombination (ZMod 2) v x = _
      simp [x]
    have h := DFunLike.congr_fun e (L x)
    change t (L x).val = f (L.symm (L x)) at h
    simpa [eq,f,x] using h
  have full : Q.map t = even (Fin (m+1)) := by
    apply le_antisymm
    · rw [show Q = Submodule.span (ZMod 2) (Set.range v) from rfl,Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [read]
      exact Simple.mem_even (.inr ⟨_,_,rfl⟩)
    apply even_le_of_pairs
    have first (a : Fin (m+1)) : pair a 0 ∈ Q.map t := by
      induction a using Fin.cases with
      | zero =>
        have z : pair (0 : Fin (m+1)) 0 = 0 := by
          ext i
          simp [pair,Pi.single_apply]
          split <;> decide
        rw [z]
        exact Submodule.zero_mem _
      | succ i => exact ⟨_,Submodule.subset_span ⟨i,rfl⟩,read i⟩
    intro a b
    have rev : pair 0 b = pair b 0 := add_comm _ _
    rw [← pair_chain a 0 b,rev]
    exact Submodule.add_mem _ (first a) (first b)
  refine ⟨t,⟨by simp; omega,?_,full⟩,read⟩
  have dim : finrank (ZMod 2) Q = m := (finrank_span_eq_card li).trans (Fintype.card_fin _)
  have a := (t.domRestrict Q).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,full,dim] at a
  have b := finrank_even (Fin (m+1))
  rw [Fintype.card_fin] at b
  have inj : Injective (t.domRestrict Q) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  exact fun x hx y hy h ↦ congrArg Subtype.val (inj (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)

namespace Board

variable (B : Board m)

abbrev c := (red B.H).col
abbrev w := (red B.W).col ∘ Fin.succ
abbrev S := Set.range B.c
abbrev V := Set.range B.w
abbrev Q := lin B.V

theorem represented (j : Fin m) : ∃ l, Dir (B.W.col j.succ) (B.H.col l) := by
  simpa [B.root] using B.anchor j.succ 0 j.succ_ne_zero

theorem contains : B.V ⊆ B.S := by
  rintro _ ⟨j,rfl⟩
  obtain ⟨l,h⟩ := B.represented j
  exact ⟨l,(red_ne h).symm⟩

theorem wtu : (B.W.submatrix id Fin.succ).IsTotallyUnimodular := by
  have ex (j : Fin m) : ∃ l : Fin B.n, ∃ s : ℤˣ, B.W.col j.succ = (s : ℤ) • B.H.col l := by
    obtain ⟨l,a|a⟩ := B.represented j
    · exact ⟨l,1,by simp [a]⟩
    exact ⟨l,-1,by simp [a]⟩
  choose f s e using ex
  apply change_signs (B.tu.submatrix id f) (fun _ ↦ 1) s
  intro i j
  simpa [mul_comm] using congrFun (e j) i

theorem wli : LinearIndependent (ZMod 2) B.w := by
  have h : LinearIndependent ℚ (overQ (B.W.submatrix id Fin.succ)).col := B.indep
  change LinearIndependent (ZMod 2) (red (B.W.submatrix id Fin.succ)).col
  rw [BinaryMatroids.independent_iff_square] at h ⊢
  obtain ⟨i,ne⟩ := h
  exact ⟨i,(square B.wtu _ i id).mp ne⟩

theorem qdim : finrank (ZMod 2) B.Q = m := (finrank_span_eq_card B.wli).trans (Fintype.card_fin _)

end Board

end GroupOptimization.GeneralDeltaIP.Astra.Host
