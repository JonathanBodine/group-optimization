import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow

theorem pfaffians_aux_wick [Field K] [Fintype I] [LinearOrder I] (M : Matrix I I K) :
    Pf M = Wick.pf (fun x y ↦ M x y) (Finset.univ.sort (· ≤ ·)) := by
  unfold Pf Wick.pf
  rw [Finset.length_sort,Finset.card_univ]
  have contract (f : I → K) (g : List I → K) :
      pairFirst f g = Wick.contract f g := by
    funext L
    induction L generalizing g with
    | nil => rfl
    | cons x L ih => rw [pairFirst,Wick.contract,ih]
  suffices h : ∀ n, pairingSum (fun i j ↦ M i j) n = Wick.expand (fun i j ↦ M i j) n by
    rw [h]
  intro n
  induction n with
  | zero => funext L; cases L <;> rfl
  | succ n ih =>
    funext L
    cases L with
    | nil => rfl
    | cons x L => rw [pairingSum,Wick.expand,ih,contract]

theorem pfaffians_aux_alt [Field K] [CharZero K] [Fintype I] [LinearOrder I]
    [Fintype J] (M : Matrix J J K) (hM : Mᵀ = -M) :
    ∃ A : AlternatingMap K (J → K) K I, ∀ C : Matrix J I K,
      A C.col = Pf (Cᵀ * M * C) := by
  let B : (J → K) →ₗ[K] (J → K) →ₗ[K] K := Matrix.toLinearMap₂' K M
  let b := fun x y ↦ B x y
  have sk : Wick.Skew b := by
    intro x y
    simp only [b,B,Matrix.toLinearMap₂'_apply']
    rw [dotProduct_mulVec,← mulVec_transpose,hM,neg_mulVec,neg_dotProduct,dotProduct_comm]
  let L := (Finset.univ : Finset I).sort (· ≤ ·)
  let F := fun v : I → J → K ↦ Wick.pf b (L.map v)
  have splitAt [DecidableEq I] (v : I → J → K) (i : I) :
      ∃ (z : K) (l : List (J → K)), (∀ j, i ≠ j → v j ∈ l) ∧
        ∀ x, F (Function.update v i x) = z * Wick.pf b (x :: l) := by
    obtain ⟨a,d,e⟩ := List.mem_iff_append.mp (show i ∈ L by simp [L])
    have nd : L.Nodup := Finset.sort_nodup ..
    rw [e,List.nodup_append] at nd
    refine ⟨(-1)^a.length,a.map v ++ d.map v,?_,?_⟩
    · intro j hij
      have m : j ∈ L := by simp [L]
      rw [e,List.mem_append,List.mem_cons] at m
      exact List.mem_append.mpr (m.imp (List.mem_map_of_mem)
        (fun h ↦ List.mem_map_of_mem (h.resolve_left (Ne.symm hij))))
    intro x
    have ea : a.map (Function.update v i x) = a.map v :=
      List.map_congr_left fun k hk ↦ Function.update_of_ne (nd.2.2 k hk i (by simp)) _ _
    have ed : d.map (Function.update v i x) = d.map v :=
      List.map_congr_left fun k hk ↦ Function.update_of_ne (fun h : k = i ↦ nd.2.1.notMem (h ▸ hk)) _ _
    unfold F
    rw [e,List.map_append,List.map_cons,ea,ed,Function.update_self,Wick.shift sk,List.length_map]
  have lin [DecidableEq I] (v : I → J → K) (i : I) (x y) (c : K) :
      F (Function.update v i (x + c • y)) =
        F (Function.update v i x) + c * F (Function.update v i y) := by
    obtain ⟨z,l,_,eq⟩ := splitAt v i
    rw [eq,eq,eq,show Wick.pf b ((x+c • y) :: l) =
      Wick.pf b (x :: l) + c * Wick.pf b (y :: l) from Wick.linear B x y c l]
    ring
  let A : AlternatingMap K (J → K) K I := {
    toFun := F
    map_update_add' := by
      intro _ v i x y
      simpa using lin v i x y 1
    map_update_smul' := by
      intro _ v i c y
      have zero : F (Function.update v i 0) = 0 := by
        have h := lin v i 0 0 1
        simpa using h.symm
      simpa only [zero_add,zero,smul_eq_mul,RingHom.id_apply] using lin v i 0 y c
    map_eq_zero_of_eq' := by
      intro v i j h ne
      obtain ⟨z,l,mem,eq⟩ := splitAt v i
      have e := eq (v i)
      rw [Function.update_eq_self] at e
      rw [e,show Wick.pf b (v i :: l) = 0 from
        Wick.repeat_zero (B := B) sk _ _ (h.symm ▸ mem j ne), mul_zero] }
  refine ⟨A,fun C ↦ ?_⟩
  change Wick.pf b (List.map C.col L) = _
  rw [Wick.pf_map,pfaffians_aux_wick,Matrix.mul_assoc]
  have ent (x y) : b (C.col x) (C.col y) = (Cᵀ * (M * C)) x y :=
    Matrix.toLinearMap₂'_apply' _ _ _
  simp only [ent,L]

end GroupOptimization.DeltaModularIP.Cut
end
