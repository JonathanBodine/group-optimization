import GeneralDeltaChallenges.Actual

/-! # Counting the nonzero terms of a signed incidence determinant

Fix one supported permutation. For any other supported permutation the
rows where the two differ form a binary dependency. Since each row has
at most two choices, this dependency determines the new permutation.
-/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix Module Finset Equiv Gain.Reading
open Stable.Box (act)
open scoped Classical

variable {m : ℕ} {v : Fin m → ℤ} {x y z : Fin m}

private theorem entry (h : Simple v) (hx : v x ≠ 0) : v x = 1 ∨ v x = -1 := by
  rcases h with rfl | ⟨u,rfl⟩ | ⟨u,w,ne,rfl⟩
  · exact (hx rfl).elim
  · by_cases hu : x = u.1
    · cases e : u.2 <;> simp [unit,act,hu,e]
    exact (hx (by simp [unit,hu])).elim
  by_cases hu : x = u.1
  · cases e : u.2 <;> simp [unit,act,hu,ne,e]
  by_cases hw : x = w.1
  · cases e : w.2 <;> simp [unit,act,hw,ne.symm,e]
  exact (hx (by simp [unit,hu,hw])).elim

private theorem choices (h : Simple v) (hx : v x ≠ 0) (hy : v y ≠ 0)
    (ne : x ≠ y) (hz : v z ≠ 0) : z = x ∨ z = y := by
  rcases h with rfl | ⟨u,rfl⟩ | ⟨u,w,_,rfl⟩
  · exact (hx rfl).elim
  · have a : x = u.1 := by by_contra hd; exact hx (by simp [unit,hd])
    have b : y = u.1 := by by_contra hd; exact hy (by simp [unit,hd])
    exact (ne (a.trans b.symm)).elim
  have hit (i) (hi : (unit u + unit w) i ≠ 0) : i = u.1 ∨ i = w.1 := by
    by_contra! no
    exact hi (by simp [unit,no.1,no.2])
  rcases hit x hx with rfl|rfl <;> rcases hit y hy with rfl|rfl
  · exact (ne rfl).elim
  · exact hit z hz
  · exact (hit z hz).symm
  exact (ne rfl).elim

private theorem changed (h : Simple v) (hx : v x ≠ 0) (hy : v y ≠ 0) (j : Fin m) :
    (v j : ZMod 2) * (if x = y then 0 else 1) =
      (if x = j then 1 else 0) + (if y = j then 1 else 0) := by
  by_cases ne : x = y
  · rw [ne,ite_eq_left rfl,mul_zero,CharTwo.add_self_eq_zero]
  have cast (i) (hi : v i ≠ 0) : (v i : ZMod 2) = 1 := by
    rcases entry h hi with e|e <;> simp [e,CharTwo.neg_eq]
  by_cases hj : v j ≠ 0
  · rcases choices h hx hy ne hj with rfl|rfl
    · simp [ne,Ne.symm ne,cast _ hj]
    simp [ne,cast _ hj]
  have nx : x ≠ j := fun e ↦ hj (e ▸ hx)
  have ny : y ≠ j := fun e ↦ hj (e ▸ hy)
  simp [nx,ny,not_not.mp hj]

private theorem det_le_count (A : Matrix (Fin m) (Fin m) ℤ) (h : ∀ i, Simple (A i)) :
    A.det.natAbs ≤ #{σ : Perm (Fin m) | ∀ i, A i (σ i) ≠ 0} := by
  rw [← Int.ofNat_le,Int.natCast_natAbs,← det_transpose,det_apply]
  let S := univ.filter (fun σ : Perm (Fin m) ↦ ∀ i, A i (σ i) ≠ 0)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  trans ∑ σ ∈ S, (1 : ℤ)
  · unfold S
    rw [sum_filter]
    apply sum_le_sum
    intro σ _
    split
    next hs =>
      have prod : |∏ i, A i (σ i)| = 1 := by
        rw [Finset.abs_prod]
        apply prod_eq_one
        intro i _
        rcases entry (h i) (hs i) with hi|hi <;> simp [hi]
      rcases Int.units_eq_one_or (Perm.sign σ) with he|he <;> simp [he,prod]
    next hs =>
      push Not at hs
      obtain ⟨i,hi⟩ := hs
      rw [prod_eq_zero (mem_univ i) (by exact hi),smul_zero,abs_zero]
  simp [S]

theorem squareBound : SquareBound := by
  intro m A simple
  refine (det_le_count A simple).trans ?_
  let S := univ.filter (fun σ : Perm (Fin m) ↦ ∀ i, A i (σ i) ≠ 0)
  change S.card ≤ _
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨τ,ht⟩ := nonempty_iff_ne_empty.mpr empty
  have good (σ : ↥S) (i) : A i (σ.val i) ≠ 0 := (mem_filter.mp σ.property).2 i
  let B := A.map (Int.castRingHom (ZMod 2))
  let K := LinearMap.ker Bᵀ.mulVecLin
  let code (σ : ↥S) (i : Fin m) : ZMod 2 := if σ.val i = τ i then 0 else 1
  have mem (σ : ↥S) : code σ ∈ K := by
    apply LinearMap.mem_ker.mpr
    funext j
    change ∑ i, (A i j : ZMod 2) * code σ i = 0
    let f (k : Fin m) : ZMod 2 := if k = j then 1 else 0
    calc
      _ = ∑ i, (f (σ.val i) + f (τ i)) := sum_congr rfl fun i _ ↦
        changed (simple i) (good σ i) ((mem_filter.mp ht).2 i) j
      _ = 0 := by rw [sum_add_distrib,Equiv.sum_comp σ.val f,Equiv.sum_comp τ f,
        CharTwo.add_self_eq_zero]
  let enc : ↥S → ↥K := fun σ ↦ ⟨code σ,mem σ⟩
  have inj : Function.Injective enc := by
    intro σ π eq
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have bit : code σ i = code π i := congrFun (congrArg Subtype.val eq) i
    by_contra ne
    rcases choices (simple i) (good σ i) (good π i) ne ((mem_filter.mp ht).2 i) with hs|hp
    · simp [code,hs,Ne.symm ne] at bit
    simp [code,hp,ne] at bit
  have bound := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at bound
  have rank := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [range_mulVecLin,col_transpose,← rank_eq_finrank_span_row,finrank_pi,Fintype.card_fin] at rank
  have dim : finrank (ZMod 2) K = m - B.rank := by unfold K; omega
  rw [dim] at bound
  exact bound

end GroupOptimization.GeneralDeltaIP.Actual
