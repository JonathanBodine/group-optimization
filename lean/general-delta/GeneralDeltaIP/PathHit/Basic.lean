import GeneralDeltaChallenges.PathHit

/-! # Either three disjoint paths or a transversal of size at most four -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathHit

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n m : ℕ} {Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {C : Fin r → Finset (Fin m)} {a c : Fin n → Fin m} {J : Finset (Fin n)}

theorem touch_symm {j k} (h : touch Y j k) : touch Y k j := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,b,a⟩

theorem three {j k l : Fin n} (a : j ∈ J) (b : k ∈ J) (c : l ∈ J)
    (jk : ¬ touch Y j k) (jl : ¬ touch Y j l) (kl : ¬ touch Y k l) : triple Y J := by
  refine ⟨![j,k,l],fun i ↦ ?_,fun i t ne ↦ ?_⟩
  · fin_cases i <;> first | exact a | exact b | exact c
  have kj := mt touch_symm jk
  have lj := mt touch_symm jl
  have lk := mt touch_symm kl
  fin_cases i <;> fin_cases t <;> first
    | exact (ne rfl).elim
    | exact jk
    | exact jl
    | exact kl
    | exact kj
    | exact lj
    | exact lk

theorem four_of (cut : Laminar) (best : Deepest) : Four := by
  rintro r n _ ⟨T,P,tree,rfl⟩ J
  let Y := (pathMatrix T P).map (Int.castRingHom (ZMod 2))
  obtain ⟨lam,draw⟩ := cut T P tree
  rcases J.eq_empty_or_nonempty with rfl | hj
  · exact Or.inr ⟨∅,by simp⟩
  obtain ⟨j,hj,B,b,hit⟩ := best Y _ _ _ lam draw J hj
  let K := J.filter fun k ↦ ¬ hits Y B k
  by_cases h : K.Nonempty
  · obtain ⟨k,hk,D,d,hit'⟩ := best Y _ _ _ lam draw K h
    obtain ⟨hkj,miss⟩ := mem_filter.mp hk
    by_cases all : ∀ l ∈ K, hits Y D l
    · refine Or.inr ⟨B ∪ D,(card_union_le ..).trans (Nat.add_le_add b d),?_⟩
      intro l hl
      by_cases found : hits Y B l
      · obtain ⟨i,hi,ne⟩ := found
        exact ⟨i,mem_union_left _ hi,ne⟩
      obtain ⟨i,hi,ne⟩ := all l (mem_filter.mpr ⟨hl,found⟩)
      exact ⟨i,mem_union_right _ hi,ne⟩
    push Not at all
    obtain ⟨l,hl,no⟩ := all
    obtain ⟨hlj,fails⟩ := mem_filter.mp hl
    exact Or.inl (three hj hkj hlj (mt (hit k hkj) miss) (mt (hit l hlj) fails)
      (mt (hit' l hl) no))
  exact Or.inr ⟨B,by omega,fun k hk ↦ by
    by_contra miss
    exact h ⟨k,mem_filter.mpr ⟨hk,miss⟩⟩⟩

end GroupOptimization.GeneralDeltaIP.PathHit
