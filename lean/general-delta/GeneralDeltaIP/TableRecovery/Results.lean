import GeneralDeltaChallenges.PotentialTable
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Replication.Read

/-! # Recovering a table from a display with full tension projection -/

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Binary Relations Replication Subdivision Matrix
open scoped Classical

variable {F V I : Type} [Fintype F] [Fintype V]

theorem faithful_iff_full (T : Relations.Rel F V) :
    Faithful T ↔ (dual T).map (marks F V) = ⊤ := by
  constructor
  · intro inj
    apply top_unique
    intro u _
    rw [← dual_dual ((dual T).map (marks F V))]
    refine mem_dual.mpr fun x hx ↦ ?_
    have mem : Sum.elim (0 : Bits F) x ∈ T := by
      rw [← dual_dual T]
      refine mem_dual.mpr fun y hy ↦ ?_
      have eq := mem_dual.mp hx _ (show marks F V y ∈ (dual T).map (marks F V) from
        ⟨y,hy,rfl⟩)
      simpa [dotProduct,Fintype.sum_sum_type,marks] using eq
    have zero := inj mem T.zero_mem (show phys F V (Sum.elim (0 : Bits F) x) = phys F V 0 by
      rw [map_zero]; rfl)
    have xz : x = 0 := funext fun i ↦ congrFun zero (.inr i)
    rw [xz,zero_dotProduct]
  intro full x hx y hy eq
  funext i
  cases i with
  | inl e => exact congrFun eq e
  | inr v =>
    have mem : Pi.single v 1 ∈ (dual T).map (marks F V) := by rw [full]; trivial
    obtain ⟨z,hz,mark⟩ := mem
    have split (t : Bits (F ⊕ V)) (ht : t ∈ T) :
        phys F V t ⬝ᵥ phys F V z + t (.inr v) = 0 := by
      have h : phys F V t ⬝ᵥ phys F V z + marks F V t ⬝ᵥ marks F V z = 0 := by
        have a := mem_dual.mp hz t ht
        rw [dotProduct,Fintype.sum_sum_type] at a
        exact a
      rw [mark,dotProduct_single,mul_one] at h
      exact h
    have h := split x hx
    rw [eq] at h
    exact add_left_cancel (h.trans (split y hy).symm)

theorem recovery : Recovery := by
  intro F V I _ _ a z U full
  have lift (x : Bits (F ⊕ I)) (u : Bits V)
      (eq : marks F I x = diff (ZMod 2) a z u) :
      emit F a z (Sum.elim (phys F I x) u) = x := by
    funext i
    cases i with
    | inl e => rfl
    | inr j => exact congrFun eq.symm j
  have balance : Balanced a z (canonical a z U) := by
    intro t ht u hu
    have mem : Sum.elim (0 : Bits F) u ∈ U.comap (emit F a z) := by
      have eq : emit F a z (Sum.elim (0 : Bits F) u) = 0 := by
        funext i
        cases i with
        | inl e => rfl
        | inr j => exact congrFun hu j
      exact Submodule.mem_comap.mpr (eq.symm ▸ U.zero_mem)
    have h := mem_dual.mp ht _ mem
    rw [dotProduct_comm] at h
    simpa [dotProduct,Fintype.sum_sum_type,marks] using h
  refine ⟨(faithful_iff_full _).mpr ?_,balance,?_,?_⟩
  · rw [canonical,dual_dual]
    apply top_unique
    intro u _
    have mem : diff (ZMod 2) a z u ∈ U.map (marks F I) := by
      rw [full]; exact ⟨u,rfl⟩
    obtain ⟨x,hx,eq⟩ := mem
    exact ⟨Sum.elim (phys F I x) u,Submodule.mem_comap.mpr ((lift x u eq).symm ▸ hx),rfl⟩
  · intro t ht
    have zero : diff (ZMod 2) a z 1 = 0 := by ext; simp [diff]
    simpa [dotProduct,marks] using balance t ht 1 zero
  rw [display,canonical,dual_dual]
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact hy
  intro x hx
  have mem : marks F I x ∈ tension (ZMod 2) a z := by
    rw [← full]; exact ⟨x,hx,rfl⟩
  obtain ⟨u,eq⟩ := mem
  exact ⟨_,Submodule.mem_comap.mpr ((lift x u eq.symm).symm ▸ hx),lift x u eq.symm⟩

theorem projection : Projection := by
  intro F V I _ _ a z T faithful
  apply le_antisymm
  · rintro _ ⟨_,⟨y,_,rfl⟩,rfl⟩
    exact ⟨marks F V y,rfl⟩
  rintro _ ⟨u,rfl⟩
  have mem : u ∈ (dual T).map (marks F V) := by
    rw [(faithful_iff_full _).mp faithful]; trivial
  obtain ⟨y,hy,rfl⟩ := mem
  exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.PotentialTable
