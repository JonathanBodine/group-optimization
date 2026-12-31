import GeneralDeltaChallenges.PotentialTable
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Replication.Read

/-! # Equations before applying the incidence map -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E F I V M W : Type} {a z : I → V} {T S : Relations.Rel F V} {U : Relations.Rel F I}
    {d : I → ℕ} {w : Bits F} {u : Bits V} {x : Bits I} {y : Bits (F ⊕ V)}

variable [Fintype F] [Fintype V]

theorem elim_dual :
    Sum.elim w u ∈ dual T ↔ ∀ t ∈ T, phys F V t ⬝ᵥ w = marks F V t ⬝ᵥ u := by
  rw [mem_dual]
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
  rw [dotProduct,Fintype.sum_sum_type]
  change phys F V t ⬝ᵥ w + marks F V t ⬝ᵥ u = 0 ↔ _
  exact ⟨fun h ↦ add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm),
    fun h ↦ by rw [h,CharTwo.add_self_eq_zero]⟩

theorem equations : Equations := by
  intro F V I _ _ a z T w x
  constructor
  · rintro ⟨y,hy,eq⟩
    have left : phys F V y = w := funext fun i ↦ congrFun eq (.inl i)
    refine ⟨marks F V y,funext fun i ↦ congrFun eq (.inr i),elim_dual.mp ?_⟩
    rw [← left,show Sum.elim (phys F V y) (marks F V y) = y by ext (i|i) <;> rfl]
    exact hy
  rintro ⟨u,rfl,eq⟩
  exact ⟨_,elim_dual.mpr eq,rfl⟩

theorem solutions (h : Balanced a z T) :
    Sum.elim w (diff (ZMod 2) a z u) ∈ display a z T ↔ Sum.elim w u ∈ dual T := by
  rw [equations,elim_dual]
  constructor
  · rintro ⟨v,same,eq⟩ t ht
    have dot := h t ht (v-u) (by rw [map_sub,same,sub_self])
    rw [dotProduct_sub,sub_eq_zero] at dot
    exact (eq _ ht).trans dot
  exact fun good ↦ ⟨u,rfl,good⟩

end GroupOptimization.GeneralDeltaIP.PotentialTable
