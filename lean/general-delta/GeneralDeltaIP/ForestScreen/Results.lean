import GeneralDeltaChallenges.ForestCodes
import GeneralDeltaIP.ForestPattern.Results
import GeneralDeltaIP.ForestSwap.Results

/-! # Screening all columns using one representative of each pattern -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset
open scoped Classical

variable {V E : Type} {T : Tree V} {H K : Finset V} {A : View → V → ℚ}
    {R : View → Prop} {u v : V} {b₁ b₂ : View → ℚ}

theorem transfer : Transfer := transfer_of swap

private theorem blocks_mono {S : Set V} (h : T.blocks H S) (sub : H ⊆ K) :
    T.blocks K S := by
  rcases h with emp|⟨⟨x,hx,mem,high⟩,⟨y,hy,up,low⟩⟩
  · exact Or.inl emp
  exact Or.inr ⟨⟨x,hx,sub mem,high⟩,⟨y,hy,sub up,low⟩⟩

theorem clean_mono (h : cleanColumn T H A R u v b₁ b₂) (sub : H ⊆ K) :
    cleanColumn T K A R u v b₁ b₂ := by
  unfold cleanColumn at h ⊢
  split at h <;> split <;> first | contradiction | exact ⟨blocks_mono h.1 sub,blocks_mono h.2 sub⟩

private theorem ends [Fintype V] (T : Tree V) (S : Set V) :
    ∃ H : Finset V, H.card ≤ 2 ∧ T.blocks H S := by
  rcases S.eq_empty_or_nonempty with empty|live
  · exact ⟨∅,by simp,Or.inl empty⟩
  obtain ⟨x,hx,high⟩ := Set.exists_max_image S T.ht S.toFinite live
  obtain ⟨y,hy,low⟩ := Set.exists_min_image S T.ht S.toFinite live
  refine ⟨{x,T.up y},?_,Or.inr ⟨⟨x,hx,by simp,high⟩,⟨y,hy,by simp,low⟩⟩⟩
  exact (card_insert_le _ _).trans (by simp)

private theorem one [Fintype V] (T : Tree V) (C : Charts T E) (e : E) :
    ∃ H : Finset V, H.card ≤ 4 ∧ cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) := by
  have pool (S U : Set V) : ∃ H : Finset V, H.card ≤ 4 ∧ T.blocks H S ∧ T.blocks H U := by
    obtain ⟨I,hi,si⟩ := ends T S
    obtain ⟨J,hj,uj⟩ := ends T U
    exact ⟨I ∪ J,(card_union_le _ _).trans (by omega),
      blocks_mono si subset_union_left,blocks_mono uj subset_union_right⟩
  unfold cleanColumn
  split <;> exact pool _ _

private theorem twins_clean (C : Charts T E) {e g : E} (tw : C.Twins e g)
    (h : cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e)) :
    cleanColumn T H C.A (C.R g) (C.u g) (C.v g) (C.a g) (C.b g) := by
  obtain ⟨hr,ha,hb,gap⟩ := tw
  rw [hr,ha,hb] at h
  refine transfer T H C.A (C.R g) (C.a g) (C.b g) _ _ _ _ C.signed (C.left g)
    (C.right g) (C.missing g) ?_ h
  intro i hi j hj
  simpa only [Charts.gap,delta,hr,ha,hb,ite_eq_left (And.intro hi hj)] using gap i j

theorem screen_of (table : Classify) : Screen := by
  intro V E _ _ d T C close
  obtain ⟨code,twins⟩ := table T C close
  have per (i : Fin (codeCount d)) : ∃ H : Finset V, H.card ≤ 4 ∧ ∀ e, code e = i →
      cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) := by
    by_cases hit : i ∈ Set.range code
    · obtain ⟨e,rfl⟩ := hit
      obtain ⟨H,small,h⟩ := one T C e
      exact ⟨H,small,fun g eq ↦ twins_clean C (twins e g eq.symm) h⟩
    exact ⟨∅,by simp,fun e eq ↦ (hit ⟨e,eq⟩).elim⟩
  choose H small clean using per
  refine ⟨univ.biUnion H,?_,fun e ↦ clean_mono (clean (code e) e rfl) ?_⟩
  · exact (card_biUnion_le_card_mul univ H 4 (fun i _ ↦ small i)).trans
      (by rw [card_univ,Fintype.card_fin,mul_comm])
  exact fun _ hx ↦ mem_biUnion.mpr ⟨code e,mem_univ _,hx⟩

end GroupOptimization.GeneralDeltaIP.ForestLift
