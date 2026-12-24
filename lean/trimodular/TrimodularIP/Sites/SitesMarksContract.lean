import TrimodularChallenges.SitesMarks
import TrimodularIP.Sites.Matrix
import TrimodularIP.Sites.Clique
import TrimodularIP.Sites.Select

/-! # Lemmas 5.4 and 5.5 for an arbitrary TU kernel -/

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Sites Representatives Finset
open scoped Classical

theorem fourMutuallyAdjacent : FourMutuallyAdjacent := by
  intro ι ρ _ _ T M ht he S hs hc
  have hv := UnitSpace.of_null ht
  have excl (q) (hq : Circuit (null T) q) (hp : 0 ≤ q) :
      (∑ i ∈ M, q i) ≠ 1 ∧ (∑ i ∈ M, q i) ≠ 4 := by
    have eq : ∑ i ∈ M, q i = ∑ i ∈ M.filter (fun i ↦ q i ≠ 0), (1 : ℤ) := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      have := abs_le.mp (hv.unit _ hq i)
      have hn : 0 ≤ q i := hp i
      split <;> omega
    rw [eq,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast he q hq hp
  by_contra! h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card S by simp; omega)
  exact four_mutually_adjacent hv M excl
    ⟨fun i ↦ (f i).val,Subtype.val_injective.comp f.injective,fun i ↦ hs (f i).property,
      fun i j hij ↦ hc _ (f i).property _ (f j).property
        (fun e ↦ hij (f.injective (Subtype.ext e)))⟩

theorem tuMarkSelection : TUMarkSelection := by
  intro ι ρ _ _ A J g h ht hi hn hr hs ho
  refine tu_select (g := g) (h := h) (.of_null ht) J ?_ ?_ hn ?_ ?_ hs
  · intro z hz
    obtain ⟨a,_,ha,_⟩ := hi z hz
    exact ⟨a,ha⟩
  · intro z hz
    obtain ⟨a,b,ha,hb,k,hk⟩ := hi z hz
    refine ⟨k,?_⟩
    rw [smul_dotProduct,sub_dotProduct,ha,hb,smul_eq_mul,← Int.cast_sub,hk]
    push_cast
    ring
  · intro q hq hp
    obtain ⟨a,he,ha⟩ := hr q hq hp
    exact ⟨a,he,by omega⟩
  intro q hq hp hm
  apply ho q hq hp
  by_contra! hz
  rw [sum_eq_zero hz] at hm
  exact lt_irrefl _ hm

end GroupOptimization.TrimodularIP
