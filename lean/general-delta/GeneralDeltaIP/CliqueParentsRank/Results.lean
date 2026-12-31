import GeneralDeltaIP.CliqueParentsRank.Basic
import GeneralDeltaIP.CliqueEdges.Simple
import GeneralDeltaIP.SignedIntact.Results

/-! # Large edge rank outside every combined parent -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Binary Function
open scoped Classical

/-- Among the surviving indices take a star based at the least one. -/
private theorem rank_of_first {n N a b : ℕ} (ι : Fin n ↪o Fin N) (T : Set (Edge N))
    (bad : Set (Fin n)) (small : bad.ncard ≤ a+3) (large : limit b + a + 6 ≤ n)
    (keep : ∀ e : Edge n, e.val.1 ∉ bad → onEdges ι e ∈ T) :
    b+2 < edgeRank T := by
  have total := Set.ncard_add_ncard_compl bad
  rw [Nat.card_fin] at total
  obtain ⟨A,sub,size⟩ := Set.exists_subset_card_eq (show limit b + 2 ≤ badᶜ.ncard by omega)
  have h : A.toFinset.card = limit b + 2 := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
  let s := A.toFinset.orderEmbOfFin h
  have good : s 0 ∉ bad := sub (Set.mem_toFinset.mp (A.toFinset.orderEmbOfFin_mem h 0))
  let edge (j : Fin (limit b + 1)) : Edge n := ⟨(s 0,s j.succ),s.strictMono (Fin.succ_pos j)⟩
  let star (j : Fin (limit b + 1)) : T := ⟨onEdges ι (edge j),keep _ good⟩
  have inj : Injective star := by
    intro i j eq
    exact Fin.succ_injective _ (s.injective (ι.injective
      (congrArg (fun z : T ↦ z.val.val.2) eq)))
  have many := Nat.card_le_card_of_injective star inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at many
  by_contra! low
  have few : T.ncard ≤ limit b :=
    (countEdges N T).trans (Nat.pow_le_pow_right (by decide : 0 < 2) low)
  omega

theorem parentRanks : ParentRanks := by
  intro E M _ _ n N k b a m U X t f g R Y P q ι p r L D I S F j₀ r₀ L₀ folded layout small large c
  cases c with
  | none =>
    apply rank_of_first ι _ {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}
      (small.trans (Nat.le_add_right a 3)) large
    intro e good hit
    change combined t I ((q ∘ onEdges ι) e) = none at hit
    simp [combined] at hit
    obtain ⟨v,hv,mem⟩ := folded.first_contact e
    exact good ⟨v,⟨hv.2,layout.inside _ hit hv⟩,mem⟩
  | some i =>
    let B : Set (M ⊕ E) := Sum.inl '' sees X t f R i
    have bound : B.ncard ≤ 3 := le_trans Set.ncard_image_le (folded.visible.small i)
    apply rank_of_first ι _ {j | ¬ Disjoint (L j) B}
      ((Signed.touched L folded.full.2.1 B).trans (bound.trans (Nat.le_add_left 3 a))) large
    intro e good hit
    change combined t I ((q ∘ onEdges ι) e) = some i at hit
    have eq : t ((q ∘ onEdges ι) e) = i := by
      unfold combined at hit
      split_ifs at hit
      exact Option.some.inj hit
    obtain ⟨v,hv,mem⟩ := folded.first_contact e
    rw [eq] at hv
    exact good (Set.not_disjoint_iff.mpr ⟨_,mem,v,hv,rfl⟩)

end GroupOptimization.GeneralDeltaIP.Clique
