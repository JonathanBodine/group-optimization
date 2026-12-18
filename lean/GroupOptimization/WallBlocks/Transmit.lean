module

public import GroupOptimization.WallBlocks.Window

/-!
# A separation along a cluster interval

The inclusive first side is large on inputs when it contains more
vertices than the order x. A flexible cluster then has at most x
outputs on the second side. A fixed connector can double that count.
The same argument works in a graph containing only a subchain.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Blocks

open DirectedPaths RootedWall Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {D H : Digraph V}
    {W p : ℕ} {A B : Finset V} {P : Chain D W p} {i j : Fin p}

theorem total (sep : DirectedSeparation H A B) (I : Finset V) :
    I.card ≤ (I ∩ A).card + (I ∩ B).card := by
  apply (card_le_card _).trans (card_union_le ..)
  intro v hv
  have h : v ∈ A ∪ B := sep.1.symm ▸ mem_univ _
  exact mem_union.mpr ((mem_union.mp h).imp
    (fun a ↦ mem_inter.mpr ⟨hv,a⟩) (fun b ↦ mem_inter.mpr ⟨hv,b⟩))

theorem lifted (sep : DirectedSeparation H A B)
    (hW : 3*(A ∩ B).card < W) (I : Finset V) (hi : I.card = W)
    (h : (I ∩ B).card ≤ 2*(A ∩ B).card) : (A ∩ B).card < (I ∩ A).card := by
  have := total sep I
  omega

theorem transfer (sep : DirectedSeparation H A B) (h : i.val+1 < p)
    (inc : (P.link i (.inr h)).arcGraph ≤ H)
    (ho : ((P.cluster i).outputs ∩ B).card ≤ (A ∩ B).card) :
    ((P.cluster (after i)).inputs ∩ B).card ≤ 2*(A ∩ B).card := by
  obtain ⟨U,hu,hv⟩ := transport (P.link i (.inr h)) inc
  have he := crossing sep U
  rw [hu,hv,P.from_out,P.to_in] at he
  omega

/-- Obtain the end estimate at j while assuming containment only of
cluster graphs and connectors indexed from i through j−1. -/
theorem transmit (sep : DirectedSeparation H A B) (hW : 3*(A ∩ B).card < W)
    (h : i < j) (hi : (A ∩ B).card < ((P.cluster i).inputs ∩ A).card)
    (inc : ∀ k, i ≤ k → k < j → (P.cluster k).graph ≤ H)
    (gap : ∀ k g, i ≤ k → k < j → (P.link k g).arcGraph ≤ H) :
    ((P.cluster j).inputs ∩ B).card ≤ 2*(A ∩ B).card := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show i.val+1 ≤ j.val from h)
  induction n generalizing j with
  | zero =>
    have hg : i.val+1 < p := by omega
    have he : j = after i := Fin.ext (by rw [next hg]; omega)
    have ho := cluster_cut (P.cluster i) (inc i le_rfl h) sep hi
    rw [he]
    exact transfer sep hg (gap i _ le_rfl h) ho
  | succ n ih =>
    let k : Fin p := ⟨i.val+1+n,by omega⟩
    have hik : i < k := show i.val < i.val+1+n by omega
    have hk : k.val+1 = j.val := by dsimp [k]; omega
    have hkj : k < j := show k.val < j.val from hk.le
    have hh := ih hik (fun m hm ht ↦ inc m hm (ht.trans hkj))
      (fun m g hm ht ↦ gap m g hm (ht.trans hkj)) rfl
    have ho := cluster_cut (P.cluster k) (inc k hik.le hkj) sep
      (lifted sep hW _ (P.cluster k).left hh)
    have hg : k.val+1 < p := hk.trans_lt j.isLt
    rw [show j = after k from Fin.ext ((next hg).trans hk).symm]
    exact transfer sep hg (gap k _ hik.le hkj) ho

end GroupOptimization.WallBridge.Blocks
