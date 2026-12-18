module

public import GroupOptimization.WallBlocks.Transmit
public import GroupOptimization.WallBlocks.Cycle
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Separations blocking a linkage across the exterior

An obstruction separating the last outputs of a window from its
first inputs must also put nearly all final outputs of the entire
chain on the first side and nearly all initial inputs on the second.
-/

namespace GroupOptimization.WallBridge.Blocks

open DirectedPaths RootedWall Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {D H : Digraph V}
    {W p l w : ℕ} {P : Chain D W p}

public theorem obstacle (S T : Finset V)
    (hn : ¬∃ L : Linkage H w, L.starts ⊆ S ∧ L.ends ⊆ T) :
    ∃ A B : Finset V, DirectedSeparation H A B ∧ (A ∩ B).card < w ∧ S ⊆ A ∧ T ⊆ B := by
  rw [setMenger] at hn
  push Not at hn
  obtain ⟨X,hx,h⟩ := hn
  let reach (v : V) := ∃ s ∈ S, WalkAvoiding H s v X
  let A := univ.filter fun v ↦ v ∈ X ∨ reach v
  let B := univ.filter fun v ↦ v ∈ X ∨ ¬ reach v
  have ha (v) : v ∈ A ↔ v ∈ X ∨ reach v := by simp [A]
  have hb (v) : v ∈ B ↔ v ∈ X ∨ ¬ reach v := by simp [B]
  refine ⟨A,B,⟨?_,?_⟩,?_,?_,?_⟩
  · ext v
    simp only [mem_union,ha,hb,mem_univ,iff_true]
    tauto
  · intro x h₁ y h₂ he
    rw [mem_sdiff,ha,hb] at h₁
    rw [mem_sdiff,hb,ha] at h₂
    have nx : x ∉ X := fun a ↦ h₁.2 (.inl a)
    have ny : y ∉ X := fun a ↦ h₂.2 (.inl a)
    obtain ⟨s,hs,hp⟩ := h₁.1.resolve_left nx
    obtain ⟨nn,hh⟩ := avoid_iff.mp hp
    exact h₂.2 (.inr ⟨s,hs,avoid_iff.mpr ⟨nn,hh.tail ⟨he,nx,ny⟩⟩⟩)
  · have : A ∩ B = X := by
      ext v
      rw [mem_inter,ha,hb]
      by_cases h : v ∈ X <;> simp [h]
    rwa [this]
  · exact fun x hs ↦ (ha x).mpr (or_iff_not_imp_left.mpr
      fun nx ↦ ⟨x,hs,avoid_iff.mpr ⟨nx,.refl⟩⟩)
  exact fun y ht ↦ (hb y).mpr (.inr fun ⟨s,hs,hr⟩ ↦ h s hs y ht hr)

namespace Window

variable (J : Window p l)

omit [Fintype V] in
public theorem outside (sub : P.graph ≤ H) {i : Fin p}
    (hi : i.val < J.start ∨ J.start+l ≤ i.val) :
    (P.cluster i).graph ≤ J.exterior P H := by
  intro x y e
  obtain ⟨hx,hy,_⟩ := (P.cluster i).sub e
  refine ⟨sub (.inl ⟨i,e⟩),fun hm ↦ False.elim ?_,fun hm ↦ False.elim ?_⟩
  · have := (J.mem hx).mp hm
    omega
  have := (J.mem hy).mp hm
  omega

omit [Fintype V] in
public theorem connector (N : Normal P) (sub : P.graph ≤ H) {i : Fin p} {g}
    (hi : i.val < J.start ∨ J.start+(l-1) ≤ i.val) :
    (P.link i g).arcGraph ≤ J.exterior P H := by
  intro x y e
  obtain ⟨ha,hb⟩ := N.edge e
  refine ⟨sub (.inr ⟨_,_,e⟩),?_,?_⟩
  · intro hm
    have := (J.mem ((P.cluster i).outgoing _ ha)).mp hm
    rwa [show J.last = i from Fin.ext (by rw [J.last_val]; omega)]
  intro hm
  have hh := (J.mem ((P.cluster (after i)).incoming _ hb)).mp hm
  have := next (g.resolve_left (by decide))
  have := J.pos
  rwa [show J.first = after i from Fin.ext (by rw [J.first_val]; omega)]

public theorem ends (N : Normal P) (sub : P.graph ≤ H) (hp : 0 < p) (hint : J.Interior)
    {A B : Finset V} (sep : DirectedSeparation (J.exterior P H) A B)
    (hW : 3*(A ∩ B).card < W)
    (hl : (P.cluster J.last).outputs ⊆ A) (hf : (P.cluster J.first).inputs ⊆ B) :
    ((P.cluster ⟨p-1,by omega⟩).outputs ∩ B).card ≤ (A ∩ B).card ∧
    ((P.cluster ⟨0,hp⟩).inputs ∩ A).card ≤ (A ∩ B).card := by
  obtain ⟨h₁,h₂⟩ := hint
  have h₀ := J.pos
  constructor
  · let j : Fin p := ⟨p-1,Nat.sub_lt hp (by decide)⟩
    have out : J.start+l ≤ j.val := show J.start+l ≤ p-1 by omega
    have low : ((P.cluster J.last).outputs ∩ B).card ≤ (A ∩ B).card :=
      card_le_card (inter_subset_inter hl Subset.rfl)
    have hg : J.last.val+1 < p := by rw [J.last_val]; omega
    have pos : (after J.last).val = J.start+l := by rw [next hg,J.last_val]; omega
    have small := transfer sep hg (J.connector N sub (.inr J.last_val.ge)) low
    apply cluster_cut (P.cluster j) (J.outside sub (.inr out)) sep
    have start := lifted sep hW _ (P.cluster (after J.last)).left small
    rcases (show after J.last ≤ j from pos.trans_le out).eq_or_lt with he|ht
    · exact he ▸ start
    apply lifted sep hW _ (P.cluster j).left
    apply transmit sep hW ht start
    · exact fun k h _ ↦ J.outside sub (.inr (pos.ge.trans h))
    exact fun k _ h _ ↦ J.connector N sub (.inr (by rw [Fin.le_def] at h; omega))
  by_contra! large
  have hi : (⟨0,hp⟩ : Fin p) < J.first := h₁
  have small := transmit sep hW hi large
    (fun k _ ht ↦ J.outside sub (.inl ht)) (fun k _ _ ht ↦ J.connector N sub (.inl ht))
  rw [inter_eq_left.mpr hf,(P.cluster _).left] at small
  omega

end Window
end GroupOptimization.WallBridge.Blocks
