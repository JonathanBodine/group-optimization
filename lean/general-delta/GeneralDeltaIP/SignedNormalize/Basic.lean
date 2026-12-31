import GeneralDeltaChallenges.SignedAlternative
import GeneralDeltaIP.GridPickCells.Rectangle
import GeneralDeltaIP.SignedTwins.Results

/-! # Common zero edges and monochromatic pairs of branch families -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Function
open scoped Classical

variable {V I R K : Type} {G J : Net V} {B : I → Set V} {r : I → V}

theorem Rooted.sub (h : Rooted G B r) (sub : G.Sub J) : Rooted J B r := by
  refine ⟨⟨h.active,h.apart,?_,?_⟩,h.root,?_⟩
  · intro i x hx y hy
    obtain ⟨_,_,inside,path⟩ := h.tree i x hx y hy
    exact ⟨_,_,inside,path.sub (fun _ _ _ edge ↦ ⟨sub edge.1,edge.2⟩)⟩
  · intro i j ne
    obtain ⟨x,hx,y,hy,edge⟩ := h.link i j ne
    exact ⟨x,hx,y,hy,sub edge⟩
  intro i j l ij il jl
  obtain ⟨x,y,S,path,inside,hit,⟨z,hz,first⟩,t,ht,last⟩ := h.cross i j l ij il jl
  exact ⟨x,y,S,path.sub sub,inside,hit,⟨z,hz,sub first⟩,t,ht,sub last⟩

namespace Normalizing

theorem select (W K : Type) [Fintype W] [Nonempty W] [Fintype K] :
    ∃ n : ℕ, ∀ color : Fin n → Fin n → W,
    ∃ (l r : K ↪ Fin n) (c : W), (∀ i j, l i ≠ r j) ∧ ∀ i j, color (l i) (r j) = c := by
  let k := Fintype.card K + 1
  obtain ⟨n,rect⟩ := Grid.rectangle (Fintype.card W) k k Fintype.card_pos
    (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨n,fun color ↦ ?_⟩
  let e := Fintype.equivFin W
  obtain ⟨A,_,B,_,dis,ha,hb,c,eq⟩ :=
    rect Set.univ (fun i j ↦ e (color i j)) (by simp)
  have emb (S : Set (Fin n)) (size : S.ncard = k) : Nonempty (K ↪ S) := by
    apply Embedding.nonempty_of_card_le
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    rw [size]
    exact Nat.le_succ _
  obtain ⟨l⟩ := emb A ha
  obtain ⟨r⟩ := emb B hb
  refine ⟨l.trans (Embedding.subtype _),r.trans (Embedding.subtype _),e.symm c,?_,?_⟩
  · exact fun i j ↦ dis.ne_of_mem (l i).property (r j).property
  · exact fun i j ↦ e.eq_symm_apply.mpr (eq _ (l i).property _ (r j).property)

/-- Use only edges simultaneously clean in all the shifted networks.
The explicit adjacency in G rules out loops even for an empty family. -/
def common (G : Net V) (H : R → Net V) (p : R → V → ZMod 2) : Net V where
  adj x y b := b = 0 ∧ (∃ a, G.adj x y a) ∧ ∀ β, ((H β).shift (p β)).adj x y b
  symm := by
    rintro _ _ _ ⟨zero,⟨a,edge⟩,all⟩
    exact ⟨zero,⟨a,G.symm edge⟩,fun β ↦ ((H β).shift (p β)).symm (all β)⟩
  ne := by
    rintro _ _ _ ⟨_,⟨_,edge⟩,_⟩
    exact G.ne edge

theorem paint (H : R → Net V) (p : R → V → ZMod 2)
    (parallel : ∀ β, Parallel G (H β)) (full : Full G B) :
    ∃ color : I → I → R → ZMod 2, ∀ i j, i ≠ j →
      ∃ x ∈ B i, ∃ y ∈ B j, (∃ b, G.adj x y b) ∧
        ∀ β, ((H β).shift (p β)).adj x y (color i j β) := by
  have one (i j : I) : ∃ c : R → ZMod 2, i ≠ j →
      ∃ x ∈ B i, ∃ y ∈ B j, (∃ b, G.adj x y b) ∧
        ∀ β, ((H β).shift (p β)).adj x y (c β) := by
    by_cases ne : i = j
    · exact ⟨0,fun h ↦ (h ne).elim⟩
    obtain ⟨a,x,hx,y,hy,adj⟩ := full.2.2.2 i j ne
    choose bit edge using fun β ↦ (parallel β x y).mp ⟨a,adj⟩
    refine ⟨fun β ↦ p β x + bit β + p β y,fun _ ↦ ⟨x,hx,y,hy,⟨a,adj⟩,?_⟩⟩
    intro β
    change (H β).adj x y (p β x + (p β x + bit β + p β y) + p β y)
    rw [(by decide : ∀ u v a : ZMod 2, u + (u + a + v) + v = a) (p β x) (p β y)]
    exact edge β
  choose color edges using one
  exact ⟨color,edges⟩

end Normalizing

end GroupOptimization.GeneralDeltaIP.Signed
