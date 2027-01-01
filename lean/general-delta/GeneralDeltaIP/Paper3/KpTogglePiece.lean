import GeneralDeltaIP.Paper3.KpToggleBase

/-!
# Odd components and the two shores obtained by deleting a root
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


variable {V : Type} {G : Net V} {A B S R : Set V} {z x y : V}

def piece (G : Net V) (S : Set V) (x : V) := {y | Signed.Joined G S x y}

theorem in_piece (hx : x ∈ S) : x ∈ piece G S x := Signed.Joined.refl hx

theorem piece_sub : piece G S x ⊆ S := fun _ p ↦ Signed.Joined.right p

theorem piece_step (h : y ∈ piece G S x) (hz : z ∈ S) {b} (e : G.adj y z b) :
    z ∈ piece G S x := Signed.Joined.extend h e hz

theorem piece_iff (_hx : x ∈ S) (hy : y ∈ S) : piece G S y = piece G S x ↔ y ∈ piece G S x := by
  constructor
  · exact fun e ↦ e ▸ (in_piece hy : y ∈ piece G S y)
  intro h
  ext v
  exact ⟨fun p ↦ Signed.Joined.trans h p,fun p ↦ Signed.Joined.trans (Signed.Joined.symm h) p⟩

theorem piece_conn (hx : x ∈ S) : Connected G (piece G S x) := by
  have sub : piece G (piece G S x) x ⊆ piece G S x := piece_sub
  have all (u) (hu : u ∈ piece G S x) : Signed.Joined G (piece G S x) x u := by
    change u ∈ piece G (piece G S x) x
    exact traverse hu (in_piece (in_piece hx))
      (fun _ h _ vs _ e ↦ piece_step h (piece_step (sub h) vs e) e)
  exact fun a ha b hb ↦ (all _ ha).symm.trans (all _ hb)

theorem rest_conn (c : Connected G R) (hz : z ∈ R) :
    Connected G (R \ piece G (R \ {z}) x) := by
  let D := piece G (R \ {z}) x
  let Y := R \ D
  have zy : z ∈ Y := ⟨hz,fun p ↦ (piece_sub p).2 rfl⟩
  have all (y) (hy : y ∈ Y) : Signed.Joined G Y z y := by
    have cov : y ∈ D ∪ piece G Y z := by
      apply traverse (c z hz y hy.1) (Or.inr (in_piece zy))
      intro u hu v hv b e
      by_cases vd : v ∈ D
      · exact Or.inl vd
      right
      rcases hu with hd|p
      · by_cases eq : v = z
        · exact eq.symm ▸ in_piece zy
        exact (vd (piece_step hd ⟨hv,eq⟩ e)).elim
      exact piece_step p ⟨hv,vd⟩ e
    exact cov.resolve_left hy.2
  exact fun a ha b hb ↦ (all _ ha).symm.trans (all _ hb)

theorem exposed (cut : Connected G {z}ᶜ) (hz : z ∈ R) (outside : Rᶜ.Nonempty)
    (a : A.Nonempty) (sub : A ⊆ R \ {z})
    (cls : ∀ u ∈ A, ∀ v ∈ R \ {z}, ∀ b, G.adj u v b → v ∈ A) : touch G A Rᶜ := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨y,hy⟩ := outside
  have yz : y ∈ ({z}ᶜ : Set V) := fun eq ↦ hy ((show y = z from eq).symm ▸ hz)
  obtain ⟨b,v,hv,w,hw,e⟩ := crossing cut (sub hu).2 hu yz (fun p ↦ hy (sub p).1)
  exact ⟨b,v,hv,w,fun wr ↦ hw.2 (cls _ hv _ ⟨wr,hw.1⟩ b e),e⟩

theorem piece_exposed (cut : Connected G {z}ᶜ) (hz : z ∈ R) (outside : Rᶜ.Nonempty)
    (hx : x ∈ R \ {z}) : touch G (piece G (R \ {z}) x) Rᶜ :=
  exposed cut hz outside ⟨x,in_piece hx⟩ piece_sub (fun _ h _ k _ e ↦ piece_step h k e)

theorem rest_exposed (cut : Connected G {z}ᶜ) (hz : z ∈ R) (outside : Rᶜ.Nonempty)
    (hx : x ∈ R \ {z}) (disc : ¬Connected G (R \ {z})) :
    touch G (R \ piece G (R \ {z}) x) Rᶜ := by
  let S := R \ {z}
  let D := piece G S x
  have a : (S \ D).Nonempty := by
    by_contra empty
    have eq : D = S := Set.Subset.antisymm piece_sub fun v hv ↦
      by_contra fun vd ↦ empty ⟨v,hv,vd⟩
    apply disc
    change Connected G S
    rw [← eq]
    exact piece_conn hx
  have out := exposed cut hz outside a Set.sdiff_subset
    (fun u hu v hv b e ↦ ⟨hv,fun vd ↦ hu.2 (piece_step vd hu.1 (G.symm e))⟩)
  exact out.mono (fun _ h ↦ ⟨h.1.1,h.2⟩) Set.Subset.rfl

variable [Fintype V] {w : V → ZMod 2}

def weight (w : V → ZMod 2) (S : Set V) := ∑ v ∈ S.toFinset, w v

theorem weight_union (w : V → ZMod 2) (d : Disjoint A B) :
    weight w (A ∪ B) = weight w A + weight w B := by
  unfold weight
  rw [Set.toFinset_union,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ h k ↦
    Set.disjoint_left.mp d (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp k)

theorem weight_single (w : V → ZMod 2) (z : V) : weight w {z} = w z := by
  simp [weight]

theorem odd_piece (nz : weight w S ≠ 0) : ∃ x ∈ S, weight w (piece G S x) ≠ 0 := by
  unfold weight at nz
  rw [← Finset.sum_fiberwise _ (piece G S)] at nz
  obtain ⟨T,_,hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨x,hx,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨hx₁,eq⟩ := Finset.mem_filter.mp hx
  subst T
  have xs := Set.mem_toFinset.mp hx₁
  have identity : (S.toFinset.filter fun y ↦ piece G S y = piece G S x) =
      (piece G S x).toFinset := by
    ext y
    simp only [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨fun h ↦ (piece_iff xs h.1).mp h.2,
      fun p ↦ ⟨piece_sub p,(piece_iff xs (piece_sub p)).mpr p⟩⟩
  rw [identity] at hT
  exact ⟨x,xs,hT⟩

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
