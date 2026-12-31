import GeneralDeltaIP.TerminalCorner.Enclose
import GeneralDeltaIP.TerminalLift.Weak

/-! # The terminal bit supported on a single remaining spoke -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

theorem Public.active [Fintype M] (pub : Public Q t) (m : M) :
    ∃ y ∈ Q, t y m ≠ 0 := by
  obtain ⟨n,ne⟩ : ∃ n : M, n ≠ m := by
    by_contra! unique
    have sub : (Set.univ : Set M) ⊆ {m} := fun x _ ↦ unique x
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Set.ncard_singleton] at le
    exact (by decide : ¬ 4 ≤ (1 : ℕ)) (pub.large.trans le)
  have hit : pair n m ∈ Q.map t := by
    rw [pub.full]
    exact Simple.mem_even (.inr ⟨n,m,rfl⟩)
  obtain ⟨y,hy,eq⟩ := hit
  exact ⟨y,hy,by rw [eq]; exact mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩

theorem Public.free_terminal [Fintype M] [Fintype V] (pub : Public Q t)
    (Z : Set (M ⊕ V)) (size : Z.ncard ≤ 3) : ∃ m, Sum.inl m ∉ Z := by
  by_contra! all
  have sub : Sum.inl '' (Set.univ : Set M) ⊆ Z := by
    rintro _ ⟨i,_,rfl⟩; exact all i
  have low := (Set.ncard_le_ncard sub).trans size
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,Set.ncard_univ,
    Nat.card_eq_fintype_card] at low
  exact (by decide : ¬ 4 ≤ (3 : ℕ)) (pub.large.trans low)

theorem from_group [Fintype K] [Fintype M] [Fintype V]
    {U Z : Set (M ⊕ V)} (pub : Public Q t) (clean : Disjoint S (Q : Set K))
    (fan : Fan S Q H e p) (d : Sketch (drop S e p) Q t h)
    (gr : Encloses S H p h X U Z c) (apart : Disjoint U (roots M V))
    (full : lin X = whole S Q) (dim : rk (whole (S \ X) Q) = 3) :
    ∃ m χ, Tip S Q t c m χ := by
  have bottom : whole (S \ X) Q = Q :=
    (Submodule.eq_of_le_of_finrank_le (show Q ≤ whole (S \ X) Q from le_sup_left)
      (dim.trans_le pub.lower)).symm
  have all : S ⊆ X := by
    intro x hx
    by_contra miss
    have hit : x ∈ whole (S \ X) Q := Near.member ⟨hx,miss⟩
    rw [bottom] at hit
    exact Set.disjoint_left.mp clean hx hit
  obtain ⟨m,avoid⟩ := pub.free_terminal Z gr.size
  let χ := (LinearMap.proj (Sum.inl m) : Bits (M ⊕ V) →ₗ[ZMod 2] ZMod 2).comp (h.comp p)
  have reads (x) (hx : x ∈ Q) : χ x = t x m := by
    change h (p x) (.inl m) = _
    rw [fan.pivot.fixes _ (fan.pivot.public_le hx),d.acts x hx]
    rfl
  have kills : ∀ x ∈ S \ {c}, χ x = 0 := by
    intro x hx
    by_contra nz
    have hit := gr.ends x (all hx.1) hx.2 (show Sum.inl m ∈ support (h (p x)) from nz)
    exact Set.disjoint_left.mp apart (hit.resolve_right avoid) ⟨m,rfl⟩
  have hc := gr.sub gr.last
  refine ⟨m,χ,⟨hc,Set.disjoint_left.mp clean hc⟩,reads,nz_one ?_,kills⟩
  intro zero
  have sub : lin X ≤ LinearMap.ker χ := by
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.mem_ker.mpr
    by_cases eq : x = c
    · rwa [eq]
    exact kills x ⟨gr.sub hx,eq⟩
  obtain ⟨y,hy,hit⟩ := pub.active m
  rw [full] at sub
  exact hit ((reads y hy).symm.trans (LinearMap.mem_ker.mp (sub (Submodule.mem_sup_left hy))))

end GroupOptimization.GeneralDeltaIP.Terminal
