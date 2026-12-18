import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Positions

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {A B I O H J : Finset V} {L M N : Region V E} {w l t : ℕ} {g : E → G} {K : AddSubgroup G}

variable [Fintype G] {C : Chain D w l true} {a b s m : ℕ}

theorem shiftIndex (C : Chain D w l true) (a b : ℕ) :
    atOffset (idx C a) b = idx C (a+b) := by
  unfold idx atOffset
  rw [Nat.add_comm a,Function.iterate_add_apply]

theorem shiftInterval (C : Chain D w l true) (u a b : ℕ) (hb : 0 < b) :
    intervalRegion C (idx C u) a b = block C (u+a) (u+b) := by
  have eq (t) : atOffset (idx C u) '' Set.Ico a t = idx C '' Set.Ico (u+a) (u+t) := by
    ext v
    constructor
    · rintro ⟨j,⟨hj,hj'⟩,rfl⟩
      exact ⟨u+j,⟨by omega,by omega⟩,(shiftIndex C _ _).symm⟩
    rintro ⟨j,⟨hj,hj'⟩,rfl⟩
    exact ⟨j-u,⟨by omega,by omega⟩,by rw [shiftIndex,show u+(j-u) = j by omega]⟩
  unfold block intervalRegion
  rw [eq,eq,show u+(b-1) = u+b-1 by omega]
  rfl

/-- Descending through strict subgroups spends at most one level per group element. -/
theorem descent (C : Chain D w l true) (hs : 0 < s) (hl : l = s^m)
    (card : Fintype.card G ≤ m) :
    ∃ (φ : V → G) (K : AddSubgroup G) (u t : ℕ), 0 < t ∧ u+s*t ≤ l ∧
      (∀ e ∈ (block C u (u+s*t)).edges, GroupConstrainedIP.switched D φ e ∈ K) ∧
      ∀ y, u ≤ y → y+t ≤ u+s*t →
        Hard D (block C y (y+t)) (GroupConstrainedIP.switched D φ) K := by
  suffices ∀ (d a : ℕ) (ψ : V → G) (H : AddSubgroup G), a+s^d ≤ l → Fintype.card H ≤ d →
      (∀ e ∈ (block C a (a+s^d)).edges, GroupConstrainedIP.switched D ψ e ∈ H) →
      ∃ (φ : V → G) (K : AddSubgroup G) (u t : ℕ), 0 < t ∧ u+s*t ≤ l ∧
        (∀ e ∈ (block C u (u+s*t)).edges, GroupConstrainedIP.switched D φ e ∈ K) ∧
        ∀ y, u ≤ y → y+t ≤ u+s*t →
          Hard D (block C y (y+t)) (GroupConstrainedIP.switched D φ) K by
    exact this m 0 0 ⊤ (by omega)
      ((Fintype.card_le_of_injective _ (Subtype.val_injective (p := (· ∈ (⊤ : AddSubgroup G))))).trans card)
      (by simp)
  intro d
  induction d with
  | zero =>
    intro a ψ H _ h _
    have : 0 < Fintype.card H := Fintype.card_pos
    omega
  | succ d ih =>
    intro a ψ H h le all
    rw [pow_succ'] at h all
    by_cases yes : ∀ y, a ≤ y → y+s^d ≤ a+s*s^d →
        Hard D (block C y (y+s^d)) (GroupConstrainedIP.switched D ψ) H
    · exact ⟨ψ,H,a,s^d,by positivity,h,all,yes⟩
    unfold Hard at yes
    push Not at yes
    obtain ⟨y,_,hy,K,hK,⟨p,hp⟩,hn⟩ := yes
    have lt := AddSubgroup.card_lt_of_lt (show K < H from ⟨hK,hn⟩)
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at lt
    apply ih y (ψ+p) K (hy.trans h) (by omega)
    intro e he
    have heq : GroupConstrainedIP.switched D (ψ+p) e =
        GroupConstrainedIP.switched D ψ e + p (D.tail e) - p (D.head e) := by
      simp only [GroupConstrainedIP.switched,Pi.add_apply]
      abel
    rw [heq]
    exact hp _ he

end GroupOptimization.GroupConstrainedIP.Routing
