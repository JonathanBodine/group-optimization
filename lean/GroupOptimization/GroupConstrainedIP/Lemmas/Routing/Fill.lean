import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Split
import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Growth

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {A B I O H J : Finset V} {L M N : Region V E} {w l t : ℕ} {g : E → G} {K : AddSubgroup G}

variable [Fintype G] [Fintype V] {C : Chain D w l true} {s a b m : ℕ}

/- One block gives a larger set for at least one choice of outputs.
The next block propagates that improvement to every choice. -/
theorem many (h : C.Trimmed) (hs : 0 < s) (hb : b ≤ l)
    (sub : ∀ e ∈ (block C a b).edges, g e ∈ K)
    (hard : ∀ y, a ≤ y → y+s ≤ b → Hard D (block C y (y+s)) g K)
    (ha : A ⊆ entry C a) (ht : 0 < A.card) (hw : A.card < w)
    (n : ℕ) (u : a+(2*n+1)*s ≤ b) :
    ∀ B, Pick B (exitSet C (a+(2*n+1)*s)) A.card →
      min (n+1) (Fintype.card K) ≤ (attainable D (block C a (a+(2*n+1)*s)) g A B).card := by
  induction n with
  | zero =>
    simp only [mul_zero,zero_add,one_mul] at u ⊢
    intro B hB
    obtain ⟨x,hx⟩ := (intervalBand h (by omega : a < a+s) (by omega)).link.can g ha hB.1 hB.2.symm
    exact (min_le_left _ _).trans (card_pos.mpr ⟨x,occurs.mpr hx⟩)
  | succ n ih =>
    let y := a+(2*n+1)*s
    have eq : a+(2*(n+1)+1)*s = y+s+s := by unfold y;ring
    rw [eq] at u ⊢
    have ay : a < y := Nat.lt_add_of_pos_right (by positivity)
    obtain ⟨r⟩ := splitBlock h ay (by omega : y < y+s) (by omega)
    have p := intervalBand h ay (by omega)
    have q := intervalBand h (by omega : y < y+s) (by omega)
    have pos : 0 < Fintype.card K := Fintype.card_pos
    have small : ∀ e ∈ (block C a (y+s)).edges, g e ∈ K :=
      fun _ he ↦ sub _ (edgeSub le_rfl (by omega) he)
    obtain ⟨B,hB,more⟩ := grow r p q small (hard y ay.le (by omega)) ht hw
      (by omega : 0 < min (n+1) (Fintype.card K)) (ih (show y ≤ b by omega))
    obtain ⟨r'⟩ := splitBlock h (by omega : a < y+s) (by omega : y+s < y+s+s) (by omega)
    intro T hT
    exact le_trans (by omega) (more.trans
      (extend r' (r.band p q) (intervalBand h (by omega) (by omega)) g hB hT))

theorem full (h : C.Trimmed) (hs : 0 < s) (hb : b ≤ l)
    (sub : ∀ e ∈ (block C a b).edges, g e ∈ K)
    (hard : ∀ y, a ≤ y → y+s ≤ b → Hard D (block C y (y+s)) g K)
    (ha : A ⊆ entry C a) (ho : B ⊆ exitSet C b)
    (card : A.card = B.card) (ht : 0 < A.card) (hw : A.card < w)
    (size : Fintype.card K ≤ m) (eq : b = a+(2*m+1)*s) :
    ∀ x ∈ K, Route D (block C a b) g A B x := by
  subst b
  have lower := many h hs hb sub hard ha ht hw m le_rfl B ⟨ho,card.symm⟩
  have all : attainable D (block C a (a+(2*m+1)*s)) g A B = (K : Set G).toFinset := by
    apply eq_of_subset_of_card_le (inside sub)
    rw [Set.toFinset_card]
    rw [min_eq_right (show Fintype.card K ≤ m+1 by omega)] at lower
    exact lower
  intro x hx
  apply occurs.mp
  rw [all]
  exact Set.mem_toFinset.mpr hx

end GroupOptimization.GroupConstrainedIP.Routing
