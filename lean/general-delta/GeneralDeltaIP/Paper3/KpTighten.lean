import GeneralDeltaIP.Paper3.KpReady

/-! # Quantifier order and distance accounting in the uniform clique argument -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed Routing

def firstFlag (k : ℕ) := k + 2 * cliqueBound k
def gainCost (k : ℕ) := cliqueBound k + cliqueBound (firstFlag k)
def secondFlag (k : ℕ) := k + 2 * gainCost k
def editCost (k : ℕ) := gainCost k + cliqueBound (secondFlag k)
def lastFlag (k : ℕ) := k + 2 * editCost k

/-- Only the threshold and hub size depend on the tentative approximation radius. -/
def Balance (k : ℕ) := ∀ j : ℕ, 1 ≤ j → ∃ z : ℕ, ∀ l n : ℕ, 5 ≤ n → ∃ N : ℕ,
  ∀ {E : Type} [Fintype E] {m : ℕ} (U : Space E) (q : Edge m → E) (P : Set E),
    N ≤ m → nonregularity U ≤ k → Specified U q P →
    NearTriangle U (Set.range q) j l →
    ∃ (M : Type) (_ : Fintype M) (W H X : Space E) (t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin j))
      (R Y : Set M) (P' : Set E) (ι : Fin n ↪o Fin m)
      (π : M → M) (r : Fin n → M) (L : Fin n → Set (M ⊕ E)),
        Y.ncard ≤ z ∧ Ready W X t f g R Y P' (q ∘ onEdges ι) π r L ∧
        finrank (ZMod 2) H ≤ j ∧ distance U (W ⊓ dual H) ≤ gainCost k

/-- Charge localization for a bounded list of quotient equations. -/
def Localize (s : ℕ) := ∀ j z : ℕ, ∃ a : ℕ,
  ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
    (W H X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin j))
    (R Y : Set M) (P : Set E) (q : Edge n → E)
    (π : M → M) (r : Fin n → M) (L : Fin n → Set (M ⊕ E)),
    Y.ncard ≤ z → Ready W X t f g R Y P q π r L →
    finrank (ZMod 2) H ≤ j → nonregularity (W ⊓ dual H) ≤ s → a ≤ n →
    ∃ (A : Set (Bits E)) (Z : Set M), A ⊆ H ∧ Z ⊆ R ∧
      (∀ w ∈ A, locations X t f R w ⊆ Z) ∧
      Low (stars (sees X t f R)) L (Sum.inl '' Z) a ∧
      finrank (ZMod 2) H ≤ finrank (ZMod 2) (Submodule.span (ZMod 2) A) + cliqueBound s

theorem hub_size (j : ℕ) {Y : Set M} {z : ℕ} (small : Y.ncard ≤ z) :
    Fintype.card (Hub Y j) ≤ 2^z * 2^j := by
  rw [← Nat.card_eq_fintype_card,Hub,Nat.card_prod,Relations.Bits,Nat.card_fun,Nat.card_fun,
    Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card,Nat.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)

theorem tighten (k : ℕ) (gains : Balance k) (localize : Localize (secondFlag k)) : Tighten k := by
  let s := lastFlag k
  let d := editCost k
  obtain ⟨h,repair⟩ := paste s
  let b := d + (2*h+7*cliqueBound s)
  let j := b+1
  obtain ⟨z,select⟩ := gains j (by omega)
  obtain ⟨a,place⟩ := localize j z
  let m := 2^cliqueBound s*3+j+5
  let c := 2^z * 2^j + a + 1
  let n := encloseSize c m b + a + 5
  obtain ⟨N,go⟩ := select (limit (2*b)) n (by unfold n; omega)
  refine ⟨b,limit (2*b),N+4,?_,Nat.one_le_iff_ne_zero.mpr (by unfold limit; positivity),
    by omega,?_⟩
  · unfold b d editCost gainCost
    omega
  intro E _ U n' q P large flag spec near
  obtain ⟨M,im,W,H,X,t,f,g,R,Y,P',ι,π,r,L,small,model,dim,close⟩ :=
    go U q P (by omega) flag spec near
  obtain ⟨A,Z,sub,incl,marks,low,rank⟩ :=
    place W H X t f g R Y P' _ π r L small model dim (nearby_flag flag close) (by unfold n; omega)
  let H₀ := Submodule.span (ZMod 2) A
  have le : H₀ ≤ H := Submodule.span_le.mpr sub
  have step : distance (W ⊓ dual H) (W ⊓ dual H₀) ≤ cliqueBound (secondFlag k) := by
    rw [inf_comm W,inf_comm W]
    apply (distance_inf_le ..).trans
    rw [distance_dual,distance_comm,distance_of_le le]
    exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact rank)
  have price : distance U (W ⊓ dual H₀) ≤ d :=
    (distance_triangle ..).trans (Nat.add_le_add close step)
  have bound := (Submodule.finrank_mono le).trans dim
  apply finish spec _ repair (show d + _ ≤ b from le_rfl)
  refine low_minor (d := c) (m := m) model.toFolded A Z incl marks ?_ (by unfold c; omega)
    ((hub_size j small).trans (by unfold c; omega)) (by unfold n; omega)
    (by unfold m; omega) ?_ flag le_rfl price
  · obtain ⟨D,B,enc,cost⟩ := low
    exact ⟨D,B,enc,cost.trans (by unfold c; omega)⟩
  change 2^cliqueBound s*3+finrank (ZMod 2) H₀ < m
  unfold m
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
