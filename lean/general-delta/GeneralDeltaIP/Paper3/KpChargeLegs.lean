import GeneralDeltaIP.Paper3.KpChargePlay

/-!
# Actual star labels and the synthetic zero arm of a physical bridge
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i : E} {w : Bits E} {a : M}


open Signed Routing

variable {m : ℕ} {P : Fin m → Set (M ⊕ E)} {r : M ⊕ E → Fin m}
    {c : ∀ i, Choice X t f g R Y i}

def value (x : Bits E) (e : Option E) : ZMod 2 := e.elim 0 x

/-- A single family of readings works for all prices. When a contact
pair is realized by one label, the arm lying in its own territory is zero. -/
structure Legs (c : ∀ i, Choice X t f g R Y i) (r : M ⊕ E → Fin m) (i : E) where
  leg : M → Option E
  exact : ∀ v, (sees X t f R i).Nontrivial → ∀ a ∈ sees X t f R i,
    value (play c r v) (leg a) = v (r (.inl a)) + v (r (.inr i))
  align : ∀ p u x, Traced (privateSpace X t i) f g x p u → (∀ e ∈ (c i).pins, x e = 0) →
    ∃ q, (sees X t f R i).Nontrivial → ∀ a ∈ sees X t f R i, value x (leg a) = p a + q
  detects : ∀ x, Traced (privateSpace X t i) f g x 0 0 → (∀ e ∈ (c i).pins, x e = 0) →
    ((sees X t f R i).Nontrivial → ∀ a ∈ sees X t f R i, value x (leg a) = 0) →
    ∀ e ∈ t ⁻¹' {i}, x e = 0

theorem star_legs (c : ∀ i, Choice X t f g R Y i) (r : M ⊕ E → Fin m)
    (nt : (sees X t f R i).Nontrivial) (j : M → E)
    (slots : ∀ a ∈ sees X t f R i, j a ∈ t ⁻¹' {i} ∧
      (c i).resp (Pi.single (j a) 1) = pair (.inl a) (.inr i))
    (price : ∀ p u x, Traced (privateSpace X t i) f g x p u → (∀ e ∈ (c i).pins, x e = 0) →
      ∃ q : ZMod 2, ∀ a ∈ sees X t f R i, x (j a) = p a + q) : Nonempty (Legs c r i) := by
  refine ⟨⟨fun a ↦ some (j a),?_,?_,?_⟩⟩
  · exact fun v _ a ha ↦ play_pair (slots a ha).1 (slots a ha).2 r v
  · intro p u x tr off
    obtain ⟨q,h⟩ := price p u x tr off
    exact ⟨q,fun _ ↦ h⟩
  intro x tr off zero
  obtain ⟨v,read⟩ := ((c i).free 0 (Set.eqOn_refl ..) x).mp ⟨tr,off⟩
  obtain ⟨a,ha⟩ := nt.nonempty
  have z : x (j a) = 0 := zero nt a ha
  have eq := read _ (single_support (slots a ha).1)
  rw [single_dotProduct,one_mul,z,(slots a ha).2,pair_dot,Sum.elim_inl,Sum.elim_inr,
    Pi.zero_apply,zero_add] at eq
  exact star_zero (c i) read (fun _ ↦ .inr eq.symm)

theorem make_legs (vis : Visible X t f g R Y)
    (part : Partition (stars (sees X t f R)) (body (sees X t f R) R) P r)
    (many : 5 ≤ m) (c : ∀ i, Choice X t f g R Y i) (i : E) :
    Nonempty (Legs c r i) := by
  rcases (c i).graph with ⟨nt,j,slots,price⟩|⟨none,edge⟩
  · exact star_legs c r nt j slots price
  have detect (x) (tr : Traced (privateSpace X t i) f g x 0 0)
      (off : ∀ e ∈ (c i).pins, x e = 0) : ∀ e ∈ t ⁻¹' {i}, x e = 0 := by
    obtain ⟨_,read⟩ := ((c i).free 0 (Set.eqOn_refl ..) x).mp ⟨tr,off⟩
    exact star_zero (c i) read (fun _ ↦ .inl (none _))
  by_cases nt : (sees X t f R i).Nontrivial
  · obtain ⟨b,hb,internal⟩ := station part many (vis.small i) nt
    let _ : Nonempty E := ⟨i⟩
    choose! j inside slot price using fun a ha ne ↦ (edge a ha b hb ne).2
    let leg (a) := if a = b then Option.none else some (j a)
    refine ⟨⟨leg,?_,?_,fun x tr off _ ↦ detect x tr off⟩⟩
    · intro v _ a ha
      by_cases eq : a = b
      · subst a
        simp [leg,value,internal,CharTwo.add_self_eq_zero]
      rw [show leg a = some (j a) from ite_eq_right eq,← internal]
      exact play_pair (inside a ha eq) (slot a ha eq) r v
    intro p u x tr off
    refine ⟨p b,?_⟩
    intro _ a ha
    by_cases eq : a = b
    · subst a
      simp [leg,value,CharTwo.add_self_eq_zero]
    rw [show leg a = some (j a) from ite_eq_right eq]
    exact price a ha eq p u x tr off
  exact ⟨⟨fun _ ↦ Option.none,fun _ h ↦ (nt h).elim,
    fun _ _ _ _ _ ↦ ⟨0,fun h ↦ (nt h).elim⟩,fun x tr off _ ↦ detect x tr off⟩⟩

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
