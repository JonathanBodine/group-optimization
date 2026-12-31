import GeneralDeltaIP.LayoutReduction.Orient
import GeneralDeltaIP.LayoutReduction.Project
import GeneralDeltaIP.BagPacking.Results

/-! # From packing in signed layouts to centred packing in TU systems -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open SignedCopies

variable {N n h e b l : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {ρ : Coordinates N l ≃ Fin n}
  {S : SignedTree N b l} {J : Finset (Coordinates N l)}

namespace Reorientation

theorem layout (tree : SignedModel T S) (extn : TreeExtension T S E ρ J)
    (s : Fin N → ℤ) (hs : ∀ i, |s i| = 1) (c : Fin N → ℤ) (p : ℕ) :
    ∃ (D : Arena N n e) (_ : Layout D b l) (a : Fin n → ℤ),
      (∀ i, |a i| = 1) ∧ a ∘ (ρ ∘ Sum.inl) = s ∧
      D.E = orient E a ∧ D.π = ρ ∘ Sum.inl ∧ D.c = c ∧ D.p = p ∧
      Coupled (orient T s) D.E D.π := by
  obtain ⟨home, own⟩ := exists_home tree.valid
  let a : Fin n → ℤ := (Sum.elim s (fun _ ↦ 1)) ∘ ρ.symm
  have orig : a ∘ (ρ ∘ Sum.inl) = s := by funext i; simp [a]
  have fixed (j i) : a (ρ (.inr (j,i))) = 1 := by simp [a]
  have unit (j) : |a j| = 1 := by
    obtain ⟨x,rfl⟩ := ρ.surjective j
    rcases x with i|⟨j,i⟩ <;> simp [a, hs]
  have h := twist extn.coupled unit
  rw [orig] at h
  let D : Arena N n e := ⟨_, h.tu, h.full, ρ ∘ Sum.inl, c, p⟩
  refine ⟨D, ⟨S, tree.valid, home, own, ρ, rfl, J, extn.auxiliary,
    a, unit, fixed, ?_⟩, a, unit, orig, rfl, rfl, rfl, rfl, h⟩
  intro u
  change orient E a *ᵥ u = 0 ↔ _
  rw [orient_mul, extn.int]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rcases i with x|⟨j,i⟩
  · exact (extn.auxiliary _ hi).elim
  · simp [fixed]

end Reorientation

open Reorientation

theorem layoutReduction : LayoutReduction := by
  intro pack r d M p _ hM big prime
  let : NeZero M := ⟨hM.ne'⟩
  have card : Fintype.card (Fin r → ZMod M) = M^r := by simp [ZMod.card]
  have cop : p.Coprime (Fintype.card (Fin r → ZMod M)) := by
    rw [card]
    exact (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM big)).pow_right _
  obtain ⟨a, bound⟩ := pack (2*d.factorial) (1+M^r) (2*M^r) (M^r) p (by positivity) prime
  refine ⟨a, ?_⟩
  intro N h T hn tu _
  obtain ⟨b,l,S,tree⟩ := signedModels T hn tu
  obtain ⟨n,e,E,ρ,J,extn⟩ := signedExtension T S tree
  refine ⟨n,e,E,ρ ∘ Sum.inl,extn.coupled,?_⟩
  intro z bz _ near U W c null
  obtain ⟨D,L,s,hs,proj,mat,orig,cost,modulus,couple⟩ :=
    layout tree extn (around z) (around_unit bz) c p
  have center : D.Center (2*d.factorial) (1+M^r) := by
    unfold Arena.Center
    rw [mat, orig]
    exact interior bz hs proj near
  have val : NullValue (orient T (around z)) W D.c M := by rw [cost]; exact null
  have out : Packed (Marked (orient T (around z)) D.c D.p) a := packing (D := D) couple
    (bound card.le cop D L (residue M W) modulus (rule couple val) center (Reorientation.active couple hM val))
  rw [cost, modulus] at out
  intro I _ f w good nn load
  exact out f w good nn load

end GroupOptimization.GeneralDeltaIP.Packing
