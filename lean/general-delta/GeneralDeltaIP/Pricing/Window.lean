import GeneralDeltaChallenges.WindowPricing
import GeneralDeltaIP.Pricing.Eligibility
import GeneralDeltaIP.Window.Recovery

/-! # Recovering all three original outcomes from a single binary answer -/

namespace GroupOptimization.GeneralDeltaIP

open Matrix GroupSFM GroupOptimization.GeneralDeltaIP.Lattice

/-- The projected feasible set is exactly the clipped image lattice. The
claim includes zero-width variables and empty feasible sets. -/
theorem Lattice.Factorization.projects {m n k : ℕ} {C : Matrix (Fin m) (Fin n) ℤ}
    (F : Factorization C) {R : Labelling.{0} n} {H : Matrix (Fin k) (Fin m) ℤ}
    (hr : IsTable F.J R) (hH : Cap.Presents H (equations C))
    {ℓ u : Fin m → ℤ} (h : ℓ ≤ u) (f x : Fin n → ℤ) :
    (ℓ ≤ C *ᵥ x ∧ C *ᵥ x ≤ u) ↔ ∃ y, (F.binary H R ℓ u f).problem.Feasible y ∧
      F.decodeBits ℓ u y = x := by
  have win := F.window H R ℓ u f h
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := (Bits.feasible_projection win _).mp (F.box_encode ℓ u f hr hH hx)
    refine ⟨y,hy,?_⟩
    exact (congrArg (fun v ↦ F.decode (ℓ + v)) he).trans
      ((congrArg F.decode (add_sub_cancel ℓ (C *ᵥ x))).trans (F.decode_mulVec x))
  rintro ⟨y,hy,rfl⟩
  obtain ⟨he,hl,hu⟩ := F.box_decode ℓ u f hr hH ((Bits.feasible_iff win y).mp hy).2
  exact ⟨hl.trans_eq he.symm,he.trans_le hu⟩

namespace Pricing

/-- The full mathematical interface from a working vertex through binary
pricing to the original integer optimum, infeasibility or an improving ray. -/
theorem windowPricing : WindowPricing := by
  intro Δ a I hi ha Q hQ
  obtain ⟨F⟩ := exists_factorization I.A hi.1
  obtain ⟨H,hH⟩ := exists_equations (C := I.A) hi.1
  obtain ⟨R,hR⟩ := exists_table F.nonsingular
  let J := F.binary H R Q.lower Q.upper Q.f
  refine ⟨J,F.decodeBits Q.lower Q.upper,
    F.binary_eligible hR hH hi.1 hi.2 ha _ _ _,?_,F.projects hR hH hQ.ordered Q.f,?_⟩
  · exact (F.binary_size H R Q.lower Q.upper Q.f hQ.width hR).trans
      (Nat.add_le_add_left (content_le hi.1 hi.2) _)
  intro z hz
  have ok := F.binary_correct Q.f hR hH hQ.ordered z hz
  cases z with
  | infeasible => exact hQ.infeasible ok
  | optimal y => exact hQ.optimal (z := F.decodeBits Q.lower Q.upper y) ok
  | unbounded _ _ => exact ok

end Pricing

end GroupOptimization.GeneralDeltaIP
