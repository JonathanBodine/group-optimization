import GeneralDeltaIP.StepCode.Input
import GeneralDeltaIP.FiberCode.Branch

/-! # Calling restricted feasibility and the relaxed minimizer

Both subroutines return a tag and payload. The caller reads typed data
only on the successful branch. A negative tag conveys the corresponding
infeasibility proof in the specification.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.StepCode

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

variable {Ξ : Type} {src : Ξ → Value}

/-- Branch on a solver reply. In the positive branch a family of witnesses
is available together with executable access to their encodings. -/
theorem dispatch {Y : Ξ → Type} {pack : ∀ i, Y i → Value}
    {bad : Ξ → Prop} {valid : ∀ i, Y i → Prop} {ok : Ξ → Value → Prop}
    (call : Procedure src (fun i out ↦ (out = noResult ∧ bad i) ∨
      ∃ y, out = withResult (pack i y) ∧ valid i y))
    (yes : ∀ {Λ : Type} (π : Λ → Ξ) (y : ∀ i, Y (π i)),
      Binary (fun i ↦ src (π i)) (fun i ↦ pack (π i) (y i)) →
      (∀ i, valid (π i) (y i)) → Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i)))
    (no : ∀ {Λ : Type} (π : Λ → Ξ), (∀ i, bad (π i)) →
      Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i))) :
    Procedure src ok := by
  obtain ⟨out,prog,h⟩ := Procedure.iff_binary.mp call
  refine tagged (A := fun i ↦ PLift (bad i)) (B := fun i ↦ {y // valid i y})
    (fun _ _ ↦ .bit false) (fun i y ↦ pack i y.val) prog ?_ ?_ ?_
  · intro i
    rcases h i with ⟨he,hb⟩ | ⟨y,he,hv⟩
    · exact Or.inl ⟨⟨hb⟩,he⟩
    exact Or.inr ⟨⟨y,hv⟩,he⟩
  · exact fun π a _ ↦ no π fun i ↦ (a i).down
  · exact fun π y hy ↦ yes π (fun i ↦ (y i).val) hy fun i ↦ (y i).property

/-- Time for price feasibility is polynomial in the list length, gain
dimension and the unary width bound already present in the request. -/
theorem prices (R M : ℕ) {J : Ξ → Task} (good : ∀ i, (J i).Good R M)
    {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    {V : Ξ → ℤ} {xs : ∀ i, List (Fin (J i).n → ℤ)}
    (hs : ∀ i, Oracles.Stored (J i).fiber (I i) (J i).S (c i) (xs i))
    (arg : Binary src (fun i ↦ (J i).test (I i) (c i) (V i)))
    (list : Binary src (fun i ↦ WordList.encode (xs i))) :
    Procedure src (fun i ↦ (J i).fiber.testReply (c i) (V i) (xs i)) := by
  have req := Binary.map arg.fst.fst.fst (arg.pair list) fun _ a ↦
    input M a.fst a.snd
  have dim := ((indexBound req.snd.snd.snd.len).add (indexBound req.snd.fst.snd)).add
    (indexBound req.snd.fst.fst)
  obtain ⟨q,d,e,run⟩ := priceLP
  refine Procedure.iff_binary.mpr (subroutine (q := q) (d := d) (e := e) req dim ?_)
  intro i
  have width := (J i).fiber.row_size (xs i) (I := I i) (M := M)
    (fun x hx ↦ ((hs i).1 x hx).1.1) (good i).2.1 (good i).2.2.1
  have call := run _ _ (2 * (J i).n * M) ((J i).fiber.rows (xs i))
    (bounds (c i) (V i) (xs i)) fun j k ↦ (width j k).trans (Nat.size_le_self _)
  have reply : priceReply ((J i).fiber.rows (xs i)) (bounds (c i) (V i) (xs i)) =
      (J i).fiber.testReply (c i) (V i) (xs i) := by
    funext out
    simp only [priceReply,Fiber.testReply,Fiber.rows_iff]
  rwa [reply] at call

theorem minimize {Ω : Type} {J : Ω → Task} (h : FactorCode J) (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    (query : Binary src (fun i ↦ (J (π i)).query (I i) (c i))) :
    Procedure src (fun i ↦ (J (π i)).relaxed (I i) (c i)) := by
  obtain ⟨q,d,e,run⟩ := h
  exact Procedure.pre ⟨q,d,e,fun i ↦ run (π i) (I i) (c i)⟩ query

end GroupOptimization.GeneralDeltaIP.Gain.StepCode
