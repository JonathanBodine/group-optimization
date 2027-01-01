import GeneralDeltaIP.Paper3.TriangleAux
import GeneralDeltaIP.Paper3.TriangleMap

/-! # Embedding the public space and the labelled columns (Lemma 3.9) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function Relations Terminal
open scoped Classical

theorem triangleCells : TriangleCells := by
  intro K _ _ E C M _ _ _ p F Q t ht hp hm
  obtain ⟨J, V, _, _, c, X, u, hc, hu, cells⟩ :=
    extending p (Q.comap F) (t.comp F) ht.large hp (pairs_of_modularity ht hp hm)
  obtain ⟨v, d, agree, evenV, zeroD, single⟩ := private_coordinates X c u cells
  let first := LinearMap.fst (ZMod 2) (↥Q) (Bits E)
  let last := LinearMap.snd (ZMod 2) (↥Q) (Bits E)
  let L := F.comp last - Q.subtype.comp first
  let R := (v.comp last - (terminal M V).comp (t.comp (Q.subtype.comp first))).prod
    (d.comp last)
  have eq (y : Q × Bits E) : L y = 0 ↔ R y = 0 := by
    obtain ⟨q, x⟩ := y
    change F x - q.val = 0 ↔ (v x - terminal M V (t q.val), d x) = (0, 0)
    rw [sub_eq_zero, Prod.mk.injEq, sub_eq_zero, zeroD]
    constructor
    · intro he
      obtain ⟨hx, hv⟩ := (hu x (t q.val)).mpr
        ⟨show F x ∈ Q from he.symm ▸ q.property, congrArg t he⟩
      exact ⟨(agree x hx).trans hv, hx⟩
    rintro ⟨he, hx⟩
    obtain ⟨h₁, h₂⟩ := (hu x (t q.val)).mp ⟨hx, (agree x hx).symm.trans he⟩
    exact ht.inj h₁ q.property h₂
  obtain ⟨Φ, act, inj⟩ := embed_range L R eq
  have actF (x : Bits E) : Φ (F x) = (v x, d x) := by
    have he := act (0, x)
    change Φ (F x - (0 : K)) = (v x - terminal M V (t (0 : K)), d x) at he
    simpa using he
  have actQ (q : K) (hq : q ∈ Q) : Φ q = (terminal M V (t q), 0) := by
    have he := act (-⟨q,hq⟩, 0)
    change Φ (F 0 - (-q)) = (v 0 - terminal M V (t (-q)), d 0) at he
    simpa using he
  refine ⟨J, V, inferInstance, inferInstance, c, Φ, hc, ?_, actQ, ?_, ?_, ?_⟩
  · have inc : Q ⊔ LinearMap.range F ≤ LinearMap.range L := by
      refine sup_le ?_ ?_
      · intro q hq
        refine ⟨(-⟨q,hq⟩, 0), ?_⟩
        change F 0 - (-q) = q
        simp
      rintro _ ⟨x, rfl⟩
      exact ⟨(0, x), sub_zero _⟩
    exact inj.mono inc
  · intro x
    rw [actF]
    exact evenV x
  · intro i j hij
    rw [actF]
    exact single i j hij
  · intro j
    obtain ⟨W, hw, h⟩ := cells.2.2 j
    refine ⟨W, hw, ?_⟩
    intro x hx hz
    rw [actF] at hz ⊢
    have mem := (zeroD x).mp hz
    exact (agree x mem).symm ▸ h x mem hx

theorem modularCliques : ModularCliques := ⟨graphicClique, triangleCells⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
