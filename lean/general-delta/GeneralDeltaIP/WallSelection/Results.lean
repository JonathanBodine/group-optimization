import GeneralDeltaChallenges.WallGeometry
import GeneralDeltaIP.InteriorStars.Basic

/-! # The trimmed wall as a subcubic selection of the square grid -/

namespace GroupOptimization.GeneralDeltaIP.Wall

open Grid Interior Subdivision Function Relations Replication
open scoped Classical

variable {r : ℕ}

/-- Incident horizontal edges have opposite parities. The vertical edges
already alternate, so they can all use the third color. -/
private def color : Edge (2*r) → Fin 3 :=
  Sum.elim (fun e ↦ ⟨e.1.val % 2,by omega⟩) (fun _ ↦ 2)

private theorem distinguish {v : Vertex (2*r)} {e f : Edge (2*r)}
    (he : edge r e) (hf : edge r f) (a : hits v e) (b : hits v f)
    (eq : color e = color f) : e = f := by
  obtain ⟨u,w⟩ := v
  have ce := he.2.2
  have cf := hf.2.2
  have same := congrArg Fin.val eq
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨k,l⟩|⟨k,l⟩ <;>
    simp [color,hits,left,right,Fin.ext_iff] at a b ce cf same ⊢ <;> omega

theorem degree : Degree := by
  intro r
  refine ⟨fun e ↦ ends_ne e.val,?_⟩
  intro v
  let S := {e : Link r | hits v e.val}
  let f : S → Fin 3 := fun e ↦ color e.val.val
  have inj : Injective f := by
    intro e g eq
    exact Subtype.ext (Subtype.ext (distinguish e.val.property g.val.property
      e.property g.property eq))
  change S.ncard ≤ 3
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective f inj).trans_eq (Nat.card_fin 3)

theorem selection : Selection := by
  intro r
  refine ⟨Subtype.val,Subtype.val_injective,degree r,?_⟩
  have read_eq (u : Bits (Vertex (2*r))) :
      read (ZMod 2) (Subtype.val : Link r → Edge (2*r)) (difference (2*r) u) =
        Subdivision.diff (ZMod 2) (lo r) (hi r) (u ∘ Subtype.val) := by
    funext e
    change difference (2*r) u e.val = u (right e.val) - u (left e.val)
    rw [value]
    exact (by decide : ∀ a b : ZMod 2, a + b = b - a) _ _
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    let u := extend (Subtype.val : Site r → Vertex (2*r)) p 0
    have eq : u ∘ Subtype.val = p := funext (Subtype.val_injective.extend_apply p 0)
    exact ⟨_,⟨u,rfl⟩,by rw [read_eq,eq]⟩
  rintro ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨_,(read_eq u).symm⟩

end GroupOptimization.GeneralDeltaIP.Wall
