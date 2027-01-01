import GeneralDeltaIP.Paper3.PhysicalTransfer

/-! # Combining the fitted branch sets with the balanced grid -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Bridge

variable {n d v m : ℕ} {a b : Fin d → Fin v} {R : Vertex n → Set (Fin v)}

def raiseBy (R : Vertex n → Set (Fin v)) (u : Bits (Vertex n)) (x : Fin v) : ZMod 2 :=
  if ∃ c, x ∈ R c ∧ u c ≠ 0 then 1 else 0

theorem constant (G : Model a b Set.univ left right R) (u : Bits (Vertex n))
    (c) (x) (hx : x ∈ R c) : raiseBy R u x = u c := by
  have test : (∃ j, x ∈ R j ∧ u j ≠ 0) ↔ u c ≠ 0 := by
    refine ⟨?_,fun h ↦ ⟨c,hx,h⟩⟩
    rintro ⟨j,hj,ne⟩
    rwa [G.apart _ _ _ hj hx] at ne
  unfold raiseBy
  simp only [test]
  exact (by decide : ∀ z : ZMod 2, (if z ≠ 0 then 1 else 0) = z) _

theorem cross (G : Model a b Set.univ left right R) (z : Bits (Fin d))
    (p : Bits (Fin v)) (u : Bits (Vertex n)) (e : Edge n)
    (h : difference n u e = transfer G z p e) :
    ∃ x ∈ R (left e), ∃ y ∈ R (right e), Adj a b (fits a b z (p + raiseBy R u)) x y := by
  let f := pick (hit G e)
  have read : u (left e) + u (right e) = z f + (p (a f) + p (b f)) :=
    (GridBasis.value u e).symm.trans h
  have link : joins a b R (left e) (right e) f := pick_spec (hit G e)
  have same : raiseBy R u (a f) + raiseBy R u (b f) = u (left e) + u (right e) := by
    rcases link with ⟨l,r⟩|⟨r,l⟩
    · rw [constant G u _ _ l,constant G u _ _ r]
    rw [constant G u _ _ r,constant G u _ _ l,add_comm]
  have ok : f ∈ fits a b z (p + raiseBy R u) := by
    change p (a f) + raiseBy R u (a f) + (p (b f) + raiseBy R u (b f)) = z f
    rw [add_add_add_comm,same,read,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  rcases link with ⟨l,r⟩|⟨r,l⟩
  · exact ⟨_,l,_,r,f,ok,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,l,_,r,f,ok,Or.inr ⟨rfl,rfl⟩⟩

theorem model (G : Model a b Set.univ left right R) (z : Bits (Fin d))
    (u : Bits (Vertex n)) {P : Vertex m → Set (Vertex n)}
    (H : Model left right {e | difference n u e = transfer G z (Internal.pin a b R z) e}
      left right P) :
    Model a b (fits a b z (Internal.pin a b R z + raiseBy R u)) left right (merged R ∘ P) := by
  refine combine G H ?_ (fun e ↦ cross G z _ u e)
  intro i g equal
  apply Internal.ties G z i g
  rintro v hv v' hv' ⟨e,he,join⟩
  apply equal _ hv _ hv'
  refine ⟨e,?_,join⟩
  have eq : raiseBy R u (a e) = raiseBy R u (b e) := by
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (constant G u i _ hv).trans (constant G u i _ hv').symm
    exact (constant G u i _ hv').trans (constant G u i _ hv).symm
  let p := Internal.pin a b R z
  change p (a e) + raiseBy R u (a e) + (p (b e) + raiseBy R u (b e)) = z e
  rwa [eq,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

end Bridge

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
