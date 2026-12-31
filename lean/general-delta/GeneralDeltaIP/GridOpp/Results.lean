import GeneralDeltaIP.GridOpp.Dual

/-! # Excluding a grid in both polarities

Restricting a larger square to its initial rows and columns gives the
smaller gradient space. The dual-grid minor handles the other polarity.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Replication Function

theorem gradient_minor {m n : ℕ} (le : m ≤ n) : HasMinor (gradient n) (gradient m) := by
  let a := Fin.castLE le
  let b := Fin.castLE (Nat.succ_le_succ le)
  have ia : Injective a := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n)) eq)
  have ib : Injective b := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n+1)) eq)
  let v : Vertex m → Vertex n := Prod.map b b
  let f : Edge m → Edge n := Sum.map (Prod.map a b) (Prod.map b a)
  have iv : Injective v := ib.prodMap ib
  have inj : Injective f := (ia.prodMap ib).sumMap (ib.prodMap ia)
  have read_edge (p : Vertex n → ZMod 2) :
      read (ZMod 2) f (difference n p) = difference m (p ∘ v) := by
    funext i
    cases i <;> rfl
  have eq : copies (gradient n) f = gradient m := by
    ext x
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨_,(read_edge p).symm⟩
    rintro ⟨p,rfl⟩
    have ext : extend v p 0 ∘ v = p := funext (iv.extend_apply p 0)
    exact ⟨_,⟨extend v p 0,rfl⟩,by rw [read_edge,ext]⟩
  rw [← eq]
  exact (Minor.refl (U := gradient n)).has.read_inj inj

theorem bothPolarities_of_dual (h : DualGrid) : BothPolarities := by
  intro E _ n U excluded
  refine ⟨fun g ↦ excluded (g.trans (gradient_minor (Nat.le_succ n))),?_⟩
  intro g
  have opp := g.dual
  rw [dual_dual] at opp
  exact excluded (opp.trans (h n))

end GroupOptimization.GeneralDeltaIP.Grid
