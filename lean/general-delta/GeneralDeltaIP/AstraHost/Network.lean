import GeneralDeltaIP.AstraHost.Pins

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The action on the terminal space and on every host triangle -/

variable {v d n m : ℕ} {B : Board m}

theorem place_col (p : Fin n → Fin v) (i : Fin n) :
    (place p).col i = Pi.single (p i) 1 := by
  ext j
  simp [place,Matrix.one_apply,Pi.single_apply]

theorem place_action {p : Fin n → Fin v} {r : Fin v} {A : Mat ℤ v n}
    (eq : ∀ i, A.col i = edge (p i) r) {ξ : Fin n → ℚ} (sum : ∑ i, ξ i = 0) :
    overQ A *ᵥ ξ = overQ (place p) *ᵥ ξ := by
  ext j
  have h (i) : (overQ A) j i = (overQ (place p)) j i - ((Pi.single r 1 : Fin v → ℤ) j : ℚ) := by
    change (A.col i j : ℚ) = ((place p).col i j : ℚ) - _
    rw [eq,edge,Pi.sub_apply,place_col,Int.cast_sub]
  simp [mulVec,dotProduct,h,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,sum]

theorem Dir.scale {a : ℤ} (s : IsUnit a) (x : Fin v → ℤ) : Dir (a • x) x := by
  rcases Int.isUnit_iff.mp s with e|e
  · exact .inl (by rw [e,one_smul])
  exact .inr (by rw [e,neg_one_smul])

theorem faces {x y z : Fin v → ℤ} (hx : Arrow x) (hy : Arrow y) (hz : Arrow z)
    (u : x ≠ 0) (w : y ≠ 0) (r : z ≠ 0) {a b : ℤ} (sa : IsUnit a) (sb : IsUnit b)
    (e : z = a • x + b • y) : (touches x ∪ touches y ∪ touches z).card = 3 := by
  have g := Dir.scale sa x
  have h := Dir.scale sb.neg y
  have eq : a • x - (-b) • y = z := by rw [e,neg_smul,sub_neg_eq_add]
  rw [← g.touches_eq,← h.touches_eq,← eq]
  exact three_vertices (hx.dir g) (hy.dir h) (by rw [eq]; exact hz)
    (g.symm.nz u) (h.symm.nz w) (by rw [eq]; exact r)

namespace Leg

variable (L : Leg B)

theorem leg_arrow (i) : Arrow (L.U *ᵥ B.H.col i) := .inr ⟨_,_,L.arcs i⟩

theorem active (i) : touches (L.U *ᵥ B.H.col i) = ends L.G i := by
  rw [L.arcs,touches_edge (L.loopless _)]
  rfl

theorem triangle (i j k) (h : Triple B.H i j k) :
    (ends L.G i ∪ ends L.G j ∪ ends L.G k).card = 3 := by
  obtain ⟨a,b,ha,hb,c⟩ := triple B.tu h
  rw [← L.active,← L.active j,← L.active k]
  exact faces (L.leg_arrow i) (L.leg_arrow j) (L.leg_arrow k)
    (L.nonzero _ (B.nz _)) (L.nonzero _ (B.nz _)) (L.nonzero _ (B.nz _)) ha hb
    (by rw [c,mulVec_add,mulVec_smul,mulVec_smul])

theorem valid : L.draw.Valid where
  connected := L.oriented.connected
  loopless := L.oriented.loopless
  simple := L.oriented.simple
  injective := L.oriented.injective
  arcs := L.oriented.arcs
  pins := L.oriented.pin_inj L.spec
  root i := by
    change L.oriented.U *ᵥ B.W.col i = _
    rw [← col_mul_eq_mulVec_col]
    exact L.oriented.pinned L.spec i
  action _ h := by
    rw [mulVec_mulVec,← mapZ]
    exact place_action (L.oriented.pinned L.spec) h
  triangle := L.oriented.triangle

end Leg

end GroupOptimization.GeneralDeltaIP.Astra.Host
