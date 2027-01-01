import GeneralDeltaIP.Paper6.ArityDetermine
import GeneralDeltaIP.Paper6.ChartLiftResults

/-! # Independent control of both active local channels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Subdivision
open Charts (rval)
namespace Draw

variable {k v : ℕ} {L : Rational k} {P S : Shore.Family k} {p : Fin k → ℕ}
  {D : Boards (Shore.Domain S) p} {a z : Fin (k*3) → Fin (v+1)}

theorem pay0 (S : Shore.Family k) (D : Boards (Shore.Domain S) p) (w : Fin k → ℚ) (i) :
    pay S D w (.inl (i,0)) = (w ∘ Shore.label S i) ⬝ᵥ rval (D i).x := rfl

theorem pay1 (S : Shore.Family k) (D : Boards (Shore.Domain S) p) (w : Fin k → ℚ) (i) :
    pay S D w (.inl (i,1)) = (w ∘ Shore.label S i) ⬝ᵥ rval (D i).y := rfl

theorem own {t : ℕ} (b x : Fin t → ℤ) :
    rval b ⬝ᵥ rval x = ((b ⬝ᵥ x : ℤ) : ℚ) := by simp [dotProduct,rval]

theorem onto (c : Articulation L P S D a z) (i : Fin k) (s t : ℚ)
    (ha : (D i).a = 0 → s = 0) (hb : (D i).b = 0 → t = 0) :
    ∃ x : Price v, Charts.diff (port z i) (port a i) x 0 = s ∧
      Charts.diff (port z i) (port a i) x 1 = t := by
  let u := s • rval (D i).a + t • rval (D i).b
  have mem : u ∈ segment L (S i) false := by
    rw [← (c.valid i).2.2]
    let T := spanRows ℚ (twin (D i).T (D i).a (D i).b)
    have row0 : rval (D i).a ∈ T := Submodule.subset_span ⟨0,rfl⟩
    have row1 : rval (D i).b ∈ T := Submodule.subset_span ⟨(0 : Fin (p i+1)).succ,rfl⟩
    exact T.add_mem (T.smul_mem _ row0) (T.smul_mem _ row1)
  obtain ⟨_,⟨w,hw,rfl⟩,eq⟩ := mem
  change w ∘ Shore.label S i = u at eq
  obtain ⟨x,cost⟩ := forward c hw
  refine ⟨x,?_,?_⟩
  · change edge a z x (.inl (i,0)) = s
    rw [cost,pay0,eq]
    unfold u
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,own,own,(c.valid i).1.apart.1]
    rcases (c.valid i).1.left with h|h
    · simp [ha h.1]
    simp [h]
  change edge a z x (.inl (i,1)) = t
  rw [cost,pay1,eq]
  unfold u
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,own,own,(c.valid i).1.apart.2]
  rcases (c.valid i).1.right with h|h
  · simp [hb h.1]
  simp [h]

theorem normalize (c : Articulation L P S D a z) (i : Fin k) :
    Charts.Replaces (D i).T (D i).a (D i).b (port z i) (port a i) :=
  Charts.normalize _ (c.valid i).1 _ _ (allowedAt c i) (onto c i)

end Draw

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
