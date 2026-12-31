import GeneralDeltaIP.FlowMoves.Penalty

/-! # Numbering the doubled instance and reading the first copy -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (d : Fin n → ℤ) (c : Fin m → ℤ)

def graph (i : Fin (edges n m).n) : Dart (Fin (vertices n).n) :=
  embed (vertices n).e.symm (vertices n).e.symm.injective (double f d ((edges n m).e i))

def pack (z : Edge n m → ℤ) (i : Fin (edges n m).n) := z ((edges n m).e i)

def unpack (z : Fin (edges n m).n → ℤ) (i : Edge n m) := z ((edges n m).e.symm i)

theorem graph_value (i : Fin (edges n m).n) (j : Fin (vertices n).n) :
    Values (graph f d) i j = Values (double f d) ((edges n m).e i) ((vertices n).e j) := by
  simpa only [Values,graph,Equiv.symm_apply_apply] using
    embed_val (vertices n).e.symm (vertices n).e.symm.injective
      (double f d ((edges n m).e i)) ((vertices n).e j)

theorem pack_cost (x z : Edge n m → ℤ) : pack x ⬝ᵥ pack z = x ⬝ᵥ z :=
  (edges n m).e.sum_comp (fun i ↦ x i * z i)

theorem pack_flux (z : Edge n m → ℤ) (j : Fin (vertices n).n) :
    flux (graph f d) (pack z) j = flux (double f d) z ((vertices n).e j) := by
  simp only [flux_apply,graph_value,pack]
  exact (edges n m).e.sum_comp (fun i ↦ z i * Values (double f d) i ((vertices n).e j))

theorem pack_good (z : Edge n m → ℤ) :
    good (graph f d) (pack z) ↔ bits z ∧ flux (double f d) z = 0 := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨fun i ↦ ?_,?_⟩
    · simpa [pack] using b ((edges n m).e.symm i)
    ext j
    simpa only [pack_flux,Equiv.apply_symm_apply,Pi.zero_apply] using
      congrFun h ((vertices n).e.symm j)
  rintro ⟨b,h⟩
  refine ⟨fun i ↦ b _,?_⟩
  ext j
  rw [pack_flux,h]
  rfl

theorem recover (z : Fin (edges n m).n → ℤ)
    (hz : good (graph f d) z)
    (opt : ∀ y, good (graph f d) y → pack (weights d c) ⬝ᵥ z ≤ pack (weights d c) ⬝ᵥ y) :
    Optimal f d c (first (unpack (n := n) (m := m) z))
      (flux f (first (unpack (n := n) (m := m) z)) = d) := by
  have eq : z = pack (unpack (n := n) (m := m) z) := by ext; simp [pack,unpack]
  rw [eq,pack_good] at hz
  refine project f d c _ hz.1 hz.2 ?_
  intro y by' hy
  have h := opt (pack y) ((pack_good f d y).mpr ⟨by',hy⟩)
  rwa [eq,pack_cost,pack_cost] at h

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves
