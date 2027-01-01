import GeneralDeltaIP.AstraDisk.Cluster
import GeneralDeltaIP.AstraDisk.OneCap

/-! # Constructing the full dual incidence system on adjoining the rim edges -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

open Matrix Binary WallGraph
variable {E V F : Type} {m : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {c d : E → F} {q : Fin (m+1) → F}

def first (a : E → V) (p : Fin (m+1) → V) := Sum.elim a p
def last (b : E → V) (p : Fin (m+1) → V) := Sum.elim b (p ∘ finRotate _)

def sideA (c : E → F) (q : Fin (m+1) → F) : E ⊕ Fin (m+1) → F ⊕ Unit :=
  Sum.inl ∘ Sum.elim c q
def sideB (d : E → F) : E ⊕ Fin (m+1) → F ⊕ Unit :=
  Sum.elim (Sum.inl ∘ d) (fun _ ↦ Sum.inr ())

variable [Fintype E]

lemma diskLaw (h : Faces.Witness a b univ p c d q) :
    graph (first a p) (last b p) = dual (graph (sideA c q) (sideB d)) := by
  have eq : graph (sideA c q) (sideB d) = dual (graph (first a p) (last b p)) := by
    ext w
    have w' : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by funext i; cases i <;> rfl
    rw [w']
    exact (Rings.onOther _ _).trans ((h.law ..).symm.trans (Rings.againstPrimal _ _).symm)
  rw [eq,dual_dual]

lemma dualCounts {a b : E → V} {c d : E → F}
    (h : graph a b = dual (graph c d)) (u : V) (f : Bits F) :
    ∑ i ∈ ports a b u, (f (c i.1) + f (d i.1)) = 0 := by
  let y : Bits V := fun v ↦ if v = u then 1 else 0
  have m : Clique.cuts a b y ∈ dual (graph c d) := h.le ⟨_,rfl⟩
  have z := mem_dual.mp m _ ⟨f,rfl⟩
  rw [dotProduct_comm] at z
  change ∑ e, (y (a e) + y (b e)) * (f (c e) + f (d e)) = 0 at z
  rw [ports,Finset.sum_filter,Fintype.sum_prod_type]
  simpa [owner,y,add_mul,ite_mul,add_comm] using z

lemma duality {a b : E → V} {c d : E → F}
    (h : graph a b = dual (graph c d))
    (z : Bits E) (orth : ∀ f : Bits F, ∑ e, z e * (f (c e) + f (d e)) = 0) :
    ∃ w : Bits V, ∀ e, z e = w (a e) + w (b e) := by
  have m : z ∈ dual (graph c d) := by
    apply mem_dual.mpr
    rintro _ ⟨f,rfl⟩
    rw [dotProduct_comm]
    exact orth f
  obtain ⟨w,rfl⟩ := h.ge m
  exact ⟨w,fun _ ↦ rfl⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
