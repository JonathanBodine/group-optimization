import GeneralDeltaIP.MarkStar.Graphic
import GeneralDeltaIP.Glue.Results

/-! # A free star can be replaced by its triangle of differences

The star map is symmetric. In the dual the extra equations are therefore
realized by matching the three pair sums in the graphic gadget and then
retaining its three inputs. The free star word guarantees compatibility.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Replication

namespace Star

variable {ι : Type}

def output (ι : Type) : ι ⊕ Fin 3 → (Fin 3 ⊕ Fin 3) ⊕ (ι ⊕ Fin 3) :=
  Sum.elim (fun i ↦ .inr (.inl i)) (fun j ↦ .inl (.inr j))

theorem read_iff (W : Submodule (ZMod 2) (ι ⊕ Fin 3 → ZMod 2))
    (x : ι ⊕ Fin 3 → ZMod 2) :
    x ∈ copies (matching gadget W Sum.inl Sum.inr) (output ι) ↔ deltaMap ι x ∈ W := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨words,eq⟩ := mem_matching.mp hy
    obtain ⟨a,b⟩ := mem_directSum.mp words
    have recov : deltaMap ι (read (ZMod 2) (output ι) y) = y ∘ Sum.inr := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact (congrFun (mem_gadget.mp a) j).symm.trans (eq j)
    rw [recov]
    exact b
  intro hx
  let z := x ∘ Sum.inr
  let y := Sum.elim (Sum.elim (differences z) z) (deltaMap ι x)
  refine ⟨y,mem_matching.mpr ⟨mem_directSum.mpr ⟨mem_gadget.mpr rfl,hx⟩,fun j ↦ rfl⟩,?_⟩
  funext i
  cases i <;> rfl

variable [Fintype ι] (V : Submodule (ZMod 2) (ι ⊕ Fin 3 → ZMod 2))

theorem symmetric (x y : ι ⊕ Fin 3 → ZMod 2) :
    deltaMap ι x ⬝ᵥ y = x ⬝ᵥ deltaMap ι y := by
  simp [dotProduct, Fintype.sum_sum_type, deltaMap, differences, Fin.sum_univ_succ]
  ring

theorem dual_map : dual (V.map (deltaMap ι)) =
    copies (matching gadget (dual V) Sum.inl Sum.inr) (output ι) := by
  ext x
  rw [read_iff,mem_dual,mem_dual]
  constructor
  · intro h y hy
    rw [← symmetric]
    exact h _ ⟨y,hy,rfl⟩
  rintro h _ ⟨y,hy,rfl⟩
  rw [symmetric]
  exact h y hy

theorem relation (free : Sum.elim (0 : ι → ZMod 2) (1 : Fin 3 → ZMod 2) ∈ V)
    (x : ι ⊕ Fin 3 → ZMod 2) (hx : x ∈ dual V) :
    x (.inr 2) = x (.inr 0) + x (.inr 1) := by
  have h := mem_dual.mp hx _ free
  simp [dotProduct,Fintype.sum_sum_type,Fin.sum_univ_succ] at h
  exact (by decide : ∀ a b c : ZMod 2, a + (b + c) = 0 → c = a + b) _ _ _ h

end Star

theorem starToTriangle : StarToTriangle := by
  intro ι _ V reg free
  have h : Regular (dual (V.map (deltaMap ι))) := by
    rw [Star.dual_map]
    exact regular _ (Star.graphic.matching_triangle_weak reg.dual Star.triangle
      (Star.relation V free))
  simpa using h.dual

end GroupOptimization.GeneralDeltaIP.Mark
