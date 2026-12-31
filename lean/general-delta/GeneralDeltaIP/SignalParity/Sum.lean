import GeneralDeltaIP.SignalParity.Basic

/-! # The sum of all split witnesses for one repeated list

The discrepancies at individual copies sum to a single common bit
on the list. A linear test vanishing on the original word and on all
the light pieces must therefore vanish on that unit vector.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.SignalParity

open Function Finset
open scoped Classical

variable {K X D J : Type} [Fintype K] [Fintype X] [Fintype D] [Fintype J]
    {B : Space K} {q : Bits K →ₗ[ZMod 2] Bits X}
    {h : Bits K →ₗ[ZMod 2] Bits D} {p : D → J} {v : Bits K} {z : Bits J}

omit [Fintype J] in
theorem unit_sum (j : J) (a : D) :
    (∑ i : {d // p d = j}, (Pi.single i.val 1 : Bits D) a) =
      (Pi.single j 1 : Bits J) (p a) := by
  by_cases ha : p a = j
  · rw [sum_eq_single (⟨a,ha⟩ : {d // p d = j})]
    · simp [ha]
    · exact fun i _ ne ↦ Pi.single_eq_of_ne (fun eq ↦ ne (Subtype.ext eq.symm)) _
    simp
  rw [Pi.single_eq_of_ne ha]
  exact sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne
    (fun eq : a = i.val ↦ ha ((congrArg p eq).trans i.property)) _

theorem force (split : SplitCopy) (test : Testbed B q h p) (iso : Isolated B q h p v z)
    {d e : D} (ne : d ≠ e) (same : p d = p e) (l : Bits J →ₗ[ZMod 2] ZMod 2)
    (zero : l z = 0) (light : ∀ t, wt t ≤ 2 → wt (z+t) ≤ 2 → l t = 0) :
    l (Pi.single (p d) 1) = 0 := by
  let A := {a // p a = p d}
  have other (i : A) : ∃ b, i.val ≠ b ∧ p i.val = p b := by
    by_cases eq : i.val = d
    · exact ⟨e,eq.symm ▸ ne,i.property.trans same⟩
    exact ⟨d,eq,i.property⟩
  choose b diff copy using other
  choose x mem sub t read small rest using fun i : A ↦
    split B q h p v z test iso i.val (b i) (diff i) (copy i)
  let y := ∑ i, x i
  let w := ∑ i, t i
  have member : y ∈ B := B.sum_mem (fun i _ ↦ mem i)
  have supp : support (q y) ⊆ support (q v) := by
    intro u hu
    by_contra out
    apply hu
    simp only [y,map_sum,Finset.sum_apply]
    exact sum_eq_zero fun i _ ↦ by_contra fun nz ↦ out (sub i nz)
  have agree (a : D) : h y a = (w + Pi.single (p d) 1 : Bits J) (p a) := by
    simp only [y,w,map_sum,Finset.sum_apply,Pi.add_apply,read,sum_add_distrib]
    exact congrArg (_ + ·) (unit_sum (p := p) (p d) a)
  have vanish : l w = 0 := by
    unfold w
    rw [map_sum]
    exact sum_eq_zero fun i _ ↦ light _ (small i) (rest i)
  have hz : l (w + Pi.single (p d) 1) = 0 := by
    rcases line test iso member supp _ agree with eq | eq
    · rw [eq,map_zero]
    rw [eq,zero]
  rwa [map_add,vanish,zero_add] at hz

end GroupOptimization.GeneralDeltaIP.Relations.SignalParity
