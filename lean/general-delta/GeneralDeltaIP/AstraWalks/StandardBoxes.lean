import GeneralDeltaIP.AstraWalks.Mosaic

/-! # Standard boxes and support of a box -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}


variable {τ υ : ℕ} {O : Box r w}

theorem boxes (l n : ℕ) (pos : 0 < l) (hr : 2*τ + 3*l*n ≤ r) (hw : 3*l*n ≤ w) :
    ∃ B : Fin n → Box r w, Separated B l τ τ ∧ ∀ i, (B i).standard l τ i.val := by
  have bound (i : Fin n) : 3*l*i.val + 3*l ≤ 3*l*n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ i.isLt
  let B (i : Fin n) : Box r w :=
    ⟨⟨τ+3*l*i.val+l,by have := bound i; omega⟩,⟨τ+3*l*i.val+2*l-1,by have := bound i; omega⟩,
     ⟨3*l*i.val+l,by have := bound i; omega⟩,⟨3*l*i.val+2*l-1,by have := bound i; omega⟩⟩
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · intro i
    have := bound i
    unfold Box.Proper
    dsimp only [B]
    omega
  · have d {i j : Fin n} (h : i < j) : 3*l*i.val + 3*l ≤ 3*l*j.val := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ h
    intro i j ne
    have : 3*l*i.val + 3*l ≤ 3*l*j.val ∨ 3*l*j.val + 3*l ≤ 3*l*i.val :=
      (lt_or_gt_of_ne ne).imp d d
    constructor <;> apply Set.disjoint_left.mpr <;>
      simp only [Box.rows,Box.cols,B,Set.mem_Icc] <;> intro x <;> omega
  intro i
  simp only [Box.standard,B,true_and]
  omega

namespace Box

def region (O : Box r w) (l : ℕ) : Set (Cell r w) :=
  {a | a.1.val ∈ O.rows l ∧ a.2.val ∈ O.cols l}

theorem padded (O : Box r w) (ord : O.first ≤ O.last) (hl : 0 < l) :
    O.forbidden F ⊆ F.Support (O.region l) := by
  have s (a : Cell r w) (m : a ∈ O.inside) : a ∈ O.region l := by
    simp only [inside,region,Set.mem_ofPred_eq,rows,cols,Set.mem_Icc] at m ⊢
    omega
  rintro _ (⟨a,i,d,j,x,m,rfl⟩|⟨a,d,⟨⟨u,v⟩,i,k⟩,x,m,rfl⟩)
  · exact m.inside (s _ i) (s _ j)
  apply m.inside <;> simp only [region,Set.mem_ofPred_eq,rows,cols,Set.mem_Icc] at i ⊢ <;> omega

theorem Proper.inner (b : O.Proper l τ υ) (hl : 0 < l) :
    O.forbidden F ⊆ F.Support {a | τ ≤ a.1.val ∧ a.1.val + υ < r} := by
  intro v e
  have ord : O.first ≤ O.last := by have := b.1; omega
  obtain ⟨a,i,d,j,x,m,rfl⟩ := O.padded ord hl e
  unfold Proper at b
  apply m.inside <;> simp only [region,Set.mem_ofPred_eq,rows,Set.mem_Icc] at i j ⊢ <;> omega

theorem outside (ord : O.first ≤ O.last) (hl : 0 < l) {j : Fin w} (h : j.val ∉ O.cols l) :
    F.column j ⊆ (O.forbidden F)ᶜ := by
  intro x m e
  have d : Disjoint {a : Cell r w | a.2 = j} (O.region l) := Set.disjoint_left.mpr
    (fun a g b ↦ h ((show a.2 = j from g) ▸ b.2))
  exact Set.disjoint_left.mp (Mosaic.apart d) m (O.padded ord hl e)

theorem unobstructed (ord : O.first ≤ O.last) (hl : 0 < l) {i : Fin r} (h : i.val ∉ O.rows l) :
    F.row i ⊆ (O.forbidden F)ᶜ := by
  intro x m e
  have d : Disjoint {a : Cell r w | a.1 = i} (O.region l) := Set.disjoint_left.mpr
    (fun a g b ↦ h ((show a.1 = i from g) ▸ b.1))
  exact Set.disjoint_left.mp (Mosaic.apart d) m (O.padded ord hl e)

end Box
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
