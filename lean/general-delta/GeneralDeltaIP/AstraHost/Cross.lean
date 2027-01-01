import GeneralDeltaIP.AstraHost.Strong

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical
open Terminal Relations Function BinaryMatroids findingSeparation_aux_search

/-! # Profiles of terminal columns in a normalized basis

If two terminals occupy distinct basis slots, no other terminal
can use both slots. Indeed its entries there would have to agree
with those two terminal signs, giving a minor of absolute value
two against the difference of the two basis terminals. -/

variable {d n m : ℕ}

theorem RepresentsDir.det {A : Mat ℤ d n} (tu : A.IsTotallyUnimodular)
    {x y} (hx : RepresentsDir A x) (hy : RepresentsDir A y)
    (i j) : |x i * y j - y i * x j| ≤ 1 := by
  rcases hx with rfl|⟨l,rfl|rfl⟩ <;> rcases hy with rfl|⟨r,rfl|rfl⟩ <;>
    simp <;> first | exact two tu i j l r | rw [add_comm,← sub_eq_add_neg,abs_sub_comm]; exact two tu i j l r

private theorem conflict {a b u v : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (ha' : a ≠ 0) (hb' : b ≠ 0)
    (hu' : u ≠ 0) (hv' : v ≠ 0) (x : |u-a| ≤ 1) (y : |v-b| ≤ 1)
    (z : |a * v - u * (-b)| ≤ 1) : False := by
  simp only [abs_le] at ha hb hu hv x y
  have e : u = a := by omega
  have f : v = b := by omega
  rw [e,f,mul_neg,sub_neg_eq_add,← two_mul,abs_mul,abs_mul,show |a| = 1 by rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]; omega,
    show |b| = 1 by rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]; omega] at z
  norm_num at z

namespace Board

variable (B : Board m)

theorem norm_rep (C : Mat ℤ B.d B.d) (a : Fin m) :
    RepresentsDir (C * B.H) ((C * B.W).col a.succ) := by
  rw [col_mul_eq_mulVec_col]
  exact RepresentsDir.map (.inr (B.represented a)) C

theorem norm_diff (C : Mat ℤ B.d B.d) (a b : Fin m) :
    RepresentsDir (C * B.H) ((C * B.W).col a.succ - (C * B.W).col b.succ) := by
  by_cases e : a = b
  · exact .inl (by rw [e,sub_self])
  rw [col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,← mulVec_sub]
  exact RepresentsDir.map (.inr (B.anchor _ _ (Fin.succ_injective _ |>.ne e))) C

theorem conflict_mod (C : Mat ℤ B.d B.d) (tu : (C * B.H).IsTotallyUnimodular)
    {x y z} (hx : x ∈ B.V) (hy : y ∈ B.V) (hz : z ∈ B.V)
    {i j : Fin B.d} (e : red C *ᵥ x = Pi.single i 1) (f : red C *ᵥ y = Pi.single j 1)
    (u : (red C *ᵥ z) i ≠ 0) (v : (red C *ᵥ z) j ≠ 0) : i = j := by
  by_contra ne
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := hz
  let A := C * B.W
  have w (k l) : |A k (Fin.succ l)| ≤ 1 := (B.norm_rep C l).bound (entry tu) k
  have iff0 (l k) : (red C *ᵥ B.w l) k = 0 ↔ A k l.succ = 0 := by
    change (red C *ᵥ (red B.W).col l.succ) k = 0 ↔ _
    rw [← col_mul_eq_mulVec_col,← show red A = red C * red B.W from Matrix.map_mul ..]
    exact bit_zero (w k l)
  have ia := (iff0 a i).not.mp (by rw [e]; simp)
  have jb := (iff0 b j).not.mp (by rw [f]; simp)
  have ja := (iff0 a j).mp (by rw [e,Pi.single_eq_of_ne (Ne.symm ne)])
  have ib := (iff0 b i).mp (by rw [f,Pi.single_eq_of_ne ne])
  have z := RepresentsDir.det tu (B.norm_diff C a b) (B.norm_rep C c) i j
  change |(A i a.succ - A i b.succ) * A j c.succ -
    A i c.succ * (A j a.succ - A j b.succ)| ≤ 1 at z
  rw [ib,ja,sub_zero,zero_sub] at z
  exact conflict (w i a) (w j b) (w i c) (w j c) ia jb
    ((iff0 c i).not.mp u) ((iff0 c j).not.mp v)
    ((B.norm_diff C c a).bound (entry tu) i) ((B.norm_diff C c b).bound (entry tu) j) z

end Board

end GroupOptimization.GeneralDeltaIP.Astra.Host
