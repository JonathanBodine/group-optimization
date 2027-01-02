import TrimodularIP.Sites.Six
import TrimodularIP.Sites.Unhit
import TrimodularIP.Linkage.Listing

/-! # Bounds on linked partners and unhit sites in Theorem 6.12 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

def CoverBound (h : LocalData D F γ I) (B : ℕ) :=
  ∀ S, Covered h S → ContainsPair h S → S.card ≤ B

variable {B : ℕ}

def linkedTo (h : LocalData D F γ I) (p i : ι) := i ≠ p ∧ Hit h {p,i}

theorem CoverBound.degree (hb : CoverBound h B) (hex : Excludes D F γ)
    (hp : p ∈ I) (hl : l ∈ I) (hne : p ≠ l) (hn : ¬ Hit h {p,l})
    (hs : S ⊆ I) : (S.filter (linkedTo h p)).card ≤ 6 * B := by
  by_cases hh : Hit h {p}
  · obtain ⟨Z,hZ,hz,hcov⟩ := six h hp hh
    have A : Anchors h p l := ⟨hp,hl,hn,fun _ ↦ hh⟩
    have hh' : S.filter (linkedTo h p) ⊆ Z.biUnion (hitSet h) := by
      intro i hi
      obtain ⟨hi,hi',hh'⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr (hcov i (hs hi) hi' hh')
    apply (card_le_card hh').trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ Z, B := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hc,he,hp'⟩ := hz q hq
        exact (card_le_card (subset_insert l _)).trans
          (hb _ (A.extend hex (hitSet_hit h hc he) hp')
            ⟨p,mem_insert_of_mem hp',l,mem_insert_self ..,hne,hn⟩)
      _ ≤ 6 * B := by simpa using Nat.mul_le_mul_right B hZ
  · have : S.filter (linkedTo h p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact hh ((mem_filter.mp hi).2.2.mono (by simp))
    simp [this]

theorem CoverBound.unhit (hb : CoverBound h B) (hex : Excludes D F γ) :
    (Projection.unhit h).card ≤ (90 * B + 1)^3 := by
  by_cases he : (Projection.unhit h).Nonempty
  · obtain ⟨p,hp⟩ := he
    obtain ⟨T,ht,hc,hT⟩ := unhit_cover h hex hp
    have hle : T.card ≤ B := by
      by_cases he' : T.Nonempty
      · obtain ⟨i,hi⟩ := he'
        exact (card_le_card (subset_insert p T)).trans
          (hb _ hT ⟨p,mem_insert_self ..,i,mem_insert_of_mem hi,(mem_erase.mp (ht hi)).1.symm,
            fun ha ↦ (mem_filter.mp hp).2 (ha.mono (by simp))⟩)
      · simp [not_nonempty_iff_eq_empty.mp he']
    let a := (Projection.unhit h).card - 1
    have hlt : a < (Selection.cubeRoot a + 1)^3 := by
      exact_mod_cast (Selection.cube_bounds (Nat.cast_nonneg (α := ℝ) a)).2
    have heq : (Projection.unhit h).card ≤ (Selection.cubeRoot a + 1)^3 := by omega
    exact heq.trans (Nat.pow_le_pow_left (Nat.add_le_add_right
      (hc.trans (Nat.mul_le_mul_left 90 hle)) 1) 3)
  · simp [not_nonempty_iff_eq_empty.mp he]

end GroupOptimization.TrimodularIP.Obstruction
