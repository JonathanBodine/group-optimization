import GeneralDeltaIP.AstraPins.Locality
import GeneralDeltaIP.Paper6.ArityReorder

/-! # Lemma 18.3. Partition the physical columns by their output components. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three.Region

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Gain.Reading Paper.S6

variable {I : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t m n u : ℕ}
    {P : Parts E p t} {B : (I × Fin 3) → Fin t → ℤ}

open Paper.S6.Signed Stable.Clause Pins

variable {c : ℕ} {g : Fin m ≃ ((I × Fin 3) ⊕ Empty)}
    {C : Fin c → Finset (Fin t)}

def assigned (P : Parts E p t) (C : Fin c → Finset (Fin t)) (l : Fin c) (i : I) :=
  ∃ v ∈ C l, touches P i v

omit [Fintype I] [DecidableEq I] in
theorem fixed_index (a : Describes P B) (h : Components (links B g) C)
    {l i v} (hl : assigned P C l i) (hv : touches P i v) :
    idx h v = l := by
  obtain ⟨w,hw,z⟩ := hl
  exact (one_component a h hv z).trans (idx_eq h hw)

def name : Labels E Empty → I := Sum.elim Sigma.fst Empty.elim

def zone (P : Parts E p t) (C : Fin c → Finset (Fin t)) (d : Fin n ≃ Labels E Empty)
    (l : Fin c) := {j | assigned P C l (name (d j))}

abbrev output (P : Parts E p t) (d : Fin n ≃ Labels E Empty) :=
  (expanded P (0 : Matrix (Fin t) Empty ℚ)).submatrix id d

variable (d : Fin n ≃ Labels E Empty)

omit [Fintype I] [DecidableEq I] in
theorem unique_zone (a : Describes P B) (h : Components (links B g) C)
    {l k : Fin c} {j} (x : j ∈ zone P C d l) (y : j ∈ zone P C d k) : l = k := by
  obtain ⟨v,hv,q⟩ := x
  exact (idx_eq h hv).symm.trans (fixed_index a h y q)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] in
theorem vertex {j} {v : Fin t} (h : output P d (.inl v) j ≠ 0) : touches P (name (d j)) v := by
  change expanded P (0 : Matrix (Fin t) Empty ℚ) (.inl v) (d j) ≠ 0 at h
  generalize d j = y at h ⊢
  rcases y with ⟨i,x⟩|x
  · by_contra bad
    change ¬ ((P i).u v ≠ 0 ∨ (P i).v v ≠ 0) at bad
    push Not at bad
    exact h (by simp [expanded,readings,PortMinor.inject,bad])
  exact x.elim

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] in
theorem internal {j} {w : Rows p} (h : output P d (.inr w) j ≠ 0) : name (d j) = w.1 := by
  change expanded P (0 : Matrix (Fin t) Empty ℚ) (.inr w) (d j) ≠ 0 at h
  generalize d j = y at h ⊢
  rcases y with ⟨i,x⟩|x
  · exact by_contra fun ne ↦ h (by
      have q : w.1 ≠ i := Ne.symm ne
      simp [expanded,privateRows,q])
  exact x.elim

theorem live (a : Describes P B) (h : Components (links B g) C)
    (l : Fin c) : (zone P C d l).Nonempty := by
  have f : LinearIndependent ℚ (output P d).row :=
    Paper.S6.Arity.Local.Splice.relabel_full _ d.symm (multipleSpectra _ _ a.good a.full).1
  obtain ⟨v,hv⟩ := h.live l
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (f.ne_zero (.inl v))
  refine ⟨j,?_⟩
  change assigned P C l (name (d j))
  exact ⟨v,hv,vertex (P := P) d hj⟩

omit [Fintype I] in
theorem one_zone (a : Describes P B) (h : Components (links B g) C)
    (l : Fin c) (i : Fin t ⊕ Rows p) :
    (zone P C d l).indicator (output P d i) = output P d i ∨
    (zone P C d l).indicator (output P d i) = 0 := by
  have constant (j k) (u : output P d i j ≠ 0) (v : output P d i k ≠ 0)
      (hj : j ∈ zone P C d l) : k ∈ zone P C d l := by
    cases i with
    | inl i =>
      change assigned P C l (name (d k))
      exact ⟨i,by rw [← fixed_index a h hj (vertex d u)];exact idx_mem _ _,vertex d v⟩
    | inr w =>
      change assigned P C l (name (d k))
      rw [internal d v,← internal d u]
      exact hj
  by_cases z : ∃ j ∈ zone P C d l, output P d i j ≠ 0
  · obtain ⟨j,hj,nz⟩ := z
    exact .inl (Set.indicator_eq_self.mpr (fun k hk ↦ constant j k nz hk hj))
  push Not at z
  right
  ext j
  by_cases a : j ∈ zone P C d l
  · exact (Set.indicator_of_mem a _).trans (z _ a)
  exact Set.indicator_of_notMem a _

end GroupOptimization.GeneralDeltaIP.Astra.Three.Region
