import TrimodularIP.Coloring.Listing
import TrimodularIP.Coloring.Indicator

/-! # Listing the positive circuits of the internal kernel under (C1) and (C2) -/

noncomputable section

namespace GroupOptimization.TrimodularIP.Coloring.Listing

open Matrix Finset Polyhedra IP GroupSFM.Machine Circuits Representatives
open GroupConstrainedIP (Runs)
open scoped Classical

variable {m n p : ℕ} {T : Mat ℤ m n} {I : Finset (Fin n)} {r : Vec ℤ n}

/-- A pair has its last coordinate repeated, so its indicator still
has two nonzero entries. -/
def decode (u : Fin n × Fin n × Fin n) : Vec ℤ n :=
  indicatorRow {u.1,u.2.1,u.2.2}

theorem accepted_circuit (s : ColoringSetup (null T) I p r)
    (u : Fin n × Fin n × Fin n) (h : accepted T I p u.1 u.2.1 u.2.2) :
    Circuit (inside (null T) I) (decode u) ∧ 0 ≤ decode u := by
  obtain ⟨hi,hc,ht⟩ := (accepted_iff.mp h).2.2
  exact (s.matrix_indicator_iff _).mpr ⟨_,hi,hc,ht,rfl⟩

/-- Every positive circuit occurs in exactly one marked slot. -/
theorem circuit_iff (s : ColoringSetup (null T) I p r) (q : Vec ℤ n) :
    Circuit (inside (null T) I) q ∧ 0 ≤ q ↔
      ∃! u : Fin n × Fin n × Fin n, accepted T I p u.1 u.2.1 u.2.2 ∧ decode u = q := by
  constructor
  · intro h
    obtain ⟨J,hi,hc,ht,rfl⟩ := (s.matrix_indicator_iff q).mp h
    obtain ⟨u,⟨hu,he⟩,huniq⟩ := (listed_iff s.modulus).mp ⟨hi,hc,ht⟩
    refine ⟨u,⟨hu,congrArg indicatorRow he⟩,?_⟩
    rintro v ⟨hv,hv'⟩
    refine huniq v ⟨hv,?_⟩
    ext i
    have mem (S : Finset (Fin n)) : i ∈ S ↔ indicatorRow S i = 1 := by simp [indicatorRow]
    rw [mem,mem]
    exact iff_of_eq (congrArg (fun x : ℤ ↦ x = 1) (congrFun hv' i))
  rintro ⟨u,⟨hu,rfl⟩,_⟩
  exact accepted_circuit s u hu

/-- The table and its circuit interpretation are obtained from just T,
the mask I and p. The exterior row and the setup are correctness promises. -/
theorem timedCircuits :
    ∃ (program : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (I : Finset (Fin n))
      (p : ℕ) (r : Vec ℤ n), ColoringSetup (null T) I p r →
      Runs program d e (m+n) (input T I p) (fun out ↦
        out = table T I p ∧
        (∀ u : Fin n × Fin n × Fin n, accepted T I p u.1 u.2.1 u.2.2 →
          Circuit (inside (null T) I) (decode u) ∧ 0 ≤ decode u) ∧
        ∀ q : Vec ℤ n, Circuit (inside (null T) I) q ∧ 0 ≤ q ↔
          ∃! u : Fin n × Fin n × Fin n, accepted T I p u.1 u.2.1 u.2.2 ∧ decode u = q) := by
  obtain ⟨program,d,e,run⟩ := timedListing
  refine ⟨program,d,e,?_⟩
  intro m n T I p r s
  obtain ⟨t,out,hex,hcalls,htime,hbits,he⟩ := run T I p s.modulus
  exact ⟨t,out,hex,hcalls,htime,hbits,he,accepted_circuit s,circuit_iff s⟩

end GroupOptimization.TrimodularIP.Coloring.Listing
