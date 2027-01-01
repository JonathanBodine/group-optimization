import GeneralDeltaIP.AstraDisk.Occupied

/-! # Uniform thresholds by finite combinatorial data -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Grid
open scoped Classical

namespace Clusters

variable {n m c v e k : ℕ} {X Y : Set (Vertex n)} {A B : Set (Vertex m)}
    {f h : ℕ → ℕ} {g : Vertex n → GroupPair c} {p q : Vertex n}
    {i j : Vertex m} {a b : Fin e → Fin v}
    {M : Marking c v e} {d : Directions e} {cut : Fin e → ℕ}
    {L : Vertex n → Vertex m} {o : Bool × Bool}
    {s : Fin c → Fin (m+1)} {U : Fin v → Set (Vertex m)} {w : Fin e → Vertex m}

abbrev Data (c : ℕ) :=
  Σ v e : Fin (c+1), (Fin e.val → Fin v.val) × (Fin e.val → Fin v.val) ×
    Marking c v.val e.val × Directions e.val

def Realized (D : Data c) (m : ℕ) : Prop :=
  match D with
  | ⟨_,_,a,b,M,d⟩ =>
    PlaneGraph a b → Unique M → ∃ s U w, Scaled (m := m) a b M d s U w

lemma uniform (realize : ∀ {c v e : ℕ}, 1 ≤ c → v ≤ c → e ≤ c →
    ∀ {a b : Fin e → Fin v}, PlaneGraph a b → ∀ {M : Marking c v e}, Unique M →
    ∀ d : Directions e, ∃ m : ℕ, ∃ s U w, Scaled (m := m) a b M d s U w) :
    MarkedClusters := by
  intro c hc
  have possible (D : Data c) : ∃ m, Realized D m := by
    obtain ⟨v,e,a,b,M,d⟩ := D
    by_cases h : PlaneGraph a b
    · by_cases k : Unique M
      · obtain ⟨m,s,U,w,t⟩ := realize hc (Nat.lt_succ_iff.mp v.isLt)
          (Nat.lt_succ_iff.mp e.isLt) h k d
        exact ⟨m,fun _ _ ↦ ⟨s,U,w,t⟩⟩
      exact ⟨0,fun _ t ↦ (k t).elim⟩
    exact ⟨0,fun t ↦ (h t).elim⟩
  choose f hf using possible
  let k := max 4 (Finset.univ.sup f)
  refine ⟨k,le_max_left ..,?_⟩
  intro n size X depth g group v e hv he a b p M u d cut
  let D : Data c := ⟨⟨v,by omega⟩,⟨e,by omega⟩,a,b,M,d⟩
  have le : f D ≤ k := (Finset.le_sup (f := f) (Finset.mem_univ D)).trans (le_max_right ..)
  obtain ⟨s,U,w,h⟩ := (show PlaneGraph a b → Unique M →
    ∃ s U w, Scaled (m := f D) a b M d s U w from hf D) p u
  obtain ⟨L,l,eq⟩ := Lift.grouped s h.strict.monotone group depth le (by omega)
  exact ⟨occupy L a b U w d cut,h.disjoint,h.connected l,h.bridge l,
    fun p hp ↦ h.agrees (eq p hp)⟩

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
