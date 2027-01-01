import GeneralDeltaIP.AstraDisk.Pixels

/-! # Deleting any collection of leaves of a tied pixel set -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}

open Interior (left right)

/-- An outward contact also certifies that the central pixel is
pendant. This will let us remove many edge centers simultaneously. -/
def pendant (X Y : Set (Vertex n)) (p : Vertex n) (i : Bool × Bool) :=
  ∃ q ∈ X \ Y, bridge {q} {p} ∧
    (if i.2 then coord i.1 q < coord i.1 p else coord i.1 p < coord i.1 q) ∧
    ∀ z ∈ X, bridge {z} {p} → z = q

lemma pendant.faces {X Y : Set (Vertex n)} (t : pendant X Y p i) :
    Clusters.faces (X \ Y) p i := by
  obtain ⟨q,w,l,m,_⟩ := t
  exact ⟨q,w,l,m⟩

lemma trim {X Y : Set (Vertex n)} (t : tied X)
    (h : ∀ p ∈ X ∩ Y, ∃ i, pendant X Y p i) : tied (X \ Y) := by
  have move (p) : ∃ q : Vertex n, (p ∉ Y → q = p) ∧
      (p ∈ X ∩ Y → q ∈ X \ Y ∧ ∀ z ∈ X, bridge {z} {p} → z = q) := by
    by_cases n : p ∈ X ∩ Y
    · obtain ⟨_,q,m,_,_,l⟩ := h p n
      exact ⟨q,fun v ↦ (v n.2).elim,fun _ ↦ ⟨m,l⟩⟩
    exact ⟨p,fun _ ↦ rfl,fun v ↦ (n v).elim⟩
  choose f hf using move
  have same (p q : Vertex n) (hp : p ∈ X ∩ Y) (hq : q ∈ X) (b : bridge {q} {p}) :
      f p = f q := by
    obtain ⟨d,e⟩ := (hf p).2 hp
    have r := e _ hq b
    subst q
    exact ((hf _).1 d.2).symm
  intro g step p hp q hq
  have ok (e) (u : left e ∈ X) (v : right e ∈ X) : g (f (left e)) = g (f (right e)) := by
    by_cases a : left e ∈ Y
    · exact congrArg g (same _ _ ⟨u,a⟩ v ⟨e,.inr ⟨rfl,rfl⟩⟩)
    by_cases b : right e ∈ Y
    · exact congrArg g (same _ _ ⟨v,b⟩ u ⟨e,.inl ⟨rfl,rfl⟩⟩).symm
    rw [(hf _).1 a,(hf _).1 b]
    exact step e ⟨u,a⟩ ⟨v,b⟩
  simpa only [comp_apply,(hf _).1 hp.2,(hf _).1 hq.2] using
    t (g ∘ f) ok p hp.1 q hq.1

lemma bridge.ne (b : bridge {p} {q}) : p ≠ q := by
  rintro rfl
  obtain ⟨e,k⟩ := b
  have t : left e = right e := by
    obtain ⟨h,v⟩ := k.elim id id
    exact (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp v).symm
  cases e <;> simp [left,right,Fin.ext_iff] at t

lemma bridge.close (b : bridge {p} {q}) (i) :
    coord i p ≤ coord i q + 1 ∧ coord i q ≤ coord i p + 1 := by
  obtain ⟨e,k|k⟩ := b
  · rw [← mem_singleton_iff.mp k.1,← mem_singleton_iff.mp k.2]
    exact (gridClose e i).symm
  rw [← mem_singleton_iff.mp k.1,← mem_singleton_iff.mp k.2]
  exact gridClose e i

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
