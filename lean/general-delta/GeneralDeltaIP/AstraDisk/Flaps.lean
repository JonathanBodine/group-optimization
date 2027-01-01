import GeneralDeltaChallenges.AstraDiskFlaps
import GeneralDeltaIP.Paper3.WallFlaps

/-! # A division of a connected graph -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set WallGraph Binary Relations Interior Paper.S3
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {C A X : Set V}
    {t : E → Set V} {x y : V} {e : E}

lemma tag_mem (t : E → Set V) (he : e ∈ H) : t e ∈ t '' H := mem_image_of_mem _ he

lemma joined (h : join a b e x y) : incident a b e x ∧ incident a b e y := by
  rcases h with ⟨h,g⟩|⟨h,g⟩
  · exact ⟨Or.inl h,Or.inr g⟩
  exact ⟨Or.inr g,Or.inl h⟩

lemma incident.vertex (hi : incident a b e x) (he : e ∈ H) : x ∈ vertices a b H :=
  Flap.touch.mpr ⟨e,he,hi⟩

lemma node_of_mem (ha : A ∈ t '' H) (hx : x ∈ A) : x ∈ nodes H t :=
  mem_biUnion ha hx

namespace Divides

variable (d : Divides a b H C t)
include d

lemma border_sub (ha : A ∈ t '' H) : A ⊆ vertices a b (piece H t A) := by
  intro x hx
  rw [← d.border A ha] at hx
  exact hx.1

lemma other (ha : A ∈ t '' H) (hx : x ∈ vertices a b (piece H t A))
    (he : e ∈ H) (hi : incident a b e x) (hne : t e ≠ A) : x ∈ A := by
  rw [← d.border A ha]
  exact ⟨hx,Or.inr (hi.vertex (show e ∈ H \ piece H t A from ⟨he,fun h ↦ hne h.2⟩))⟩

lemma unique (ha : A ∈ t '' H) (hx : x ∈ vertices a b (piece H t A))
    (hn : x ∉ nodes H t) (he : e ∈ H) (hi : incident a b e x) : t e = A :=
  by_contra fun ne ↦ hn (node_of_mem ha (d.other ha hx he hi ne))

lemma node (ha : A ∈ t '' H) (hx : x ∈ vertices a b (piece H t A))
    (hn : x ∈ nodes H t) : x ∈ A := by
  obtain ⟨B,hb,hx'⟩ := mem_iUnion₂.mp hn
  by_cases eq : B = A
  · exact eq ▸ hx'
  obtain ⟨e,⟨he,rfl'⟩,hi⟩ := Flap.touch.mp (d.border_sub hb hx')
  exact d.other ha hx he hi (fun hh ↦ eq ((show t e = B from rfl').symm.trans hh))

lemma corners_nodes : C ⊆ nodes H t := by
  intro x hc
  obtain ⟨e,he,hi⟩ := Flap.touch.mp (d.included hc)
  apply node_of_mem (tag_mem t he)
  rw [← d.border _ (tag_mem t he)]
  exact ⟨Flap.touch.mpr ⟨e,⟨he,rfl⟩,hi⟩,Or.inl hc⟩

lemma nodes_sub : nodes H t ⊆ vertices a b H := by
  intro x hx
  obtain ⟨A,ha,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨e,he,hi⟩ := Flap.touch.mp (d.border_sub ha hx)
  exact Flap.touch.mpr ⟨e,he.1,hi⟩

lemma nodeAt (he : e ∈ H) (hi : incident a b e x) (hn : x ∈ nodes H t) : x ∈ t e :=
  d.node (tag_mem t he) (hi.vertex ⟨he,rfl⟩) hn

/-- Every flap touching X has a node in X. -/
lemma meets (ha : A ∈ t '' H) (hx : x ∈ vertices a b (piece H t A))
    (ht : Tied a b H X) (hX : x ∈ X) (hn : (X ∩ nodes H t).Nonempty) :
    (X ∩ A).Nonempty := by
  by_contra h
  let P := vertices a b (piece H t A)
  have step {u v : V} (hu : u ∈ X) (adj : Adj a b H u v) (hp : u ∈ P) : v ∈ P := by
    obtain ⟨e,he,hj⟩ := adj
    have eq := d.unique ha hp (fun hn ↦ h ⟨u,hu,d.node ha hp hn⟩) he (joined hj).1
    exact (joined hj).2.vertex ⟨he,eq⟩
  obtain ⟨y,hy,hn⟩ := hn
  have eq := ht (fun z ↦ if z ∈ P then 1 else 0) (by
    intro u hu v hv adj
    have hh : u ∈ P ↔ v ∈ P := ⟨step hu adj,step hv (by
      obtain ⟨e,he,hj⟩ := adj
      exact ⟨e,he,hj.symm⟩)⟩
    simp [hh]) _ hX _ hy
  have no : y ∉ P := fun hy' ↦ h ⟨y,hy,d.node ha hy' hn⟩
  simp [show x ∈ P from hx,no] at eq

lemma has_node (ha : A ∈ t '' H) : A.Nonempty := by
  obtain ⟨e,he,rfl⟩ := ha
  obtain ⟨c,hc⟩ := d.corners
  obtain ⟨y,_,hy⟩ := d.meets (tag_mem t he)
    (show a e ∈ vertices a b (piece H t (t e)) from .inl ⟨e,⟨he,rfl⟩,rfl⟩) d.connected
    (.inl ⟨e,he,rfl⟩) ⟨c,d.included hc,d.corners_nodes hc⟩
  exact ⟨y,hy⟩

lemma tied (ha : A ∈ t '' H) : Tied a b (piece H t A) (vertices a b (piece H t A)) := by
  obtain ⟨z,hz⟩ := d.has_node ha
  intro f hf x hx y hy
  let L := piece H t A
  let P := vertices a b L
  have joined_vertices {u v} (adj : Adj a b L u v) : u ∈ P ∧ v ∈ P := by
    obtain ⟨e,he,hj⟩ := adj
    exact ⟨(joined hj).1.vertex he,(joined hj).2.vertex he⟩
  have fixed (u : V) (hu : u ∈ A) : f u = f z := by
    obtain ⟨T,_,ht⟩ := d.links A ha u hu z hz
    exact ht f (fun i _ j _ h ↦ hf _ (joined_vertices h).1 _ (joined_vertices h).2 h)
      u (.inl rfl) z (.inr (.inl rfl))
  let g : Bits V := fun v ↦ if v ∈ P then f v else f z
  have across {e} (he : e ∈ H) (ne : t e ≠ A) {u} (hi : incident a b e u) : g u = f z := by
    by_cases hm : u ∈ P
    · exact (ite_eq_left hm).trans (fixed _ (d.other ha hm he hi ne))
    exact ite_eq_right hm
  have sub : P ⊆ vertices a b H := by
    intro u hu
    obtain ⟨e,he,hi⟩ := Flap.touch.mp hu
    exact Flap.touch.mpr ⟨e,he.1,hi⟩
  have eq := d.connected g (by
    rintro i _ j _ ⟨e,he,hj⟩
    by_cases ht : t e = A
    · have h : Adj a b L i j := ⟨e,⟨he,ht⟩,hj⟩
      obtain ⟨hi,hj'⟩ := joined_vertices h
      simpa only [g,ite_eq_left hi,ite_eq_left hj'] using hf i hi j hj' h
    exact (across he ht (joined hj).1).trans (across he ht (joined hj).2).symm)
    x (sub hx) y (sub hy)
  simpa only [g,ite_eq_left (show x ∈ P from hx),ite_eq_left (show y ∈ P from hy)] using eq

end Divides

lemma Divides.run (d : Divides a b H C t) (ha : A ∈ t '' H)
    {p : ℕ → V} {s : ℕ → E} {i j : ℕ} (h : segment a b H p s i j)
    (start : p i ∈ vertices a b (piece H t A))
    (first : i < j → t (s i) = A)
    (no : ∀ k, i < k → k < j → p k ∉ nodes H t) :
    (∀ k, i ≤ k → k < j → s k ∈ piece H t A) ∧
    (∀ k, i ≤ k → k ≤ j → p k ∈ vertices a b (piece H t A)) := by
  have step (k : ℕ) (lo : i ≤ k) (hi : k < j) (mem : p k ∈ vertices a b (piece H t A)) :
      s k ∈ piece H t A := by
    obtain ⟨he,hj⟩ := h k lo hi
    refine ⟨he,?_⟩
    rcases lo.eq_or_lt with rfl|lt
    · exact first hi
    exact d.unique ha mem (no _ lt hi) he (joined hj).1
  have mem (k : ℕ) (lo : i ≤ k) (hi : k ≤ j) : p k ∈ vertices a b (piece H t A) := by
    induction k,lo using Nat.le_induction with
    | base => exact start
    | succ k lo ih =>
      exact (joined (h k lo hi).2).2.vertex (step _ lo hi (ih (Nat.le_of_succ_le hi)))
  exact ⟨fun k lo hi ↦ step _ lo hi (mem _ lo hi.le),mem⟩

theorem flapsAndNodes : FlapsAndNodes := by
  intro E V a b H C t d
  refine ⟨?_,?_,?_,d.corners_nodes,fun A ha ↦ ⟨d.has_node ha,d.tied ha⟩⟩
  · intro x hx
    obtain ⟨e,he,hi⟩ := Flap.touch.mp hx.1
    have hv : x ∈ vertices a b (piece H t (t e)) := Flap.touch.mpr ⟨e,⟨he,rfl⟩,hi⟩
    exact ⟨t e,⟨tag_mem t he,hv,fun _ h i ↦ d.unique (tag_mem t he) hv hx.2 h i⟩,
      fun A h ↦ (h.2.2 e he hi).symm⟩
  · intro A ha
    exact Subset.antisymm (fun _ hx ↦ d.node ha hx.1 hx.2)
      (fun _ hx ↦ ⟨d.border_sub ha hx,node_of_mem ha hx⟩)
  · intro A ha p e j hi h no
    obtain ⟨es,vs⟩ := d.run ha h hi
      (fun h0 ↦ d.unique ha hi (no _ h0) (h _ le_rfl h0).1 (joined (h _ le_rfl h0).2).1)
      (fun k _ hk ↦ no k hk)
    exact ⟨fun i ↦ es i (Nat.zero_le _),fun i ↦ vs i (Nat.zero_le _),
      d.node ha (vs j (Nat.zero_le _) le_rfl)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
