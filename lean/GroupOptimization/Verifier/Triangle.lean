import GroupOptimization.Verifier.Displays
import GroupOptimization.Verifier.Pieces
import GroupOptimization.TU.LaminarTreeAlg

/-!
# Obtaining a common integral line from the LaminarTrees promises

The binary characteristic vector of the triangle is a cycle. The
supplied TU block lifts this vector to a ternary signing. Extending by
zero and undoing the signs yields an integral line on the ordered keys.
The StarRefinement line equality transports it to the other endpoint.
-/

namespace GroupOptimization.Verifier

open StarRefinement Polyhedra LaminarTrees Matrix
open private label_at_end from GroupOptimization.TU.StarRefinement

variable {T : SumTree} {l : Link} {n r : ℕ}

def Line (T : SumTree) (l : Link) : Prop :=
  ∃ w : Vector, Ker T w ∧ (∀ a ∈ l.keys, w a = 1 ∨ w a = -1) ∧ ∀ a ∉ l.keys, w a = 0

theorem Line.toggle (h : Line T l) : Toggle T l := by
  obtain ⟨w,hk,hp,hz⟩ := h
  exact ⟨w,hk,fun a ha ↦ by rcases hp a ha with h | h <;> rw [h] <;> decide,hz⟩

theorem signing_circuit {e : ℕ} {B : Mat ℤ r e} {M : Matroid (Fin e)} {D : Set (Fin e)}
    (ht : TotallyUnimodular B) (hm : SignedSums.RepresentsAll B M) (hc : M.IsCircuit D) :
    ∃ y, B *ᵥ y = 0 ∧ (∀ i ∈ D, y i = 1 ∨ y i = -1) ∧ ∀ i ∉ D, y i = 0 := by
  classical
  have hs : BinaryMatroids.IsCycle M D := by
    exact ⟨{D}, by simpa, by simp, by simp⟩
  let x : Vec ℤ e := fun i ↦ if i ∈ D then 1 else 0
  have hx := (cycles_action ht hm D).mpr hs
  have he : (fun i ↦ if i ∈ D then (1 : ZMod 2) else 0) = (fun i ↦ (x i : ZMod 2)) := by
    funext i
    simp [x]
  rw [he] at hx
  obtain ⟨y,hy,hk⟩ := binary_signing ht x hx
  refine ⟨y,hk,fun i hi ↦ ?_,fun i hi ↦ (hy i).zero (by simp [x,hi])⟩
  have hh := hy i
  simp only [Matches, Ternary, x, ite_eq_left hi] at hh
  omega

theorem local_line (h : T.labelling n) {b : Bag} (hb : b ∈ T.bags)
    {s : Supplement b.rep} (hs : BagSpec T b s) (hl : l ∈ T.links)
    (hi : l.incident b.id) (he : l.keys.length = 3) :
    ∃ w : Vector, b.allows w ∧ (∀ a ∈ l.keys, w a = 1 ∨ w a = -1) ∧
      ∀ a ∉ l.keys, w a = 0 := by
  classical
  obtain ⟨ht,M,hm,_,hp,hd⟩ := hs
  have hc := hp l hl hi
  simp only [ProperEnd,he] at hc
  obtain ⟨y,hk,hy,hz⟩ := signing_circuit ht hm hc.2.1
  let w : Vector := Function.extend b.label (fun i ↦ signed (b.neg i) (y i)) 0
  have hw i : w (b.label i) = signed (b.neg i) (y i) := (h.1 b hb).1.extend_apply ..
  refine ⟨w, ?_, ?_, ?_⟩
  · have he : coords b w = y := by funext i; rw [coords, hw, sign_invol]
    rw [allows_iff, he, (display_spec ht hm hd).2]
    exact hk
  · intro a ha
    obtain ⟨i,rfl⟩ := (h.2.2.2.2 b hb a (h.2.2.2.1 l hl a ha)).mpr ⟨l,hl,hi,ha⟩
    rw [hw]
    rcases hy i ha with h' | h' <;> cases b.neg i <;> simp [signed,h']
  intro a ha
  by_cases hu : a ∈ b.labels
  · obtain ⟨i,rfl⟩ := hu
    rw [hw, hz i ha]
    simp [signed]
  exact Function.extend_apply' _ _ _ (fun h' ↦ hu h')

theorem common_line {o : Output} {A : Mat ℤ r n} (ho : o.Correct A) (hl : l ∈ o.tree.links)
    (he : l.keys.length = 3) : Line o.tree l := by
  obtain ⟨_,_,hp,_,_⟩ := ho.2.2.1
  obtain ⟨hl₁,hl₂,_⟩ := hp.1.2.2.2.1 _ hl
  obtain ⟨b,hb,hi⟩ := List.mem_map.mp hl₁
  obtain ⟨c,hc,hj⟩ := List.mem_map.mp hl₂
  obtain ⟨s,hs⟩ := spec_at ho hb
  obtain ⟨w,hw,hu,hz⟩ := local_line hp.2.1 hb hs hl (.inl hi) he
  have hc' := (hp.2.2.2 _ hl he _ hb hi _ hc hj w hz).mp hw
  refine ⟨w,fun d hd ↦ ?_,hu,hz⟩
  rw [← allows_iff]
  by_cases ha : l.incident d.id
  · rcases ha with h | h
    · rwa [List.inj_on_of_nodup_map hp.1.2.1 hd hb (h.trans hi.symm)]
    rwa [List.inj_on_of_nodup_map hp.1.2.1 hd hc (h.trans hj.symm)]
  have h : Set.EqOn w 0 d.labels :=
    fun _ ht ↦ hz _ (fun u ↦ ha (label_at_end hp.2.1 hd hl u ht))
  rw [Bag.allows_congr d h, allows_iff]
  exact ker_zero o.tree d hd

end GroupOptimization.Verifier
