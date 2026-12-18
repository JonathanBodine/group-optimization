module

public import GroupOptimization.WallLines.Frame
import all GroupOptimization.EP.WellLinkedFenceSetup
import Mathlib.Data.List.TakeDrop

/-!
# Sparse contact neighborhoods

Generalize the prefix selection from OrderedReturns, GroupOptimization.EP.WellLinkedFenceSetup,
to paths that need only visit the first u of u+s designated lines.
The same last-hit lemma and sparse packing lemma then apply unchanged.
-/

namespace GroupOptimization.WallBridge.Lines

open DirectedPaths FenceClosure OrderedReturns Blocks Finset
open scoped Classical

variable {V : Type*} {D : Digraph V} {W p f g u v s : ℕ}

private theorem stop (hu : 0 < u) (X Y : Linkage D (u+s)) (P : DirPath D)
    (apart : PoolDisjoint X Y) (met : ∀ i : Fin u, Meets P (X.paths (i.castAdd s))) :
    ∃ color : Outcome u s, ∃ Q : DirPath D, Q.verts.IsPrefix P.verts ∧
      (if color.1 then Won X Y color.2.1 color.2.2 Q else Won Y X color.2.1 color.2.2 Q) := by
  classical
  let ready (n : ℕ) := u ≤ (hits X (P.verts.take n)).card ∨ u ≤ (hits Y (P.verts.take n)).card
  have large : u ≤ (hits X P.verts).card := by
    have sub : univ.map (Fin.castAddEmb s : Fin u ↪ Fin (u+s)) ⊆ hits X P.verts := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact mem_hits.mpr (met j)
    simpa using card_le_card sub
  have finish : ready P.verts.length := Or.inl (by simpa)
  let ex : ∃ n, ready n := ⟨_,finish⟩
  have le := Nat.find_min' ex finish
  have reached := Nat.find_spec ex
  have no {m : ℕ} (hm : m < Nat.find ex) := Nat.find_min ex hm
  generalize eq : Nat.find ex = n at reached le no
  cases n with
  | zero =>
    have empty (A : Linkage D (u+s)) : hits A [] = ∅ := by ext; simp [hits]
    simp [ready,empty,hu.ne'] at reached
  | succ k =>
    have hk : k < P.verts.length := by omega
    let l := P.verts.take (k+1)
    let pre := P.verts.take_prefix (k+1)
    have snoc : l = P.verts.take k ++ [P.verts[k]] := (List.take_concat_get' ..).symm
    have ne : l ≠ [] := by rw [snoc]; simp [P.nonempty]
    let Q : DirPath D := ⟨⟨l,ne,P.chain.infix pre.isInfix⟩,pre.isInfix.nodup P.nodup⟩
    have small := no (show k < k+1 by omega)
    simp only [ready,not_or,not_le] at small
    rcases reached with h|h
    · obtain ⟨w,z,h⟩ := wins_last X Y (Q := Q) apart snoc small.1 small.2 h
      exact ⟨(true,w,z),Q,pre,h⟩
    · obtain ⟨w,z,h⟩ := wins_last Y X (Q := Q) (swap_disjoint apart) snoc small.2 small.1 h
      exact ⟨(false,w,z),Q,pre,h⟩

private theorem repeated {X Y : Linkage D (u+s)} (hu : 0<u) (hv : 0<v)
    (T : Linkage D (middleCount u v s)) (apart : PoolDisjoint X Y)
    (met : ∀ i (j : Fin u), Meets (T.paths i) (X.paths (j.castAdd s))) :
    ∃ (color : Outcome u s) (pick : Fin v ↪o Fin (middleCount u v s)), ∀ i,
      ∃ Q : DirPath D, Q.verts.IsPrefix (T.paths (pick i)).verts ∧
      (if color.1 then Won X Y color.2.1 color.2.2 Q else Won Y X color.2.1 color.2.2 Q) := by
  classical
  choose color h using fun i ↦ stop hu X Y (T.paths i) apart (met i)
  have pos : 0 < middleCount u v s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hv)
    (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
  let inst : Nonempty (Outcome u s) := ⟨color ⟨0,pos⟩⟩
  have enough : Fintype.card (Outcome u s)*v ≤ Fintype.card (Fin (middleCount u v s)) := by
    simp [Outcome,Kset,middleCount,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  obtain ⟨a,ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card color enough
  obtain ⟨p,hp⟩ := take_labels _ ha
  exact ⟨a,p,fun i ↦ ((mem_filter.mp (hp i)).2 : color (p i) = a) ▸ h (p i)⟩

variable [DecidableEq V] {P : Chain D W p} {Z : Set V} {A : Linkage D f} {B : Linkage D g}

public theorem sparse (hu : 0<u) (hv : 0<v) (C : Frame P Z A B (middleCount u v s) u)
    (N : Normal P) (H : Digraph V) (sub : P.graph ≤ H)
    (c : Fin (u+s) ↪ Fin f) (b : Fin (u+s) ↪ Fin g)
    (apart : ∀ i j, ¬ Meets (A.paths (c i)) (B.paths (b j))) : Choice H Z A B u v s := by
  obtain ⟨T,met,ao,bo,arc,zone⟩ := ordered_paths C N c
  have dis : PoolDisjoint (OrderedReturns.restrict A c) (OrderedReturns.restrict B b) := apart
  obtain ⟨⟨flag,win,res⟩,p,hp⟩ := repeated hu hv T dis met
  cases flag with
  | true =>
    obtain ⟨L,U,M,⟨result,h₁,h₂⟩,fam,_⟩ := sparse_pack A B T c b p.toEmbedding win res H Z dis
      hp (fun _ _ _ lt ↦ ao _ _ _ (p.strictMono lt)) (arc.trans sub) zone
    exact ⟨L,U,M,result,.inl fam,h₁,h₂⟩
  | false =>
    let rev := Fin.revPerm.toEmbedding.trans p.toEmbedding
    obtain ⟨L,U,M,⟨result,h₁,h₂⟩,fam,_⟩ := sparse_pack B A T b c rev win res H Z
      (swap_disjoint dis) (fun i ↦ hp i.rev)
      (fun _ _ _ lt ↦ bo _ _ _ (p.strictMono (Fin.rev_lt_rev.mpr lt))) (arc.trans sub) zone
    exact ⟨L,U,M,result,.inr fam,h₁,h₂⟩

end GroupOptimization.WallBridge.Lines
