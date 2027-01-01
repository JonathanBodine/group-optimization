import GeneralDeltaChallenges.AstraWalksContacts
import GeneralDeltaIP.AstraWalks.Marks
import GeneralDeltaIP.AstraWalks.Bridges
import GeneralDeltaIP.AstraWalks.Segments

/-! # Congestion under restrictions, mate-reversal and loop erasure -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

variable {J K : Type} [Fintype J] [Fintype K] {c t : ℕ}

theorem count_split (v : V) (L : List (State V)) :
    (L.map Prod.fst).count v = L.count (v,false) + L.count (v,true) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rcases x with ⟨w,b⟩
    by_cases eq : w = v <;> cases b <;>
      simp [ih,eq] <;> omega

theorem subcount {U : Type} [DecidableEq U] {L M : List U} (nd : L.Nodup)
    (inc : L ⊆ M) (x : U) : L.count x ≤ M.count x := by
  by_cases h : x ∈ L
  · exact (List.nodup_iff_count_le_one.mp nd x).trans (List.count_pos_iff.mpr (inc h))
  simp [List.count_eq_zero_of_not_mem h]

theorem smaller {L M : List (State V)} (nd : L.Nodup) (sub : L ⊆ M) (v : V) :
    (L.map Prod.fst).count v ≤ (M.map Prod.fst).count v := by
  rw [count_split,count_split]
  exact Nat.add_le_add (subcount nd sub _) (subcount nd sub _)

theorem restrict {A : J → DirPath D} {B : K → DirPath H} (h : Load A c)
    (e : K ↪ J) (sub : ∀ i, (B i).verts ⊆ (A (e i)).verts) : Load B c := by
  intro v
  refine le_trans (sum_le_sum fun i _ ↦ smaller (B i).nodup (sub i) v) ?_
  rw [← sum_image (f := fun j ↦ ((A j).verts.map Prod.fst).count v) e.injective.injOn]
  exact (sum_le_sum_of_subset (subset_univ _)).trans (h v)

theorem one {U : Type} [DecidableEq U] (L : J → List U) (h : ∀ i, (L i).Nodup)
    (dis : Pairwise fun i j ↦ (L i).Disjoint (L j)) (x : U) :
    ∑ i, (L i).count x ≤ 1 := by
  by_cases a : ∃ i, x ∈ L i
  · obtain ⟨j,m⟩ := a
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact List.nodup_iff_count_le_one.mp (h j) x
    exact fun i _ ne ↦ List.count_eq_zero_of_not_mem fun hit ↦ dis ne hit m
  push Not at a
  exact le_trans (sum_eq_zero fun i _ ↦ List.count_eq_zero_of_not_mem (a i)).le (by decide)

theorem two (P : Linkage D n) : Load P.paths 2 := by
  intro v
  simp_rw [count_split]
  rw [sum_add_distrib]
  have a := one (fun i ↦ (P.paths i).verts) (fun i ↦ (P.paths i).nodup) P.disjoint
  exact Nat.add_le_add (a _) (a _)

theorem simple {A : Set (State V)} (sheet : ∀ x ∈ A, mate x ∉ A) (P : Linkage D n)
    (sub : ∀ x, P.UsesVertex x → x ∈ A) : Load P.paths 1 := by
  intro v
  apply one
  · intro i
    apply List.Nodup.map_on _ (P.paths i).nodup
    intro x hx y hy e
    exact (mate_cases e).resolve_right fun k ↦ sheet y (sub _ ⟨_,hy⟩) (k ▸ sub _ ⟨_,hx⟩)
  intro i j ne v hv kv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨y,hy,e⟩ := List.mem_map.mp kv
  rcases mate_cases e with rfl | rfl
  · exact P.disjoint ne hx hy
  exact sheet _ (sub _ ⟨_,hx⟩) (sub _ ⟨_,hy⟩)

theorem spread {P : Linkage D n} (h : PhysicalPaths D (fun i ↦ (P.paths i).verts)) :
    Load P.paths 1 := by
  intro v
  exact one _ (fun i ↦ (h.1 i).2.2)
    (fun _ _ ne _ hi hj ↦ disjoint_left.mp (h.2 ne) (List.mem_toFinset.mpr hi)
      (List.mem_toFinset.mpr hj)) v

open private Packing.Joins Packing.Joins.trans from GeneralDeltaIP.LiveCore.Results

theorem merge {A B : J → DirPath D} (a : Load A c) (b : Load B t)
    (eq : ∀ i, (A i).finish = (B i).start) :
    ∃ C : J → DirPath D, Load C (c+t) ∧ ∀ i, (C i).start = (A i).start ∧
      (C i).finish = (B i).finish := by
  have join (i) : Packing.Joins D ((A i).verts ++ (B i).verts).toFinset
      (A i).start (B i).finish := by
    apply Packing.Joins.trans (y := (A i).finish)
    · exact ⟨A i,rfl,rfl,fun x hx ↦ List.mem_toFinset.mpr (List.mem_append_left _ hx)⟩
    exact ⟨B i,(eq i).symm,rfl,fun x hx ↦ List.mem_toFinset.mpr (List.mem_append_right _ hx)⟩
  unfold Packing.Joins at join
  choose C l r sub using join
  refine ⟨C,?_,fun i ↦ ⟨l i,r i⟩⟩
  intro v
  refine le_trans ?_ (Nat.add_le_add (a v) (b v))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← List.count_append,← List.map_append]
  exact smaller (C i).nodup (fun x hx ↦ List.mem_toFinset.mp (sub i x hx)) v

def reverse (p : DirPath (directed f)) : DirPath (directed f) where
  verts := p.verts.reverse.map mate
  nonempty := by simp [p.nonempty]
  chain := by
    rw [List.isChain_map,List.isChain_reverse]
    apply p.chain.imp
    rintro _ _ ⟨i,g⟩
    exact ⟨i,Trails.backwards g⟩
  nodup := List.Nodup.map (Function.LeftInverse.injective (g := mate) mate_twice)
    (List.nodup_reverse.mpr p.nodup)

theorem load_reverse {B : J → DirPath (directed f)} (b : Load B t) :
    Load (fun i ↦ reverse (B i)) t := by
  intro v
  simpa [reverse,List.map_map,Function.comp_def,mate] using b v

@[simp] theorem reverse_start (p : DirPath (directed f)) : (reverse p).start = mate p.finish := by
  simp [reverse,DirPath.start,DirWalk.start,DirPath.finish,DirWalk.finish]

@[simp] theorem reverse_finish (p : DirPath (directed f)) : (reverse p).finish = mate p.start := by
  simp [reverse,DirPath.start,DirWalk.start,DirPath.finish,DirWalk.finish]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
