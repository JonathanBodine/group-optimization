import GeneralDeltaIP.AstraWalks.Matched
import GeneralDeltaIP.AstraWalks.Paths

/-! # Splicing two contacting cycles and erasing loops -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open GainGraphs Finset GroupConstrainedIP disjointPathsForBatch_aux_Routing
open scoped Classical
open private RootedAt.disjointPathsForBatch_aux_iff RootedAt.disjointPathsForBatch_aux_perm
  RootedAt.disjointPathsForBatch_aux_follows disjointPathsForBatch_aux_split
  from GroupOptimization.GroupConstrainedIP.Lemmas.FlowAlgorithm

variable {n e : ℕ} {G : Type} {D : GainMultidigraph (Fin n) (Fin e) G}

private theorem trim {u v : Fin n} {l : List (Fin e)} (h : Follows D u l v) :
    ∃ r, Follows D u r v ∧ (r.map D.tail ++ [v]).Nodup ∧ r.Sublist l := by
  induction l generalizing u with
  | nil => exact ⟨[],h,by simp,.refl _⟩
  | cons a l ih =>
    obtain ⟨rfl,h⟩ := h
    obtain ⟨r,hr,hn,sub⟩ := ih h
    by_cases hv : D.tail a = v
    · exact ⟨[],hv,by simp,List.nil_sublist _⟩
    by_cases ha : D.tail a ∈ r.map D.tail
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
      obtain ⟨x,y,rfl⟩ := List.append_of_mem hb
      obtain ⟨z,_,hs⟩ := (follows_append ..).mp hr
      have hz := hs.1.symm.trans he
      refine ⟨b :: y,hz ▸ hs,?_,(List.sublist_append_right _ _).trans (sub.cons a)⟩
      rw [List.map_append,List.append_assoc] at hn
      exact (List.nodup_append.mp hn).2.1
    exact ⟨a::r,⟨rfl,hr⟩,List.nodup_cons.mpr ⟨by simp [ha,hv],hn⟩,sub.cons_cons _⟩

theorem sublength {d : Fin e → ℝ} (h : 0 ≤ d) {a b : List (Fin e)} (s : a.Sublist b) :
    (a.map d).sum ≤ (b.map d).sum := by
  induction s with
  | slnil => exact le_rfl
  | cons i _ ih => simpa using ih.trans (le_add_of_nonneg_left (show 0 ≤ d i from h i))
  | cons_cons i _ ih => simpa using ih

theorem rootAt (C : SimpleCycle D) {x} (hx : x ∈ C.verts) : RootedAt D.tail C.arcs x :=
  RootedAt.disjointPathsForBatch_aux_iff.mpr (by simpa [SimpleCycle.verts] using hx)

variable [AddCommGroup G]

private theorem along {d : Fin e → ℝ} (non : 0 ≤ d) (C : SimpleCycle D)
    {x y} (hx : x ∈ C.verts) (hy : y ∈ C.verts) :
    ∃ l : List (Fin e), Follows D x l y ∧ (l.map d).sum ≤ (C.arcs.map d).sum ∧
      ∀ i ∈ l, D.tail i ∈ C.verts := by
  let r := rootAt C hx
  let W : Walk D := ⟨x,x,r.turn,RootedAt.disjointPathsForBatch_aux_follows r
    (C.closed ▸ C.follows)⟩
  have perm : W.arcs.Perm C.arcs := RootedAt.disjointPathsForBatch_aux_perm r
  have mem : y ∈ W.verts := by
    rw [walk_verts_eq]
    exact List.mem_append_left _ ((perm.map D.tail).mem_iff.mpr (by simpa [SimpleCycle.verts] using hy))
  obtain ⟨l,b,eq,ha,_⟩ := disjointPathsForBatch_aux_split W mem
  refine ⟨l,ha,?_,fun i hi ↦ ?_⟩
  · rw [← (perm.map d).sum_eq,eq]
    exact sublength non (List.sublist_append_left _ _)
  have hz := perm.mem_iff.mp (show i ∈ W.arcs by rw [eq]; exact List.mem_append_left _ hi)
  simp only [SimpleCycle.verts,List.mem_toFinset]
  exact List.mem_map_of_mem hz

theorem splice {d : Fin e → ℝ} (non : 0 ≤ d) (C R : SimpleCycle D)
    {x y} (hx : x ∈ C.verts) (hy : y ∈ R.verts) (touch : ¬ Disjoint C.verts R.verts) :
    ∃ P : ArcPath D, P.start = x ∧ P.finish = y ∧
      (P.arcs.map d).sum ≤ (C.arcs.map d).sum + (R.arcs.map d).sum ∧
      ∀ u ∈ P.toWalk.verts, u ∈ C.verts ∨ u ∈ R.verts := by
  obtain ⟨v,hv,hr⟩ := not_disjoint_iff.mp touch
  obtain ⟨a,ha,ca,sa⟩ := along non C hx hv
  obtain ⟨b,hb,cb,sb⟩ := along non R hr hy
  obtain ⟨l,hl,nodup,sub⟩ := trim (show Follows D x (a++b) y from (follows_append ..).mpr ⟨v,ha,hb⟩)
  let W : Walk D := ⟨x,y,l,hl⟩
  refine ⟨⟨W,by rw [walk_verts_eq]; exact nodup⟩,rfl,rfl,?_,?_⟩
  · refine (sublength non sub).trans ?_
    rw [List.map_append,List.sum_append]
    exact add_le_add ca cb
  intro u hu
  rw [walk_verts_eq] at hu
  rcases List.mem_append.mp hu with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (List.mem_append.mp (sub.subset hi)).imp (sa i) (sb i)
  obtain rfl : u = y := List.mem_singleton.mp h
  exact .inr hy

end GroupOptimization.GeneralDeltaIP.AstraWalks
