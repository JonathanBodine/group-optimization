import GroupOptimization.Tape.Slices
import GroupOptimization.EP.GainGraph
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.Minimization.LayerLabels

/-! # Cycle extraction and rational circulation decomposition -/

noncomputable section

/-!
# A deterministic cut at a repeated vertex

Select the last tail which occurs again. Its return segment is
a simple cycle. We use exactly the same operation in rational
circulation decomposition and in erasing cycles in the projected walk.
-/

namespace GroupOptimization.RationalWalks

open GroupSFM.Machine GainGraphs
open scoped Classical

variable {A V : Type*} {f : A → V} {l : List A}

def Again (f : A → V) (l : List A) (i : Fin l.length) :=
  ∃ j, i < j ∧ f (l.get i) = f (l.get j)

def Repeats (f : A → V) (l : List A) := ∃ i, Again f l i

theorem repeats_iff : Repeats f l ↔ ¬(l.map f).Nodup := by
  have mem (i j : Fin l.length) (h : i < j)
      (he : f (l.get i) = f (l.get j)) (hn : (l.map f).Nodup) : False := by
    have k : (l.map f).length = l.length := by simp
    have eq := List.nodup_iff_injective_getElem.mp hn
      (a₁ := (Fin.cast k.symm i)) (a₂ := (Fin.cast k.symm j)) (by
        simpa only [List.getElem_map,Fin.val_cast,List.get_eq_getElem] using he)
    exact h.ne (Fin.ext (congrArg (@Fin.val (l.map f).length) eq))
  constructor
  · rintro ⟨i,j,h,e⟩
    exact mem _ _ h e
  intro h
  by_contra hn
  apply h
  apply List.nodup_iff_injective_getElem.mpr
  intro i j he
  have k : (l.map f).length = l.length := by simp
  have eq : f (l.get (Fin.cast k i)) = f (l.get (Fin.cast k j)) := by
    simpa only [List.getElem_map,Fin.val_cast,List.get_eq_getElem] using he
  rcases lt_trichotomy i j with lt|eq'|gt
  · exact (hn ⟨Fin.cast k i,Fin.cast k j,lt,eq⟩).elim
  · exact eq'
  · exact (hn ⟨Fin.cast k j,Fin.cast k i,gt,eq.symm⟩).elim

namespace Repeats

variable (h : Repeats f l)

noncomputable def first := pick h

noncomputable def last := pick (pick_spec h)

theorem lt : h.first < h.last := (pick_spec (pick_spec h)).1

theorem same : f (l.get h.first) = f (l.get h.last) := (pick_spec (pick_spec h)).2

noncomputable def before := l.take h.first.val

noncomputable def segment := (l.drop h.first.val).take (h.last.val - h.first.val)

noncomputable def after := l.drop h.last.val

noncomputable def rest := h.before ++ h.after

theorem split : l = h.before ++ h.segment ++ h.after := by
  have ht := h.lt
  simp only [before,segment,after,List.append_assoc]
  conv => rhs; rhs; rhs; rw [show h.last.val = h.first.val + (h.last.val-h.first.val) by omega,
    ← List.drop_drop]
  rw [List.take_append_drop,List.take_append_drop]

theorem shorter : h.rest.length < l.length := by
  have ht := h.lt
  simp only [rest,before,after,List.length_append,List.length_take,List.length_drop]
  omega

theorem length_segment : h.segment.length = h.last.val - h.first.val := by
  simp only [segment,List.length_take,List.length_drop]
  omega

theorem nonempty : h.segment ≠ [] := by
  have ht := h.lt
  exact List.ne_nil_of_length_pos (by rw [h.length_segment]; omega)

theorem part : h.segment.Sublist l := (List.take_sublist ..).trans (List.drop_sublist ..)

theorem remainder : h.rest.Sublist l := by
  calc
    h.rest.Sublist ((h.before ++ h.segment) ++ h.after) :=
      (List.sublist_append_left ..).append_right _
    _ = l := h.split.symm

theorem distinct {i j : Fin l.length} (h₁ : h.first ≤ i) (h₂ : i < j)
    (h₃ : j < h.last) : f (l.get i) ≠ f (l.get j) := by
  intro he
  have hi : i ≤ h.first := le_pick h (show Again f l i from ⟨_,h₂,he⟩)
  obtain rfl := le_antisymm h₁ hi
  have hj : j ≤ h.first := le_pick h (show Again f l j from ⟨_,h₃,he.symm.trans h.same⟩)
  exact h₂.not_ge hj

theorem nodup : (h.segment.map f).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  have no (i j : Fin (h.segment.map f).length) (hij : i < j) :
      (h.segment.map f)[i.val] ≠ (h.segment.map f)[j.val] := by
    have hs : (h.segment.map f).length = h.last.val-h.first.val :=
      by rw [List.length_map,h.length_segment]
    let a := (⟨h.first.val+i.val,by omega⟩ : Fin l.length)
    let b := (⟨h.first.val+j.val,by omega⟩ : Fin l.length)
    have ha : h.first ≤ a := Nat.le_add_right ..
    have hb : a < b := Nat.add_lt_add_left hij _
    have hc : b < h.last := by change h.first.val + j.val < h.last.val; omega
    simpa only [segment,List.getElem_map,List.getElem_take,List.getElem_drop,
      List.get_eq_getElem,a,b] using h.distinct ha hb hc
  intro i j he
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (no _ _ lt he).elim
  · exact eq
  · exact (no _ _ gt he.symm).elim

end Repeats
end GroupOptimization.RationalWalks

/-!
# The cycle at the selected cut

The open walk obtained by skipping the cycle retains both endpoints.
-/

namespace GroupOptimization.RationalWalks.Repeats

open GainGraphs

variable {V E G : Type*} {D : GainMultidigraph V E G}
  {u v : V} {l : List E} (h : Repeats D.tail l)

theorem follows_parts (hw : Follows D u l v) :
    let a := D.tail (l.get h.first)
    Follows D u h.before a ∧ Follows D a h.segment a ∧ Follows D a h.after v := by
  obtain ⟨a,ha,h₁⟩ := (follows_append _ _).mp
    (show Follows D u ((h.before ++ h.segment) ++ h.after) v from h.split ▸ hw)
  obtain ⟨b,h₂,h₃⟩ := (follows_append _ _).mp ha
  have he₁ : D.tail (l.get h.last) = a := by
    rw [after,List.drop_eq_getElem_cons h.last.isLt] at h₁
    exact h₁.1
  have he₂ : D.tail (l.get h.first) = b := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show h.last.val-h.first.val ≠ 0 by
      have := h.lt
      omega)
    rw [segment,List.drop_eq_getElem_cons h.first.isLt,hr,List.take_succ_cons] at h₃
    exact h₃.1
  dsimp only
  rw [← he₁,← h.same] at h₁ h₃
  rw [← he₂] at h₂ h₃
  exact ⟨h₂,h₃,h₁⟩

noncomputable def cycle (hw : Follows D u l v) : SimpleCycle D where
  start := D.tail (l.get h.first)
  finish := D.tail (l.get h.first)
  arcs := h.segment
  follows := (h.follows_parts hw).2.1
  closed := rfl
  nonempty := h.nonempty
  nodupVerts := h.nodup

theorem bypass (hw : Follows D u l v) : Follows D u h.rest v :=
  (follows_append _ _).mpr ⟨_,(h.follows_parts hw).1,(h.follows_parts hw).2.2⟩

theorem sum {M : Type*} [AddCommMonoid M] (f : E → M) :
    (l.map f).sum = (h.segment.map f).sum + (h.rest.map f).sum := by
  calc
    _ = ((h.before ++ h.segment ++ h.after).map f).sum :=
      congrArg (fun w ↦ (w.map f).sum) h.split
    _ = _ := by simp only [rest,List.map_append,List.sum_append]; ac_rfl

end GroupOptimization.RationalWalks.Repeats

/-!
# A simple cycle of nonzero quotient gain inside a closed walk

Maintain the ordered arc list. If the detected cycle has trivial
quotient gain, skip it. Otherwise keep just this cycle. This also
handles infinite groups when only the mathematical conclusion is
needed.
-/

namespace GroupOptimization.RationalWalks

open GainGraphs
open scoped Classical

variable {V E G : Type*} [AddCommGroup G]
  (D : GainMultidigraph V E G) (H : AddSubgroup G) (l : List E)

structure Outside : Prop where
  closed : ∃ u, Follows D u l u
  gain : (l.map D.gain).sum ∉ H

noncomputable def reduce :=
  if h : Repeats D.tail l then
    if (h.segment.map D.gain).sum ∈ H then h.rest else h.segment
  else l

theorem reduce_part : (reduce D H l).Sublist l := by
  rw [reduce]
  split
  · rename_i h
    split
    · exact h.remainder
    · exact h.part
  exact List.Sublist.refl _

theorem reduce_length (h : Repeats D.tail l) : (reduce D H l).length < l.length := by
  have ht := h.lt
  rw [reduce,dite_eq_left h]
  split
  · exact h.shorter
  rw [h.length_segment]
  omega

variable {D H l}

namespace Outside

theorem step (h : Outside D H l) : Outside D H (reduce D H l) := by
  obtain ⟨u,hu⟩ := h.closed
  rw [reduce]
  split
  · rename_i r
    split
    · rename_i hm
      refine ⟨⟨u,r.bypass hu⟩,fun hr ↦ h.gain ?_⟩
      rw [r.sum D.gain]
      exact H.add_mem hm hr
    · rename_i hn
      exact ⟨⟨_,(r.follows_parts hu).2.1⟩,hn⟩
  exact h

theorem witness (h : Outside D H l) (hn : (l.map D.tail).Nodup) :
    ∃ C : SimpleCycle D, C.arcs = l ∧ C.gain ∉ H := by
  obtain ⟨u,hu⟩ := h.closed
  have he : l ≠ [] := by
    intro he
    exact h.gain (by simp [he])
  exact ⟨⟨⟨u,u,l,hu⟩,rfl,he,hn⟩,rfl,h.gain⟩

theorem iterate (h : Outside D H l) (k : ℕ) : Outside D H ((reduce D H)^[k] l) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step

end Outside

theorem iterate_part (D : GainMultidigraph V E G) (H : AddSubgroup G)
    (l : List E) (k : ℕ) : ((reduce D H)^[k] l).Sublist l := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (reduce_part _ _ _).trans ih

theorem iterate_nodup (k : ℕ) (hk : l.length ≤ k) :
    (((reduce D H)^[k] l).map D.tail).Nodup := by
  induction k generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : Repeats D.tail l
    · exact ih (by have := reduce_length D H l h; omega)
    rw [reduce,dite_eq_right h]
    exact ((iterate_part _ _ _ _).map _).nodup
      (not_not.mp (mt repeats_iff.mpr h))

noncomputable def extract (D : GainMultidigraph V E G) (H : AddSubgroup G)
    (l : List E) := (reduce D H)^[l.length] l

theorem extract_correct (h : Outside D H l) :
    ∃ C : SimpleCycle D, C.arcs = extract D H l ∧ C.gain ∉ H ∧ C.arcs.Sublist l := by
  obtain ⟨C,hc,hg⟩ := (h.iterate l.length).witness
    (iterate_nodup _ le_rfl)
  exact ⟨C,hc,hg,hc.symm ▸ iterate_part _ _ _ _⟩

end GroupOptimization.RationalWalks

/-!
# Following the support of a rational circulation

Write balance by testing against arbitrary rational potentials.
For a positive incoming arc the indicator of its head as potential
proves that an outgoing positive arc exists.
-/

namespace GroupOptimization.RationalWalks

open GroupSFM.Machine GainGraphs Finset
open scoped Classical

variable {V G : Type*} {e : ℕ} (D : GainMultidigraph V (Fin e) G)
  (x : Fin e → ℚ)

def Balanced :=
  ∀ z : V → ℚ, ∑ i, x i * (z (D.head i) - z (D.tail i)) = 0

structure Circulation : Prop where
  pos : ∀ i, 0 ≤ x i
  balance : Balanced D x

def Live := ∃ i, 0 < x i

def Next (i j : Fin e) := D.tail j = D.head i ∧ 0 < x j

noncomputable def followNext (i : Fin e) :=
  if h : ∃ j, Next D x i j then pick h else i

noncomputable def route (i : Fin e) (k : ℕ) :=
  List.ofFn fun j : Fin k ↦ (followNext D x)^[j.val] i

noncomputable def trace (h : Live x) := route D x (pick h) (e+1)

variable {D x}

namespace Circulation

theorem incoming (h : Circulation D x) {i} (hi : 0 < x i) : ∃ j, Next D x i j := by
  by_contra hn
  have hz (j) (hj : D.tail j = D.head i) : x j = 0 :=
    le_antisymm (not_lt.mp fun t ↦ hn ⟨j,hj,t⟩) (h.pos _)
  let z := fun v ↦ if v = D.head i then (1:ℚ) else 0
  have out (j) : x j * z (D.tail j) = 0 := by
    by_cases hj : D.tail j = D.head i
    · rw [hz _ hj,zero_mul]
    simp [z,hj]
  have hb := h.balance z
  simp only [mul_sub,out,sub_zero] at hb
  refine hb.not_gt (sum_pos' (fun j _ ↦ mul_nonneg (h.pos _) ?_) ⟨i,mem_univ _,?_⟩)
  · unfold z
    split <;> norm_num
  simpa [z] using hi

theorem step (h : Circulation D x) {i} (hi : 0 < x i) :
    Next D x i (followNext D x i) := by
  rw [RationalWalks.followNext,dite_eq_left (h.incoming hi)]
  exact pick_spec _

theorem follow (h : Circulation D x) {i} (hi : 0 < x i) (k : ℕ) :
    Follows D (D.tail i) (route D x i k) (D.tail ((followNext D x)^[k] i)) := by
  induction k generalizing i with
  | zero => simp [route,Follows]
  | succ k ih =>
    have ht := h.step hi
    have hr : route D x i (k+1) = i :: route D x (followNext D x i) k := by
      simp [route,List.ofFn_succ,Function.iterate_succ_apply]
    rw [hr,Function.iterate_succ_apply]
    exact ⟨rfl,ht.1 ▸ ih ht.2⟩

theorem active (h : Circulation D x) (t : Live x) {i} (hi : i ∈ trace D x t) :
    0 < x i := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  generalize j.val = k
  induction k with
  | zero => exact pick_spec t
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (h.step ih).2

end Circulation

theorem trace_repeats (D : GainMultidigraph V (Fin e) G) (t : Live x) :
    Repeats D.tail (trace D x t) := by
  rw [repeats_iff]
  intro hn
  have hd := hn.of_map
  have h := card_le_univ (trace D x t).toFinset
  rw [List.toFinset_card_of_nodup hd,Fintype.card_fin] at h
  simp [trace,route] at h

noncomputable def arcs (D : GainMultidigraph V (Fin e) G) (t : Live x) :=
  (trace_repeats D t).segment

noncomputable def Circulation.cycle (h : Circulation D x) (t : Live x) :=
  (trace_repeats D t).cycle (h.follow (pick_spec t) _)

theorem Circulation.used (h : Circulation D x) (t : Live x) {i}
    (hi : i ∈ arcs D t) : 0 < x i :=
  h.active t ((trace_repeats D t).part.subset hi)

end GroupOptimization.RationalWalks

/-!
# Removing a positive simple cycle

The weight is the minimum on the chosen support cycle.
Every nonempty step exhausts at least one arc.
-/

namespace GroupOptimization.RationalWalks

open GroupSFM.Machine GainGraphs Finset
open scoped Classical

variable {V G : Type*} {e : ℕ} (D : GainMultidigraph V (Fin e) G)
  (x : Fin e → ℚ)

structure Piece (e : ℕ) where
  ids : List (Fin e)
  weight : ℚ

namespace Piece

def flow (p : Piece e) (i : Fin e) := if i ∈ p.ids then p.weight else 0

def Correct (p : Piece e) :=
  (p.ids = [] ∧ p.weight = 0) ∨
  (∃ C : SimpleCycle D, C.arcs = p.ids ∧ 0 < p.weight)

variable {D}

theorem Correct.pos {p : Piece e} (h : Correct D p) : 0 ≤ p.weight :=
  h.elim (fun h ↦ h.2.ge) (fun ⟨_,_,hp⟩ ↦ hp.le)

end Piece

def Lowest (t : Live x) (i : Fin e) :=
  i ∈ arcs D t ∧ ∀ j ∈ arcs D t, x i ≤ x j

theorem lowest (t : Live x) : ∃ i, Lowest D x t i := by
  have hs : (arcs D t).toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (trace_repeats D t).nonempty
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  obtain ⟨i,hi,h⟩ := exists_min_image _ x hs
  exact ⟨i,List.mem_toFinset.mp hi,fun _ hj ↦ h _ (List.mem_toFinset.mpr hj)⟩

noncomputable def cyclePiece : Piece e :=
  if t : Live x then ⟨arcs D t,x (pick (lowest D x t))⟩ else ⟨[],0⟩

noncomputable def next (i : Fin e) := x i - (cyclePiece D x).flow i

def support := univ.filter (fun i ↦ 0 < x i)

variable {D x}

namespace Circulation

theorem correct (h : Circulation D x) : (cyclePiece D x).Correct D := by
  unfold cyclePiece
  split
  · rename_i t
    exact .inr ⟨h.cycle t,rfl,h.used t (pick_spec (lowest D x t)).1⟩
  exact .inl ⟨rfl,rfl⟩

theorem nonneg (h : Circulation D x) (i : Fin e) : 0 ≤ next D x i := by
  rw [next,Piece.flow,cyclePiece]
  split
  · rename_i t
    split
    · rename_i hi
      exact sub_nonneg.mpr ((pick_spec (lowest D x t)).2 _ hi)
    simpa using h.pos i
  simpa using h.pos i

theorem le (h : Circulation D x) (i : Fin e) : next D x i ≤ x i := by
  rw [next,Piece.flow]
  refine sub_le_self _ ?_
  split
  · exact h.correct.pos
  exact le_rfl

theorem shrinks (h : Circulation D x) (t : Live x) :
    (support (next D x)).card < (support x).card := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ i,((mem_filter.mp hi).2).trans_le (h.le i)⟩
  · intro hsub
    let i := pick (lowest D x t)
    have hi : i ∈ arcs D t := (pick_spec (lowest D x t)).1
    have hn := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ i,h.used t hi⟩))).2
    simp only [next,Piece.flow,cyclePiece,dite_eq_left t,ite_eq_left hi] at hn
    simp [i] at hn

end Circulation
end GroupOptimization.RationalWalks

/-!
# Conservation under cyclic subtraction
-/

namespace GroupOptimization.RationalWalks

open GainGraphs Finset

variable {V G : Type*} {e : ℕ} {D : GainMultidigraph V (Fin e) G}
  {x : Fin e → ℚ} {p : Piece e}

theorem Piece.Correct.weighted (h : p.Correct D) (c : Fin e → ℚ) :
    ∑ i, p.flow i * c i = p.weight * (p.ids.map c).sum := by
  have hn : p.ids.Nodup := by
    rcases h with ⟨he,_⟩|⟨C,hc,_⟩
    · simp [he]
    rw [← hc]
    exact C.nodupVerts.of_map
  rw [← List.sum_toFinset _ hn,mul_sum]
  have hf : univ.filter (fun i ↦ i ∈ p.ids) = p.ids.toFinset := by ext; simp
  simp only [flow,ite_mul,zero_mul,← sum_filter,hf]

theorem telescope (z : V → ℚ) {u v : V} {l : List (Fin e)} (h : Follows D u l v) :
    (l.map fun i ↦ z (D.head i) - z (D.tail i)).sum = z v - z u := by
  induction l generalizing u with
  | nil => obtain rfl : u = v := h; simp
  | cons i l ih =>
    obtain ⟨he,h⟩ := h
    rw [List.map_cons,List.sum_cons,ih h,he]
    abel

theorem Piece.Correct.balanced (h : p.Correct D) : Balanced D p.flow := by
  intro z
  rw [h.weighted]
  rcases h with ⟨he,_⟩|⟨C,hc,_⟩
  · simp [he]
  rw [← hc,telescope z C.follows,C.closed,sub_self,mul_zero]

theorem Circulation.residual (h : Circulation D x) : Circulation D (next D x) := by
  refine ⟨h.nonneg,?_⟩
  intro z
  simp only [next,sub_mul,sum_sub_distrib,h.balance z,h.correct.balanced z,sub_self]

theorem Circulation.iterate (h : Circulation D x) (k : ℕ) :
    Circulation D ((next D)^[k] x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.residual

theorem Circulation.empty (h : Circulation D x) (t : ¬ Live x) : x = 0 :=
  funext fun i ↦ le_antisymm (not_lt.mp fun hi ↦ t ⟨i,hi⟩) (h.pos i)

theorem Circulation.finished (h : Circulation D x) (k : ℕ)
    (hk : (support x).card ≤ k) : (next D)^[k] x = 0 := by
  induction k generalizing x with
  | zero =>
    refine h.empty fun ⟨i,hi⟩ ↦ ?_
    exact hk.not_gt (card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih h.residual
    by_cases ht : Live x
    · have := h.shrinks ht
      omega
    · have h0 := h.empty ht
      have he : next D x = 0 :=
        funext fun i ↦ le_antisymm ((h.le i).trans_eq (congrFun h0 i)) (h.nonneg i)
      simp [he,support]

end GroupOptimization.RationalWalks

/-!
# A rational cycle decomposition in at most as many steps as arcs

A zero-weight row with the empty list pads the output after exhaustion.
The weighted equality holds for every rational cost, including vertex
load and the distinguished return-edge weights in the lifted graph.
-/

namespace GroupOptimization.RationalWalks

open GainGraphs Finset

variable {V G : Type*} {e : ℕ} (D : GainMultidigraph V (Fin e) G)
  (x : Fin e → ℚ)

noncomputable def decompose (i : Fin e) := cyclePiece D ((next D)^[i.val] x)

structure Decomposition (p : Fin e → Piece e) : Prop where
  correct : ∀ i, (p i).Correct D
  flow : ∀ j, (∑ i, (p i).flow j) = x j

theorem peel (k : ℕ) (j : Fin e) :
    ∑ i : Fin k, (cyclePiece D ((next D)^[i.val] x)).flow j = x j - (next D)^[k] x j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Function.iterate_succ_apply']
    rw [next]
    abel

variable {D x}

theorem Circulation.decompose (h : Circulation D x) : Decomposition D x (decompose D x) := by
  refine ⟨fun i ↦ (h.iterate i.val).correct,fun j ↦ ?_⟩
  have h0 := h.finished e (by simpa using card_le_univ (support x))
  simp only [_root_.GroupOptimization.RationalWalks.decompose,
    peel,h0,Pi.zero_apply,sub_zero]

theorem Decomposition.weighted {p : Fin e → Piece e} (h : Decomposition D x p)
    (c : Fin e → ℚ) :
    ∑ i, (p i).weight * ((p i).ids.map c).sum = ∑ j, x j * c j := by
  calc
    _ = ∑ i, ∑ j, (p i).flow j * c j :=
      sum_congr rfl fun i _ ↦ ((h.correct i).weighted c).symm
    _ = _ := by rw [sum_comm]; simp only [← sum_mul,h.flow]

end GroupOptimization.RationalWalks

/-!
# A common denominator for all residual flows

All stored values remain in the unit interval. This holds after
capacity normalization, before applying the decomposition algorithm.
-/

namespace GroupOptimization.RationalWalks

open GroupSFM.Machine GroupSFM.Schrijver GainGraphs

variable {V G : Type*} {e : ℕ} {D : GainMultidigraph V (Fin e) G}
  {x : Fin e → ℚ}

theorem clear (D : GainMultidigraph V (Fin e) G) {b : ℕ} (hx : ∀ i, Clears b (x i)) (i) :
    Clears b (next D x i) := by
  rw [next,Piece.flow]
  apply (hx i).sub
  split
  · rw [cyclePiece]
    split
    · exact hx _
    exact Clears.zero _
  exact Clears.zero _

theorem Circulation.unit (h : Circulation D x) (hx : ∀ i, x i ≤ 1) (k : ℕ) (i) :
    (next D)^[k] x i ≤ 1 ∧ Clears (denominators x) ((next D)^[k] x i) := by
  induction k generalizing i with
  | zero => exact ⟨hx _,denominator_clears x _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨((h.iterate k).le i).trans (ih i).1,
      clear _ (fun j ↦ (ih j).2) i⟩

theorem Circulation.width (h : Circulation D x) (hx : ∀ i, x i ≤ 1) (k : ℕ) :
    (Value.rats ((next D)^[k] x)).width ≤ 2 * (e * (Value.rats x).width + 1) + 1 := by
  have hd := denominator_size (f := x) (Fintype.card_fin e).le (Value.rats_entry x)
  refine Value.rats_width fun i ↦ ?_
  obtain ⟨hi,hc⟩ := h.unit hx k i
  exact (hc.unit_size (denominator_pos x) ((h.iterate k).pos i) hi).trans (by omega)

theorem storage {Ω : Type*} {E : Env Ω} {e k : Ω → ℕ} {V G : Ω → Type*}
    {D : ∀ i, GainMultidigraph (V i) (Fin (e i)) (G i)} {x : ∀ i, Fin (e i) → ℚ}
    (he : Time E.N e) (h : ∀ i, Circulation (D i) (x i)) (hb : ∀ i j, x i j ≤ 1)
    (hw : Small E.N E.pre (fun i ↦ (Value.rats (x i)).width)) :
    Storage E k (fun i j ↦ .rats ((next (D i))^[j] (x i))) (fun _ _ _ ↦ True) := by
  constructor
  · simp only [Value.rats_words]
    exact ((he.add he).add (.const 1)).pull Sigma.fst
  · have ht := ((Small.const 2).mul (((Small.of_time he).mul hw).add (.const 1))).add (.const 1)
    exact ((ht.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦
      (h i.1).width (hb i.1) _

end GroupOptimization.RationalWalks

/-!
# Charging operations on ordered arc lists
-/

namespace GroupOptimization.GroupSFM.Machine

open RationalWalks GainGraphs
open scoped Classical

def Value.pathIds {e : ℕ} (l : List (Fin e)) :=
  Value.list (fun i ↦ .idx i.val) l

namespace Run

variable {Ω : Type*} {E : Env Ω} {e n : Ω → ℕ}
    {f : ∀ i, Fin (e i) → Fin (n i)} {l : ∀ i, List (Fin (e i))}
    {j : ∀ i, Fin (e i)}
    (hl : SP E (fun i ↦ .pathIds (l i)))
    (hf : SP E (fun i ↦ .indices (fun a ↦ (f i a).val)))

include hl

theorem pathMem (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (j i ∈ l i))) := by
  have h := hl.len.any (R := fun i a ↦ (l i).get a = j i) fun D r ha ↦
    ((hl.pull r).listGet (i := fun i ↦ i.2) ha).eqFin (hj.pull r)
  exact h.iff fun i ↦ List.mem_iff_get.symm

theorem pathSum {c : ∀ i, Fin (e i) → ℚ} (hc : SP E (fun i ↦ .rats (c i))) :
    SP E (fun i ↦ .rat ((l i).map (c i)).sum) := by
  refine (hl.len.sumQ (x := fun i a ↦ c i ((l i).get a)) fun D r ha ↦
    (hc.pull r).entry ((hl.pull r).listGet (i := fun i ↦ i.2) ha)).congr fun i ↦ ?_
  rw [← List.sum_ofFn]
  change Value.rat ((List.ofFn (c i ∘ (l i).get)).sum) = _
  rw [← List.map_ofFn,List.ofFn_get]

include hf

theorem pathMap : SP E (fun i ↦ .pathIds ((l i).map (f i))) :=
  hl.listMap fun _ r hj ↦ (hf.pull r).get hj

theorem pathAgain {k : ∀ i, Fin (l i).length} (hk : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .bit (decide (Again (f i) (l i) (k i)))) := by
  have h := hl.len.any (R := fun i a ↦ k i < a ∧ f i ((l i).get (k i)) = f i ((l i).get a))
    fun _ r ha ↦ ((hk.pull r).lt ha).conj (((hf.pull r).get ((hl.listGet hk).pull r)).eqFin
      ((hf.pull r).get ((hl.pull r).listGet (i := fun i ↦ i.2) ha)))
  exact h.iff fun _ ↦ Iff.rfl

theorem pathRepeats :
    SP E (fun i ↦ .bit (decide (Repeats (f i) (l i)))) := by
  refine (hl.len.any (R := fun i ↦ Again (f i) (l i)) ?_).iff fun _ ↦ Iff.rfl
  intro F r hk
  exact (hl.pull r).pathAgain (hf.pull r) (k := fun i ↦ i.2) hk

variable (h : ∀ i, Repeats (f i) (l i))

include h

theorem pathFirst : SP E (fun i ↦ .idx (h i).first.val) :=
  hl.len.selectIndex (R := fun i ↦ Again (f i) (l i)) h fun _ r hk ↦
    (hl.pull r).pathAgain (hf.pull r) (k := fun i ↦ i.2) hk

theorem pathLast : SP E (fun i ↦ .idx (h i).last.val) := by
  have hk := hl.pathFirst hf h
  refine hl.len.selectIndex (R := fun i a ↦ (h i).first < a ∧
    f i ((l i).get (h i).first) = f i ((l i).get a)) (fun i ↦ pick_spec (h i)) ?_
  intro F r ha
  exact ((hk.pull r).lt ha).conj (((hf.pull r).get ((hl.listGet hk).pull r)).eqFin
    ((hf.pull r).get ((hl.pull r).listGet (i := fun i ↦ i.2) ha)))

theorem pathSegment : SP E (fun i ↦ .pathIds (h i).segment) :=
  (hl.listDrop (hl.pathFirst hf h)).listTake
    ((hl.pathLast hf h).sub (hl.pathFirst hf h))

theorem pathBypass : SP E (fun i ↦ .pathIds (h i).rest) :=
  (hl.listTake (hl.pathFirst hf h)).append (hl.listDrop (hl.pathLast hf h))

end Run
end GroupOptimization.GroupSFM.Machine

/-!
# Charging a walk in the support

The orbit is tabulated up to one more than the arc count.
Each iterate can be recomputed using a single arc index as state.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open RationalWalks GainGraphs
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {e n : Ω → ℕ}
    {G : Ω → Type*} {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
    {x : ∀ i, Fin (e i) → ℚ} {a : ∀ i, Fin (e i)}
    (hs : SP E (fun i ↦ .indices (fun j ↦ ((D i).tail j).val)))
    (ht : SP E (fun i ↦ .indices (fun j ↦ ((D i).head j).val)))
    (hx : SP E (fun i ↦ .rats (x i)))

include hx

theorem pathLive : SP E (fun i ↦ .bit (decide (Live (x i)))) := by
  refine (hx.len.any (R := fun i j ↦ 0 < x i j) ?_).iff fun _ ↦ Iff.rfl
  intro F l hj
  exact (zeroQ F).ltQ ((hx.pull l).entry hj)

include hs ht

theorem pathNext {b : ∀ i, Fin (e i)}
    (ha : SP E (fun i ↦ .idx (a i).val)) (hb : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .bit (decide (Next (D i) (x i) (a i) (b i)))) :=
  (((hs.get hb).eqFin (ht.get ha)).conj ((zeroQ E).ltQ (hx.entry hb))).iff fun _ ↦ Iff.rfl

theorem pathAdvance (ha : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .idx (RationalWalks.followNext (D i) (x i) (a i)).val) := by
  have h := hx.len.any (R := fun i ↦ Next (D i) (x i) (a i))
    fun _ l hb ↦ pathNext (hs.pull l) (ht.pull l) (hx.pull l) (ha.pull l) hb
  refine h.branchOn ?_ ?_
  · intro F l
    have t := (hx.pull l).len.selectIndex
      (R := fun i ↦ Next (D i.1) (x i.1) (a i.1)) (fun i ↦ i.2) fun _ r hb ↦
        pathNext (hs.pull (r.trans l)) (ht.pull (r.trans l))
          (hx.pull (r.trans l)) (ha.pull (r.trans l)) hb
    exact t.congr fun i ↦ by rw [RationalWalks.followNext,dite_eq_left i.2]
  · intro F l
    exact (ha.pull l).congr fun i ↦ by rw [RationalWalks.followNext,dite_eq_right i.2]

theorem pathIterate {k : Ω → ℕ} (ha : SP E (fun i ↦ .idx (a i).val))
    (hk : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .idx (((RationalWalks.followNext (D i) (x i))^[k i]) (a i)).val) := by
  let s := fun i j ↦ Value.idx (((RationalWalks.followNext (D i) (x i))^[j]) (a i)).val
  refine hk.fold (s := s) ha ⟨?_,.const 0⟩ ?_
  · exact (hx.len.idx_time.pull Sigma.fst).mono fun i ↦
      (((RationalWalks.followNext (D i.1) (x i.1))^[i.2.val]) (a i.1)).isLt
  intro F r _ h
  exact (pathAdvance (hs.pull r) (ht.pull r) (hx.pull r) h).congr
    fun i ↦ by simp only [s,Function.iterate_succ_apply']

theorem pathTrace (h : ∀ i, Live (x i)) :
    SP E (fun i ↦ .pathIds (trace (D i) (x i) (h i))) := by
  have ha := hx.len.selectIndex (R := fun i j ↦ 0 < x i j) h
    fun F l hj ↦ (zeroQ F).ltQ ((hx.pull l).entry hj)
  have hl := hx.len.add (one E)
  have ht' := hl.vec
    (x := fun i j ↦ .idx (((RationalWalks.followNext (D i) (x i))^[j.val]) (pick (h i))).val)
    fun _ r hj ↦ pathIterate (hs.pull r) (ht.pull r) (hx.pull r) (ha.pull r) hj
  refine ht'.congr fun i ↦ Value.vec_eq (by simp [trace,route]) fun a b h ↦ ?_
  rw [List.get_eq_getElem]
  simp only [trace,route,List.getElem_ofFn,h]

theorem pathCycle (h : ∀ i, Live (x i)) :
    SP E (fun i ↦ .pathIds (arcs (D i) (h i))) :=
  (pathTrace hs ht hx h).pathSegment hs
    (fun i ↦ trace_repeats (D i) (h i))

end GroupOptimization.GroupSFM.Machine.Run

/-!
# Charging selection of the support cycle, minimum and subtraction
-/

namespace GroupOptimization.GroupSFM.Machine

open RationalWalks GainGraphs
open scoped Classical

def Value.cyclePiece {e : ℕ} (p : Piece e) := pair (.pathIds p.ids) (.rat p.weight)

namespace Run

variable {Ω : Type*} {E : Env Ω} {e n : Ω → ℕ}
    {G : Ω → Type*} {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
    {x : ∀ i, Fin (e i) → ℚ}
    (hs : SP E (fun i ↦ .indices (fun j ↦ ((D i).tail j).val)))
    (ht : SP E (fun i ↦ .indices (fun j ↦ ((D i).head j).val)))
    (hx : SP E (fun i ↦ .rats (x i)))

include hx

theorem pathLowest {t : ∀ i, Live (x i)}
    (hl : SP E (fun i ↦ .pathIds (arcs (D i) (t i)))) :
    SP E (fun i ↦ .idx (pick (lowest (D i) (x i) (t i))).val) := by
  refine hx.len.selectIndex (R := fun i ↦ Lowest (D i) (x i) (t i))
    (fun i ↦ lowest _ _ _) ?_
  intro F r ha
  have h₁ := (hl.pull r).pathMem ha
  have h₂ := (hx.pull r).len.all
    (R := fun (i : Steps e) j ↦ j ∈ arcs (D i.1) (t i.1) → x i.1 i.2 ≤ x i.1 j)
    fun _ l hj ↦ ((hl.pull (l.trans r)).pathMem hj).imp
      (((hx.pull r).entry ha).pull l |>.leQ ((hx.pull (l.trans r)).entry hj))
  exact (h₁.conj h₂).iff fun _ ↦ Iff.rfl

include hs ht

theorem choosePiece :
    SP E (fun i ↦ .cyclePiece (cyclePiece (D i) (x i))) := by
  refine (pathLive hx).branchOn ?_ ?_
  · intro F l
    have hl := pathCycle (hs.pull l) (ht.pull l) (hx.pull l) (fun i ↦ i.2)
    have hc := (hx.pull l).entry (pathLowest (hx.pull l) hl)
    exact (hl.both hc).congr fun i ↦ by rw [cyclePiece,dite_eq_left i.2]; rfl
  · intro F l
    have hl := nil F (fun i (a : Fin (e i.1)) ↦ Value.idx a.val)
    exact (hl.both (zeroQ F)).congr fun i ↦ by rw [cyclePiece,dite_eq_right i.2]; rfl

theorem residualArcs : SP E (fun i ↦ .rats (next (D i) (x i))) := by
  have hp := choosePiece hs ht hx
  refine hx.len.vector fun F l hj ↦ ?_
  exact ((hx.pull l).entry hj).subQ
    (((hp.fst.pull l).pathMem hj).iteQ (hp.snd.pull l) (zeroQ F))

end Run
end GroupOptimization.GroupSFM.Machine

/-!
# The charged rational cycle decomposition

Use a separate bounded scan for each requested output row.
The state consists only of the residual capacities.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open RationalWalks GainGraphs

variable {Ω : Type*} {E : Env Ω} {e n : Ω → ℕ}
    {G : Ω → Type*} {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
    {x : ∀ i, Fin (e i) → ℚ}
    (hs : SP E (fun i ↦ .indices (fun j ↦ ((D i).tail j).val)))
    (ht : SP E (fun i ↦ .indices (fun j ↦ ((D i).head j).val)))
    (hx : SP E (fun i ↦ .rats (x i)))
    (h : ∀ i, Circulation (D i) (x i)) (hb : ∀ i j, x i j ≤ 1)

include hs ht hx h hb

theorem residualScan {k : Ω → ℕ} (hk : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .rats ((next (D i))^[k i] (x i))) := by
  refine hx.share fun F r hy hw ↦ ?_
  refine (hk.pull r).fold hy (storage hy.len.idx_time h hb hw) ?_
  intro T l _ hz
  exact (residualArcs (hs.pull (l.trans r)) (ht.pull (l.trans r)) hz).congr
    fun i ↦ by simp only [Function.iterate_succ_apply',id_eq]

theorem decomposeUnit :
    SP E (fun i ↦ .vec (e i) (fun j ↦ .cyclePiece (decompose (D i) (x i) j))) := by
  refine hx.len.vec fun _ r hj ↦ ?_
  exact choosePiece (hs.pull r) (ht.pull r)
    (residualScan (hs.pull r) (ht.pull r) (hx.pull r) (fun i ↦ h i.1) (fun i ↦ hb i.1) hj)

end GroupOptimization.GroupSFM.Machine.Run
