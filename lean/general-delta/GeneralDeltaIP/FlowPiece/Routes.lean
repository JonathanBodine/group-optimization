import GeneralDeltaChallenges.FlowPiece
import GeneralDeltaIP.FlowEquality.Walk

/-! # Comparing short routes modulo the toll subgroup -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

variable {h k : G} {l m : ℚ}

def Short (A : Atlas J.n G) (R : J.Roots E) (H : AddSubgroup G) (b : ℚ)
    (x y : State (Fin J.n)) (h : G) (l : ℚ) :=
  ∃ L, Follows R.graph x L y ∧ (L.map (A.len R b)).sum ≤ l ∧ (L.map R.graph.gain).sum - h ∈ H

theorem Short.add (s : A.Short R H b x y h l) (t : A.Short R H b y z k m) :
    A.Short R H b x z (h+k) (l+m) := by
  obtain ⟨L,p,hL,gL⟩ := s
  obtain ⟨K,q,hK,gK⟩ := t
  refine ⟨L++K,(follows_append _ _).mpr ⟨_,p,q⟩,?_,?_⟩
  · simpa only [List.map_append,List.sum_append] using add_le_add hL hK
  rw [List.map_append,List.sum_append,add_sub_add_comm]
  exact H.add_mem gL gK

theorem Short.zero (good : A.Good R H b P M B)
    (s : A.Short R H b x x h l) (lt : l < 1) : h ∈ H := by
  obtain ⟨L,p,hL,gL⟩ := s
  have mem : (L.map R.graph.gain).sum ∈ H := by
    by_contra bad
    exact lt.not_ge ((good.charge ⟨_,_,_,p⟩ rfl bad).trans hL)
  simpa using H.sub_mem mem gL

private def reflect (e : E × Bool) := (e.1,!e.2)

private theorem backwards (L : List (E × Bool)) (p : Follows R.graph x L y) :
    Follows R.graph (mate y) (L.reverse.map reflect) (mate x) := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := p; rfl
  | cons e L ih =>
    obtain ⟨rfl,p⟩ := p
    rw [List.reverse_cons,List.map_append]
    refine (follows_append _ _).mpr ⟨_,ih p,?_⟩
    rcases e with ⟨i,_|_⟩ <;> simp [Follows,Instance.Roots.graph,gainLift,reflect,mate]

theorem Short.flip (s : A.Short R H b x y h l) :
    A.Short R H b (mate y) (mate x) h l := by
  obtain ⟨L,p,hL,gL⟩ := s
  refine ⟨_,backwards L p,?_,?_⟩
  · have e : A.len R b ∘ reflect = A.len R b := by
      funext j
      rcases j with ⟨i,_|_⟩ <;>
        simp [len,reflect,Instance.Roots.graph,gainLift,mate] <;> ring
    rwa [List.map_map,e,List.map_reverse,List.sum_reverse]
  rw [List.map_map,List.map_reverse,List.sum_reverse]
  exact gL

def Round (A : Atlas J.n G) (R : J.Roots E) (H : AddSubgroup G) (b : ℚ)
    (x y : State (Fin J.n)) (h : G) (l : ℚ) :=
  A.Short R H b x y h l ∧ A.Short R H b y x (-h) l

theorem Round.flip (s : A.Round R H b x y h l) :
    A.Round R H b (mate y) (mate x) h l := ⟨s.1.flip,s.2.flip⟩

theorem Round.symm (s : A.Round R H b x y h l) :
    A.Round R H b y x (-h) l := ⟨s.2,by rw [neg_neg]; exact s.1⟩

theorem Round.add (s : A.Round R H b x y h l) (t : A.Round R H b y z k m) :
    A.Round R H b x z (h+k) (l+m) :=
  ⟨s.1.add t.1,by rw [neg_add_rev,add_comm l]; exact t.2.add s.2⟩

theorem Round.weaken (s : A.Round R H b x y h l) (le : l ≤ m) :
    A.Round R H b x y h m := by
  obtain ⟨⟨L,p,hL,gL⟩,⟨K,q,hK,gK⟩⟩ := s
  exact ⟨⟨L,p,hL.trans le,gL⟩,⟨K,q,hK.trans le,gK⟩⟩

theorem round_tag (good : A.Good R H b P M B) (near : x ∈ A.close o) :
    A.Round R H b o x (A.tag o x) (1/16) := by
  obtain ⟨p,q,hp,ep,hq,eq,lp,lq,gp⟩ := good.routed _ _ near
  have f : A.Short R H b o x (A.tag o x) (1/16) :=
    ⟨p.arcs,by rw [← hp,← ep]; exact p.follows,lp,gp⟩
  have rev : Follows R.graph x q.arcs o := by rw [← hq,← eq]; exact q.follows
  have t : A.Short R H b x o q.gain (1/16) :=
    ⟨q.arcs,rev,lq,by change q.gain - q.gain ∈ H; simp⟩
  exact ⟨f,_,rev,lq,by rw [sub_neg_eq_add]; exact (t.add f).zero good (by norm_num)⟩

theorem compare (good : A.Good R H b P M B)
    (e : E × Bool)
    (p : A.Round R H b o (R.graph.tail e) h (3/16))
    (q : A.Round R H b o (R.graph.head e) k (3/16))
    (lt : A.len R b e ≤ 1/4) : R.graph.gain e - (k-h) ∈ H := by
  have s : A.Short R H b (R.graph.tail e) (R.graph.head e) (R.graph.gain e) (1/4) :=
    ⟨[e],⟨rfl,rfl⟩,by simpa using lt,by simp⟩
  rw [show R.graph.gain e - (k-h) = h + R.graph.gain e + -k by abel]
  exact ((p.1.add s).add q.2).zero good (by norm_num)

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas
