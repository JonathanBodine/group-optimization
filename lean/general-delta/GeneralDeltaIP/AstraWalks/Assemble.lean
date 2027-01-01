import GeneralDeltaIP.AstraWalks.PairEnds
import GeneralDeltaIP.AstraWalks.Gaps

/-! # Closing the routed words, including unequal track orientations -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {J : Type} [Fintype J]

private def gather (A : J → Finset I) (p : J → J) (k : J) :=
  (univ.filter fun i ↦ p i = k).biUnion A

private theorem gathered {A : J → Finset I} {p : J → J} {k : J} {i : I} :
    i ∈ gather A p k ↔ ∃ j, p j = k ∧ i ∈ A j := by simp [gather]

private theorem apart {A : J → Finset I} (p : J → J)
    (h : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    Pairwise fun i j ↦ Disjoint (gather A p i) (gather A p j) := by
  intro i j ne
  refine disjoint_left.mpr fun _ a b ↦ ?_
  obtain ⟨k,hk,u⟩ := gathered.mp a
  obtain ⟨l,hl,v⟩ := gathered.mp b
  exact disjoint_left.mp (h (fun eq ↦ ne (hk.symm.trans ((congrArg p eq).trans hl)))) u v

theorem pack {A B : J → Finset I} (w : FewWords f a)
    (p q : J → J) (x : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (y : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (z : ∀ i j, Disjoint (A i) (B j)) (ne : ∀ i, (A i).Nonempty)
    (eq : ∀ k, (∑ i, if p i = k then ∑ e ∈ A i, (f e).val else 0) +
      (∑ i, if q i = k then ∑ e ∈ B i, (f e).val else 0) = 0) :
    (univ.image p).card ≤ a := by
  let K := univ.image p
  let W (j : K) := gather A p j.val ∪ gather B q j.val
  have dis (i j) : Disjoint (gather A p i) (gather B q j) := by
    refine disjoint_left.mpr fun _ u v ↦ ?_
    obtain ⟨k,_,m⟩ := gathered.mp u
    obtain ⟨l,_,n⟩ := gathered.mp v
    exact disjoint_left.mp (z k l) m n
  suffices Fintype.card K ≤ a by simpa using this
  apply w W
  · intro j
    obtain ⟨i,_,hi⟩ := mem_image.mp j.2
    obtain ⟨e,he⟩ := ne i
    refine ⟨⟨e,mem_union_left _ (gathered.mpr ⟨i,hi,he⟩)⟩,?_⟩
    unfold W
    rw [sum_union (dis ..)]
    unfold gather
    rw [sum_biUnion (fun i _ j _ n ↦ x n),sum_biUnion (fun i _ j _ n ↦ y n),
      sum_filter,sum_filter]
    exact eq _
  intro i j d
  have n : i.val ≠ j.val := mt Subtype.ext d
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨apart p x n,dis ..⟩,
    disjoint_union_right.mpr ⟨(dis ..).symm,apart q y n⟩⟩

namespace Tour.Frame

open Wiring
variable {S : Finset I} {T : Tour f S} {D : Frame T J} {s : Equiv.Perm J}

def fromPos (D : Frame T J) (i : J) := T.potential (D.read i) (D.beginAt i)
def toPos (D : Frame T J) (i : J) := T.potential (D.read i) (D.endAt i)

theorem gapSum (next : ∀ i, D.Follows i (s i)) (M : Match D.read s) (k : J) :
    (∑ i, if M.tag i = k then ∑ e ∈ D.gap i (s i), (f e).val else 0) =
    ∑ i, ((if M.dst i = k then D.toPos i else 0) - (if M.src i = k then D.fromPos i else 0)) := by
  let B (i : J) := if M.tag (s.symm i) = k then atom (T.x (D.lo i)) else 0
  let E (i : J) := if M.tag i = k then atom (T.x (D.hi i)) else 0
  calc
    _ = ∑ i, (E i - B (s i)) := by
      apply sum_congr rfl
      intro i _
      rw [(next i).endpoints.2]
      simp only [B,E,Equiv.symm_apply_apply]
      split <;> simp
    _ = ∑ i, (E i - B i) := by rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp s B]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      cases h : D.read i <;>
        simp [B,E,Match.src,Match.dst,lo,hi,fromPos,toPos,potential,orient,beginAt,endAt,start,
          finish,h,opposite]
      split_ifs <;> abel

theorem closed (w : FewWords f a) (next : ∀ i, D.Follows i (s i)) (M : Match D.read s)
    (route : D.Route M.wire D.endAt) : Fintype.card J ≤ 2*a := by
  obtain ⟨A,d,totals,inside⟩ := route
  let B i := D.gap i (s i)
  have sep : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j n
    rcases lt_or_gt_of_ne (D.distinct.ne n) with t|t
    · exact (next i).disjoint (next j) t
    exact ((next j).disjoint (next i) t).symm
  have diff (i j) : Disjoint (B i) (A j) := by
    refine disjoint_left.mpr fun e u v ↦ ?_
    obtain ⟨k,hk⟩ := inside _ _ v
    rw [D.run_covers] at hk
    exact disjoint_left.mp ((next i).avoid k) u hk
  refine M.large.trans (Nat.mul_le_mul_left _ (pack w M.tag M.src sep d diff
    (fun i ↦ (next i).endpoints.1) ?_))
  intro k
  unfold B
  rw [gapSum next]
  let E (i : J) := if M.dst i = k then D.toPos i else 0
  let U (i : J) := if M.src i = k then D.fromPos i else 0
  have eq (i : J) : (if M.src i = k then ∑ e ∈ A i, (f e).val else 0) =
      U i - E (M.wire i) := by
    rw [totals]
    unfold U E fromPos toPos
    rw [M.close]
    split <;> simp
  simp_rw [eq]
  rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp M.wire E]
  exact sub_add_sub_cancel .. |>.trans (sub_self _)

end Tour.Frame
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
