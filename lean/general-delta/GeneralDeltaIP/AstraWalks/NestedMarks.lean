import GeneralDeltaIP.RobustMarks.Results
import GeneralDeltaIP.AstraWalks.Marks

/-! # Interval marks for nested components under deletions -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Marks
open GeneralDeltaIP.Flow Finset Packing DirectedPaths BrambleWall
open Flow.MarkIntervals
open scoped Classical

variable {V I : Type} {f : I → Dart V} {R X : Finset V}
  {B : Finset (Finset (State V))} {S : Finset (State V)} {d F : ℕ}
  {L U W : List (State V)} {Ω : Finset V → Finset (State V)}

private theorem between {m : State V} (C : Component f X S)
    (avoid : Disjoint (used (U ++ m :: W)) X)
    (walk : Trail f R (U ++ m :: W)) (left : Meets U S) (right : Meets (m :: W) S) :
    m ∈ S := by
  obtain ⟨u, hu, start⟩ := left
  obtain ⟨w, hw, stop⟩ := right
  rcases List.mem_cons.mp hw with rfl | hw
  · exact stop
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  obtain ⟨c, e, rfl⟩ := List.append_of_mem hw
  let K := (u :: b ++ m :: c) ++ [w]
  have sub : K <:+: ((a ++ u :: b) ++ m :: (c ++ w :: e)) :=
    ⟨a, e, by simp [K]⟩
  have safe : Disjoint (used K) X := by
    refine Disjoint.mono_left ?_ avoid
    intro v hv
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact used_mem (sub.subset h)
  have ne : K ≠ [] := by simp [K]
  have a := along (walk.1.infix sub) ne safe m (by simp [K])
  have b := back (walk.1.infix sub) ne safe m (by simp [K])
  exact C.maximal u start _ ⟨by simpa [K] using a,
    (show Route f X m w by simpa [K] using b).trans (C.comm stop start).1⟩

variable (family : ∀ T ∈ B, ∃ H : Finset V, H.card ≤ F ∧ T = Ω H)
    (nest : Nested f Ω F) (le : d ≤ F)
include family nest le

private theorem meeting (rich : Eludes (touched B L) d) (size : X.card ≤ d) :
    Meets L (Ω X) := by
  obtain ⟨T,mem,avoid⟩ := rich X size
  obtain ⟨ht,x,hx,xt⟩ := mem_filter.mp mem
  obtain ⟨H,small,rfl⟩ := family T ht
  have b : (H ∪ X).card ≤ 2*F := (card_union_le _ _).trans (by omega)
  obtain ⟨y,u⟩ := (nest.component _ b).strong.1
  have m := nest.mono H _ subset_union_left b u
  have n := nest.mono X _ subset_union_right b u
  exact ⟨x,hx,(nest.component X (by omega)).maximal y n _
    (withinSet (nest.component H (by omega)).strong avoid m xt)⟩

private theorem pick
    (walk : Trail f R (U ++ W)) (left : Eludes (touched B U) d)
    (right : Eludes (touched B W) d) :
    ∃ m ∈ used (U ++ W), ∀ X : Finset V, X.card ≤ d →
      Disjoint (used (U ++ W)) X → m ∈ sites (Ω X) := by
  cases W with
  | nil =>
    obtain ⟨T, mem, _⟩ := right ∅ (by simp)
    obtain ⟨x, hx, _⟩ := (mem_filter.mp mem).2
    simp at hx
  | cons m W =>
    refine ⟨m.1, used_mem (by simp), ?_⟩
    intro X size avoid
    exact mem_image_of_mem _ (between (nest.component X (by omega)) avoid walk
      (meeting family nest le left size) (meeting family nest le right size))

open private divide charge from GeneralDeltaIP.MarkIntervals.Results

private theorem select
    (n : ℕ) (walk : Trail f R L) (rich : Eludes (touched B L) (2*n*(d+1))) :
    ∃ A ⊆ used L, A.card = n ∧ ∀ X : Finset V, X.card ≤ d →
      (A \ sites (Ω X)).card ≤ (used L ∩ X).card := by
  induction n generalizing L with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ n ih =>
    rw [show 2*(n+1)*(d+1) = d+1+(d+1+2*n*(d+1)) by ring] at rich
    obtain ⟨U, Z, rfl, left, rest⟩ := cut_eludes rich
    obtain ⟨V', W, rfl, right, tail⟩ := cut_eludes rest
    rw [← List.append_assoc] at walk ⊢
    obtain ⟨pair, suffix, dis⟩ := divide walk
    obtain ⟨m, mem, keep⟩ := pick family nest le pair left right
    obtain ⟨A, sub, card, bound⟩ := ih suffix tail
    have fresh : m ∉ A := fun hm ↦ disjoint_left.mp dis mem (sub hm)
    have union : used ((U ++ V') ++ W) = used (U ++ V') ∪ used W := by simp [used]
    rw [union]
    refine ⟨insert m A, insert_subset (mem_union_left _ mem) (sub.trans subset_union_right),
      by rw [card_insert_of_notMem fresh, card], ?_⟩
    intro X size
    exact charge dis (bound X size) (keep X size)

omit family nest le

theorem selectMarks : SelectMarks := by
  intro V I _ f q d F pack pos big Ω nest
  have le : d ≤ F := by nlinarith [Nat.mul_le_mul_right (d*(d+1)) (show 1 ≤ 2*(q+1) by omega)]
  let B := univ.filter fun S ↦ ∃ H : Finset V, H.card ≤ F ∧ S = Ω H
  have family (T) (ht : T ∈ B) : ∃ H : Finset V, H.card ≤ F ∧ T = Ω H := (mem_filter.mp ht).2
  have c : Cluster f univ B := by
    constructor
    · intro S m
      obtain ⟨H,h,rfl⟩ := family S m
      exact (nest.component _ (by omega)).strong
    · exact fun _ _ ↦ subset_univ _
    intro S m
    obtain ⟨H,h,rfl⟩ := family S m
    exact nest.stable _ (by omega)
  have rich : Eludes B ((q+1)*(2*d*(d+1))) := by
    intro X small
    have x : X.card ≤ F := small.trans (by convert big using 1; ring)
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,X,x,rfl⟩,(nest.component _ (by omega)).outside⟩
  obtain ⟨L,trail,rich⟩ := denseTrail f univ B q _ c (pack.mono (subset_univ _)) rich
  obtain ⟨A,sub,card,bound⟩ := select family nest le d trail rich
  refine ⟨L,A,trail,sub,card,fun X small ↦ (nest.component X (by omega)).strong.1,
    fun X small ↦ (nest.component X (by omega)).outside,fun X small ↦ ?_⟩
  have C := nest.component X (by omega)
  refine le_trans (card_le_card ?_) ((bound X small.le).trans (card_le_card inter_subset_right))
  intro v m
  obtain ⟨h,bad⟩ := mem_filter.mp m
  refine mem_sdiff.mpr ⟨h,fun k ↦ bad ⟨disjoint_left.mp C.outside k,?_⟩⟩
  obtain ⟨y,u,rfl⟩ := mem_image.mp k
  intro x eq z t
  refine C.comm ?_ t
  obtain ⟨a,b⟩ := x
  obtain ⟨a',b'⟩ := y
  change a = a' at eq
  subst a'
  have l := nest.stable _ (by omega) _ u
  cases b <;> cases b' <;> first | exact u | exact l

end GroupOptimization.GeneralDeltaIP.AstraWalks.Marks
