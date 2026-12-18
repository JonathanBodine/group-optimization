module

public import GroupOptimization.Local.Domain
public import GroupOptimization.Local.Pins

/-!
# A telescoping potential for each local table

Lemma C.1, the telescoping bound for one table. At each chain we cap the selected
prefix and take the largest member satisfying the cap. These sets are cheap,
since one pin suffices. Subtracting the joint loss from the sum of individual
losses gives a bounded potential whose change controls the slack of uncrossing.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {d : ℕ}
variable {D : Finset (Finset V)} {F : Finset V → ℝ} {η : ℝ}
variable {X Y T C : Finset V} {a : Fin d → Finset V}

/-- The largest member selecting at most the given trace on a support. -/
def cap (D : Finset (Finset V)) (C X : Finset V) : Finset V :=
  cover (D.filter fun U ↦ U ∩ C ⊆ X ∩ C)

theorem cap_mem (hD : UnionInterClosed D) (h0 : ∅ ∈ D) (C X : Finset V) : cap D C X ∈ D :=
  cover_mem hD h0 (filter_subset _ _)

theorem subset_cap (hx : X ∈ D) (C : Finset V) : X ⊆ cap D C X :=
  subset_cover (mem_filter.mpr ⟨hx, Subset.rfl⟩)

theorem cap_trace : cap D C X ∩ C ⊆ X ∩ C := by
  intro v hv
  obtain ⟨ha, hc⟩ := mem_inter.mp hv
  obtain ⟨U, hu, hvu⟩ := mem_cover.mp ha
  exact (mem_filter.mp hu).2 (mem_inter.mpr ⟨hvu, hc⟩)

theorem cap_mono (h : X ∩ C ⊆ Y ∩ C) : cap D C X ⊆ cap D C Y := by
  intro v hv
  obtain ⟨U, hu, hvu⟩ := mem_cover.mp hv
  obtain ⟨hd, hs⟩ := mem_filter.mp hu
  exact mem_cover.mpr ⟨U, mem_filter.mpr ⟨hd, hs.trans h⟩, hvu⟩

theorem cap_eq (h : X ∩ C = Y ∩ C) : cap D C X = cap D C Y :=
  Subset.antisymm (cap_mono h.le) (cap_mono h.ge)

theorem cap_meet (hD : UnionInterClosed D) (h0 : ∅ ∈ D) (C X Y : Finset V) :
    cap D C (X ∩ Y) = cap D C X ∩ cap D C Y := by
  refine Subset.antisymm
    (subset_inter (cap_mono (inter_subset_inter inter_subset_left Subset.rfl))
      (cap_mono (inter_subset_inter inter_subset_right Subset.rfl))) ?_
  refine subset_cover (mem_filter.mpr
    ⟨hD.inter (cap_mem hD h0 _ _) (cap_mem hD h0 _ _), ?_⟩)
  intro v hv
  obtain ⟨hvxy, hc⟩ := mem_inter.mp hv
  obtain ⟨hvx, hvy⟩ := mem_inter.mp hvxy
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (cap_trace (mem_inter.mpr ⟨hvx, hc⟩))).1,
    (mem_inter.mp (cap_trace (mem_inter.mpr ⟨hvy, hc⟩))).1⟩, hc⟩

/-- A cap costs at most one exclusion. Its optimality inside its lower interval is
needed later when bounding the loss of several simultaneous constraints. -/
theorem Rich.cap_estimate (hD : Rich D F T η) (ho : Ordered D C) (X : Finset V)
    (hη : 0 ≤ η) : Optimal D F (cap D C X) ∧ F T - η ≤ F (cap D C X) := by
  obtain ⟨P, hp, _, he⟩ := ho.upper X
  have hcap (U : Finset V) (hu : U ∈ D) (hd : Disjoint U P)
      (hm : ∀ ⦃W⦄, W ∈ D → Disjoint W P → W ⊆ U) : U = cap D C X := by
    refine Subset.antisymm (subset_cover (mem_filter.mpr ⟨hu, (he U hu).mp hd⟩)) ?_
    have h := cap_mem hD.ring hD.empty C X
    exact hm h ((he _ h).mpr cap_trace)
  rcases P.eq_empty_or_nonempty with rfl | hn
  · rw [← hcap T hD.top (by simp) (fun _ h _ ↦ hD.largest h)]
    exact ⟨hD.optimal, sub_le_self _ hη⟩
  obtain ⟨v, hv⟩ := hn
  have hsingle := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simpa using hp)
  subst P
  obtain ⟨N, hn, hvn, hmax, hopt, hc⟩ := hD.exclude v
  rw [← hcap N hn (disjoint_singleton_right.mpr hvn)
    (fun _ h hd ↦ hmax h (disjoint_singleton_right.mp hd))]
  exact ⟨hopt, hc⟩

/-- On one chain the two traces are comparable, so join and meet simply permute
the cap values. -/
theorem Ordered.cap_values (ho : Ordered D C) (hx : X ∈ D) (hy : Y ∈ D)
    (F : Finset V → ℝ) :
    F (cap D C (X ∪ Y)) - F (cap D C Y) =
      F (cap D C X) - F (cap D C (X ∩ Y)) := by
  have he : X ∩ Y ∩ C = X ∩ C ∩ (Y ∩ C) := by ext; simp
  rcases ho hx hy with h | h
  · have hu : (X ∪ Y) ∩ C = Y ∩ C := by rw [union_inter_distrib_right, union_eq_right.mpr h]
    have hi : X ∩ Y ∩ C = X ∩ C := by rw [he, inter_eq_left.mpr h]
    rw [cap_eq hu, cap_eq hi, sub_self, sub_self]
  have hu : (X ∪ Y) ∩ C = X ∩ C := by rw [union_inter_distrib_right, union_eq_left.mpr h]
  have hi : X ∩ Y ∩ C = Y ∩ C := by rw [he, inter_eq_right.mpr h]
  rw [cap_eq hu, cap_eq hi]

/-- The largest realization of a pattern of d traces. -/
def joint (D : Finset (Finset V)) (T : Finset V) (a : Fin d → Finset V) (X : Finset V) :=
  limits T univ fun i ↦ cap D (a i) X

@[simp] theorem mem_joint {v : V} :
    v ∈ joint D T a X ↔ v ∈ T ∧ ∀ i, v ∈ cap D (a i) X := by
  simp [joint]

theorem Rich.joint_mem (hD : Rich D F T η) (a : Fin d → Finset V) (X : Finset V) :
    joint D T a X ∈ D :=
  limits_mem hD.ring hD.top univ fun _ ↦ cap_mem hD.ring hD.empty _ _

theorem Rich.joint_trace (hD : Rich D F T η) (hx : X ∈ D) (a : Fin d → Finset V)
    (i : Fin d) : joint D T a X ∩ a i = X ∩ a i := by
  refine Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨h, hc⟩ := mem_inter.mp hv
    exact cap_trace (mem_inter.mpr ⟨(mem_joint.mp h).2 i, hc⟩)
  intro v hv
  obtain ⟨h, hc⟩ := mem_inter.mp hv
  exact mem_inter.mpr ⟨mem_joint.mpr ⟨hD.largest hx h, fun i ↦ subset_cap hx _ h⟩, hc⟩

theorem joint_meet (hD : UnionInterClosed D) (h0 : ∅ ∈ D) (T : Finset V)
    (a : Fin d → Finset V) (X Y : Finset V) :
    joint D T a X ∩ joint D T a Y = joint D T a (X ∩ Y) := by
  ext v
  simp only [mem_inter, mem_joint, cap_meet hD h0, forall_and]
  tauto

/-- Sum of individual losses minus the actual joint loss. -/
def potential (D : Finset (Finset V)) (F : Finset V → ℝ) (T : Finset V)
    (a : Fin d → Finset V) (X : Finset V) : ℝ :=
  (∑ i, (F T - F (cap D (a i) X))) - (F T - F (joint D T a X))

/-- Bounds on the potential, independent of chain lengths. -/
theorem Rich.potential_bounds (hD : Rich D F T η) (hF : RewardSupermodular D F)
    (ho : ∀ i, Ordered D (a i)) (hη : 0 ≤ η) (X : Finset V) :
    0 ≤ potential D F T a X ∧ potential D F T a X ≤ d * η := by
  have hm (i) : cap D (a i) X ∈ D := cap_mem hD.ring hD.empty _ _
  have hl := limits_cost hD.ring hF hD.top univ (fun i ↦ cap D (a i) X) (fun _ ↦ T)
    hm (fun _ ↦ hD.optimal) (fun i ↦ hD.largest (hm i)) (fun _ ↦ Subset.rfl)
  refine ⟨sub_nonneg.mpr hl, ?_⟩
  have hj := hD.joint_mem a X
  have ht := hD.optimal hj (hD.largest hj)
  have hs : (∑ i, (F T - F (cap D (a i) X))) ≤ ∑ _ : Fin d, η :=
    sum_le_sum fun i _ ↦ by linarith [(hD.cap_estimate (ho i) X hη).2]
  unfold potential
  exact le_trans (sub_le_self _ (sub_nonneg.mpr ht)) (by simpa using hs)

/-- Lemma C.1 for a family under a bound on exclusion losses. In an uncrossing at the largest realizations
the increase in penalty is at most the increase of potential at the meet. -/
theorem Rich.pattern_loss (hD : Rich D F T η) (hF : RewardSupermodular D F)
    (ho : ∀ i, Ordered D (a i)) (hη : 0 ≤ η) (hx : X ∈ D) (hy : Y ∈ D) :
    slack F (joint D T a X) (joint D T a Y) ≤
      potential D F T a (X ∩ Y) - potential D F T a X := by
  let U := joint D T a X ∪ joint D T a Y
  let A (i : Fin d) := cap D (a i) Y
  let B (i : Fin d) := cap D (a i) (X ∪ Y)
  have hsub (i) : A i ⊆ B i :=
    cap_mono (inter_subset_inter subset_union_right Subset.rfl)
  have hu (i) : U ⊆ B i := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact cap_mono (inter_subset_inter subset_union_left Subset.rfl)
        ((mem_joint.mp h).2 i)
    exact hsub i ((mem_joint.mp h).2 i)
  have hui := hD.ring.union (hD.joint_mem a X) (hD.joint_mem a Y)
  have hl := limits_cost hD.ring hF hui univ A B (fun i ↦ cap_mem hD.ring hD.empty _ _)
    (fun i ↦ (hD.cap_estimate (ho i) (X ∪ Y) hη).1) hsub hu
  have he : limits U univ A = joint D T a Y := by
    refine Subset.antisymm ?_ ?_
    · intro v hv
      obtain ⟨huv, h⟩ := mem_limits.mp hv
      exact mem_joint.mpr ⟨hD.largest hui huv, fun i ↦ h i (mem_univ _)⟩
    intro v hv
    exact mem_limits.mpr ⟨mem_union_right _ hv, fun i _ ↦ (mem_joint.mp hv).2 i⟩
  have hs : (∑ i, (F (B i) - F (A i))) =
      (∑ i, (F T - F (cap D (a i) (X ∩ Y)))) - ∑ i, (F T - F (cap D (a i) X)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [A, B]
    rw [(ho i).cap_values hx hy]
    abel
  rw [show limits _ univ A = _ from he, hs] at hl
  unfold slack potential
  rw [joint_meet hD.ring hD.empty]
  linarith

namespace Menu

variable {G ι : Type*} [AddCommGroup G] {J : Finset ι} {M : Menu V G ι d}

/-- A slack budget for arbitrary pairs of sets. The argument is asymmetric, since
the proof follows the option at the meet while the next input can be any default. -/
structure Efficient (M : Menu V G ι d) (D : Finset (Finset V)) (J : Finset ι) (η : ℝ)
    (π : ι → Finset V → ℝ) : Prop where
  bounds : ∀ j ∈ J, ∀ ⦃X⦄, X ∈ D → 0 ≤ π j X ∧ π j X ≤ d * η
  cross : ∀ j ∈ J, ∀ ⦃X Y a b p q⦄, X ∈ D → Y ∈ D →
    M.offer j X a p → M.offer j Y b q →
      ∃ u v r s, M.offer j (X ∩ Y) u r ∧ M.offer j (X ∪ Y) v s ∧
        u + v = a + b ∧ r + s ≤ p + q + π j (X ∩ Y) - π j X

/-- The output options of the selected realizations are available at the actual meet
and join because each table depends only on its own pattern. -/
theorem Valid.efficient (h : M.Valid D J F) (hD : Rich D F T η)
    (hF : RewardSupermodular D F) (hη : 0 ≤ η) :
    M.Efficient D J η (fun j ↦ potential D F T (M.chain j)) := by
  refine ⟨fun j hj X _ ↦ hD.potential_bounds hF (h.ordered j hj) hη X, ?_⟩
  intro j hj X Y a b p q hx hy ha hb
  let U := joint D T (M.chain j) X
  let W := joint D T (M.chain j) Y
  have hu : U ∈ D := hD.joint_mem _ _
  have hw : W ∈ D := hD.joint_mem _ _
  have hux : M.Same j U X := hD.joint_trace hx _
  have hwy : M.Same j W Y := hD.joint_trace hy _
  rw [← (h.depends j hj hu hx hux).2] at ha
  rw [← (h.depends j hj hw hy hwy).2] at hb
  obtain ⟨u, v, r, s, hr, hs, he, hc⟩ := h.uncross j hj hu hw ha hb
  rw [(h.depends j hj (hD.ring.inter hu hw) (hD.ring.inter hx hy) (hux.inter hwy)).2] at hr
  rw [(h.depends j hj (hD.ring.union hu hw) (hD.ring.union hx hy) (hux.union hwy)).2] at hs
  refine ⟨u, v, r, s, hr, hs, he, hc.trans ?_⟩
  rw [add_sub_assoc]
  exact add_le_add_right (hD.pattern_loss hF (h.ordered j hj) hη hx hy) _

end Menu

end GroupOptimization.Positive.Local
