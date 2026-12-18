import GroupOptimization.CongruencySubmodular.TransversalWithTables
import GroupOptimization.CongruencySubmodular.Lemmas.Growth

/-!
# Appendix C. Transversals with tables
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open Finset GroupOptimization.Positive GroupSFM Tables

open scoped Classical Pointwise

namespace Growth

variable {V G : Type} [DecidableEq V] [AddCommGroup G] [Fintype G] {k d : ℕ}

namespace Setup

open Local

variable [Fintype V] (S : Setup V G d k)

private theorem generated_induction {p : Finset V → Prop}
    (h0 : p ∅) (hr : ∀ X ∈ S.𝓡, p X)
    (hu : ∀ X Y, p X → p Y → p (X ∪ Y)) (hi : ∀ X Y, p X → p Y → p (X ∩ Y))
    {X} (hx : X ∈ S.Lhat) : p X := by
  let D := univ.filter p
  have mem (X) : X ∈ D ↔ p X := by simp [D]
  apply (mem _).mp
  have hh : RingFamily D → S.Lhat ⊆ D := fun r ↦
    S.generated.2 ⟨r,(mem _).mpr h0,fun _ h ↦ (mem _).mpr (hr _ h)⟩
  refine hh ?_ hx
  exact ⟨fun _ h _ g ↦ (mem _).mpr (hu _ _ ((mem _).mp h) ((mem _).mp g)),
    fun _ h _ g ↦ (mem _).mpr (hi _ _ ((mem _).mp h) ((mem _).mp g))⟩

omit [Fintype V] in
private theorem inL : S.Lhat ⊆ S.L := by
  refine S.generated.2 ⟨S.ring, S.empty, ?_⟩
  exact fun _ h ↦ (mem_pin.mp (mem_filter.mp h).1).1

omit [Fintype V] in
private theorem sm : RewardSupermodular S.Lhat S.F :=
  fun _ _ hx hy ↦ S.supermodular.reward (S.inL hx) (S.inL hy)

private theorem scale : 0 < S.δ ∧ ∀ v, S.F S.T - S.δ ≤
    S.F (Transversals.T S.L S.F (insert v S.J₀)) := by
  let b := budget (Fintype.card G) d S.Z.card
  have h := S.small
  have hb : b ≤ beta (Fintype.card G) d S.Z.card :=
    (Nat.sub_le ..).trans (Nat.sub_le ..)
  obtain ⟨pos,_,bound⟩ := valuesAfterExcludingElements V S.L S.ring S.empty S.F S.supermodular
    S.normalized b (by unfold b; omega) (fun P hit ↦ hb.trans (S.large P hit).le)
    S.J₀ S.small S.δ S.attains S.minimum
  exact ⟨pos,fun v ↦ sub_le_comm.mp (bound v ∅ S.empty (empty_subset _)).2⟩

private theorem rich : Rich S.Lhat S.F S.T S.δ := by
  have ring := S.generated.1.1.closed
  have hem := S.generated.1.2.1
  have hr : S.𝓡 ⊆ S.Lhat := S.generated.1.2.2
  have ht : S.T ∈ S.Lhat := cover_mem ring hem hr
  have hsub {X} (hx : X ∈ S.Lhat) : X ⊆ S.T :=
    S.generated_induction (p := fun Y ↦ Y ⊆ S.T) (empty_subset _)
      (fun _ h ↦ subset_cover h) (fun _ _ ↦ union_subset)
      (fun _ _ h _ ↦ inter_subset_left.trans h) hx
  have optimal (A) (ha : A ⊆ S.𝓡) : Optimal S.Lhat S.F (cover A) := by
    have minimal (X) (hx : X ∈ A) : Transversals.MinimalPositive S.L S.F X := by
      have h := (mem_filter.mp (ha hx)).2
      obtain ⟨hl,_,hd⟩ := mem_pin.mp h.1.1
      exact ⟨⟨hl,h.1.2⟩, fun Y hy hyx ↦ h.2
        ⟨mem_pin.mpr ⟨hy.1, empty_subset _, hd.mono_left hyx⟩,hy.2⟩ hyx⟩
    have top := unionsOfMinimalPositiveSets V S.L S.ring S.empty S.F S.supermodular
      S.normalized A minimal
    exact fun _ hx ↦ top.2.1 _ (S.inL hx)
  refine ⟨ring,hem,ht,fun _ h ↦ hsub h,optimal _ Subset.rfl,fun v ↦ ?_⟩
  let A := Transversals.survivors S.L S.F (insert v S.J₀)
  have eq : A = S.𝓡.filter (fun X ↦ v ∉ X) := by
    have pin_eq (J X) : X ∈ Transversals.survivors S.L S.F J ↔
        Transversals.MinimalPositive S.L S.F X ∧ Disjoint X J := by
      rw [Transversals.survivors, mem_filter]
      constructor
      · rintro ⟨h,hp,hm⟩
        obtain ⟨hl,_,hd⟩ := mem_pin.mp h
        exact ⟨⟨⟨hl,hp.2⟩,fun Y hy sub ↦ hm
          ⟨mem_pin.mpr ⟨hy.1,empty_subset _,hd.mono_left sub⟩,hy.2⟩ sub⟩,hd⟩
      · rintro ⟨⟨⟨hl,hp⟩,hm⟩,hd⟩
        have hx := mem_pin.mpr ⟨hl, empty_subset _, hd⟩
        exact ⟨hx,⟨hx,hp⟩,fun Y hy ↦ hm ⟨(mem_pin.mp hy.1).1,hy.2⟩⟩
    ext X
    simp only [A, 𝓡, mem_filter, pin_eq, disjoint_insert_right]
    tauto
  have sub : A ⊆ S.𝓡 := eq ▸ filter_subset _ _
  refine ⟨cover A, cover_mem ring hem (sub.trans hr), ?_, ?_, optimal A sub, S.scale.2 v⟩
  · intro hv
    obtain ⟨X,hx,hh⟩ := mem_cover.mp hv
    rw [eq] at hx
    exact (mem_filter.mp hx).2 hh
  · intro X hx
    apply S.generated_induction (p := fun Y ↦ v ∉ Y → Y ⊆ cover A) _ _ _ _ hx
    · exact fun _ ↦ empty_subset _
    · intro Y hy hv
      apply subset_cover
      rw [eq]
      exact mem_filter.mpr ⟨hy,hv⟩
    · exact fun _ _ h g hv ↦ union_subset (h fun a ↦ hv (mem_union_left _ a))
        (g fun a ↦ hv (mem_union_right _ a))
    · intro X Y h g hv
      by_cases hX : v ∈ X
      · exact inter_subset_right.trans (g fun a ↦ hv (mem_inter.mpr ⟨hX,a⟩))
      exact inter_subset_left.trans (h hX)

private abbrev M := menu S.tables S.labels S.offset (AddMonoidHom.id ℝ)

omit [Fintype V] in
private theorem validM : S.M.Valid S.Lhat univ S.F :=
  (valid_menu S.valid S.labels S.offset (AddMonoidHom.id ℝ) (fun _ _ h ↦ h) S.uncross).restrict S.inL

omit [Fintype V] in
private theorem pattern_same (j) {X Y} (hx : X ∈ S.Lhat) (hy : Y ∈ S.Lhat) :
    (S.tables j).pattern X = (S.tables j).pattern Y ↔ S.M.Same j X Y := by
  refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ congrArg card (h i)⟩
  have c : (X ∩ S.M.chain j i).card = (Y ∩ S.M.chain j i).card := congrFun h i
  rcases S.validM.ordered j (mem_univ _) i hx hy with e|e
  · exact eq_of_subset_of_card_le e c.ge
  exact (eq_of_subset_of_card_le e c.le).symm

omit [Fintype V] in
private theorem pattern_inf (j) {X Y} (hx : X ∈ S.Lhat) (hy : Y ∈ S.Lhat) :
    (S.tables j).pattern (X ∩ Y) = (S.tables j).pattern X ⊓ (S.tables j).pattern Y := by
  ext i
  let C := S.M.chain j i
  change (X ∩ Y ∩ C).card = min (X ∩ C).card (Y ∩ C).card
  rw [show X ∩ Y ∩ C = X ∩ C ∩ (Y ∩ C) by ext; simp]
  rcases S.validM.ordered j (mem_univ _) i hx hy with h|h
  · rw [inter_eq_left.mpr h, min_eq_left (card_le_card h)]
  rw [inter_eq_right.mpr h, min_eq_right (card_le_card h)]

private theorem largest (j) {X} (hx : X ∈ S.Lhat) :
    S.N j ((S.tables j).pattern X) = joint S.Lhat S.T (S.M.chain j) X := by
  refine Subset.antisymm (biUnion_subset.mpr ?_) ?_
  · intro Y hy
    obtain ⟨hy,eq⟩ := mem_filter.mp hy
    have hs := (S.pattern_same j hy hx).mp eq
    exact fun _ h ↦ mem_joint.mpr ⟨S.rich.largest hy h, fun i ↦
      subset_cover (mem_filter.mpr ⟨hy,(hs i).subset⟩) h⟩
  · have hm := S.rich.joint_mem (S.M.chain j) X
    exact subset_cover (mem_filter.mpr ⟨hm, (S.pattern_same j hm hx).mpr
      (S.rich.joint_trace hx _)⟩)

private theorem value (j) {X} (hx : X ∈ S.Lhat) :
    potential S.Lhat S.F S.T (S.M.chain j) (S.N j ((S.tables j).pattern X)) =
      potential S.Lhat S.F S.T (S.M.chain j) X := by
  rw [S.largest j hx]
  have eq (i) := cap_eq (D := S.Lhat) (S.rich.joint_trace hx (S.M.chain j) i)
  have hj : joint S.Lhat S.T (S.M.chain j) (joint S.Lhat S.T (S.M.chain j) X) =
      joint S.Lhat S.T (S.M.chain j) X := congrArg (Local.limits S.T univ) (funext eq)
  unfold potential
  simp_rw [eq, hj]

end Setup
end Growth

open Growth

/-- Lemma C.1 (Telescoping bound for one table). Under the standing assumptions
of Appendix C, some potential between zero and dδ on the occurring patterns
bounds the slack at the two largest members by its increase at the meet. -/
theorem telescopingBoundForOneTable :
  ∀ {V G : Type} [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] {d k : ℕ} (S : Setup V G d k) (j : Fin k),
    ∃ π : (Fin d → ℕ) → ℝ,
      (∀ x ∈ S.patterns j, 0 ≤ π x ∧ π x ≤ d * S.δ) ∧
      ∀ x ∈ S.patterns j, ∀ y ∈ S.patterns j,
        slack S.F (S.N j x) (S.N j y) ≤ π (x ⊓ y) - π x := by
  intro V G _ _ _ _ d k S j
  refine ⟨fun x ↦ Local.potential S.Lhat S.F S.T (S.M.chain j) (S.N j x), ?_, ?_⟩
  · exact fun _ _ ↦ S.rich.potential_bounds S.sm (S.validM.ordered j (mem_univ _)) S.scale.1.le _
  intro x hx y hy
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
  dsimp only
  rw [← S.pattern_inf j hX hY, S.value j (S.rich.ring.inter hX hY), S.value j hX,
    S.largest j hX, S.largest j hY]
  exact S.rich.pattern_loss S.sm (S.validM.ordered j (mem_univ _)) S.scale.1.le hX hY

namespace Growth.Setup
open Local

variable {V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G] {k d : ℕ}
variable (S : Setup V G d k)

private theorem efficient :
    ∃ π, S.M.Efficient S.Lhat univ S.δ π := by
  choose π bounds cross using telescopingBoundForOneTable S
  refine ⟨fun j X ↦ π j ((S.tables j).pattern X),
    fun j _ X hx ↦ bounds j _ (mem_image_of_mem _ hx), ?_⟩
  intro j hj X Y a b p q hx hy ha hb
  let U := joint S.Lhat S.T (S.M.chain j) X
  let W := joint S.Lhat S.T (S.M.chain j) Y
  have hu : U ∈ S.Lhat := S.rich.joint_mem _ _
  have hw : W ∈ S.Lhat := S.rich.joint_mem _ _
  have hux : S.M.Same j U X := S.rich.joint_trace hx _
  have hwy : S.M.Same j W Y := S.rich.joint_trace hy _
  have h := S.validM
  rw [← (h.depends j hj hu hx hux).2] at ha
  rw [← (h.depends j hj hw hy hwy).2] at hb
  obtain ⟨u,v,r,s,hr,hs,he,hc⟩ := h.uncross j hj hu hw ha hb
  rw [(h.depends j hj (S.rich.ring.inter hu hw) (S.rich.ring.inter hx hy) (hux.inter hwy)).2] at hr
  rw [(h.depends j hj (S.rich.ring.union hu hw) (S.rich.ring.union hx hy) (hux.union hwy)).2] at hs
  refine ⟨u,v,r,s,hr,hs,he,hc.trans ?_⟩
  have hπ := cross j _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  rw [S.largest j hx, S.largest j hy, ← S.pattern_inf j hx hy] at hπ
  rw [add_sub_assoc]
  exact add_le_add_right hπ _

private abbrev atom (v : V) := S.T.filter fun w ↦ ∀ X ∈ S.𝓡, v ∈ X ↔ w ∈ X

private theorem together {v w} (hw : w ∈ S.atom v) {X} (hx : X ∈ S.Lhat) : v ∈ X ↔ w ∈ X := by
  refine S.generated_induction (p := fun Y ↦ v ∈ Y ↔ w ∈ Y) (by simp)
    (mem_filter.mp hw).2 ?_ ?_ hx
  · intro A B ha hb
    rw [mem_union, mem_union, ha, hb]
  intro A B ha hb
  rw [mem_inter, mem_inter, ha, hb]

/-- Immediate supersets differ from H by exactly one minimal outside atom. -/
private theorem outside {H} (hh : H ∈ S.Lhat) :
    (∀ A ∈ ready S.Lhat H, A \ H ∈ S.minimalOutside H) ∧
    (∀ C ∈ S.minimalOutside H, H ∪ C ∈ ready S.Lhat H ∧ Disjoint C H) := by
  have atoms : S.minimalOutside H = (S.T.image S.atom).filter (fun C ↦ ¬ C ⊆ H ∧ H ∪ C ∈ S.Lhat) := by
    ext C
    simp only [minimalOutside, atom, mem_filter, mem_image]
    apply and_congr_left
    intro _
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    apply iff_of_eq
    apply congrArg (· = C)
    ext w
    simp
  rw [atoms]
  constructor
  · intro A ha
    obtain ⟨hm,lt,_⟩ := mem_ready.mp ha
    obtain ⟨v,hv,hn⟩ := exists_of_ssubset lt
    have eq : S.atom v = A \ H := by
      ext w
      constructor
      · intro h
        exact mem_sdiff.mpr ⟨(S.together h hm).mp hv,mt (S.together h hh).mpr hn⟩
      intro h
      obtain ⟨hw,hw'⟩ := mem_sdiff.mp h
      refine mem_filter.mpr ⟨S.rich.largest hm hw,fun X hx ↦ ?_⟩
      have hx' : X ∈ S.Lhat := S.generated.1.2.2 hx
      exact ⟨fun g ↦ (mem_union.mp (ready_forced S.rich.ring ha hx' hh hv g hn hw)).resolve_left hw',
        fun g ↦ (mem_union.mp (ready_forced S.rich.ring ha hx' hh hw g hw' hv)).resolve_left hn⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨v,S.rich.largest hm hv,eq⟩,
      fun h ↦ hn (h (mem_sdiff.mpr ⟨hv,hn⟩)), by rwa [union_sdiff_self_eq_union, union_eq_right.mpr lt.1]⟩
  · intro C hc
    obtain ⟨h,hn,hm⟩ := mem_filter.mp hc
    change C ∈ S.T.image S.atom at h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    have hv' : v ∉ H := fun h ↦ hn fun _ hw ↦ (S.together hw hh).mp h
    refine ⟨mem_ready.mpr ⟨hm, ⟨subset_union_left, fun e ↦ hn (subset_union_right.trans e)⟩,
      ?_⟩, disjoint_left.mpr fun _ hw ↦ mt (S.together hw hh).mpr hv'⟩
    intro X hx lt hsub
    obtain ⟨w,hw,hw'⟩ := exists_of_ssubset lt
    have hit := (S.together ((mem_union.mp (hsub hw)).resolve_left hw') hx).mpr hw
    exact Subset.antisymm hsub (union_subset lt.1 fun _ hy ↦ (S.together hy hx).mp hit)

private theorem count {H} (hh : H ∈ S.Lhat) :
    (ready S.Lhat H).card = (S.minimalOutside H).card := by
  obtain ⟨toAtom,toReady⟩ := S.outside hh
  apply card_bij (fun A _ ↦ A \ H) toAtom
  · intro A ha B hb h
    have eq := congrArg (H ∪ ·) h
    rwa [union_sdiff_self_eq_union, union_sdiff_self_eq_union,
      union_eq_right.mpr (mem_ready.mp ha).2.1.1, union_eq_right.mpr (mem_ready.mp hb).2.1.1] at eq
  · intro C hc
    obtain ⟨hr,hd⟩ := toReady C hc
    exact ⟨_,hr,by rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd]⟩

omit [Fintype V] in
private theorem available (H) :
    S.AdmitsZero H ↔ S.M.Available univ H (S.ρ/2) 0 := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨fun j ↦ (w j).1, fun j _ ↦ ⟨_,⟨_,(hw j).1,rfl⟩,(hw j).2⟩,he⟩
  rintro ⟨a,h,he⟩
  choose p hp hcost using fun j ↦ h j (mem_univ _)
  choose q hq eq using hp
  refine ⟨fun j ↦ (a j,q j), fun j ↦ ⟨hq j, ?_⟩, he⟩
  exact (show q j = p j from eq j).le.trans (hcost j)

omit [Fintype V] in
private theorem allowance : (Fintype.card G : ℝ) * (d * S.δ) = S.ρ/2 := by unfold ρ; ring

end Growth.Setup

/-- Lemma C.2 (One growth step). Suppose H admits total label zero with affordable
options. If more than (d+1)(m−1) atoms are minimal outside H, a nonempty subset
of them can be added while retaining this property. If a marked table offers
two distinct affordable labels at H, its pattern can also be preserved. -/
theorem oneGrowthStep :
  ∀ {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G]
    {d k : ℕ} (S : Setup V G d k) (H : Finset V) (_member : H ∈ S.Lhat)
    (_zero : S.AdmitsZero H) (_many : S.CanGrow H)
    -- With none, growth is unrestricted. With some j, growth must preserve table j's pattern.
    (mark : Option (Fin k)) (_two : ∀ j ∈ mark, S.TwoLabels H j),
    ∃ H' ∈ S.Lhat, S.AddsAtoms H H' ∧ S.AdmitsZero H' ∧
      ∀ j ∈ mark, (S.tables j).pattern H' = (S.tables j).pattern H := by
  intro V G _ _ _ _ d k S H hh hz many mark two
  obtain ⟨π,he⟩ := S.efficient
  have hm : (d+1)*(Fintype.card G-1) < (Local.ready S.Lhat H).card := by
    rw [S.count hh]
    exact many
  have room : S.M.Room S.Lhat univ H (S.ρ/2) := by
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact ⟨fun _ ↦ by omega,fun _ ↦ by rw [Nat.add_mul,Nat.one_mul]; exact hm⟩
  let W := mark.toFinset
  have hc : W.card ≤ 1 := by cases mark <;> simp [W]
  have halt (j) (hj : j ∈ W) : ∃ a, S.M.Cheap j H (S.ρ/2) a ∧ a ≠ S.M.defaultLabel j H := by
    obtain ⟨a,b,ha,hb,ne⟩ := two j (by simpa [W] using hj)
    by_cases h : a.1 = S.M.defaultLabel j H
    · exact ⟨b.1,⟨_,⟨_,hb.1,rfl⟩,hb.2⟩,fun eq ↦ ne (h.trans eq.symm)⟩
    exact ⟨a.1,⟨_,⟨_,ha.1,rfl⟩,ha.2⟩,h⟩
  obtain ⟨B,sub,hn,_,hz',same⟩ := he.grow S.validM S.rich.ring hh S.scale.1.le S.allowance.le
    ((S.available H).mp hz) room (subset_univ W) hc halt
  have mem := Local.full_mem S.rich.ring hh sub
  refine ⟨_,mem,?_,(S.available _).mpr hz',fun j hj ↦
    (S.pattern_same j mem hh).mpr (same j (by simpa [W] using hj))⟩
  refine ⟨B.image (fun X ↦ X \ H),image_subset_iff.mpr (fun X hx ↦ (S.outside hh).1 X (sub hx)),
    hn.image _, ?_⟩
  ext v
  simp only [Local.mem_full,mem_union,mem_biUnion,mem_image,exists_exists_and_eq_and,
    id_eq,mem_sdiff]
  grind

/-- Claim C.A (The final set). Assume the standing setup and the terminating
sequence constructed in the proof of Theorem 6.1, preserving the first marked
pattern. H admits affordable total label zero, has value above M−ρ and has
two distinct affordable labels at some table. -/
theorem finalSet :
  ∀ {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G]
    {d k : ℕ} (S : Setup V G d k) (H : Finset V) (_sequence : S.EndsAt H),
    S.AdmitsZero H ∧ S.F H > S.F S.T - S.ρ ∧ S.Nonrigid H := by
  intro V G _ _ _ _ d k S H sequence
  obtain ⟨last,X,h0,hH,hmem,step,preserve,stop⟩ := sequence
  have hh : H ∈ S.Lhat := hH ▸ hmem last le_rfl
  have δ := S.scale.1
  have arity := S.arity
  have size : 2 ≤ Fintype.card G := by
    have := S.proper
    have := card_pos.mpr (show S.Z.Nonempty from ⟨_,S.zero⟩)
    omega
  have endSize : (Local.ready S.Lhat H).card ≤ (d+1)*(Fintype.card G - 1) := by
    rw [S.count hh]
    exact le_of_not_gt stop
  have ht := empty_total S.valid S.empty S.labels S.defaultZero
  have hα : 2 * (d * S.δ) ≤ S.ρ/2 := by
    rw [← S.allowance]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have nonneg : 0 ≤ S.ρ/2 := le_trans (by positivity) hα
  refine ⟨?_,?_,?_⟩
  · cases last with
    | zero =>
      rw [← hH,h0, S.available]
      exact ⟨_,fun _ hj ↦ S.validM.cheap_default hj S.rich.empty nonneg,ht⟩
    | succ i => exact hH ▸ (step i (Nat.lt_succ_self _)).2.2
  · have cost := S.rich.ready_cost S.sm hh δ.le
    have lt : (Local.ready S.Lhat H).card < 2 * d * Fintype.card G := by
      have := Nat.mul_lt_mul_of_pos_left (show Fintype.card G - 1 < Fintype.card G by omega)
        (show 0 < d + 1 by omega)
      exact endSize.trans_lt (this.trans_le (Nat.mul_le_mul_right _ (by omega)))
    have lt' : ((Local.ready S.Lhat H).card : ℝ) < 2*d*Fintype.card G := by exact_mod_cast lt
    exact (sub_lt_sub_left (mul_lt_mul_of_pos_right lt' δ) _).trans_le cost
  -- If H is rigid, preservation of the first marked pattern makes every
  -- earlier set rigid too. Propagate the telescoping estimate along X.
  by_contra rigid
  have all (i) (hi : i ≤ last) : S.M.Rigid univ (X i) (S.ρ/2) := by
    have none : ¬ S.Nonrigid (X i) := by
      intro hr
      let P (t : ℕ) := S.Nonrigid (X t)
      have ex : ∃ t, P t := ⟨i,hr⟩
      have le := (Nat.find_min' ex hr).trans hi
      obtain ⟨j,⟨a,b,ha,hb,ne⟩,hold⟩ := preserve _ le (Nat.find_spec ex)
        (fun l lt ↦ Nat.find_min ex lt)
      have e := hold last le le_rfl
      rw [hH] at e
      apply rigid
      exact ⟨j,a,b,by simpa only [Growth.Setup.Affordable,Table.Offers,e] using ha,
        by simpa only [Growth.Setup.Affordable,Table.Offers,e] using hb,ne⟩
    intro j hj a ha
    by_contra ne
    obtain ⟨_,⟨q,hq,rfl⟩,le⟩ := ha
    obtain ⟨r,hr,er⟩ := S.validM.defaults j hj (hmem i hi)
    exact none ⟨j,(a,q),(_,r),⟨hq,le⟩,⟨hr,(show r = 0 from er).le.trans nonneg⟩,ne⟩
  obtain ⟨π,he⟩ := S.efficient
  have strong (i) (hi : i ≤ last) : S.M.Strong S.Lhat univ (X i) S.δ π := by
    induction i with
    | zero =>
      have hr := all 0 hi
      rw [h0] at hr ⊢
      exact Local.Menu.Strong.empty he hα hr
    | succ i ih =>
      have le := Nat.le_of_succ_le hi
      obtain ⟨A,sub,_,eq⟩ := (step i hi).2.1
      let B := A.image fun C ↦ X i ∪ C
      have hb : B ⊆ Local.ready S.Lhat (X i) :=
        image_subset_iff.mpr (fun _ h ↦ ((S.outside (hmem i le)).2 _ (sub h)).1)
      have ef : X (i+1) = Local.full (X i) B := by
        rw [eq]
        ext v
        simp only [B, Local.mem_full, mem_union, mem_biUnion, mem_image,
          exists_exists_and_eq_and, id_eq]
        grind
      have hr := all (i+1) hi
      rw [ef] at hr ⊢
      exact (ih le).extend he S.validM S.rich.ring (hmem i le) hb δ.le hα hr
  have hstrong := strong last le_rfl
  rw [hH] at hstrong
  let D := Local.below S.Lhat H
  have ring := Local.below_ring S.rich.ring H
  have hem : ∅ ∈ D := Local.mem_below.mpr ⟨S.rich.empty,empty_subset _⟩
  obtain ⟨g,hg⟩ := (hstrong.modular he S.validM S.rich.ring).additive ring hem ht
  have sub : D ⊆ S.Lhat := filter_subset _ _
  have hv : S.M.Valid S.L univ S.F :=
    valid_menu S.valid _ _ (AddMonoidHom.id ℝ) (fun _ _ h ↦ h) S.uncross
  obtain ⟨Q,hq,hit⟩ := (positiveTransversal V G).reward D S.F g ring hem
    (fun _ _ hx hy ↦ S.sm (sub hx) (sub hy)) S.normalized (fun X hx hx0 ↦
      (safe_menu S.avoids).default_le hv (S.inL (sub hx)) (by rw [hg X hx,hx0]; exact S.zero))
  obtain ⟨P,hp,_,hmax⟩ := Local.ready_representatives S.rich.ring hh
  have meet : Meets S.L S.F (S.J₀ ∪ (P ∪ Q)) := by
    intro U hu pos
    obtain ⟨Y,hy,h⟩ := exists_minimal_positive hu pos
    by_contra no
    have dis := (disjoint_union_right.mp
      ((not_not.mp (mt not_disjoint_iff_nonempty_inter.mp no)).mono_left hy))
    have y : Y ∈ S.𝓡 := by
      have mem := mem_pin.mpr ⟨h.1, empty_subset _, dis.1⟩
      exact mem_filter.mpr ⟨mem,⟨mem,h.2.1⟩,fun Z hz lo ↦ by_contra fun hn ↦
        hz.2.not_ge (h.2.2 Z (mem_pin.mp hz.1).1 ⟨lo,hn⟩)⟩
    have hY := S.generated.1.2.2 y
    obtain ⟨dp,dq⟩ := disjoint_union_right.mp dis.2
    exact not_disjoint_iff_nonempty_inter.mpr
      (hit Y (Local.mem_below.mpr ⟨hY,hmax hY dp⟩) h.2.1) dq
  have tooMany := (S.large _ meet).trans_le ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le P Q) _))
  have hsmall := S.small
  unfold budget at hsmall
  have := hp.trans (endSize.trans (Nat.mul_le_mul_left (d+1) (Nat.sub_le _ 1)))
  omega

/-- Claim C.B (Increase in the size of Z). Assume the standing setup, the final
set of Claim C.A and the choices and alternatives set aside in the proof of
Theorem 6.1. Subtracting a and every possible subset sum of changes from Z
gives a set containing zero with at least |I| additional labels. -/
theorem increaseInSizeOfZ :
  ∀ {V G : Type} [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] {d k : ℕ} (S : Setup V G d k) (H : Finset V)
    (_sequence : S.EndsAt H) (_zero : S.AdmitsZero H) (_high : S.F H > S.F S.T - S.ρ)
    (_two : S.Nonrigid H) (w₀ w alt : Choices G ℝ k) (I₀ I : Finset (Fin k))
    (_defaults : S.Defaults H w₀) (_fewest : S.FewestChanges H w₀ w I₀)
    (_aside : S.SetAside H w₀ alt I₀ I),
    let a := total S.labels S.offset H w
    let sums := I.powerset.image fun B ↦ ∑ j ∈ B, ((alt j).1 - (w j).1)
    let Z' := S.Z.biUnion fun z ↦ sums.image fun σ ↦ z - a - σ
    0 ∈ Z' ∧ S.Z.card + I.card ≤ Z'.card := by
  intro V G _ _ _ _ d k S H _ _ _ _ w₀ w alt I₀ I defaults few aside a sums Z'
  let diff (j) := (alt j).1 - (w j).1
  have ha : a ∈ S.Z := few.2.1
  have sub : Local.enlarged S.Z a diff I ⊆ Z' := by
    intro t ht
    obtain ⟨B,hb,h⟩ := Local.mem_enlarged.mp ht
    exact mem_biUnion.mpr ⟨_, h, mem_image.mpr ⟨_,mem_image.mpr ⟨B,mem_powerset.mpr hb,rfl⟩,
      by dsimp only [diff]; abel⟩⟩
  refine ⟨sub (Local.zero_mem_enlarged ha),le_trans ?_ (card_le_card sub)⟩
  unfold Growth.Setup.SetAside at aside
  split at aside
  · rename_i empty
    obtain ⟨j,rfl,_,ne⟩ := aside
    have he : w j = w₀ j := by
      by_contra h
      have : j ∈ I₀ := few.2.2.1.symm ▸ mem_filter.mpr ⟨mem_univ _,h⟩
      simp [empty] at this
    rw [card_singleton]
    apply Local.card_enlarged_single
    · intro z hz
      change z ∈ AddAction.stabilizer G S.Z at hz
      rwa [S.trivialStabilizer,AddSubgroup.mem_bot] at hz
    exact sub_ne_zero.mpr (by rwa [he])
  · obtain ⟨rfl,eq⟩ := aside
    apply Local.card_enlarged ha
    intro B hb hn bad
    let u := Local.switch w alt B
    have hu (j) : S.Affordable H j (u j) := by
      by_cases h : j ∈ B
      · rw [show u j = w₀ j by simp [u,Local.switch,h,eq _ (hb h)]]
        obtain ⟨row,hr,hl,he⟩ := defaults j
        rw [he]
        refine ⟨⟨row,hr,hl,List.mem_cons_self⟩, ?_⟩
        change (0 : ℝ) ≤ S.ρ/2
        rw [← S.allowance]
        have := S.scale.1
        positivity
      simpa [u, Local.switch,h] using few.1 j
    have val : total S.labels S.offset H u = a + ∑ j ∈ B, diff j := by
      have h (j) : (u j).1 = Local.switch (fun i ↦ (w i).1) (fun i ↦ (alt i).1) B j := by
        simp [u,Local.switch,apply_ite Prod.fst]
      unfold total
      simp_rw [h]
      rw [Local.sum_switch (subset_univ B), ← add_assoc]
      rfl
    have hle := few.2.2.2 u hu (by rwa [val])
    apply (card_lt_card (show (univ.filter fun j ↦ u j ≠ w₀ j) ⊂ I from ?_)).not_ge hle
    constructor
    · intro j hj
      by_cases h : j ∈ B
      · exact hb h
      rw [few.2.2.1]
      simpa [u, Local.switch,h] using hj
    · obtain ⟨j,hj⟩ := hn
      intro incl
      have h := (mem_filter.mp (incl (hb hj))).2
      exact h (by simp [u,Local.switch,hj,eq _ (hb hj)])

end GroupOptimization.CongruencySubmodular
