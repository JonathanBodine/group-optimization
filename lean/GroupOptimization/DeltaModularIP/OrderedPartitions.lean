import GroupOptimization.DeltaModularIP.OrderedPartitions.Definitions
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Flow.Repair

/-!
# Appendix N. Ordered partitions

Vertices and arcs are numbered in input order. The lists in the tree of cuts keep arc
occurrences separate, even when different walks use the same arc. The tree is described
one branch at a time. A terminal intersection child is distinct from a leaf.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.OrderedPartitions

open GainGraphs GroupSFM.Machine
open scoped Classical

variable {n m k : ℕ} {G : Type}

variable {Γ : Network Unit n m} {cC : ℕ+}

/-! ## Statements -/

/-- Lemma N.2 (Potentials on a piece). If every simple cycle of nonzero label has
length at least one, the labels of fixed shortest walks from the center give a
potential on all arcs of the piece shorter than 1/4. -/
theorem potentialsOnAPiece [AddCommGroup G] [Fintype G] (Γ : Network G n m)
    (cycles : ∀ C : SimpleCycle Γ.D, C.gain ≠ 0 → 1 ≤ (C.arcs.map Γ.ℓ).sum)
    (Q : Finset (Fin n)) (c : Fin n) (center : Center Γ Q c) (φ : Fin n → G)
    (paths : ∀ x ∈ Q, ∃ W : Walk Γ.D, W.start = c ∧ W.finish = x ∧
      ↑(W.arcs.map Γ.ℓ).sum = d Γ c x ∧ W.gain = φ x) :
    ∀ e, Γ.D.tail e ∈ Q → Γ.D.head e ∈ Q → Γ.ℓ e < 1/4 →
      Γ.D.gain e = φ (Γ.D.head e) - φ (Γ.D.tail e) := by
  let plan : Shared.Flow.Orders.Plan n G :=
    ⟨0, Fin.elim0, fun u ↦ if u = c then Q else ∅, fun _ ↦ φ⟩
  have routes : plan.Routed Γ.D Γ.ℓ := by
    intro u x hx
    change x ∈ (if u = c then Q else ∅) at hx
    by_cases hu : u = c
    · subst u
      rw [ite_eq_left rfl] at hx
      obtain ⟨p, ps, pf, pl, pg⟩ := paths x hx
      obtain ⟨hp, hq⟩ := center.2 x hx
      rw [← pl, WithTop.coe_le_coe] at hp
      unfold d at hq
      dsimp only at hq
      split at hq
      · rename_i h
        obtain ⟨q, qs, qf, ql⟩ := h.choose_spec.1
        rw [WithTop.coe_le_coe, ← ql] at hq
        exact ⟨p, q, ps, pf, qs, qf, hp, hq, pg⟩
      · simp at hq
    · simp [hu] at hx
  have zero (W : Walk Γ.D) (closed : W.finish = W.start) (short : (W.arcs.map Γ.ℓ).sum < 1) :
      W.gain = 0 := by
    by_contra ne
    have out : RationalWalks.Outside Γ.D ⊥ W.arcs :=
      ⟨⟨W.start, closed ▸ W.follows⟩, by simpa [Walk.gain] using ne⟩
    obtain ⟨C, _, hg, sub⟩ := RationalWalks.extract_correct out
    apply short.not_ge
    refine (cycles C (by simpa using hg)).trans ((sub.map Γ.ℓ).sum_le_sum ?_)
    intro r hr
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    exact Γ.nonneg e
  intro e hx hy cheap
  exact routes.potential zero c e (by simpa [plan] using hx) (by simpa [plan] using hy) cheap.le

open Shared.Flow.Orders (metric distance_le route average)
open Finset

private abbrev radiiWithFewCrossings_aux_D (Γ : Network Unit n m) :=
  metric Γ.D Γ.ℓ Γ.nonneg

local notation "δ" => radiiWithFewCrossings_aux_D

private theorem radiiWithFewCrossings_aux_eq (u v : Fin n) (h : (δ Γ).dist u v < 1) :
    d Γ u v = ↑((δ Γ).dist u v) := by
  obtain ⟨W, hu, hv, le, _⟩ := route Γ.D Γ.ℓ Γ.nonneg u v h
  have least : IsLeast {r : ℚ | ∃ W : Walk Γ.D, W.start = u ∧ W.finish = v ∧
      (W.arcs.map Γ.ℓ).sum = r} ((δ Γ).dist u v) := by
    refine ⟨⟨W, hu, hv, le.antisymm ?_⟩, ?_⟩
    · subst u v
      exact distance_le _ _ Γ.nonneg _ _ W.follows
    · rintro r ⟨P,rfl,rfl,rfl⟩
      exact distance_le _ _ Γ.nonneg _ _ P.follows
  unfold d
  dsimp only
  split
  · rename_i h'
    rw [h'.choose_spec.unique least]
  · exact False.elim (by rename_i bad; exact bad ⟨_,least⟩)

private theorem radiiWithFewCrossings_aux_le {r : ℚ} (hr : r < 1) (u v : Fin n) :
    d Γ u v ≤ ↑r ↔ (δ Γ).dist u v ≤ r := by
  constructor
  · unfold d
    dsimp only
    split
    · rename_i h
      obtain ⟨W,rfl,rfl,hW⟩ := h.choose_spec.1
      rw [WithTop.coe_le_coe, ← hW]
      exact le_trans (distance_le _ _ Γ.nonneg _ _ W.follows)
    · simp
  · intro h
    rw [radiiWithFewCrossings_aux_eq u v (h.trans_lt hr)]
    exact WithTop.coe_le_coe.mpr h

private theorem radiiWithFewCrossings_aux_arc (Γ : Network Unit n m) (e : Fin m) :
    (δ Γ).dist (Γ.D.tail e) (Γ.D.head e) ≤ Γ.ℓ e := by
  simpa [metric, radiiWithFewCrossings_aux_D] using distance_le Γ.D Γ.ℓ Γ.nonneg _ _ (l := [e])
    (show Follows Γ.D (Γ.D.tail e) [e] (Γ.D.head e) from ⟨rfl,rfl⟩)

private theorem radiiWithFewCrossings_aux_sum {α M : Type} [AddCommMonoid M]
    (l : List α) (f : α → M) : ∑ i, f (l.get i) = (l.map f).sum := by
  rw [← List.sum_ofFn, ← Function.comp_def (f := f) (g := l.get), ← List.map_ofFn,
    List.ofFn_get]

private theorem radiiWithFewCrossings_aux_count (S : Finset (Fin n)) (w : Fin m → ℕ)
    (f : Fin n → ℕ) (hf : ∀ x, f x ≤ 1)
    (hw : ∀ e, (if Crosses Γ S e then 1 else 0) + f (Γ.D.tail e) ≤
      2 * w e + f (Γ.D.head e)) (L : List (Walk Γ.D)) :
    crossings Γ (L.flatMap Walk.arcs) S ≤ 2 * ((L.flatMap Walk.arcs).map w).sum + L.length := by
  have path {x y} {l : List (Fin m)} (h : Follows Γ.D x l y) :
      crossings Γ l S + f x ≤ 2 * (l.map w).sum + f y := by
    induction l generalizing x with
    | nil => obtain rfl : x = y := h; simp [crossings]
    | cons e l ih =>
      obtain ⟨rfl,ht⟩ := h
      have a := ih ht
      have b := hw e
      unfold crossings at *
      by_cases hc : Crosses Γ S e <;> simp [hc] at b ⊢ <;> omega
  induction L with
  | nil => simp [crossings]
  | cons W L ih =>
    have a := path W.follows
    have b := hf W.finish
    simp only [crossings, List.flatMap_cons, List.filter_append, List.length_append,
      List.map_append, List.sum_append, List.length_cons] at *
    omega

private theorem radiiWithFewCrossings_aux_side (walks : List (Walk Γ.D))
    (short : ShortList Γ cC walks) (c : Fin n) (b : Bool) :
    ∃ r, CutRadius Γ cC r ∧ crossings Γ (walks.flatMap Walk.arcs)
      (if b then forward Γ c r else backward Γ c r) ≤ 33 * (cC : ℕ) := by
  let l := walks.flatMap Walk.arcs
  let t x := if b then (δ Γ).dist c x else (δ Γ).dist x c
  let lo e := t (if b then Γ.D.tail e else Γ.D.head e)
  let hi e := t (if b then Γ.D.head e else Γ.D.tail e)
  have bound : ∑ i, Γ.ℓ (l.get i) < (((16 * (cC : ℕ) : ℕ) : ℚ) + 1) / 16 := by
    rw [radiiWithFewCrossings_aux_sum]
    push_cast
    dsimp [l]
    linarith [short.2.1]
  obtain ⟨r,hr,hr',few⟩ := average univ (fun i ↦ lo (l.get i)) (fun i ↦ hi (l.get i))
    (fun i ↦ Γ.ℓ (l.get i)) (16 * cC) (by
      intro i _
      let e := l.get i
      refine ⟨Γ.nonneg _, ?_⟩
      change hi e - lo e ≤ Γ.ℓ e
      cases b <;> simp [hi,lo,t] <;> linarith [radiiWithFewCrossings_aux_arc Γ e,
        (δ Γ).tri c (Γ.D.tail e) (Γ.D.head e), (δ Γ).tri (Γ.D.tail e) (Γ.D.head e) c]) bound
  let R := (insert (1/8 : ℚ) (univ.image t)).filter (· ≤ r)
  have mem : 1/8 ∈ R := mem_filter.mpr ⟨mem_insert_self ..,hr⟩
  let q := R.max' ⟨_,mem⟩
  obtain ⟨hq,le⟩ := mem_filter.mp (R.max'_mem ⟨_,mem⟩)
  change q ≤ r at le
  have lt : q < 1 := by linarith
  refine ⟨q,⟨?_,le_max' _ _ mem, le.trans hr'⟩,?_⟩
  · rcases mem_insert.mp hq with h|h
    · exact Or.inl h
    obtain ⟨x,_,he⟩ := mem_image.mp h
    change t x = q at he
    rw [← he] at lt ⊢
    right; left
    cases b
    · exact ⟨x,c,radiiWithFewCrossings_aux_eq _ _ lt⟩
    · exact ⟨c,x,radiiWithFewCrossings_aux_eq _ _ lt⟩
  let S := if b then forward Γ c q else backward Γ c q
  have hs (x) : x ∈ S ↔ t x ≤ r := by
    have he : x ∈ S ↔ t x ≤ q := by
      cases b <;> simp [S,forward,backward,t,radiiWithFewCrossings_aux_le lt]
    exact he.trans ⟨fun h ↦ h.trans le,fun h ↦ le_max' R _ (mem_filter.mpr
      ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ x)),h⟩)⟩
  let w (e) : ℕ := if lo e ≤ r ∧ r < hi e then 1 else 0
  have few' : (l.map w).sum ≤ 16 * (cC : ℕ) := by
    rw [← radiiWithFewCrossings_aux_sum]
    simpa [w] using few
  let f (x) : ℕ := if x ∈ S ↔ b = true then 1 else 0
  refine (radiiWithFewCrossings_aux_count S w f (by intro x; unfold f; split <;> omega)
    ?_ walks).trans ?_
  · intro e
    simp only [Crosses,Enters,f,w,lo,hi,hs]
    cases b <;> simp <;> grind
  · dsimp [l] at few'
    have := short.1
    omega

/-- Lemma N.3 (Radii with few crossings). For the fixed short list, every vertex
has backward and forward radii in Rad ∩ [1/8,3/16] with at most 33cC crossings each. -/
theorem radiiWithFewCrossings (walks : List (Walk Γ.D)) (short : ShortList Γ cC walks)
    (c : Fin n) :
    ∃ rMinus rPlus, CutRadius Γ cC rMinus ∧ CutRadius Γ cC rPlus ∧
      crossings Γ (walks.flatMap Walk.arcs) (backward Γ c rMinus) ≤ 33 * (cC : ℕ) ∧
      crossings Γ (walks.flatMap Walk.arcs) (forward Γ c rPlus) ≤ 33 * (cC : ℕ) := by
  obtain ⟨a,ha,fa⟩ := radiiWithFewCrossings_aux_side walks short c false
  obtain ⟨b,hb,fb⟩ := radiiWithFewCrossings_aux_side walks short c true
  exact ⟨a,b,ha,hb,fa,fb⟩

private theorem halvingAPart_aux_sum (Γ : Network Unit n m) {l r : List (Fin m)}
    (h : l.Sublist r) : (l.map Γ.ℓ).sum ≤ (r.map Γ.ℓ).sum := by
  refine (h.map Γ.ℓ).sum_le_sum ?_
  intro x hx
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
  exact Γ.nonneg e

private theorem halvingAPart_aux_cover (ζ : ArcPath Γ.D)
    (short : (ζ.arcs.map Γ.ℓ).sum ≤ 1/16) {π l r : List (Fin m)}
    (part : List.IsInfix π ζ.arcs) {e : Fin m} (median : Median Γ π l e r)
    {rm rp : ℚ} (hm : rm ∈ Set.Icc (1/8) (3/16)) (hp : rp ∈ Set.Icc (1/8) (3/16)) :
    (∀ f ∈ l ++ [e], Γ.D.tail f ∈ backward Γ (Γ.D.tail e) rm) ∧
    (∀ f ∈ e :: r, Γ.D.head f ∈ forward Γ (Γ.D.head e) rp) := by
  have len := (halvingAPart_aux_sum Γ part.sublist).trans short
  have de := median.1
  obtain ⟨a,b,eq⟩ := part
  have walk := ζ.follows
  rw [← eq, de] at walk
  obtain ⟨v,hw,_⟩ := (follows_append _ _).mp walk
  obtain ⟨u,_,hw⟩ := (follows_append _ _).mp hw
  obtain ⟨x,hx,hy⟩ := (follows_append _ _).mp hw
  obtain ⟨rfl,hy⟩ := hy
  rw [de] at len
  have small {w} (h : List.Sublist w (l ++ e :: r)) :=
    (halvingAPart_aux_sum Γ h).trans len
  have left := (small (List.sublist_append_left ..)).trans (show (1:ℚ)/16 ≤ 1/8 by norm_num)
  have right := (small ((List.sublist_cons_of_sublist e (List.Sublist.refl r)).trans
    (List.sublist_append_right ..))).trans (show (1:ℚ)/16 ≤ 1/8 by norm_num)
  constructor
  · intro f hf
    simp only [backward,mem_filter,mem_univ,true_and,
      radiiWithFewCrossings_aux_le (lt_of_le_of_lt hm.2 (by norm_num))]
    rcases List.mem_append.mp hf with hf|hf
    · obtain ⟨s,t,rfl⟩ := List.append_of_mem hf
      obtain ⟨w,_,h⟩ := (follows_append _ _).mp hx
      have hw : Γ.D.tail f = w := h.1
      subst w
      exact (distance_le _ _ Γ.nonneg _ _ h).trans
        ((halvingAPart_aux_sum Γ (List.sublist_append_right ..)).trans (left.trans hm.1))
    · obtain rfl := List.mem_singleton.mp hf
      rw [(δ Γ).self]; linarith [hm.1]
  · intro f hf
    simp only [forward,mem_filter,mem_univ,true_and,
      radiiWithFewCrossings_aux_le (lt_of_le_of_lt hp.2 (by norm_num))]
    rcases List.mem_cons.mp hf with rfl|hf
    · rw [(δ Γ).self]; linarith [hp.1]
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hf
    rw [show s ++ f :: t = (s ++ [f]) ++ t by simp] at hy right
    obtain ⟨w,h,_⟩ := (follows_append _ _).mp hy
    obtain ⟨_,_,_,he⟩ := (follows_append _ _).mp h
    obtain rfl : Γ.D.head f = w := he
    exact (distance_le _ _ Γ.nonneg _ _ h).trans
      ((halvingAPart_aux_sum Γ (List.sublist_append_left ..)).trans (right.trans hp.1))

/-- Equation (N.1) (Halving a part). Under the median-arc and radius assumptions
of N.5, the two children in just one ball can contain arcs only from the
corresponding half of the part. The cut vertices need not belong to S. -/
theorem halvingAPart (S : Finset (Fin n)) (ζ : ArcPath Γ.D)
    (short : (ζ.arcs.map Γ.ℓ).sum ≤ 1/16) (π πMinus πPlus : List (Fin m))
    (part : List.IsInfix π ζ.arcs) (e : Fin m) (median : Median Γ π πMinus e πPlus)
    (rMinus rPlus : ℚ) (hm : rMinus ∈ Set.Icc (1/8) (3/16))
    (hp : rPlus ∈ Set.Icc (1/8) (3/16)) :
    let BMinus := backward Γ (Γ.D.tail e) rMinus
    let BPlus := forward Γ (Γ.D.head e) rPlus
    (∀ f ∈ π, Inside Γ ((S ∩ BMinus) \ BPlus) f → f ∈ πMinus) ∧
    (∀ f ∈ π, Inside Γ ((S ∩ BPlus) \ BMinus) f → f ∈ πPlus) ∧
    (∀ f ∈ π, ¬ Inside Γ (S \ (BMinus ∪ BPlus)) f) := by
  obtain ⟨l,r⟩ := halvingAPart_aux_cover ζ short part median hm hp
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro f hf h
    rw [median.1] at hf
    exact (List.mem_append.mp hf).resolve_right fun h' ↦ (mem_sdiff.mp h.2).2 (r f h')
  · intro f hf h
    rw [median.1, show πMinus ++ e :: πPlus = (πMinus ++ [e]) ++ πPlus by simp] at hf
    exact (List.mem_append.mp hf).resolve_left fun h' ↦ (mem_sdiff.mp h.1).2 (l f h')
  · intro f hf h
    rw [median.1] at hf
    rcases List.mem_append.mp hf with hf|hf
    · exact (mem_sdiff.mp h.1).2 (mem_union_left _ (l f (by simp [hf])))
    exact (mem_sdiff.mp h.2).2 (mem_union_right _ (r f hf))

private theorem leavesOfTheTree_aux_nn (Γ : Network Unit n m) (l : List (Fin m)) :
    0 ≤ (l.map Γ.ℓ).sum := by
  simpa using halvingAPart_aux_sum Γ (List.nil_sublist l)

/-- Two consecutive parts cost at least b together. Carry the first part's length
through the induction, using the full allowance b at a break between runs. -/
private def leavesOfTheTree_aux_credit (Γ : Network Unit n m) (b : ℚ)
    (l : List (Fin m)) (L : List (List (Fin m))) : ℚ :=
  if ∃ e ∈ l.head?, b < Γ.ℓ e then b else match L with
  | [] => b
  | p :: _ => (p.map Γ.ℓ).sum

private theorem leavesOfTheTree_aux_divide {b : ℚ} (hb : 0 ≤ b)
    {l : List (Fin m)} {L} (h : Divides Γ b l L) :
    let v := leavesOfTheTree_aux_credit Γ b l L
    (0 ≤ v ∧ v ≤ b) ∧
    ((L.length : ℚ) + ((l.filter fun e ↦ decide (b < Γ.ℓ e)).length : ℚ)) * b + v ≤
      2 * (l.map Γ.ℓ).sum + b ∧
    L.flatten = l.filter (fun e ↦ decide (Γ.ℓ e ≤ b)) ∧
    ∀ p ∈ L, List.IsInfix p l ∧ p ≠ [] ∧ (p.map Γ.ℓ).sum ≤ b := by
  induction h with
  | nil => simp [leavesOfTheTree_aux_credit,hb]
  | @delete e w L long rest ih =>
    rw [show leavesOfTheTree_aux_credit Γ b (e::w) L = b by simp [leavesOfTheTree_aux_credit,long]]
    refine ⟨⟨hb,le_rfl⟩,?_,by simp [long.not_ge,ih.2.2.1],?_⟩
    · simp [long]
      linarith [ih.2.1,ih.1.1]
    · intro p hp
      obtain ⟨⟨s,t,eq⟩,z⟩ := ih.2.2.2 p hp
      exact ⟨⟨e::s,t,congrArg (e :: ·) eq⟩,z⟩
  | @keep p w L ne short mx rest ih =>
    have le (e) (he : e ∈ p) : Γ.ℓ e ≤ b := by
      simpa using (halvingAPart_aux_sum Γ (List.singleton_sublist.mpr he)).trans short
    have eqv : leavesOfTheTree_aux_credit Γ b (p ++ w) (p :: L) = (p.map Γ.ℓ).sum := by
      cases p with
      | nil => contradiction
      | cons e p => simp [leavesOfTheTree_aux_credit, (le e (by simp)).not_gt]
    rw [eqv]
    have total : b ≤ (p.map Γ.ℓ).sum + leavesOfTheTree_aux_credit Γ b w L := by
      cases rest with
      | nil => simpa [leavesOfTheTree_aux_credit] using leavesOfTheTree_aux_nn Γ p
      | @delete e t M long _ =>
        simpa [leavesOfTheTree_aux_credit,long] using leavesOfTheTree_aux_nn Γ p
      | @keep q t M qne qs _ _ =>
        cases q with
        | nil => contradiction
        | cons e q =>
          have x := mx e (by simp)
          have h : Γ.ℓ e ≤ b := by
            simp at qs
            linarith [leavesOfTheTree_aux_nn Γ q]
          simp [leavesOfTheTree_aux_credit,h.not_gt]
          linarith [leavesOfTheTree_aux_nn Γ q]
    have fl : (p.filter fun e ↦ decide (b < Γ.ℓ e)) = [] :=
      List.filter_eq_nil_iff.mpr fun e he ↦ by simp [(le e he).not_gt]
    have fs : (p.filter fun e ↦ decide (Γ.ℓ e ≤ b)) = p :=
      List.filter_eq_self.mpr fun e he ↦ by simp [le e he]
    refine ⟨⟨leavesOfTheTree_aux_nn Γ p,short⟩,?_,?_,?_⟩
    · simp only [List.filter_append, fl, List.nil_append, List.length_cons, Nat.cast_add,
        Nat.cast_one, List.map_append, List.sum_append]
      linarith [ih.2.1]
    · simp [fs,ih.2.2.1]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hm
      · exact ⟨⟨[],w,rfl⟩,ne,short⟩
      obtain ⟨⟨s,t,eq⟩,z⟩ := ih.2.2.2 q hm
      exact ⟨⟨p++s,t,by simp [← eq]⟩,z⟩

private theorem leavesOfTheTree_aux_many {α : Type} (f : α → List (Fin m)) {b : ℚ}
    (hb : 0 ≤ b) {xs : List α} {L}
    (h : List.Forall₂ (fun x parts ↦ Divides Γ b (f x) parts) xs L) :
    let l := xs.flatMap f
    ((L.flatten.length : ℚ) + ((l.filter fun e ↦ decide (b < Γ.ℓ e)).length : ℚ)) * b ≤
      2 * (l.map Γ.ℓ).sum + xs.length * b ∧
    L.flatten.flatten = l.filter (fun e ↦ decide (Γ.ℓ e ≤ b)) ∧
    ∀ p ∈ L.flatten, ∃ x ∈ xs, List.IsInfix p (f x) ∧ p ≠ [] ∧ (p.map Γ.ℓ).sum ≤ b := by
  induction h with
  | nil => simp
  | @cons x L xs M h _ ih =>
    have z := leavesOfTheTree_aux_divide hb h
    refine ⟨?_,?_,?_⟩
    · simp only [List.flatten_cons, List.length_append, List.flatMap_cons,
        List.filter_append, List.map_append, List.sum_append, List.length_cons,
        Nat.cast_add,Nat.cast_one]
      linarith [z.2.1,z.1.1,ih.1]
    · simp [z.2.2.1,ih.2.1]
    · intro p hp
      rcases List.mem_append.mp (List.flatten_cons .. ▸ hp) with a|a
      · exact ⟨x,by simp,z.2.2.2 p a⟩
      obtain ⟨y,hy,hy'⟩ := ih.2.2 p a
      exact ⟨y,by simp [hy],hy'⟩

private theorem leavesOfTheTree_aux_cell {walks : List (Walk Γ.D)} {T S ζ t balls}
    (h : Branch Γ cC walks T S ζ t balls) :
    T ⊆ S ∧ balls.length + 2 * (if ζ = [] then 0 else min t (cR cC)) ≤ 2 * ζ.length * cR cC ∧
    (∀ U ∈ balls, BasicBall Γ cC U ∧ crossings Γ (walks.flatMap Walk.arcs) U ≤ 33 * (cC : ℕ)) ∧
    (∀ x y, (x ∈ S ↔ y ∈ S) → (∀ U ∈ balls, x ∈ U ↔ y ∈ U) → (x ∈ T ↔ y ∈ T)) := by
  induction h with
  | leaf => simp
  | @skip S π ζ t balls done rest ih =>
    refine ⟨ih.1,?_,ih.2.2⟩
    have le := ih.2.1
    simp [mul_add,add_mul] at le ⊢
    omega
  | @cut S S' π π' l r e ζ t balls rm rp U V room med hm hp back front fm fp child rest ih =>
    refine ⟨Subset.trans ih.1 ?_,?_,?_,?_⟩
    · intro x hx
      rcases child.2 with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩ <;> simp [eq] at hx <;> tauto
    · have := ih.2.1
      simp only [List.length_cons,List.cons_ne_nil,↓reduceIte] at this ⊢
      omega
    · intro W hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl|rfl|hw
      · exact ⟨⟨_,_,hm.1,Or.inl back⟩,fm⟩
      · exact ⟨⟨_,_,hp.1,Or.inr front⟩,fp⟩
      exact ih.2.2.1 _ hw
    · intro x y hxy hb
      apply ih.2.2.2 x y _ (fun W hw ↦ hb W (by simp [hw]))
      have a := hb U (by simp)
      have b := hb V (by simp)
      rcases child.2 with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩ <;> simp only [eq,mem_sdiff,
        mem_inter,mem_union,hxy,a,b]

private def leavesOfTheTree_aux_mass (Γ : Network Unit n m) (T : Finset (Fin n))
    (l : List (Fin m)) := ((l.filter fun e ↦ decide (Inside Γ T e)).map Γ.ℓ).sum

private theorem leavesOfTheTree_aux_parts {walks : List (Walk Γ.D)} {T S ζ t balls}
    (h : Branch Γ cC walks T S ζ t balls)
    (good : ∀ p ∈ ζ, ∃ Z : ArcPath Γ.D, List.IsInfix p Z.arcs ∧ (Z.arcs.map Γ.ℓ).sum ≤ 1/16)
    (cap : ∀ p ∈ ζ.head?, (p.map Γ.ℓ).sum * 2^t ≤ 1/16) :
    leavesOfTheTree_aux_mass Γ T ζ.flatten * 2^(cR cC) ≤ ζ.length * (1/16 : ℚ) := by
  induction h with
  | leaf => simp [leavesOfTheTree_aux_mass]
  | @skip S π ζ t balls done rest ih =>
    have z := ih (fun p hp ↦ good p (by simp [hp])) (by
      intro p hp
      obtain ⟨Z,hz,hs⟩ := good p (List.mem_cons_of_mem _ (List.mem_of_mem_head? hp))
      simpa using (halvingAPart_aux_sum Γ hz.sublist).trans hs)
    have first : leavesOfTheTree_aux_mass Γ T π * 2^(cR cC) ≤ 1/16 := by
      rcases done with rfl|rfl
      · simp [leavesOfTheTree_aux_mass]
      exact (mul_le_mul_of_nonneg_right (halvingAPart_aux_sum Γ List.filter_sublist)
        (by positivity)).trans (cap π (by simp))
    simp only [leavesOfTheTree_aux_mass,List.flatten_cons,List.filter_append,List.map_append,
      List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith
  | @cut S S' π π' l r e ζ t balls rm rp U V room med hm hp back front fm fp child rest ih =>
    obtain ⟨Z,hz,hs⟩ := good π (by simp)
    have sub := (leavesOfTheTree_aux_cell rest).1
    have smaller {W} (eq : S' = W) {f} (inside : Inside Γ T f) : Inside Γ W f :=
      eq ▸ (show Inside Γ S' f from ⟨sub inside.1,sub inside.2⟩)
    have keep (f) (hf : f ∈ π) (inside : Inside Γ T f) : f ∈ π' := by
      subst U V
      have halves := halvingAPart S Z hs π l r hz e med rm rp hm.2 hp.2
      rcases child.2 with ⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩
      · exact halves.1 f hf (smaller eq inside)
      · exact halves.2.1 f hf (smaller eq inside)
      exact (halves.2.2 f hf (smaller eq inside)).elim
    have inf : List.IsInfix π' π ∧ (π'.map Γ.ℓ).sum ≤ (π.map Γ.ℓ).sum/2 := by
      rcases child.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      · exact ⟨⟨[],e::r,med.1.symm⟩,med.2.1⟩
      · exact ⟨⟨l++[e],[],by simp [med.1]⟩,med.2.2⟩
      exact ⟨by simp,by simp; linarith [leavesOfTheTree_aux_nn Γ π]⟩
    have eqf : (π.filter fun e ↦ decide (Inside Γ T e)) =
        π'.filter fun e ↦ decide (Inside Γ T e) := by
      have nd := (List.nodup_cons.mp Z.simple).2.of_map |>.sublist hz.sublist
      have hsub := inf.1.sublist.filter (fun e ↦ decide (Inside Γ T e))
      apply (List.Sublist.eq_of_length hsub _).symm
      apply le_antisymm hsub.length_le
      apply List.Nodup.length_le_of_subset (nd.filter _)
      intro f hf
      simp only [List.mem_filter,decide_eq_true_eq] at hf ⊢
      exact ⟨keep _ hf.1 hf.2,hf.2⟩
    have new := ih (by
      intro p h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨Z,inf.1.trans hz,hs⟩
      exact good _ (by simp [h])) (by
        intro p h
        have h' : π' = p := by simpa using h
        subst p
        rw [pow_succ]
        linarith [cap π (by simp), mul_le_mul_of_nonneg_right inf.2
          (show (0:ℚ) ≤ 2^t by positivity)])
    simpa only [leavesOfTheTree_aux_mass,List.flatten_cons,List.filter_append,eqf,
      List.length_cons] using new

-- A run not crossing a branch ball belongs to the leaf iff its first vertex does.
private def leavesOfTheTree_aux_runs (L : Leaf Γ cC) (x : Fin n) (w : List (Fin m)) :=
  let skip e := decide (L.Skip e)
  ((x :: (w.filter skip).map Γ.D.head).zip (w.splitOnP skip)).filter fun p ↦ decide (p.1 ∈ L.T)

private theorem leavesOfTheTree_aux_split (L : Leaf Γ cC) (W : ArcPath Γ.D) :
    ∃ F : List (ArcPath Γ.D),
      F.length ≤ (W.arcs.filter fun e ↦ decide (L.Skip e)).length + 1 ∧
      (∀ P ∈ F, ∀ v ∈ P.toWalk.verts, v ∈ L.T ∧ v ∈ W.toWalk.verts) ∧
      F.flatMap (fun P ↦ P.arcs) = W.arcs.filter (fun e ↦ decide (Inside Γ L.T e ∧ ¬ L.Skip e)) ∧
      (W.start ∈ L.T → ∃ P R, F = P :: R ∧ P.start = W.start) ∧
      F.map (fun P ↦ (P.start, P.arcs)) = leavesOfTheTree_aux_runs L W.start W.arcs := by
  rcases W with ⟨⟨x,y,w,h⟩,nd⟩
  induction w generalizing x with
  | nil =>
    by_cases hx : x ∈ L.T
    · let P : ArcPath Γ.D := ⟨⟨x,y,[],h⟩,nd⟩
      exact ⟨[P],by simp,by simp [P,Walk.verts,hx],rfl,fun _ ↦ ⟨P,[],rfl,rfl⟩,
        by simp [leavesOfTheTree_aux_runs,P,hx]⟩
    exact ⟨[],by simp,by simp,rfl,fun a ↦ (hx a).elim,by simp [leavesOfTheTree_aux_runs,hx]⟩
  | cons e w ih =>
    obtain ⟨rfl,h⟩ := h
    obtain ⟨nmem,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨F,len,good,arcs,hd,runs⟩ := ih _ h nd'
    simp only [Walk.verts,List.map_cons] at *
    have sub (P) (hp : P ∈ F) (v) (hv : v ∈ P.toWalk.verts) :=
      And.intro (good P hp v hv).1 (List.mem_cons_of_mem (Γ.D.tail e) (good P hp v hv).2)
    have same (keep : ¬ L.Skip e) : Γ.D.tail e ∈ L.T ↔ Γ.D.head e ∈ L.T := by
      apply (leavesOfTheTree_aux_cell L.branch).2.2.2 _ _ (by simp)
      intro U hu
      by_contra hn
      exact keep (Or.inr ⟨U,hu,by unfold Crosses Enters; tauto⟩)
    obtain ⟨p,ps',parts⟩ := List.exists_cons_of_ne_nil
      (List.splitOnP_ne_nil (fun a ↦ decide (L.Skip a)) w)
    by_cases hx : Γ.D.tail e ∈ L.T
    · by_cases skip : L.Skip e
      · let P : ArcPath Γ.D := ⟨⟨Γ.D.tail e,Γ.D.tail e,[],rfl⟩,by simp [Walk.verts]⟩
        refine ⟨P::F,by simp [skip]; omega,?_,by simp [P,skip,arcs],fun _ ↦ ⟨P,F,rfl,rfl⟩,?_⟩
        · intro Q hQ v hv
          rcases List.mem_cons.mp hQ with rfl|hQ
          · simp [P] at hv
            simp [hv,hx]
          exact sub Q hQ v hv
        · rw [List.map_cons,runs]
          simp [P,leavesOfTheTree_aux_runs,List.splitOnP_cons_eq_ite_modifyHead,skip,hx]
      have hy := (same skip).mp hx
      obtain ⟨P,R,rfl,ps⟩ := hd hy
      have notin : Γ.D.tail e ∉ P.toWalk.verts :=
        fun hv ↦ nmem (good P (by simp) _ hv).2
      let Q : ArcPath Γ.D :=
        ⟨⟨Γ.D.tail e,P.finish,e::P.arcs,⟨rfl,ps ▸ P.follows⟩⟩,
          by simpa [Walk.verts,← ps] using List.nodup_cons.mpr ⟨notin,P.simple⟩⟩
      refine ⟨Q::R,by simpa [skip] using len,?_,?_,fun _ ↦ ⟨Q,R,rfl,rfl⟩,?_⟩
      · intro U hU v hv
        rcases List.mem_cons.mp hU with rfl|hU
        · change v ∈ Γ.D.tail e :: Γ.D.head e :: P.arcs.map Γ.D.head at hv
          rw [← ps] at hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact ⟨hx,by simp⟩
          exact sub P (by simp) v hv
        exact sub U (by simp [hU]) v hv
      · simpa [Q,Inside,hx,hy,skip] using arcs
      · simp [leavesOfTheTree_aux_runs,List.splitOnP_cons_eq_ite_modifyHead,skip,hx,hy,parts,Q,ps]
          at runs ⊢
        exact runs
    · refine ⟨F,?_,sub,by simp [Inside,hx,arcs],fun a ↦ (hx a).elim,?_⟩
      · simp only [List.filter_cons]
        split <;> first | omega | simp only [List.length_cons]; omega
      rw [runs]
      by_cases skip : L.Skip e
      · simp [leavesOfTheTree_aux_runs,List.splitOnP_cons_eq_ite_modifyHead,skip,hx]
      have hy := mt (same skip).mpr hx
      simp [leavesOfTheTree_aux_runs,List.splitOnP_cons_eq_ite_modifyHead,skip,hx,hy,parts]

private theorem leavesOfTheTree_aux_open (L : Leaf Γ cC) :
    (L.opened.flatMap (fun W ↦ W.path.arcs)).Subperm (L.walks.flatMap Walk.arcs) ∧
    L.opened.length = L.walks.length := by
  suffices ∀ (ws : List (Walk Γ.D)) (os : List (Opened Γ)), List.Forall₂ Opened.Opens ws os →
      (os.flatMap (fun W ↦ W.path.arcs)).Subperm (ws.flatMap Walk.arcs) ∧ os.length = ws.length from
    this _ _ L.opening
  intro ws os h
  induction h with
  | nil => exact ⟨.refl _,rfl⟩
  | @cons W O _ _ h _ ih =>
    refine ⟨List.Subperm.append ?_ ih.1,by simp [ih.2]⟩
    unfold Opened.Opens at h
    split at h
    · subst W; exact .refl _
    exact (List.sublist_append_left ..).subperm.trans h.2.perm.symm.subperm

private theorem leavesOfTheTree_aux_all (L : Leaf Γ cC) (os : List (Opened Γ)) :
    let l := os.flatMap (fun W ↦ W.path.arcs)
    let skipped := (l.filter fun e ↦ decide (L.Skip e)).length
    (os.flatMap fun W ↦ W.closing.toList ++
      W.path.arcs.filter fun e ↦ decide (L.Skip e)).length ≤ os.length + skipped ∧
    ∃ F : List (ArcPath Γ.D), F.length ≤ os.length + skipped ∧
      (∀ P ∈ F, ∀ v ∈ P.toWalk.verts, v ∈ L.T) ∧
      F.flatMap (fun P ↦ P.arcs) = l.filter (fun e ↦ decide (Inside Γ L.T e ∧ ¬ L.Skip e)) ∧
      F.map (fun P ↦ (P.start, P.arcs)) =
        os.flatMap fun W ↦ leavesOfTheTree_aux_runs L W.path.start W.path.arcs := by
  induction os with
  | nil => exact ⟨by simp,[],by simp⟩
  | cons W os ih =>
    obtain ⟨h,F,len,sub,eq,runs⟩ := ih
    obtain ⟨G,gl,gs,ge,_,gr⟩ := leavesOfTheTree_aux_split L W.path
    have cl : W.closing.toList.length ≤ 1 := by cases W.closing <;> simp
    refine ⟨?_,G++F,?_,?_,?_,?_⟩
    · simp only [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons]
      omega
    · simp only [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons]
      omega
    · intro P hp v hv
      exact (List.mem_append.mp hp).elim (fun a ↦ (gs P a v hv).1) (fun a ↦ sub P a v hv)
    · rw [List.flatMap_append,ge,eq,List.flatMap_cons,List.filter_append]
    · rw [List.map_append,gr,runs,List.flatMap_cons]

private theorem leavesOfTheTree_aux_filter {α : Type} (l : List α) (p q r : α → Bool)
    (h : ∀ x, r x → p x ∨ q x) :
    (l.filter r).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x
    simp only [List.filter_cons]
    split_ifs <;> grind

private theorem leavesOfTheTree_aux_long (Γ : Network Unit n m) (b : ℚ) (l : List (Fin m)) :
    ((l.filter fun e ↦ decide (b < Γ.ℓ e)).length : ℚ) * b ≤ (l.map Γ.ℓ).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    by_cases h : b < Γ.ℓ e <;> simp [h] <;> linarith [Γ.nonneg e]

private theorem leavesOfTheTree_aux_depth (L : Leaf Γ cC) :
    L.balls.length ≤ 2 * cH cC ∧
    leavesOfTheTree_aux_mass Γ L.T L.ζ.flatten < 1/1000 ∧
    (L.ζ.flatten.Perm ((L.opened.flatMap fun W ↦ W.path.arcs).filter
      fun e ↦ decide (Γ.ℓ e ≤ 1/16))) := by
  obtain ⟨U,div,perm⟩ := L.segments
  have z := leavesOfTheTree_aux_many (fun W : Opened Γ ↦ W.path.arcs) (by norm_num) div
  have len : ((L.opened.flatMap fun W ↦ W.path.arcs).map Γ.ℓ).sum ≤ (cC : ℕ) := by
    obtain ⟨_,h,s⟩ := (leavesOfTheTree_aux_open L).1
    exact (h.map Γ.ℓ).sum_eq.ge.trans ((halvingAPart_aux_sum Γ s).trans L.short.2.1)
  have count : L.ζ.length ≤ 49 * (cC : ℕ) := by
    rw [perm.length_eq]
    have hw : (L.opened.length : ℚ) ≤ (cC : ℕ) := by
      exact_mod_cast (leavesOfTheTree_aux_open L).2.le.trans L.short.1
    have hh := z.1
    have hp : 0 ≤ (((L.opened.flatMap fun W ↦ W.path.arcs).filter
        fun e ↦ decide (1/16 < Γ.ℓ e)).length : ℚ) := by positivity
    have : (U.flatten.length : ℚ) ≤ 49 * (cC : ℕ) := by linarith
    exact_mod_cast this
  have good (p) (hp : p ∈ L.ζ) : ∃ Z : ArcPath Γ.D, List.IsInfix p Z.arcs ∧
      (Z.arcs.map Γ.ℓ).sum ≤ 1/16 := by
    obtain ⟨W,_,⟨s,t,he⟩,_,hs⟩ := z.2.2 p (perm.mem_iff.mp hp)
    have h := W.path.follows
    have nd := W.path.simple
    rw [Walk.verts,← he,List.map_append,List.map_append] at nd
    rw [← he] at h
    obtain ⟨y,h,_⟩ := (follows_append _ _).mp h
    obtain ⟨x,hx,hp⟩ := (follows_append _ _).mp h
    have sub : (x :: p.map Γ.D.head).Sublist W.path.toWalk.verts := by
      rw [Walk.verts,← he,List.map_append,List.map_append,← List.cons_append,
        ← List.cons_append,← follows_vertices hx, List.append_assoc (s.map Γ.D.tail) [x],List.singleton_append]
      exact (List.sublist_append_right ..).trans (List.sublist_append_left ..)
    exact ⟨⟨⟨x,y,p,hp⟩,W.path.simple.sublist sub⟩,⟨[],[],by simp⟩,hs⟩
  refine ⟨?_,?_,by rw [← z.2.1]; exact perm.flatten⟩
  · have h := (leavesOfTheTree_aux_cell L.branch).2.1
    simp only [zero_min,ite_self,mul_zero,add_zero] at h
    unfold cH
    rw [← mul_assoc]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count))
  have mass := leavesOfTheTree_aux_parts L.branch good (by
    intro p hp
    obtain ⟨_,_,hin,_,hs⟩ := z.2.2 p (perm.mem_iff.mp (List.mem_of_mem_head? hp))
    simpa using hs)
  have pow : 4096 * ((cC : ℕ) : ℚ) ≤ 2^cR cC := by
    rw [cR,pow_add]
    exact_mod_cast Nat.mul_le_mul_left (2^12) (Nat.le_pow_clog (by decide : 1 < 2) (cC : ℕ))
  have count' : (L.ζ.length : ℚ) ≤ 49 * (cC : ℕ) := by exact_mod_cast count
  by_contra! h
  have pos : (0:ℚ) < (cC : ℕ) := by exact_mod_cast cC.2
  linarith [mul_le_mul h pow (by positivity) (by positivity)]

/-- Lemma N.4 (Leaves of the tree). At a leaf, at most cD occurrences are closing,
long or cross a branch ball. The other internal occurrences form at most cK simple
paths in the leaf of total length less than 1/1000. -/
theorem leavesOfTheTree (L : Leaf Γ cC) :
    L.disregarded.length ≤ cD cC ∧ ∃ F, L.Fragments F ∧ L.DeletionFragments F := by
  obtain ⟨depth,mass,perm⟩ := leavesOfTheTree_aux_depth L
  obtain ⟨dis,F,len,sub,eq,runs⟩ := leavesOfTheTree_aux_all L L.opened
  have count : L.opened.length + ((L.opened.flatMap fun W ↦ W.path.arcs).filter
      fun e ↦ decide (L.Skip e)).length ≤ cD cC := by
    obtain ⟨sp,eql⟩ := leavesOfTheTree_aux_open L
    rw [eql]
    refine (Nat.add_le_add L.short.1 (sp.filter _).length_le).trans ?_
    let l := L.walks.flatMap Walk.arcs
    have long : (l.filter fun e ↦ decide (1/16 < Γ.ℓ e)).length ≤ 16 * (cC : ℕ) := by
      have h := (leavesOfTheTree_aux_long Γ (1/16) l).trans L.short.2.1
      have : ((l.filter fun e ↦ decide (1/16 < Γ.ℓ e)).length : ℚ) ≤ 16 * (cC : ℕ) := by linarith
      exact_mod_cast this
    have cross (bs : List (Finset (Fin n))) (sub : bs ⊆ L.balls) :
        (l.filter fun e ↦ decide (∃ U ∈ bs, Crosses Γ U e)).length ≤ bs.length * (33 * (cC : ℕ)) := by
      induction bs with
      | nil => simp
      | cons U bs ih =>
        rw [List.length_cons,add_mul,one_mul,add_comm]
        refine (leavesOfTheTree_aux_filter l (fun e ↦ decide (Crosses Γ U e))
          (fun e ↦ decide (∃ V ∈ bs, Crosses Γ V e)) _ ?_).trans (Nat.add_le_add
          (((leavesOfTheTree_aux_cell L.branch).2.2.1 U (sub (by simp))).2)
          (ih (fun x hx ↦ sub (by simp [hx]))))
        simp
    refine (Nat.add_le_add_left ((leavesOfTheTree_aux_filter l (fun e ↦ decide (1/16 < Γ.ℓ e))
      (fun e ↦ decide (∃ U ∈ L.balls, Crosses Γ U e)) (fun e ↦ decide (L.Skip e))
      (by simp [Leaf.Skip])).trans
      (Nat.add_le_add long ((cross L.balls (fun _ h ↦ h)).trans
        (Nat.mul_le_mul_right _ depth)))) _).trans ?_
    have h : 1 ≤ cH cC := by unfold cH cR; have := cC.2; exact Nat.succ_le_of_lt (by positivity)
    unfold cD
    nlinarith
  have deletion : L.DeletionFragments F := by
    let inside (p : Fin n × List (Fin m)) := decide (∀ v ∈ p.1 :: p.2.map Γ.D.head, v ∈ L.T)
    have keep : (F.map fun P ↦ (P.start, P.arcs)).filter inside =
        F.map fun P ↦ (P.start, P.arcs) := by
      apply List.filter_eq_self.mpr
      intro p hp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hp
      exact decide_eq_true (sub P hP)
    apply List.Perm.of_eq
    refine keep.symm.trans ?_
    rw [runs]
    simp [leavesOfTheTree_aux_runs, inside, List.filter_flatMap, Bool.and_comm]
  refine ⟨dis.trans count,F,⟨len.trans (count.trans (Nat.le_add_left ..)),sub,?_,?_⟩,deletion⟩
  · rw [eq,List.filter_flatMap]
  rw [eq]
  unfold leavesOfTheTree_aux_mass at mass
  rw [((perm.filter _).map Γ.ℓ).sum_eq, List.filter_filter] at mass
  let f (e : Fin m) := decide (Inside Γ L.T e ∧ ¬ L.Skip e)
  have h : ((L.opened.flatMap fun W ↦ W.path.arcs).filter
      (fun e ↦ decide (Inside Γ L.T e) && decide (Γ.ℓ e ≤ 1/16))).filter f =
      (L.opened.flatMap fun W ↦ W.path.arcs).filter f := by
    rw [List.filter_filter]
    congr 1
    funext e
    simp [f, Leaf.Skip]
    grind
  change (((L.opened.flatMap fun W ↦ W.path.arcs).filter f).map Γ.ℓ).sum < _
  rw [← h]
  exact lt_of_le_of_lt (halvingAPart_aux_sum Γ List.filter_sublist) mass

private theorem goodBalls_aux_K (cC : ℕ+) : 0 < cK cC :=
  Nat.add_pos_left cC.2 _

private theorem goodBalls_aux_a (cC : ℕ+) : 0 < a cC ∧ a cC < 1/16 ∧
    (cK cC : ℚ) * a cC = 1/500 := by
  have h : (1 : ℚ) ≤ cK cC := by exact_mod_cast goodBalls_aux_K cC
  unfold a
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  field_simp

private theorem goodBalls_aux_eta (cC : ℕ+) (x : Fin n) : 0 < η cC n := by
  have := (goodBalls_aux_a cC).1
  have : 0 < n := Nat.zero_lt_of_lt x.isLt
  unfold η
  positivity

private theorem goodBalls_aux_mult (cC : ℕ+) (x : Fin n) :
    Multiple cC n (a cC) ∧ Multiple cC n (1/8) := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  have := goodBalls_aux_K cC
  refine ⟨⟨2*n,?_⟩,⟨125*cK cC*n,?_⟩⟩ <;> unfold η a <;> push_cast <;> field_simp
  ring

private theorem goodBalls_aux_low (Γ : Network Unit n m) (cC : ℕ+) (u v : Fin n)
    (h : ρ Γ cC u v < 1) :
    (δ Γ).dist u v ≤ ρ Γ cC u v ∧ Multiple cC n (ρ Γ cC u v) := by
  have pos := goodBalls_aux_eta cC u
  have he : d Γ u v ≤ ↑(ρ Γ cC u v) ∧ Multiple cC n (ρ Γ cC u v) := by
    unfold ρ at h ⊢
    generalize d Γ u v = t at h ⊢
    cases t using WithTop.recTopCoe with
    | top => simp at h
    | coe r =>
      simp only [WithTop.recTopCoe_coe,min_lt_iff,lt_self_iff_false,false_or] at h
      simp only [WithTop.recTopCoe_coe,min_eq_right h.le,WithTop.coe_le_coe]
      exact ⟨(div_le_iff₀' pos).mp (Int.le_ceil _),⟨_,mul_comm ..⟩⟩
  exact ⟨(radiiWithFewCrossings_aux_le h u v).mp he.1,he.2⟩

private theorem goodBalls_aux_nn (Γ : Network Unit n m) (cC : ℕ+) (u v : Fin n) :
    0 ≤ ρ Γ cC u v := by
  by_cases h : ρ Γ cC u v < 1
  · exact ((δ Γ).nn u v).trans (goodBalls_aux_low Γ cC u v h).1
  linarith

private theorem goodBalls_aux_cap (Γ : Network Unit n m) (cC : ℕ+) (u v : Fin n) :
    ρ Γ cC u v ≤ 1 := by
  unfold ρ
  cases d Γ u v using WithTop.recTopCoe <;> simp

private theorem goodBalls_aux_iff {b : ℚ} (mul : Multiple cC n b) (lt : b < 1) (u v : Fin n) :
    ρ Γ cC u v ≤ b ↔ (δ Γ).dist u v ≤ b := by
  refine ⟨fun h ↦ (goodBalls_aux_low _ _ _ _ (h.trans_lt lt)).1.trans h,fun h ↦ ?_⟩
  unfold ρ
  rw [radiiWithFewCrossings_aux_eq _ _ (h.trans_lt lt),WithTop.recTopCoe_coe]
  obtain ⟨j,rfl⟩ := mul
  apply min_le_of_right_le
  rw [mul_comm, mul_le_mul_iff_left₀ (goodBalls_aux_eta cC u),Int.cast_le,Int.ceil_le]
  exact (div_le_iff₀ (goodBalls_aux_eta cC u)).mpr h

private theorem goodBalls_aux_self (Γ : Network Unit n m) (cC : ℕ+) (u : Fin n) :
    ρ Γ cC u u = 0 :=
  le_antisymm ((goodBalls_aux_iff ⟨0,by simp⟩ (by norm_num) _ _).mpr ((δ Γ).self u).le)
    (goodBalls_aux_nn ..)

private theorem goodBalls_aux_tri (Γ : Network Unit n m) (cC : ℕ+) (u v w : Fin n) :
    ρ Γ cC u w ≤ ρ Γ cC u v + ρ Γ cC v w := by
  by_cases h : ρ Γ cC u v + ρ Γ cC v w < 1
  · obtain ⟨a,i,hi⟩ := goodBalls_aux_low Γ cC u v (by linarith [goodBalls_aux_nn Γ cC v w])
    obtain ⟨b,j,hj⟩ := goodBalls_aux_low Γ cC v w (by linarith [goodBalls_aux_nn Γ cC u v])
    exact (goodBalls_aux_iff ⟨i+j,by rw [Int.cast_add,add_mul,← hi,← hj]⟩ h u w).mpr
      (((δ Γ).tri u v w).trans (add_le_add a b))
  exact (goodBalls_aux_cap ..).trans (le_of_not_gt h)

private theorem goodBalls_aux_arc (Γ : Network Unit n m) (cC : ℕ+) (e : Fin m) :
    ρ Γ cC (Γ.D.tail e) (Γ.D.head e) ≤ Γ.ℓ e + η cC n := by
  have h := radiiWithFewCrossings_aux_arc Γ e
  have pos := goodBalls_aux_eta cC (Γ.D.tail e)
  by_cases he : Γ.ℓ e < 1
  · unfold ρ
    rw [radiiWithFewCrossings_aux_eq _ _ (h.trans_lt he),WithTop.recTopCoe_coe]
    apply min_le_of_right_le
    let t := (δ Γ).dist (Γ.D.tail e) (Γ.D.head e)
    have a := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (t / η cC n)) pos
    rw [mul_add, mul_div_cancel₀ _ pos.ne',mul_one] at a
    exact a.le.trans (add_le_add_left h _)
  exact (goodBalls_aux_cap ..).trans (by linarith)

private theorem goodBalls_aux_size (P : Portions Γ cC k) :
    let l := P.fragments.flatMap (fun F ↦ F.arcs)
    k + (l.filter fun e ↦ decide (a cC/2 < Γ.ℓ e)).length ≤ 4 * cK cC ∧
    (∀ i, (P.path i).arcs ≠ [] ∧ ((P.path i).arcs.map Γ.ℓ).sum ≤ a cC/2 ∧
      ∀ v ∈ (P.path i).toWalk.verts, v ∈ P.leaf.T) ∧
    (List.ofFn fun i ↦ (P.path i).arcs).flatten.Perm
      (l.filter fun e ↦ decide (Γ.ℓ e ≤ a cC/2)) := by
  obtain ⟨hs,sub,_,len⟩ := P.data
  obtain ⟨L,h,perm⟩ := P.division
  obtain ⟨ha,_,hK⟩ := goodBalls_aux_a cC
  obtain ⟨z,eq,good⟩ := leavesOfTheTree_aux_many (fun F : ArcPath Γ.D ↦ F.arcs) (by positivity) h
  refine ⟨?_,?_,by rw [← eq]; exact perm.flatten⟩
  · rw [← perm.length_eq,List.length_ofFn] at z
    have hle : (P.fragments.length : ℚ) ≤ cK cC := by exact_mod_cast hs
    apply Nat.le_of_not_lt
    intro bad
    have b := (Nat.cast_lt (α := ℚ)).mpr bad
    push_cast at b
    linarith [mul_lt_mul_of_pos_right b ha,mul_le_mul_of_nonneg_right hle ha.le]
  intro i
  obtain ⟨F,hF,hin,ne,le⟩ := good (P.path i).arcs (perm.mem_iff.mp
    (List.mem_ofFn.mpr ⟨i,rfl⟩))
  refine ⟨ne,le,fun v hv ↦ sub F hF v ?_⟩
  rcases List.mem_cons.mp hv with rfl|hv
  · have q := (P.path i).follows
    cases he : (P.path i).arcs with
    | nil => contradiction
    | cons e w =>
      rw [he] at q
      rw [← q.1]
      exact tail_mem_verts _ (hin.sublist.subset (by simp [he]))
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  exact head_mem_verts _ (hin.sublist.subset he)

private theorem goodBalls_aux_mesh (cC : ℕ+) (Γ : Network Unit n m) (h : Fin n)
    {s : ℝ} (hs : s ∈ Set.Icc (1/8) (3/16)) :
    let r := meshRadius cC n s
    roundedBall Γ cC h s = backward Γ h r ∧ Multiple cC n r ∧ CutRadius Γ cC r := by
  let r := meshRadius cC n s
  have pos : (0:ℝ) < η cC n := by exact_mod_cast goodBalls_aux_eta cC h
  have mul : Multiple cC n r := ⟨_,mul_comm ..⟩
  have le : (r : ℝ) ≤ s := by
    simp only [r,meshRadius,Rat.cast_mul,Rat.cast_intCast]
    exact (le_div_iff₀' pos).mp (Int.floor_le _)
  have test {x : ℚ} (mx : Multiple cC n x) : x ≤ r ↔ (x : ℝ) ≤ s := by
    refine ⟨fun hx ↦ le_trans (by exact_mod_cast hx : (x:ℝ) ≤ r) le, ?_⟩
    obtain ⟨j,rfl⟩ := mx
    intro hx
    rw [Rat.cast_mul,Rat.cast_intCast] at hx
    unfold r meshRadius
    rw [mul_comm (η cC n),mul_le_mul_iff_left₀ (goodBalls_aux_eta cC h),Int.cast_le,Int.le_floor]
    exact (le_div_iff₀ pos).mpr hx
  have lo : 1/8 ≤ r := (test (goodBalls_aux_mult cC h).2).mpr (by push_cast; exact hs.1)
  have hi : r ≤ 3/16 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact le.trans hs.2
  have lt : r < 1 := by linarith
  refine ⟨?_,mul,Or.inr (Or.inr ⟨mul,by constructor <;> linarith⟩),lo,hi⟩
  ext x
  simp only [roundedBall,backward,mem_filter,mem_univ,true_and]
  change _ ↔ d Γ x h ≤ ↑r
  rw [radiiWithFewCrossings_aux_le lt,← goodBalls_aux_iff mul lt]
  by_cases z : ρ Γ cC x h < 1
  · exact (test (goodBalls_aux_low Γ cC x h z).2).symm
  have : (1:ℝ) ≤ ρ Γ cC x h := by exact_mod_cast le_of_not_gt z
  constructor <;> intro <;> linarith [hs.2]

private theorem goodBalls_aux_cost (P : Portions Γ cC k) (i : Fin k) :
    (((P.path i).arcs.map fun e ↦ ρ Γ cC (Γ.D.tail e) (Γ.D.head e)).sum) ≤ a cC := by
  have count := (P.path i).simple.length_le_card
  simp [Walk.verts] at count
  have npos : 0 < n := by omega
  have le (l : List (Fin m)) : (l.map fun e ↦ ρ Γ cC (Γ.D.tail e) (Γ.D.head e)).sum ≤
      (l.map Γ.ℓ).sum + l.length * η cC n := by
    induction l with
    | nil => simp
    | cons e l ih => simp; linarith [goodBalls_aux_arc Γ cC e]
  have eq : (n : ℚ) * η cC n = a cC/2 := by unfold η; field_simp
  have h : ((P.path i).arcs.length : ℚ) ≤ n := by exact_mod_cast (by omega :
    (P.path i).arcs.length ≤ n)
  linarith [le (P.path i).arcs, ((goodBalls_aux_size P).2.1 i).2.1,
    mul_le_mul_of_nonneg_right h (goodBalls_aux_eta cC (P.path i).start).le]

/-- Lemma N.5 (Good balls). At a configuration satisfying (M1) and (M2) with an
active portion, every active head admits a ball with no entrance and with slack.
Rounding its threshold down gives a basic backward ball in the stated range. -/
theorem goodBalls (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (valid : ω.Valid Γ cC) (inv : Invariant P ω E) (active : ω.active.Nonempty) :
    ∀ i ∈ ω.active, ∃ s, GoodBall P ω E i s ∧
      let r := meshRadius cC n s
      roundedBall Γ cC (ω.h i) s = backward Γ (ω.h i) r ∧
        Multiple cC n r ∧ CutRadius Γ cC r := by
  -- The full portions and all heads already have sufficiently small total cost.
  clear valid inv active
  intro i _
  let l := (List.ofFn fun j ↦ (P.path j).arcs).flatten
  let y x := ρ Γ cC x (ω.h i)
  let lo : Fin k ⊕ Fin l.length → ℚ :=
    Sum.elim (fun j ↦ y (ω.h j)) (fun j ↦ y (Γ.D.head (l.get j)))
  let hi : Fin k ⊕ Fin l.length → ℚ :=
    Sum.elim (fun j ↦ y (ω.h j) + 3*a cC) (fun j ↦ y (Γ.D.tail (l.get j)))
  let cost (e) := ρ Γ cC (Γ.D.tail e) (Γ.D.head e)
  let w : Fin k ⊕ Fin l.length → ℚ := Sum.elim (fun _ ↦ 3*a cC) (fun j ↦ cost (l.get j))
  have ha := (goodBalls_aux_a cC).1
  have hw (j) (_ : j ∈ univ) : 0 ≤ w j ∧ hi j - lo j ≤ w j := by
    cases j with
    | inl j => simp [w,hi,lo,ha.le]
    | inr j =>
      exact ⟨goodBalls_aux_nn ..,sub_le_iff_le_add.mpr (goodBalls_aux_tri ..)⟩
  have bound : ∑ j, w j < ((0:ℕ)+1:ℚ)/16 := by
    have sm : (l.map cost).sum ≤ (k : ℚ)*a cC := by
      simp only [l,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
      simpa using (sum_le_sum (s := univ) fun j _ ↦ goodBalls_aux_cost P j)
    have hk : (k : ℚ) ≤ 4*cK cC := by
      exact_mod_cast (show k ≤ 4*cK cC from (Nat.le_add_right ..).trans (goodBalls_aux_size P).1)
    rw [Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      radiiWithFewCrossings_aux_sum,Nat.cast_zero]
    linarith [(goodBalls_aux_a cC).2.2,mul_le_mul_of_nonneg_right hk ha.le]
  obtain ⟨r,h1,h2,h3⟩ := average univ lo hi w 0 hw bound
  have skip (j) (h : lo j ≤ r) : hi j ≤ r := by
    by_contra! bad
    exact (not_lt_of_ge h3) (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h,bad⟩⟩)
  have hr : (r : ℝ) ∈ Set.Icc (1/8) (3/16) := by
    constructor
    · simpa using (Rat.cast_le (K := ℝ)).mpr h1
    · simpa using (Rat.cast_le (K := ℝ)).mpr h2
  refine ⟨r,⟨hr,?_,?_⟩,goodBalls_aux_mesh cC Γ _ hr⟩
  · rintro e ⟨⟨j,hj⟩,_⟩ ⟨ht,hh⟩
    have he : e ∈ l := List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
    obtain ⟨u,hu⟩ := List.mem_iff_get.mp he
    have h := skip (.inr u)
    simp only [lo,hi,Sum.elim_inr,hu,y] at h
    simp [roundedBall] at ht hh
    exact ht.not_ge (h hh)
  · intro j _ hj
    have h := skip (.inl j)
    simp only [lo,hi,Sum.elim_inl,y] at h
    simp [roundedBall] at hj
    rw [le_sub_iff_add_le]
    exact_mod_cast h hj

private theorem selectedHeads_aux_split (V : Finset (Fin n)) (l : List (Fin n))
    (h : l.IsChain (fun x y ↦ y ∈ V → x ∈ V)) :
    (l.filter fun x ↦ decide (x ∈ V)) ++ (l.dropWhile fun x ↦ decide (x ∈ V)) = l ∧
    ∀ x ∈ l.dropWhile (fun x ↦ decide (x ∈ V)), x ∉ V := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨first,rest⟩ := List.isChain_cons.mp h
    obtain ⟨eq,out⟩ := ih rest
    by_cases ha : a ∈ V
    · simpa [ha] using And.intro eq out
    have empty : ∀ x ∈ l, x ∉ V := by
      intro x hx hx'
      rw [← eq] at hx
      rcases List.mem_append.mp hx with hm|hm
      · cases e : l.filter (fun x ↦ decide (x ∈ V)) with
        | nil => simp [e] at hm
        | cons y ys =>
          have hy : y ∈ V := of_decide_eq_true (List.mem_filter.mp (show y ∈ l.filter
            (fun x ↦ decide (x ∈ V)) by simp [e])).2
          rw [e] at eq
          apply ha (first y _ hy)
          rw [← eq]
          simp
      exact out x hm hx'
    have nil : (l.filter fun x ↦ decide (x ∈ V)) = [] := List.filter_eq_nil_iff.mpr (by
      intro x hx; simp [empty x hx])
    simp [ha,nil]
    exact empty

private theorem selectedHeads_aux_rest {P : Portions Γ cC k} {ω : Configuration n k}
    {E} (inv : Invariant P ω E) {z : Choice k}
    (no : ∀ e, RemainingArc P E e → ¬ Enters Γ (B Γ cC ω z) e) (l) :
    inBall P ω E z l ++ ((remaining P E l).dropWhile fun x ↦ decide (x ∈ B Γ cC ω z)) =
      remaining P E l ∧
    ∀ x ∈ ((remaining P E l).dropWhile fun x ↦ decide (x ∈ B Γ cC ω z)), x ∉ B Γ cC ω z := by
  have walk {x y w} (h : Follows Γ.D x w y) :
      (x :: w.map Γ.D.head).IsChain
        (fun u v ↦ ∃ e ∈ w, Γ.D.tail e = u ∧ Γ.D.head e = v) := by
    induction w generalizing x with
    | nil => simp
    | cons e w ih =>
      rw [List.map_cons,List.isChain_cons_cons]
      refine ⟨⟨e,by simp,h.1,rfl⟩,(ih h.2).imp ?_⟩
      rintro u v ⟨f,hf,he⟩
      exact ⟨f,by simp [hf],he⟩
  have hw := walk (P.path l).follows
  change (P.path l).toWalk.verts.IsChain _ at hw
  rw [← (inv.2.2 l).1] at hw
  apply selectedHeads_aux_split
  apply hw.right_of_append.imp_of_mem_imp
  rintro u v hu hv ⟨e,he,rfl,rfl⟩ hh
  by_contra ht
  exact no e ⟨⟨l,he⟩,of_decide_eq_true (List.mem_filter.mp hu).2,
    of_decide_eq_true (List.mem_filter.mp hv).2⟩ ⟨ht,hh⟩

private theorem selectedHeads_aux_active {P : Portions Γ cC k} {ω : Configuration n k}
    {E} (inv : Invariant P ω E) {l} (h : l ∈ ω.active) :
    (remaining P E l).head? = some (ω.h l) ∧ ψ Γ cC (remaining P E l) ≤ ω.b l :=
  by simpa only [ite_eq_left h] using (inv.2.2 l).2

private theorem selectedHeads_aux_inactive {P : Portions Γ cC k} {ω : Configuration n k}
    {E} (inv : Invariant P ω E) {l} (h : l ∉ ω.active) :
    remaining P E l = [] ∧ ω.h l = (P.path l).finish :=
  by simpa only [ite_eq_right h] using (inv.2.2 l).2

private theorem selectedHeads_aux_bound {x y : Fin n} {s : ℝ} (hs : s ≤ 3/16)
    (h : x ∈ roundedBall Γ cC y s) : ρ Γ cC x y ≤ 3/16 := by
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact ((mem_filter.mp h).2).trans hs

/-- Lemma N.6 (The selected heads). Under (M1) and (M2), choose good balls and a
maximal M(j*). The selected heads are close in both directions. No remaining arc
enters B, outside vertices have slack, and B takes exactly the initial subpaths
of the selected remaining parts. -/
theorem selectedHeads (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (valid : ω.Valid Γ cC) (inv : Invariant P ω E) (z : Choice k) (choice : Selected P ω E z) :
    let u := ω.h z.j
    let ball := B Γ cC ω z
    let chosen := I Γ cC ω z
    (z.j ∈ M Γ cC ω z z.j ∩ chosen ∧ ball ⊆ roundedBall Γ cC u (z.s z.j)) ∧
    (∀ l ∈ chosen, ρ Γ cC u (ω.h l) ≤ 3/16 ∧ ρ Γ cC (ω.h l) u ≤ 3/16) ∧
    (∀ e, RemainingArc P E e → ¬ Enters Γ ball e) ∧
    (∀ y ∉ ball, ∀ l ∈ chosen, 3 * a cC < ρ Γ cC y (ω.h l)) ∧
    (∀ l ∈ ω.active, List.IsPrefix (inBall P ω E z l) (remaining P E l) ∧
      (l ∉ chosen → inBall P ω E z l = []) ∧ (l ∈ chosen → ω.h l ∈ inBall P ω E z l)) ∧
    (∀ x, (P.Vertex x ∧ x ∉ E ∧ x ∈ ball) ↔ x ∈ consumed P ω E z) := by
  clear valid
  have self (i) (hi : i ∈ ω.active) : i ∈ M Γ cC ω z i := by
    refine mem_filter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [goodBalls_aux_self,Rat.cast_zero]
    linarith [(choice.1 i hi).1.1]
  have jm := self z.j choice.2.1
  have uB : ω.h z.j ∈ B Γ cC ω z :=
    mem_filter.mpr ⟨mem_univ _,fun i hi ↦ (mem_filter.mp hi).2⟩
  have sub : B Γ cC ω z ⊆ roundedBall Γ cC (ω.h z.j) (z.s z.j) :=
    fun _ hx ↦ (mem_filter.mp hx).2 _ jm
  have no (e) (he : RemainingArc P E e) : ¬ Enters Γ (B Γ cC ω z) e := by
    rintro ⟨ht,hh⟩
    apply ht
    refine mem_filter.mpr ⟨mem_univ _,fun i hi ↦ ?_⟩
    by_contra out
    exact (choice.1 i (mem_filter.mp hi).1).2.1 _ he ⟨out,(mem_filter.mp hh).2 _ hi⟩
  have parts (l) (hl : l ∈ ω.active) :
      List.IsPrefix (inBall P ω E z l) (remaining P E l) ∧
      (l ∉ I Γ cC ω z → inBall P ω E z l = []) ∧
      (l ∈ I Γ cC ω z → ω.h l ∈ inBall P ω E z l) := by
    obtain ⟨eq,_⟩ := selectedHeads_aux_rest inv no l
    have hd := (selectedHeads_aux_active inv hl).1
    refine ⟨⟨_,eq⟩,?_,fun hi ↦ List.mem_filter.mpr
      ⟨List.mem_of_mem_head? hd,decide_eq_true (mem_filter.mp hi).2⟩⟩
    intro h
    by_contra hn
    have e := congrArg List.head? eq
    rw [List.head?_append_of_ne_nil _ hn,hd] at e
    exact h (mem_filter.mpr ⟨hl,of_decide_eq_true (List.mem_filter.mp
      (show ω.h l ∈ inBall P ω E z l from List.mem_of_mem_head? e)).2⟩)
  refine ⟨⟨mem_inter.mpr ⟨jm,mem_filter.mpr ⟨choice.2.1,uB⟩⟩,sub⟩,?_,no,?_,parts,?_⟩
  · intro l hl
    obtain ⟨ha,hb⟩ := mem_filter.mp hl
    have eq := choice.2.2 l ha (fun i hi ↦ mem_filter.mpr
      ⟨(mem_filter.mp hi).1,(mem_filter.mp hb).2 _ hi⟩)
    have mem := self l ha
    rw [eq] at mem
    exact ⟨selectedHeads_aux_bound (choice.1 l ha).1.2 (mem_filter.mp mem).2,
      selectedHeads_aux_bound (choice.1 _ choice.2.1).1.2 (sub hb)⟩
  · intro y hy l hl
    by_contra! h
    apply hy
    refine mem_filter.mpr ⟨mem_univ _,fun i hi ↦ mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have slack := (choice.1 i (mem_filter.mp hi).1).2.2 l (mem_filter.mp hl).1
      ((mem_filter.mp (mem_filter.mp hl).2).2 i hi)
    have le := (goodBalls_aux_tri Γ cC y (ω.h l) (ω.h i)).trans (add_le_add_left h _)
    have le' := (Rat.cast_le (K := ℝ)).mpr le
    push_cast at le'
    linarith
  · intro x
    constructor
    · rintro ⟨⟨l,hx⟩,hne,hb⟩
      have hr : x ∈ remaining P E l := List.mem_filter.mpr ⟨hx,decide_eq_true hne⟩
      have ha : l ∈ ω.active := by
        by_contra h
        simp [(selectedHeads_aux_inactive inv h).1] at hr
      have hm : x ∈ inBall P ω E z l := List.mem_filter.mpr ⟨hr,decide_eq_true hb⟩
      refine mem_biUnion.mpr ⟨l,?_,List.mem_toFinset.mpr hm⟩
      by_contra h
      simp [(parts l ha).2.1 h] at hm
    · intro hx
      obtain ⟨l,_,hm⟩ := mem_biUnion.mp hx
      obtain ⟨hr,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
      obtain ⟨hv,he⟩ := List.mem_filter.mp hr
      exact ⟨⟨l,hv⟩,of_decide_eq_true he,of_decide_eq_true hb⟩

private theorem oneStep_aux_nn (Γ : Network Unit n m) (cC : ℕ+) (l : List (Fin n)) :
    0 ≤ ψ Γ cC l := by
  induction l with
  | nil => simp [ψ]
  | cons x l ih =>
    cases l with
    | nil => simp [ψ]
    | cons y l => exact add_nonneg (goodBalls_aux_nn Γ cC x y) ih

private theorem oneStep_aux_dist (Γ : Network Unit n m) (cC : ℕ+)
    {l : List (Fin n)} {x y} (h : l.head? = some x) (p q : List (Fin n))
    (e : p ++ y :: q = l) : ρ Γ cC x y + ψ Γ cC (y :: q) ≤ ψ Γ cC l := by
  subst l
  induction p generalizing x with
  | nil =>
    obtain rfl : y = x := Option.some.inj h
    simp [goodBalls_aux_self]
  | cons a p ih =>
    obtain rfl : a = x := Option.some.inj h
    rw [List.cons_append]
    generalize he : p ++ y :: q = t at *
    cases t with
    | nil => simp at he
    | cons b t =>
      change _ ≤ ρ Γ cC a b + ψ Γ cC (b :: t)
      linarith [ih (x := b) rfl,goodBalls_aux_tri Γ cC a b y]

private theorem oneStep_aux_mem (Γ : Network Unit n m) (cC : ℕ+)
    {l : List (Fin n)} {x y} (h : l.head? = some x) (hy : y ∈ l) :
    ρ Γ cC x y ≤ ψ Γ cC l := by
  obtain ⟨p,q,e⟩ := List.append_of_mem hy
  linarith [oneStep_aux_dist Γ cC h p q e.symm,oneStep_aux_nn Γ cC (y::q)]

private theorem oneStep_aux_end (Γ : Network Unit n m) (cC : ℕ+)
    {l : List (Fin n)} {x y} (h : l.head? = some x) (last : l.getLast? = some y)
    {p q} (e : p ++ q = l) {v} (hv : v ∈ p) :
    ρ Γ cC v (q.head?.getD y) ≤ ψ Γ cC l := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hv
  rw [List.append_assoc,List.cons_append] at e
  have le := oneStep_aux_dist Γ cC h s (t++q) e
  have mem : q.head?.getD y ∈ v :: (t++q) := by
    cases q with
    | nil =>
      rw [← e,List.getLast?_append_of_ne_nil _ (by simp)] at last
      exact List.mem_of_mem_getLast? last
    | cons a q => simp
  linarith [oneStep_aux_mem Γ cC (x := v) rfl mem,goodBalls_aux_nn Γ cC x v]

private theorem oneStep_aux_ball (P : Portions Γ cC k) (ω : Configuration n k)
    (E) (z) (choice : Selected P ω E z) :
    ∃ balls : List (Finset (Fin n)), balls.length ≤ k ∧
      (∀ W ∈ balls, MeshBall Γ cC W) ∧ ∀ x, x ∈ B Γ cC ω z ↔ ∀ W ∈ balls, x ∈ W := by
  refine ⟨(M Γ cC ω z z.j).toList.map (fun i ↦ roundedBall Γ cC (ω.h i) (z.s i)),?_,?_,?_⟩
  · simpa using (M Γ cC ω z z.j).card_le_univ
  · intro W h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨eq,mu,rad⟩ := goodBalls_aux_mesh cC Γ (ω.h i)
      (choice.1 i (mem_filter.mp (mem_toList.mp hi)).1).1
    exact ⟨_,_,mu,rad,eq⟩
  simp [B]

private theorem oneStep_aux_forward {b : ℚ} {x y : Fin n} (hb : Multiple cC n b)
    (lt : b < 1) : y ∈ forward Γ x b ↔ ρ Γ cC x y ≤ b := by
  simp [forward,radiiWithFewCrossings_aux_le lt,goodBalls_aux_iff hb lt]

private theorem oneStep_aux_backward {x y : Fin n} :
    x ∈ backward Γ y (a cC) ↔ ρ Γ cC x y ≤ a cC := by
  have lt : a cC < 1 := by linarith [(goodBalls_aux_a cC).2.1]
  simp [backward,radiiWithFewCrossings_aux_le lt,goodBalls_aux_iff
    (goodBalls_aux_mult cC y).1 lt]

private theorem oneStep_aux_emitted (pieces : List (Finset (Fin n))) (x : Fin n) :
    x ∈ emitted pieces ↔ ∃ S ∈ pieces, x ∈ S := by
  suffices ∀ U : Finset (Fin n), x ∈ pieces.foldl (· ∪ ·) U ↔ x ∈ U ∨ ∃ S ∈ pieces, x ∈ S by
    simpa [emitted] using this ∅
  induction pieces with
  | nil => simp
  | cons a l ih => simp [ih,or_assoc]

private theorem oneStep_aux_events (R : Move n) (h : R.piece ⊆ R.S \ R.S') :
    emitted R.events = R.S \ R.S' := by
  ext x
  rw [oneStep_aux_emitted]
  have h' := fun hx : x ∈ R.piece ↦ mem_sdiff.mp (h hx)
  by_cases he : R.piece = ∅ <;> simp [Move.events,emissions,he]
  tauto

private abbrev oneStep_aux_tail (P : Portions Γ cC k) (ω : Configuration n k)
    (E : Finset (Fin n)) (z : Choice k) (i : Fin k) :=
  (remaining P E i).dropWhile fun x ↦ decide (x ∈ B Γ cC ω z)

private theorem oneStep_aux_update {P : Portions Γ cC k} {ω : Configuration n k} {E z}
    (valid : ω.Valid Γ cC) (inv : Invariant P ω E) (choice : Selected P ω E z) :
    let ω' := update P ω E z
    let t := oneStep_aux_tail P ω E z
    ω'.Valid Γ cC ∧
    (∀ i, if i ∈ ω'.active then (t i).head? = some (ω'.h i) ∧ ψ Γ cC (t i) ≤ ω'.b i
      else t i = [] ∧ ω'.h i = (P.path i).finish) ∧
    (∀ i ∈ ω'.active, i ∈ ω.active ∧ ω'.h i ∉ B Γ cC ω z ∧
      ρ Γ cC (ω.h i) (ω'.h i) + ω'.b i ≤ ω.b i) := by
  let ω' := update P ω E z
  let t := oneStep_aux_tail P ω E z
  obtain ⟨_,_,no,_,parts,_⟩ := selectedHeads P ω E valid inv z choice
  have same (i) (hi : i ∉ I Γ cC ω z) : t i = remaining P E i := by
    by_cases h : i ∈ ω.active
    · simpa only [(parts i h).2.1 hi,List.nil_append] using (selectedHeads_aux_rest inv no i).1
    simp [t,oneStep_aux_tail,(selectedHeads_aux_inactive inv h).1]
  have hx (i) (hi : i ∈ I Γ cC ω z) {x} (he : nextHead P ω E z i = some x) :
      ρ Γ cC (ω.h i) x + ψ Γ cC (t i) ≤ ω.b i := by
    obtain ⟨head,le⟩ := selectedHeads_aux_active inv (mem_filter.mp hi).1
    have eq : inBall P ω E z i ++ t i = remaining P E i := (selectedHeads_aux_rest inv no i).1
    obtain ⟨q,hq⟩ := List.head?_eq_some_iff.mp (show (t i).head? = some x from he)
    rw [hq] at eq ⊢
    exact (oneStep_aux_dist Γ cC head _ _ eq).trans le
  have post (i) : if i ∈ ω'.active then (t i).head? = some (ω'.h i) ∧ ψ Γ cC (t i) ≤ ω'.b i
      else t i = [] ∧ ω'.h i = (P.path i).finish := by
    by_cases hi : i ∈ I Γ cC ω z
    · have act := (mem_filter.mp hi).1
      cases he : nextHead P ω E z i with
      | none =>
        have h : (t i).head? = none := he
        simp [ω',update,hi,he,act,List.head?_eq_none_iff.mp h]
      | some x =>
        have h : (t i).head? = some x := he
        simp [ω',update,hi,he,act,h]
        linarith [hx i hi he]
    simpa [ω',update,hi,same i hi] using (inv.2.2 i).2
  refine ⟨?_,post,?_⟩
  · intro i
    by_cases hi : i ∈ I Γ cC ω z
    · simp only [update,ite_eq_left hi]
      refine ⟨?_,?_,Or.inr (oneStep_aux_ball P ω E z choice)⟩
      · cases he : nextHead P ω E z i with
        | none => exact ⟨0,by simp⟩
        | some x =>
          obtain ⟨j,hj⟩ := (valid i).1
          have lt : ρ Γ cC (ω.h i) x < 1 := by
            linarith [hx i hi he,oneStep_aux_nn Γ cC (t i),(valid i).2.1.2,(goodBalls_aux_a cC).2.1]
          obtain ⟨u,hu⟩ := (goodBalls_aux_low Γ cC _ _ lt).2
          exact ⟨j-u,by simp [hj,hu,sub_mul]⟩
      · cases he : nextHead P ω E z i with
        | none => exact ⟨le_rfl,(goodBalls_aux_a cC).1.le⟩
        | some x =>
          change ω.b i - ρ Γ cC (ω.h i) x ∈ Set.Icc _ _
          constructor <;> linarith [hx i hi he,oneStep_aux_nn Γ cC (t i),
            (valid i).2.1.2,goodBalls_aux_nn Γ cC (ω.h i) x]
    simpa [update,hi] using valid i
  · intro i hi
    have act := (mem_filter.mp hi).1
    have h := post i
    rw [ite_eq_left hi] at h
    refine ⟨act,(selectedHeads_aux_rest inv no i).2 _ (List.mem_of_mem_head? h.1),?_⟩
    by_cases sel : i ∈ I Γ cC ω z
    · cases he : nextHead P ω E z i with
      | none => simp [update,sel,he] at hi
      | some x => simp [update,sel,he]
    simp [update,sel,goodBalls_aux_self]

private theorem oneStep_aux_A {P : Portions Γ cC k} {ω : Configuration n k}
    (v : ω.Valid Γ cC) {x} : x ∈ A P ω ↔ x ∈ P.leaf.T ∧
      (∃ i ∈ ω.active, ρ Γ cC (ω.h i) x ≤ ω.b i) ∧
      (∀ i, x ∈ ω.Ξ i → ¬ ρ Γ cC x (ω.h i) ≤ a cC) := by
  have f i := oneStep_aux_forward (Γ := Γ) (x := ω.h i) (y := x) (v i).1
    (show ω.b i < 1 by linarith [(v i).2.1.2,(goodBalls_aux_a cC).2.1])
  simp [A,f,oneStep_aux_backward,and_assoc]

private theorem oneStep_aux_prefix {u v l : List (Fin n)} {S : Finset (Fin n)}
    (eq : u ++ v = l) (hu : ∀ x ∈ u, x ∈ S) (hv : ∀ x ∈ v, x ∉ S) :
    (l.filter fun x ↦ decide (x ∈ S)) = u ∧ (l.filter fun x ↦ decide (x ∉ S)) = v := by
  subst l
  have h1 : (u.filter fun x ↦ decide (x ∈ S)) = u :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hu x hx)
  have h2 : (u.filter fun x ↦ decide (x ∉ S)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hu x hx]
  have h3 : (v.filter fun x ↦ decide (x ∈ S)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hv x hx]
  have h4 : (v.filter fun x ↦ decide (x ∉ S)) = v :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hv x hx)
  simp only [List.filter_append,h1,h2,h3,h4,List.append_nil,List.nil_append,and_self]

/-- Lemma N.7 (One step). For the chosen good balls and maximal head under (M1)
and (M2), the update shrinks A and removes Q with center u. Q contains every
consumed vertex, all other unemitted portion vertices remain, and the new
configuration satisfies (M1) and (M2) after the emissions. -/
theorem oneStep (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (valid : ω.Valid Γ cC) (inv : Invariant P ω E) (z : Choice k) (choice : Selected P ω E z) :
    let ω' := update P ω E z
    let R := step P ω E z
    let Q := R.piece
    let u := ω.h z.j
    (A P ω' ⊆ A P ω ∧ Q ⊆ A P ω \ A P ω' ∧ Q = (A P ω \ A P ω') ∩ R.Y) ∧
    (consumed P ω E z ⊆ Q ∧ u ∈ Q ∧ Center Γ Q u) ∧
    (∀ x, P.Vertex x → x ∉ E → x ∉ consumed P ω E z → x ∈ A P ω') ∧
    (ω'.Valid Γ cC ∧ Invariant P ω' (E ∪ emitted R.events)) := by
  let ω' := update P ω E z
  let R := step P ω E z
  let ball := B Γ cC ω z
  let chosen := I Γ cC ω z
  let t := oneStep_aux_tail P ω E z
  obtain ⟨⟨jmem,sub⟩,near,no,slack,parts,con⟩ := selectedHeads P ω E valid inv z choice
  obtain ⟨v',post,paid⟩ := oneStep_aux_update valid inv choice
  have ha := (goodBalls_aux_a cC).1
  have lt : a cC < 1 := by linarith [(goodBalls_aux_a cC).2.1]
  have old {x} (hx : P.Vertex x) (he : x ∉ E) : x ∈ A P ω := by
    obtain ⟨i,h⟩ := hx
    rw [← inv.2.1]
    exact mem_sdiff.mpr ⟨((goodBalls_aux_size P).2.1 i).2.2 x h,he⟩
  have shrink : A P ω' ⊆ A P ω := by
    intro x hx
    obtain ⟨ht,⟨i,hi,hf⟩,ex⟩ := (oneStep_aux_A (P := P) v').mp hx
    obtain ⟨act,out,cost⟩ := paid i hi
    refine (oneStep_aux_A valid).mpr ⟨ht,⟨i,act,?_⟩,?_⟩
    · exact (goodBalls_aux_tri Γ cC _ (ω'.h i) _).trans ((add_le_add_right hf _).trans cost)
    intro l hl h
    by_cases sel : l ∈ chosen
    · have bad := slack _ out l sel
      linarith [goodBalls_aux_tri Γ cC (ω'.h i) x (ω.h l),(v' i).2.1.2]
    unfold chosen at sel
    apply ex l <;> simp [update,sel,hl,h]
  have inQ {x} (hx : x ∈ R.piece) :
      x ∈ A P ω ∧ x ∈ ball ∧ (∃ i ∈ chosen, ρ Γ cC (ω.h i) x ≤ a cC) ∧
      (∃ i ∈ chosen, ρ Γ cC x (ω'.h i) ≤ a cC) := by
    obtain ⟨hx,hY⟩ := mem_inter.mp hx
    obtain ⟨h,hb⟩ := mem_inter.mp hY
    obtain ⟨hb',hf⟩ := mem_inter.mp h
    obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hf
    obtain ⟨j,hj,bj⟩ := mem_biUnion.mp hb
    exact ⟨hx,hb',⟨i,hi,(oneStep_aux_forward (goodBalls_aux_mult cC x).1 lt).mp fi⟩,
      j,hj,oneStep_aux_backward.mp bj⟩
  have diff : R.piece ⊆ A P ω \ A P ω' := by
    intro x hx
    obtain ⟨a1,hb,_,i,hi,h⟩ := inQ hx
    refine mem_sdiff.mpr ⟨a1,fun h' ↦ (oneStep_aux_A v').mp h' |>.2.2 i ?_ h⟩
    unfold chosen at hi
    simpa [update,hi] using hb
  have all : consumed P ω E z ⊆ R.piece := by
    intro x hx
    obtain ⟨hv,he,hb⟩ := (con x).mpr hx
    obtain ⟨i,hi,hin⟩ := mem_biUnion.mp hx
    have hm := List.mem_toFinset.mp hin
    obtain ⟨hd,le⟩ := selectedHeads_aux_active inv (mem_filter.mp hi).1
    have bound := le.trans (valid i).2.1.2
    have last : (remaining P E i).getLast? = some (P.path i).finish := by
      have e := congrArg List.getLast? (inv.2.2 i).1
      rw [List.getLast?_append_of_ne_nil _ (by intro h; simp [h] at hd),walk_verts_eq] at e
      simpa using e
    refine mem_inter.mpr ⟨old hv he,mem_inter.mpr ⟨mem_inter.mpr ⟨hb,
        mem_biUnion.mpr ⟨i,hi,(oneStep_aux_forward (goodBalls_aux_mult cC x).1 lt).mpr ?_⟩⟩,
      mem_biUnion.mpr ⟨i,hi,oneStep_aux_backward.mpr ?_⟩⟩⟩
    · exact (oneStep_aux_mem Γ cC hd (List.mem_filter.mp hm).1).trans bound
    · simp only [update,ite_eq_left hi,nextHead]
      exact (oneStep_aux_end Γ cC hd last (selectedHeads_aux_rest inv no i).1 hm).trans bound
  have hj := (mem_inter.mp jmem).2
  have uQ : ω.h z.j ∈ R.piece := all (mem_biUnion.mpr
    ⟨z.j,hj,List.mem_toFinset.mpr ((parts _ choice.2.1).2.2 hj)⟩)
  have remain (x) (hv : P.Vertex x) (he : x ∉ E) (hc : x ∉ consumed P ω E z) : x ∈ A P ω' := by
    have out : x ∉ ball := fun h ↦ hc ((con x).mp ⟨hv,he,h⟩)
    obtain ⟨ht,_,ex⟩ := (oneStep_aux_A valid).mp (old hv he)
    refine (oneStep_aux_A v').mpr ⟨ht,?_,?_⟩
    · obtain ⟨i,hx⟩ := hv
      have mem : x ∈ remaining P E i := List.mem_filter.mpr ⟨hx,decide_eq_true he⟩
      rw [← (selectedHeads_aux_rest inv no i).1] at mem
      have h := (List.mem_append.mp mem).resolve_left fun hm ↦
        out (of_decide_eq_true (List.mem_filter.mp hm).2)
      have status := post i
      split at status
      · rename_i hi
        exact ⟨i,hi,(oneStep_aux_mem Γ cC status.1 h).trans status.2⟩
      simp [status.1] at h
    · intro i hi
      by_cases sel : i ∈ I Γ cC ω z
      · exact (out (by simpa [update,sel] using hi)).elim
      simp only [update,ite_eq_right sel] at hi ⊢
      exact ex i hi
  refine ⟨⟨shrink,diff,?_⟩,⟨all,uQ,⟨⟨_,uQ⟩,?_⟩⟩,remain,v',?_⟩
  · ext x
    exact ⟨fun h ↦ mem_inter.mpr ⟨diff h,(mem_inter.mp h).2⟩,fun h ↦
      mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩⟩
  · intro x hx
    obtain ⟨_,hb,⟨i,hi,fi⟩,_⟩ := inQ hx
    have toU := selectedHeads_aux_bound (choice.1 _ choice.2.1).1.2 (sub hb)
    have fromU := (goodBalls_aux_tri Γ cC (ω.h z.j) (ω.h i) x).trans
      (add_le_add (near _ hi).1 fi)
    have goal {u v : Fin n} (h : ρ Γ cC u v ≤ 1/4) : d Γ u v ≤ ↑(1/4 : ℚ) :=
      (radiiWithFewCrossings_aux_le (by norm_num) _ _).mpr
        ((goodBalls_aux_low _ _ _ _ (by linarith : ρ Γ cC u v < 1)).1.trans h)
    exact ⟨goal (by linarith [(goodBalls_aux_a cC).2.1]),goal (by linarith)⟩
  · change Invariant P ω' (E ∪ emitted R.events)
    rw [oneStep_aux_events R diff]
    change Invariant P ω' (E ∪ (A P ω \ A P ω'))
    refine ⟨?_,?_,?_⟩
    · rw [← inv.2.1]
      exact union_subset inv.1 (Subset.trans (sdiff_subset ..) (sdiff_subset ..))
    · rw [← inv.2.1] at shrink ⊢
      ext x
      have := fun h : x ∈ A P ω' ↦ mem_sdiff.mp (shrink h)
      simp only [mem_sdiff,mem_union]
      tauto
    · intro i
      let pre := (P.path i).toWalk.verts.filter fun x ↦ decide (x ∈ E)
      have eq : (pre ++ inBall P ω E z i) ++ t i = (P.path i).toWalk.verts := by
        rw [List.append_assoc,show inBall P ω E z i ++ t i = _ from (selectedHeads_aux_rest inv no i).1]
        exact (inv.2.2 i).1
      have cut := oneStep_aux_prefix (S := E ∪ (A P ω \ A P ω')) eq (by
        intro x hx
        rcases List.mem_append.mp hx with hp|hp
        · exact mem_union_left _ (of_decide_eq_true (List.mem_filter.mp hp).2)
        obtain ⟨hr,hb⟩ := List.mem_filter.mp hp
        obtain ⟨hv,he⟩ := List.mem_filter.mp hr
        exact mem_union_right _ (diff (all ((con x).mp
          ⟨⟨i,hv⟩,of_decide_eq_true he,of_decide_eq_true hb⟩)))) (by
        intro x hx h
        have hmem : x ∈ remaining P E i := by
          rw [← (selectedHeads_aux_rest inv no i).1]
          exact List.mem_append_right _ hx
        obtain ⟨hv,he⟩ := List.mem_filter.mp hmem
        have hne : x ∉ E := of_decide_eq_true he
        have hc : x ∉ consumed P ω E z := fun h ↦
          (selectedHeads_aux_rest inv no i).2 x hx ((con x).mpr h).2.2
        exact (mem_sdiff.mp ((mem_union.mp h).resolve_left hne)).2 (remain x ⟨i,hv⟩ hne hc))
      dsimp only [remaining]
      rw [cut.1,cut.2]
      exact ⟨eq,post i⟩

private theorem emptyingALeaf_aux_comb (bs : List (Finset (Fin n))) (S : Finset (Fin n)) :
    Combination bs S ↔ ∀ x y, (∀ U ∈ bs, x ∈ U ↔ y ∈ U) → (x ∈ S ↔ y ∈ S) := by
  let f (x : Fin n) := bs.map fun U ↦ decide (x ∈ U)
  have eq (x y) : f x = f y ↔ ∀ U ∈ bs, x ∈ U ↔ y ∈ U := by
    simp [f,List.map_inj_left]
  constructor
  · rintro ⟨χ,h⟩ x y hxy
    rw [h x,h y,show bs.map (fun U ↦ decide (x ∈ U)) = _ from (eq x y).mpr hxy]
  intro h
  refine ⟨fun v ↦ decide (∃ x ∈ S, f x = v),fun x ↦ ?_⟩
  rw [decide_eq_true_eq]
  exact ⟨fun hx ↦ ⟨x,hx,rfl⟩,fun ⟨y,hy,e⟩ ↦ (h y x ((eq y x).mp e)).mp hy⟩

private def emptyingALeaf_aux_support (Γ : Network Unit n m) (cC : ℕ+)
    (S : Finset (Fin n)) (d : ℕ) : Prop :=
  ∃ bs : List (Finset (Fin n)), bs.length ≤ d ∧ (∀ U ∈ bs, BasicBall Γ cC U) ∧
    ∀ x y, (∀ U ∈ bs, x ∈ U ↔ y ∈ U) → (x ∈ S ↔ y ∈ S)

private theorem emptyingALeaf_aux_basic {U} (h : BasicBall Γ cC U) :
    emptyingALeaf_aux_support Γ cC U 1 :=
  ⟨[U],le_rfl,by simpa,fun _ _ a ↦ a U (by simp)⟩

private theorem emptyingALeaf_aux_binary {U V W : Finset (Fin n)} {d e}
    (a : emptyingALeaf_aux_support Γ cC U d) (b : emptyingALeaf_aux_support Γ cC V e)
    (h : ∀ x y, (x ∈ U ↔ y ∈ U) → (x ∈ V ↔ y ∈ V) → (x ∈ W ↔ y ∈ W)) :
    emptyingALeaf_aux_support Γ cC W (d+e) := by
  obtain ⟨l,hl,bl,cl⟩ := a
  obtain ⟨r,hr,br,cr⟩ := b
  refine ⟨l++r,by simp; omega,fun S hs ↦ (List.mem_append.mp hs).elim (bl S) (br S),?_⟩
  exact fun x y eq ↦ h x y (cl x y fun _ hu ↦ eq _ (List.mem_append_left _ hu))
    (cr x y fun _ hu ↦ eq _ (List.mem_append_right _ hu))

private theorem emptyingALeaf_aux_union (J : Finset (Fin k)) (f : Fin k → Finset (Fin n))
    {d} (h : ∀ i, emptyingALeaf_aux_support Γ cC (f i) d) :
    emptyingALeaf_aux_support Γ cC (J.biUnion f) (k*d) := by
  suffices emptyingALeaf_aux_support Γ cC (J.biUnion f) (J.card*d) by
    obtain ⟨l,hl,r⟩ := this
    exact ⟨l,hl.trans (Nat.mul_le_mul_right _ (by simpa using J.card_le_univ)),r⟩
  induction J using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert i J hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact emptyingALeaf_aux_binary (h i) ih fun _ _ a b ↦ by simp only [mem_union,a,b]

private theorem emptyingALeaf_aux_mesh {S : Finset (Fin n)}
    (h : S = ∅ ∨ ∃ bs : List (Finset (Fin n)), bs.length ≤ k ∧
      (∀ U ∈ bs, MeshBall Γ cC U) ∧ ∀ x, x ∈ S ↔ ∀ U ∈ bs, x ∈ U) :
    emptyingALeaf_aux_support Γ cC S k := by
  rcases h with rfl|⟨l,len,b,e⟩
  · exact ⟨[],by simp,by simp,by simp⟩
  refine ⟨l,len,?_,fun x y h ↦ ?_⟩
  · intro U hu
    obtain ⟨c,r,_,hr,eq⟩ := b U hu
    exact ⟨c,r,hr.1,.inl eq⟩
  rw [e,e]
  exact forall_congr' fun U ↦ forall_congr' fun hu ↦ h U hu

private theorem emptyingALeaf_aux_aug (P : Portions Γ cC k) (later)
    (hc : Combination P.leaf.balls later) {S : Finset (Fin n)} {d}
    (h : emptyingALeaf_aux_support Γ cC S d) (le : 2*cH cC+d ≤ cN cC) :
    CNSet Γ cC ((P.leaf.T ∩ S) ∪ later) := by
  obtain ⟨l,len,b,f⟩ := h
  obtain ⟨_,_,good,cell⟩ := leavesOfTheTree_aux_cell P.leaf.branch
  refine ⟨P.leaf.balls++l,?_,fun U hu ↦ (List.mem_append.mp hu).elim
    (fun h ↦ (good U h).1) (b U), (emptyingALeaf_aux_comb ..).mpr ?_⟩
  · rw [List.length_append]
    exact (Nat.add_le_add (leavesOfTheTree_aux_depth P.leaf).1 len).trans le
  intro x y hxy
  have a (U) (hu : U ∈ P.leaf.balls) := hxy U (List.mem_append_left _ hu)
  simp only [mem_union,mem_inter,cell x y (by simp) a,(emptyingALeaf_aux_comb ..).mp hc x y a,
    f x y fun U hu ↦ hxy U (List.mem_append_right _ hu)]

private theorem emptyingALeaf_aux_rad (cC : ℕ+) (Γ : Network Unit n m) (x : Fin n) :
    a cC ∈ Rad Γ cC :=
  Or.inr (Or.inr ⟨(goodBalls_aux_mult cC x).1,(goodBalls_aux_a cC).1.le,
    by linarith [(goodBalls_aux_a cC).2.1]⟩)

private theorem emptyingALeaf_aux_cn (P : Portions Γ cC k) (later)
    (hc : Combination P.leaf.balls later) {ω : Configuration n k} (v : Configuration.Valid ω Γ cC) :
    CNSet Γ cC (A P ω ∪ later) := by
  let F i := forward Γ (ω.h i) (ω.b i)
  let X i := ω.Ξ i ∩ backward Γ (ω.h i) (a cC)
  have fs (i) : emptyingALeaf_aux_support Γ cC (F i) 1 :=
    emptyingALeaf_aux_basic ⟨_,_,Or.inr (Or.inr ⟨(v i).1,(v i).2.1.1,
      by linarith [(v i).2.1.2,(goodBalls_aux_a cC).2.1]⟩),Or.inr rfl⟩
  have xs (i) : emptyingALeaf_aux_support Γ cC (X i) (k+1) :=
    emptyingALeaf_aux_binary (emptyingALeaf_aux_mesh (v i).2.2)
      (emptyingALeaf_aux_basic ⟨ω.h i,_,emptyingALeaf_aux_rad cC Γ (ω.h i),Or.inl rfl⟩)
      fun _ _ a b ↦ by simp only [X,mem_inter,a,b]
  have eq : A P ω = P.leaf.T ∩ (ω.active.biUnion F \ univ.biUnion X) := by
    ext; simp [A,F,X,and_assoc]
  rw [eq]
  apply emptyingALeaf_aux_aug P later hc (emptyingALeaf_aux_binary
    (emptyingALeaf_aux_union ω.active _ fs) (emptyingALeaf_aux_union univ _ xs)
    (fun _ _ a b ↦ by simp only [mem_sdiff,a,b]))
  have hk : k ≤ 4*cK cC := (Nat.le_add_right ..).trans (goodBalls_aux_size P).1
  unfold cN
  nlinarith [goodBalls_aux_K cC]

private theorem emptyingALeaf_aux_Y {P : Portions Γ cC k} {ω E z}
    (choice : Selected P ω E z) (ω' : Configuration n k) : CNSet Γ cC (Y Γ cC ω ω' z) := by
  have f i : emptyingALeaf_aux_support Γ cC (forward Γ (ω.h i) (a cC)) 1 :=
    emptyingALeaf_aux_basic ⟨_,_,emptyingALeaf_aux_rad cC Γ (ω.h i),Or.inr rfl⟩
  have b i : emptyingALeaf_aux_support Γ cC (backward Γ (ω'.h i) (a cC)) 1 :=
    emptyingALeaf_aux_basic ⟨_,_,emptyingALeaf_aux_rad cC Γ (ω'.h i),Or.inl rfl⟩
  have ball := emptyingALeaf_aux_mesh (Or.inr (oneStep_aux_ball P ω E z choice))
  let J := I Γ cC ω z
  have sub := emptyingALeaf_aux_binary (W := B Γ cC ω z ∩ J.biUnion (fun i ↦ forward Γ (ω.h i) (a cC)))
    ball (emptyingALeaf_aux_union J _ f) (fun _ _ a b ↦ by simp only [mem_inter,a,b])
  obtain ⟨l,len,b',h⟩ := emptyingALeaf_aux_binary (W := Y Γ cC ω ω' z) sub
    (emptyingALeaf_aux_union J _ b) (fun _ _ a b ↦ by unfold J at *; simp only [Y,mem_inter,a,b])
  refine ⟨l,?_,b',(emptyingALeaf_aux_comb ..).mpr h⟩
  have hk : k ≤ 4*cK cC := (Nat.le_add_right ..).trans (goodBalls_aux_size P).1
  unfold cN
  nlinarith [goodBalls_aux_K cC]

private theorem emptyingALeaf_aux_init (P : Portions Γ cC k) :
    let E := emitted (first P).events
    (initial P).Valid Γ cC ∧ Invariant P (initial P) E ∧ ∀ x, P.Vertex x → x ∉ E := by
  have v : (initial P).Valid Γ cC := fun i ↦
    ⟨(goodBalls_aux_mult cC (P.path i).start).1,⟨(goodBalls_aux_a cC).1.le,le_rfl⟩,Or.inl rfl⟩
  have cost (i) : ψ Γ cC (P.path i).toWalk.verts ≤ a cC := by
    have eq {x l y} (h : Follows Γ.D x l y) :
        ψ Γ cC (x :: l.map Γ.D.head) =
        (l.map fun e ↦ ρ Γ cC (Γ.D.tail e) (Γ.D.head e)).sum := by
      induction l generalizing x with
      | nil => rfl
      | cons e l ih =>
        obtain ⟨rfl,h⟩ := h
        exact congrArg (ρ Γ cC (Γ.D.tail e) (Γ.D.head e) + ·) (ih h)
    rw [Walk.verts,eq (P.path i).follows]
    exact goodBalls_aux_cost P i
  have e : emitted (first P).events = P.leaf.T \ A P (initial P) :=
    oneStep_aux_events _ (by simp [first])
  have none (x) (hx : P.Vertex x) : x ∉ emitted (first P).events := by
    obtain ⟨i,hi⟩ := hx
    rw [e]
    intro h
    apply (mem_sdiff.mp h).2
    exact (oneStep_aux_A v).mpr ⟨(mem_sdiff.mp h).1,⟨i,mem_univ _,
      (oneStep_aux_mem Γ cC (x := (P.path i).start) rfl hi).trans (cost i)⟩,by simp [initial]⟩
  refine ⟨v,⟨by rw [e]; exact sdiff_subset ..,?_,?_⟩,none⟩
  · rw [e]
    ext x
    have h (hx : x ∈ A P (initial P)) := ((oneStep_aux_A v).mp hx).1
    simp only [mem_sdiff]; tauto
  · intro i
    have h := oneStep_aux_prefix (S := emitted (first P).events) (List.nil_append
      (P.path i).toWalk.verts) (by simp) (fun x hx ↦ none x ⟨i,hx⟩)
    dsimp only [remaining]
    rw [h.1,h.2,ite_eq_left (show i ∈ (initial P).active from mem_univ _)]
    exact ⟨rfl,rfl,cost i⟩

private theorem emptyingALeaf_aux_run {P : Portions Γ cC k} {moves ω E}
    (run : Run P moves ω E) :
    ω.Valid Γ cC ∧ Invariant P ω E ∧ moves.length + (A P ω).card ≤ n ∧
    emitted ((first P :: moves).flatMap Move.events) = E := by
  induction run with
  | start =>
    obtain ⟨v,h,_⟩ := emptyingALeaf_aux_init P
    exact ⟨v,h,by simpa using (A P (initial P)).card_le_univ,by simp⟩
  | @advance moves ω E z _ choice ih =>
    obtain ⟨⟨shrink,diff,_⟩,⟨_,hq,_⟩,_,v,inv⟩ := oneStep P ω E ih.1 ih.2.1 z choice
    have lt := card_lt_card (show A P (update P ω E z) ⊂ A P ω from
      ⟨shrink,fun h ↦ (mem_sdiff.mp (diff hq)).2 (h (mem_sdiff.mp (diff hq)).1)⟩)
    refine ⟨v,inv,?_,?_⟩
    · have := ih.2.2.1
      simp; omega
    · rw [← List.cons_append,List.flatMap_append,← ih.2.2.2]
      ext x
      simp only [oneStep_aux_emitted,List.mem_append,List.flatMap_singleton,mem_union]
      grind

private theorem emptyingALeaf_aux_choose {P : Portions Γ cC k} {moves ω E}
    (run : Run P moves ω E) (ha : ω.active.Nonempty) : ∃ z, Selected P ω E z := by
  obtain ⟨v,inv,_⟩ := emptyingALeaf_aux_run run
  choose! s good _ using goodBalls P ω E v inv ha
  let z := Choice.mk s ha.choose
  obtain ⟨j,hj,big⟩ := ω.active.exists_max_image (fun i ↦ (M Γ cC ω z i).card) ha
  exact ⟨⟨s,j⟩,good,hj,fun i hi sub ↦ (eq_of_subset_of_card_le sub (big i hi)).symm⟩

private theorem emptyingALeaf_aux_done {P : Portions Γ cC k} {moves ω E}
    (run : Run P moves ω E) (h : ω.active = ∅) : E = P.leaf.T ∧ A P ω = ∅ := by
  have a : A P ω = ∅ := by simp [A,h]
  obtain ⟨_,⟨sub,eq,_⟩,_⟩ := emptyingALeaf_aux_run run
  exact ⟨Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp (eq.trans a)),a⟩

private theorem emptyingALeaf_aux_cross (P : Portions Γ cC k) (S : Finset (Fin n)) (i)
    (h : ((P.path i).toWalk.verts.filter fun x ↦ decide (x ∈ S)) ++ remaining P S i =
      (P.path i).toWalk.verts) :
    crossings Γ (P.path i).arcs S ≤ 1 := by
  let R := fun x y : Fin n ↦ y ∈ S → x ∈ S
  have pair : (P.path i).toWalk.verts.Pairwise R := by
    rw [← h,List.pairwise_append]
    refine ⟨List.pairwise_of_forall_mem_list ?_,List.pairwise_of_forall_mem_list ?_,?_⟩
    · exact fun _ hx _ _ _ ↦ of_decide_eq_true (List.mem_filter.mp hx).2
    · exact fun _ _ _ hy a ↦ (of_decide_eq_true (List.mem_filter.mp hy).2 a).elim
    · exact fun _ hx _ _ _ ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  have walk {x y l} (hw : Follows Γ.D x l y) (hp : (x :: l.map Γ.D.head).Pairwise R) :
      crossings Γ l S ≤ if x ∈ S then 1 else 0 := by
    induction l generalizing x with
    | nil => simp [crossings]
    | cons e l ih =>
      obtain ⟨rfl,hw⟩ := hw
      obtain ⟨f,hp⟩ := List.pairwise_cons.mp hp
      have le := ih hw hp
      have f' : Γ.D.head e ∈ S → Γ.D.tail e ∈ S := f _ (by simp)
      by_cases ht : Γ.D.tail e ∈ S <;> by_cases hh : Γ.D.head e ∈ S <;>
        simp [crossings,Crosses,Enters,ht,hh] at le ⊢ <;> grind
  exact (walk (P.path i).follows pair).trans (by split <;> simp)

private theorem emptyingALeaf_aux_few (P : Portions Γ cC k) {ω E}
    (inv : Invariant P ω E) {S : Finset (Fin n)}
    (same : ∀ x, P.Vertex x → (x ∈ S ↔ x ∈ E)) :
    crossings Γ (P.fragments.flatMap fun F ↦ F.arcs) S ≤ 5 * cK cC := by
  have each (i) := emptyingALeaf_aux_cross P S i (by
    have eq (x) (hx : x ∈ (P.path i).toWalk.verts) := same x ⟨i,hx⟩
    unfold remaining
    rw [List.filter_congr (show ∀ x ∈ (P.path i).toWalk.verts, decide (x ∈ S) =
        decide (x ∈ E) from fun x hx ↦ by simp [eq x hx]),
      List.filter_congr (show ∀ x ∈ (P.path i).toWalk.verts, decide (x ∉ S) =
        decide (x ∉ E) from fun x hx ↦ by simp [eq x hx])]
    exact (inv.2.2 i).1)
  let l := P.fragments.flatMap fun F ↦ F.arcs
  let small := fun e ↦ decide (Γ.ℓ e ≤ a cC/2)
  let hit := fun e ↦ decide (Crosses Γ S e)
  obtain ⟨num,_,perm⟩ := goodBalls_aux_size P
  have light : ((l.filter small).filter hit).length ≤ k := by
    rw [← (perm.filter hit).length_eq,List.filter_flatten,List.length_flatten,
      List.map_ofFn,List.map_ofFn,List.sum_ofFn]
    simpa [crossings,hit] using sum_le_sum (s := univ) fun i _ ↦ each i
  have le := leavesOfTheTree_aux_filter l (fun e ↦ decide (a cC/2 < Γ.ℓ e))
    (fun e ↦ hit e && small e) hit (by intro e h; simp [h,small]; grind)
  rw [← List.filter_filter] at le
  change (l.filter hit).length ≤ _
  unfold l at *
  omega

private theorem emptyingALeaf_aux_move {later : Finset (Fin n)} {R : Move n} {suffix}
    (hs : CNSet Γ cC (R.S ∪ later)) (ht : CNSet Γ cC (R.S' ∪ later))
    (hy : CNSet Γ cC R.Y) (dis : Disjoint later R.S) (lt : R.S' ⊂ R.S)
    (eq : R.piece = (R.S \ R.S') ∩ R.Y) (center : R.piece = ∅ ∨ Center Γ R.piece R.c)
    (rest : ScheduleSegment Γ cC later (R.S' ∪ later) suffix) :
    ScheduleSegment Γ cC later (R.S ∪ later) (R :: suffix) := by
  have diff : (R.S ∪ later) \ (R.S' ∪ later) = R.S \ R.S' := by
    ext x
    have h := fun h : x ∈ R.S ↦ disjoint_left.mp dis.symm h
    simp only [mem_union,mem_sdiff]; tauto
  have eq' : R.piece = ((R.S ∪ later) \ (R.S' ∪ later)) ∩ R.Y := by rw [diff,eq]
  have lt' : R.S' ∪ later ⊂ R.S ∪ later := by
    refine ⟨union_subset_union lt.1 (Subset.refl _),fun h ↦ lt.2 ?_⟩
    exact fun x hx ↦ (mem_union.mp (h (mem_union_left _ hx))).resolve_right
      (disjoint_left.mp dis.symm hx)
  rw [ScheduleSegment]
  refine ⟨rfl,⟨hs,ht,lt',hy,?_⟩,eq',?_,rest⟩
  · rw [eq'] at center
    exact center
  · change _ = (emissions (((R.S ∪ later) \ (R.S' ∪ later)) ∩ R.Y) R.c
      ((R.S ∪ later) \ ((R.S' ∪ later) ∪ (((R.S ∪ later) \ (R.S' ∪ later)) ∩ R.Y)))).map _
    rw [← eq',← sdiff_sdiff_left,diff,sdiff_sdiff_left]
    rfl

/-- Keep an arbitrary continuation at the end so that a step can be prepended
to it when inducting backwards over the run. -/
private theorem emptyingALeaf_aux_schedule {P : Portions Γ cC k} {moves ω E}
    (run : Run P moves ω E) (later) (dis : Disjoint later P.leaf.T)
    (hc : Combination P.leaf.balls later) (suffix)
    (tail : ScheduleSegment Γ cC later (A P ω ∪ later) suffix) :
    ScheduleSegment Γ cC later (P.leaf.T ∪ later) (schedule P moves ++ suffix) := by
  induction run generalizing suffix with
  | start =>
    unfold schedule
    split
    · rename_i h
      rw [h]
      exact tail
    · rename_i h
      have hs : CNSet Γ cC (P.leaf.T ∪ later) := by
        simpa using emptyingALeaf_aux_aug P later hc (S := univ) (d := 0)
          ⟨[],by simp,by simp,by simp⟩ (by simp [cN])
      have ss : A P (initial P) ⊆ P.leaf.T := fun _ h ↦ (mem_inter.mp (mem_sdiff.mp h).1).1
      exact emptyingALeaf_aux_move (R := first P) hs
        (emptyingALeaf_aux_cn P later hc (emptyingALeaf_aux_init P).1)
        ⟨[],by simp,by simp,fun _ ↦ false,by simp [first]⟩ dis
        ⟨ss,fun s ↦ h (Subset.antisymm s ss)⟩ (by simp [first]) (Or.inl rfl) tail
  | @advance moves ω E z run choice ih =>
    obtain ⟨v,inv,_⟩ := emptyingALeaf_aux_run run
    obtain ⟨⟨sub,diff,eq⟩,⟨_,hq,center⟩,_,v',_⟩ := oneStep P ω E v inv z choice
    have h : schedule P (moves ++ [step P ω E z]) ++ suffix =
        schedule P moves ++ (step P ω E z :: suffix) := by unfold schedule; split <;> simp
    rw [h]
    apply ih
    exact emptyingALeaf_aux_move (R := step P ω E z) (emptyingALeaf_aux_cn P later hc v)
      (emptyingALeaf_aux_cn P later hc v') (emptyingALeaf_aux_Y choice _)
      (dis.mono_right (show A P ω ⊆ P.leaf.T by rw [← inv.2.1]; exact sdiff_subset ..))
      ⟨sub,fun h ↦ (mem_sdiff.mp (diff hq)).2 (h (mem_sdiff.mp (diff hq)).1)⟩
      eq (Or.inr center) tail

private theorem emptyingALeaf_aux_every {P : Portions Γ cC k} {moves ω E}
    (run : Run P moves ω E) : FewFragmentCrossings P moves := by
  induction run with
  | start =>
    intro pieces hp
    obtain ⟨_,inv,_⟩ := emptyingALeaf_aux_init P
    apply emptyingALeaf_aux_few P inv
    intro x hx
    have no := (emptyingALeaf_aux_init P).2.2 x hx
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hp
    refine ⟨fun h ↦ ?_,fun h ↦ (no h).elim⟩
    obtain ⟨S,hs,hx⟩ := (oneStep_aux_emitted ..).mp h
    exact (oneStep_aux_emitted ..).mpr ⟨S,hp.subset hs,hx⟩
  | @advance moves ω E z run choice ih =>
    intro pieces hp
    rw [← List.cons_append,List.flatMap_append,List.flatMap_singleton] at hp
    let old := (first P :: moves).flatMap Move.events
    let R := step P ω E z
    obtain ⟨v,inv,_,eq⟩ := emptyingALeaf_aux_run run
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append old R.events) with h|h
    · exact ih pieces h
    obtain ⟨extra,he⟩ := h
    subst pieces
    cases extra with
    | nil => exact ih _ (by simp [old])
    | cons S rest =>
      obtain ⟨⟨_,diff,_⟩,⟨all,hq,_⟩,remain,_,inv'⟩ := oneStep P ω E v inv z choice
      have ne : R.piece ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,hq⟩
      have hS : S = R.piece := by
        obtain ⟨u,hu⟩ := hp
        rw [List.append_assoc] at hu
        have e : (S::rest) ++ u = R.events := List.append_cancel_left hu
        simpa [Move.events,emissions,ne] using congrArg List.head? e
      apply emptyingALeaf_aux_few P inv'
      intro x hx
      have mono : x ∈ emitted (old ++ S::rest) → x ∈ E ∪ emitted R.events := by
        intro h
        obtain ⟨U,hu,hx⟩ := (oneStep_aux_emitted ..).mp h
        rcases List.mem_append.mp (hp.subset hu) with hu|hu
        · rw [← eq]
          exact mem_union_left _ ((oneStep_aux_emitted ..).mpr ⟨U,hu,hx⟩)
        exact mem_union_right _ ((oneStep_aux_emitted ..).mpr ⟨U,hu,hx⟩)
      refine ⟨mono,fun h ↦ (oneStep_aux_emitted ..).mpr ?_⟩
      by_cases he : x ∈ E
      · rw [← eq] at he
        obtain ⟨U,hu,hx⟩ := (oneStep_aux_emitted ..).mp he
        exact ⟨U,List.mem_append_left _ hu,hx⟩
      have hc : x ∈ consumed P ω E z := by
        by_contra bad
        have h' := (mem_union.mp h).resolve_left he
        rw [oneStep_aux_events _ diff] at h'
        exact (mem_sdiff.mp h').2 (remain x hx he bad)
      exact ⟨S,List.mem_append_right _ List.mem_cons_self,hS.symm ▸ all hc⟩

/-- Lemma N.8 (Emptying a leaf). The process emits all of T in at most 4cK n steps.
The bound applies to every run, and a step is possible whenever a portion is active.
Adjoining any disjoint Boolean combination of the branch balls gives a schedule segment.
At every moment at most 5cK fragment occurrences have one end emitted. -/
theorem emptyingALeaf (P : Portions Γ cC k) :
    (∃ moves ω, Run P moves ω P.leaf.T ∧ ω.active = ∅) ∧
    ∀ moves ω E, Run P moves ω E →
      moves.length ≤ 4 * cK cC * n ∧
      (ω.active.Nonempty → ∃ z, Selected P ω E z) ∧
      (ω.active = ∅ → E = P.leaf.T ∧ ∀ later, Disjoint later P.leaf.T →
        Combination P.leaf.balls later →
        ScheduleSegment Γ cC later (P.leaf.T ∪ later) (schedule P moves)) ∧
      FewFragmentCrossings P moves := by
  let rec finish (moves ω E) (r : Run P moves ω E) :
      ∃ ms w, Run P ms w P.leaf.T ∧ w.active = ∅ := by
    by_cases a : ω.active = ∅
    · exact ⟨moves,ω,(emptyingALeaf_aux_done r a).1 ▸ r,a⟩
    obtain ⟨z,hz⟩ := emptyingALeaf_aux_choose r (nonempty_iff_ne_empty.mpr a)
    exact finish _ _ _ (r.advance hz)
  termination_by n - moves.length
  decreasing_by
    have := (emptyingALeaf_aux_run (r.advance hz)).2.2.1
    simp at this ⊢
    omega
  refine ⟨finish _ _ _ .start,fun moves ω E r ↦ ⟨?_,emptyingALeaf_aux_choose r,?_,
    emptyingALeaf_aux_every r⟩⟩
  · have h := (emptyingALeaf_aux_run r).2.2.1
    exact le_trans (by omega : moves.length ≤ n) (Nat.le_mul_of_pos_left _
      (by have := goodBalls_aux_K cC; positivity))
  · intro ha
    obtain ⟨eq,empty⟩ := emptyingALeaf_aux_done r ha
    refine ⟨eq,fun later dis hc ↦ ?_⟩
    have tail : ScheduleSegment Γ cC later (A P ω ∪ later) [] := by
      rw [ScheduleSegment]
      exact ⟨by simp [empty],emptyingALeaf_aux_cn P later hc (emptyingALeaf_aux_run r).1⟩
    simpa using emptyingALeaf_aux_schedule r later dis hc [] tail

open Shared.Flow.Orders (Menu)
open GroupConstrainedIP
open private coverByPairsOfBalls_aux_shorten coverByPairsOfBalls_aux_distRun
  partitionSubroutine_aux_forget from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

/-! ## Enumerating the stages of the graph

Scaling by one plus the sum of the lengths puts every finite shortest distance
below one. The distance table can then use one for unreachable pairs. Every
nonempty ball has a furthest member, so distance breakpoints suffice even for
the listed mesh radii. -/

private def directedAcyclicGraph_aux_scale (Γ : Network Unit n m) := (∑ e, Γ.ℓ e) + 1

private theorem directedAcyclicGraph_aux_pos (Γ : Network Unit n m) :
    0 < directedAcyclicGraph_aux_scale Γ :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun e _ ↦ Γ.nonneg e) one_pos

private def directedAcyclicGraph_aux_scaled (Γ : Network Unit n m) : Network Unit n m :=
  ⟨Γ.D,Γ.loopless,fun e ↦ Γ.ℓ e / directedAcyclicGraph_aux_scale Γ,
    fun e ↦ div_nonneg (Γ.nonneg e) (directedAcyclicGraph_aux_pos Γ).le⟩

private abbrev directedAcyclicGraph_aux_metric (Γ : Network Unit n m) :=
  δ (directedAcyclicGraph_aux_scaled Γ)

local notation "δₛ" => directedAcyclicGraph_aux_metric

private theorem directedAcyclicGraph_aux_distance (Γ : Network Unit n m) (x y : Fin n) :
    (δₛ Γ).dist x y ≤ 1 ∧ ∀ r : ℚ, d Γ x y ≤ ↑r ↔
      (δₛ Γ).dist x y < 1 ∧ (δₛ Γ).dist x y * directedAcyclicGraph_aux_scale Γ ≤ r := by
  let H := directedAcyclicGraph_aux_scaled Γ
  let q := directedAcyclicGraph_aux_scale Γ
  have pos := directedAcyclicGraph_aux_pos Γ
  have scale (l : List (Fin m)) : (l.map H.ℓ).sum = (l.map Γ.ℓ).sum / q := by
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.map_cons,List.sum_cons,ih,add_div]; rfl
  have le (l : List (Fin m)) (h : Follows Γ.D x l y) :
      (δₛ Γ).dist x y * q ≤ (l.map Γ.ℓ).sum :=
    (le_div_iff₀ pos).mp ((distance_le H.D H.ℓ H.nonneg x y (l := l) h).trans_eq (scale l))
  refine ⟨Shared.Flow.Orders.distance_cap H.D H.ℓ H.nonneg _ _,fun r ↦ ⟨?_,?_⟩⟩
  · unfold d
    dsimp only
    split
    · rename_i h
      obtain ⟨W,rfl,rfl,eq⟩ := h.choose_spec.1
      rw [WithTop.coe_le_coe,← eq]
      intro hr
      refine ⟨?_,(le _ W.follows).trans hr⟩
      obtain ⟨l,hl,nd,_⟩ := coverByPairsOfBalls_aux_shorten (d := Γ.ℓ) Γ.nonneg W.follows
      have b : (l.map Γ.ℓ).sum ≤ ∑ e, Γ.ℓ e := by
        rw [← List.sum_toFinset Γ.ℓ nd.of_map]
        exact sum_le_univ_sum_of_nonneg Γ.nonneg
      apply (mul_lt_mul_iff_left₀ pos).mp
      rw [one_mul]
      exact ((le _ hl).trans b).trans_lt (lt_add_one _)
    simp
  · rintro ⟨lt,b⟩
    obtain ⟨P,hx,hy,hp,_⟩ := route H.D H.ℓ H.nonneg x y lt
    rw [scale] at hp
    have least : IsLeast {s : ℚ | ∃ W : Walk Γ.D, W.start = x ∧ W.finish = y ∧
        (W.arcs.map Γ.ℓ).sum = s} ((δₛ Γ).dist x y * q) := by
      refine ⟨⟨P,hx,hy,le_antisymm ((div_le_iff₀ pos).mp hp) ?_⟩,?_⟩
      · exact le _ (hx ▸ hy ▸ P.follows)
      rintro _ ⟨W,hs,hf,rfl⟩
      exact le _ (hs ▸ hf ▸ W.follows)
    unfold d
    dsimp only
    split
    · rename_i h
      rw [h.choose_spec.unique least,WithTop.coe_le_coe]
      exact b
    rename_i h
    exact (h ⟨_,least⟩).elim

private def directedAcyclicGraph_aux_balls (Γ : Network Unit n m) :=
  [∅,univ] ++ List.ofFn (Menu.disks (δₛ Γ) false).get ++ List.ofFn (Menu.disks (δₛ Γ) true).get

private theorem directedAcyclicGraph_aux_disk (Γ : Network Unit n m) (b : Bool) (x y : Fin n) :
    let r := if b then (δₛ Γ).dist x y else (δₛ Γ).dist y x
    let W := Shared.Flow.Orders.ball (δₛ Γ) b x r
    W = univ ∨ BasicBall Γ cC W := by
  let f z := if b then (δₛ Γ).dist x z else (δₛ Γ).dist z x
  let g z := if b then d Γ x z else d Γ z x
  have metric z : f z ≤ 1 ∧ ∀ r : ℚ, g z ≤ ↑r ↔ f z < 1 ∧
      f z * directedAcyclicGraph_aux_scale Γ ≤ r := by
    cases b
    · exact directedAcyclicGraph_aux_distance Γ z x
    exact directedAcyclicGraph_aux_distance Γ x z
  by_cases h : f y < 1
  · right
    let r := f y * directedAcyclicGraph_aux_scale Γ
    have eq : g y = ↑r := by
      have le := ((metric y).2 r).mpr ⟨h,le_rfl⟩
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top le)
      have low := ((metric y).2 s).mp hs.ge
      exact le_antisymm le (hs ▸ WithTop.coe_le_coe.mpr low.2)
    have mem (z) : g z ≤ ↑r ↔ f z ≤ f y := by
      rw [(metric z).2,mul_le_mul_iff_left₀ (directedAcyclicGraph_aux_pos Γ)]
      exact and_iff_right_of_imp (fun h' ↦ h'.trans_lt h)
    refine ⟨x,r,Or.inr (Or.inl ?_),?_⟩
    · cases b
      · exact ⟨y,x,eq⟩
      exact ⟨x,y,eq⟩
    cases b
    · left; ext z; simpa [Shared.Flow.Orders.ball,backward,f,g] using (mem z).symm
    right; ext z; simpa [Shared.Flow.Orders.ball,forward,f,g] using (mem z).symm
  left
  exact eq_univ_of_forall fun z ↦ mem_filter.mpr
    ⟨mem_univ _,(metric z).1.trans (le_of_not_gt h)⟩

private theorem directedAcyclicGraph_aux_sound {U}
    (h : U ∈ directedAcyclicGraph_aux_balls Γ) : U = ∅ ∨ U = univ ∨ BasicBall Γ cC U := by
  simp only [directedAcyclicGraph_aux_balls,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_ofFn] at h
  rcases h with ((h|h)|⟨i,rfl⟩)|⟨i,rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (directedAcyclicGraph_aux_disk Γ false
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  exact .inr (directedAcyclicGraph_aux_disk Γ true
    (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

private theorem directedAcyclicGraph_aux_complete {U}
    (h : BasicBall Γ cC U) : U ∈ directedAcyclicGraph_aux_balls Γ := by
  obtain ⟨x,r,_,h⟩ := h
  have both (b : Bool) (e : U = if b then forward Γ x r else backward Γ x r) :
      U ∈ directedAcyclicGraph_aux_balls Γ := by
    let f z := if b then (δₛ Γ).dist x z else (δₛ Γ).dist z x
    have mem (z) : z ∈ U ↔ f z < 1 ∧ f z * directedAcyclicGraph_aux_scale Γ ≤ r := by
      rw [e]
      cases b <;> simp [forward,backward,f,(directedAcyclicGraph_aux_distance Γ _ _).2]
    by_cases ne : U.Nonempty
    · obtain ⟨y,hy,max⟩ := exists_max_image U f ne
      have eq : U = Shared.Flow.Orders.ball (δₛ Γ) b x (f y) := by
        ext z
        refine ⟨fun hz ↦ mem_filter.mpr ⟨mem_univ _,max z hz⟩,fun hz ↦ ?_⟩
        have le : f z ≤ f y := (mem_filter.mp hz).2
        obtain ⟨lt,hr⟩ := (mem y).mp hy
        exact (mem z).mpr ⟨le.trans_lt lt,
          (mul_le_mul_of_nonneg_right le (directedAcyclicGraph_aux_pos Γ).le).trans hr⟩
      have has : (Menu.disks (δₛ Γ) b).has U := by rw [eq]; exact Menu.has_grid _ x y
      obtain ⟨i,hi⟩ := has
      cases b
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,hi⟩))
      exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,hi⟩)
    simp [directedAcyclicGraph_aux_balls,not_nonempty_iff_eq_empty.mp ne]
  exact h.elim (both false) (both true)

private def directedAcyclicGraph_aux_tuples {α : Type} (l : List α) :
    (d : ℕ) → List (Fin d → α)
  | 0 => [Fin.elim0]
  | d+1 => (l ×ˢ directedAcyclicGraph_aux_tuples l d).map fun p ↦ Fin.cons p.1 p.2

private theorem directedAcyclicGraph_aux_tuple_mem {α : Type} (l : List α) {d} (p : Fin d → α) :
    p ∈ directedAcyclicGraph_aux_tuples l d ↔ ∀ i, p i ∈ l := by
  induction d with
  | zero => simp [directedAcyclicGraph_aux_tuples,Subsingleton.elim p Fin.elim0]
  | succ d ih =>
    rw [directedAcyclicGraph_aux_tuples]
    constructor
    · intro h
      obtain ⟨⟨x,q⟩,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁,h₂⟩ := List.mem_product.mp hm
      intro i
      cases i using Fin.cases with
      | zero => simpa using h₁
      | succ j => simpa using (ih q).mp h₂ j
    intro h
    exact List.mem_map.mpr ⟨(p 0,fun i ↦ p i.succ),List.mem_product.mpr
      ⟨h _,(ih _).mpr fun i ↦ h _⟩,by funext i; cases i using Fin.cases <;> simp⟩

private def directedAcyclicGraph_aux_apply {d : ℕ} (χ : (Fin d → Bool) → Bool)
    (p : Fin d → Finset (Fin n)) :=
  univ.filter fun x ↦ χ (fun i ↦ decide (x ∈ p i)) = true

private def directedAcyclicGraph_aux_enumerate (Γ : Network Unit n m) {d : ℕ}
    (fs : List ((Fin d → Bool) → Bool)) :=
  fs.flatMap fun χ ↦ (directedAcyclicGraph_aux_tuples (directedAcyclicGraph_aux_balls Γ) d).map
    (directedAcyclicGraph_aux_apply χ)

private def directedAcyclicGraph_aux_main (Γ : Network Unit n m) (cC : ℕ+) :=
  (directedAcyclicGraph_aux_enumerate Γ (d := cN cC) univ.toList).dedup

private theorem directedAcyclicGraph_aux_main_mem (S : Finset (Fin n)) :
    S ∈ directedAcyclicGraph_aux_main Γ cC ↔ CNSet Γ cC S := by
  simp only [directedAcyclicGraph_aux_main,List.mem_dedup,directedAcyclicGraph_aux_enumerate,
    List.mem_flatMap,mem_toList,mem_univ,true_and,List.mem_map,directedAcyclicGraph_aux_tuple_mem]
  constructor
  · rintro ⟨χ,p,hp,rfl⟩
    let l := (List.ofFn p).filter (fun U ↦ decide (BasicBall Γ cC U))
    refine ⟨l,(List.length_filter_le ..).trans (by simp),fun U hu ↦
      of_decide_eq_true (List.mem_filter.mp hu).2,(emptyingALeaf_aux_comb ..).mpr ?_⟩
    intro x y hxy
    have eq : (fun i ↦ decide (x ∈ p i)) = (fun i ↦ decide (y ∈ p i)) := by
      funext i
      rcases directedAcyclicGraph_aux_sound (cC := cC) (hp i) with h|h|h
      · simp [h]
      · simp [h]
      simp [hxy _ (List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true h⟩)]
    simp only [directedAcyclicGraph_aux_apply,mem_filter,eq]
    simp
  · rintro ⟨l,len,b,comb⟩
    let p : Fin (cN cC) → Finset (Fin n) := fun i ↦ if h : i.val < l.length then l[i.val] else ∅
    let f (x : Fin n) (i) := decide (x ∈ p i)
    refine ⟨fun v ↦ decide (∃ x ∈ S, f x = v),p,?_,?_⟩
    · intro i
      dsimp only [p]
      split
      · exact directedAcyclicGraph_aux_complete (b _ (List.getElem_mem _))
      simp [directedAcyclicGraph_aux_balls]
    ext x
    simp only [directedAcyclicGraph_aux_apply,mem_filter,mem_univ,true_and,decide_eq_true_eq]
    refine ⟨?_,fun h ↦ ⟨x,h,rfl⟩⟩
    rintro ⟨y,hy,eq⟩
    apply ((emptyingALeaf_aux_comb ..).mp comb y x ?_).mp hy
    intro U hu
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    simpa [f,p,i.isLt] using congrFun eq (i.castLE len)

private def directedAcyclicGraph_aux_tupleCode :
    (d : ℕ) → (Fin d → Finset (Fin n)) → Value
  | 0,_ => .bit true
  | d+1,p => .pair (.mask (p 0)) (directedAcyclicGraph_aux_tupleCode d (fun i ↦ p i.succ))

section
variable {Ω : Type} {E : Env Ω} {N M' : Ω → ℕ} {H : ∀ i, Network Unit (N i) (M' i)}
  {l : ∀ i, List (Finset (Fin (N i)))}

private theorem directedAcyclicGraph_aux_tuplesSP (d : ℕ)
    (h : SP E (fun i ↦ .list .mask (l i))) :
    SP E (fun i ↦ .list (directedAcyclicGraph_aux_tupleCode d)
      (directedAcyclicGraph_aux_tuples (l i) d)) := by
  induction d with
  | zero =>
    exact (Run.yes E).singleton (e := fun _ ↦ directedAcyclicGraph_aux_tupleCode 0)
      (a := fun _ ↦ Fin.elim0)
  | succ d ih =>
    simp only [directedAcyclicGraph_aux_tuples,Value.list_map]
    refine (h.product ih).congr fun i ↦ ?_
    congr 1

private theorem directedAcyclicGraph_aux_test (d : ℕ) (χ : (Fin d → Bool) → Bool)
    {p : ∀ i, Fin d → Finset (Fin (N i))} {x : ∀ i, Fin (N i)}
    (hp : SP E (fun i ↦ directedAcyclicGraph_aux_tupleCode d (p i)))
    (hx : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .bit (χ (fun j ↦ decide (x i ∈ p i j)))) := by
  induction d with
  | zero =>
    have he (i) : (fun j ↦ decide (x i ∈ p i j)) = Fin.elim0 := Subsingleton.elim ..
    simp only [he]
    cases χ Fin.elim0
    · exact Run.no E
    exact Run.yes E
  | succ d ih =>
    simp only [directedAcyclicGraph_aux_tupleCode] at hp
    let q := fun i (j : Fin d) ↦ p i j.succ
    have ht (b : Bool) := ih (fun v ↦ χ (Fin.cons b v)) (p := q) hp.snd
    refine ((hp.fst.mem hx).ite (ht true) (ht false)).congr fun i ↦ ?_
    split <;> congr 2 <;> funext j <;> cases j using Fin.cases <;> simp_all only
      [Fin.cons_zero,Fin.cons_succ,q,decide_true,decide_false]

private theorem directedAcyclicGraph_aux_enumSP {d} (fs : List ((Fin d → Bool) → Bool))
    (hn : SP E (fun i ↦ .idx (N i))) (h : SP E (fun i ↦ .list .mask (directedAcyclicGraph_aux_balls (H i)))) :
    SP E (fun i ↦ .list .mask (directedAcyclicGraph_aux_enumerate (H i) fs)) := by
  induction fs with
  | nil => exact Run.nil E _
  | cons χ fs ih =>
    simp only [directedAcyclicGraph_aux_enumerate,List.flatMap_cons]
    refine Run.append (P := fun _ _ ↦ True) ?_ ih
    refine (directedAcyclicGraph_aux_tuplesSP d h).listMap ?_
    intro D a hp
    refine (hn.pull a).mask ?_
    intro F b hx
    exact (directedAcyclicGraph_aux_test d χ (hp.pull b) hx).holds.iff fun _ ↦ by
      simp [directedAcyclicGraph_aux_apply]

private theorem directedAcyclicGraph_aux_dedup (hn : SP E (fun i ↦ .idx (N i)))
    (h : SP E (fun i ↦ .list .mask (l i))) : SP E (fun i ↦ .list .mask (l i).dedup) := by
  refine h.scan (g := fun _ xs ↦ .list .mask xs.dedup) (Run.nil E _) ⟨?_,?_⟩ ?_
  · have len := h.len.idx_time
    have count := hn.idx_time
    refine (((len.mul ((count.add count).add (.const 1))).add len).add
      (.const 1) |>.pull Sigma.fst).mono fun i ↦ ?_
    refine (Value.list_words (enc := Value.mask) (w := N i.1+N i.1+1)
      (fun _ _ ↦ by simp)).trans ?_
    have le := (List.dedup_sublist (l := (l i.1).drop ((l i.1).length - i.2.val))).length_le
    simp only [List.length_drop] at le
    gcongr <;> omega
  · exact (Small.const 0).mono fun _ ↦ Value.list_width fun _ _ ↦ by simp
  intro D _ a xs ha hs
  have test : SP D (fun i ↦ .bit (decide (a i ∈ xs i))) := by
    have ex := hs.len.any (R := fun i j ↦ a i = (xs i).dedup.get j) (by
      intro F b hj
      have y := (hs.pull b).listGet (i := fun i ↦ i.2) hj
      exact (((ha.pull b).subset y).conj (y.subset (ha.pull b))).iff fun _ ↦
        Subset.antisymm_iff.symm)
    exact ex.iff fun i ↦ by
      rw [← List.mem_dedup (l := xs i),List.mem_iff_get]
      exact exists_congr fun _ ↦ eq_comm
  refine (test.ite hs ((ha.singleton (e := fun _ ↦ Value.mask)).append hs)).congr fun i ↦ ?_
  dsimp only
  rw [List.dedup_cons]
  split <;> rfl

end

section
variable {Ω : Type} {E : Env Ω} {N M' : Ω → ℕ} {H : ∀ i, Network Unit (N i) (M' i)}

private theorem directedAcyclicGraph_aux_table (hn : SP E (fun i ↦ .idx (N i)))
    (arcs : SP E (fun i ↦ .vec (M' i) fun e ↦ .endpoints ((H i).D.tail e,(H i).D.head e)))
    (hw : SP E (fun i ↦ .rats (H i).ℓ)) :
    SP E (fun i ↦ Menu.distances (δ (H i))) := by
  refine hn.vec fun _ l u ↦ (hn.pull l).vec fun _ r v ↦ ?_
  have dst := coverByPairsOfBalls_aux_distRun
    (D := fun i : Steps (fun i : Steps N ↦ N i.1) ↦ partitionSubroutine_aux_forget (H i.1.1).D)
    (v := fun i ↦ i.2) (hn.pull (r.trans l)) (arcs.pull (r.trans l))
    (hw.pull (r.trans l)) (fun i ↦ (H i.1.1).nonneg) v
  exact dst.entry (j := fun i ↦ i.1.2) (u.pull r)

private theorem directedAcyclicGraph_aux_mainSP (cC : ℕ+) (hn : SP E (fun i ↦ .idx (N i)))
    (arcs : SP E (fun i ↦ .vec (M' i) fun e ↦ .endpoints ((H i).D.tail e,(H i).D.head e)))
    (hw : SP E (fun i ↦ .rats (H i).ℓ)) :
    SP E (fun i ↦ .list .mask (directedAcyclicGraph_aux_main (H i) cC)) := by
  have sc : SP E (fun i ↦ .rat (directedAcyclicGraph_aux_scale (H i))) :=
    hw.sumQArray.addQ (Run.oneQ E)
  have scaled : SP E (fun i ↦ .rats (directedAcyclicGraph_aux_scaled (H i)).ℓ) :=
    by
      refine hw.len.vec fun _ r x ↦ ?_
      have he := (hw.pull r).entry (j := fun i : Steps M' ↦ i.2) x
      exact he.divQ (sc.pull r) (fun i ↦ (directedAcyclicGraph_aux_pos _).ne')
  have data := directedAcyclicGraph_aux_table (H := fun i ↦ directedAcyclicGraph_aux_scaled (H i))
    hn arcs scaled
  have disks (b : Bool) : SP E (fun i ↦ .list .mask (List.ofFn (Menu.disks (δₛ (H i)) b).get)) := by
    refine (Menu.diskCode b data).congr fun i ↦ Value.vec_eq List.length_ofFn.symm ?_
    intro j k eq
    simp
    congr 2
    exact Fin.ext eq
  have constants : SP E (fun i ↦ .list .mask ([∅,univ] : List (Finset (Fin (N i))))) :=
    (hn.empty.singleton (e := fun _ ↦ Value.mask)).append (hn.univ.singleton (e := fun _ ↦ Value.mask))
  exact directedAcyclicGraph_aux_dedup hn (directedAcyclicGraph_aux_enumSP (H := H) _ hn
    ((constants.append (disks false)).append (disks true)))

private theorem directedAcyclicGraph_aux_filter {α : Ω → Type} {x : ∀ i, List (α i)}
    {enc : ∀ i, α i → Value} {p : ∀ i, α i → Bool}
    (hx : SP E (fun i ↦ .list (enc i) (x i)))
    (test : ∀ D : Env (Scan x), Lift D E Sigma.fst →
      SP D (fun i ↦ enc i.1 ((x i.1).get i.2)) →
      SP D (fun i ↦ .bit (p i.1 ((x i.1).get i.2)))) :
    SP E (fun i ↦ .list (enc i) ((x i).filter (p i))) := by
  let f := fun i a ↦ if p i a then [a] else []
  have h (i) (l) : List.flatMap (f i) l = l.filter (p i) := by
    induction l with
    | nil => rfl
    | cons a l ih => cases hp : p i a <;> simp [ih,hp,f]
  refine (hx.flatList (f := f) (enc := enc) ?_).congr fun i ↦ by rw [h]
  intro D r hv
  exact ((test D r hv).holds.ite (hv.singleton (e := fun i : Scan x ↦ enc i.1))
    (Run.nil D (fun i ↦ enc i.1))).congr fun i ↦ by unfold f; split <;> rfl

private theorem directedAcyclicGraph_aux_diff {U V : ∀ i, Finset (Fin (N i))}
    (a : SP E (fun i ↦ .mask (U i))) (b : SP E (fun i ↦ .mask (V i))) :
    SP E (fun i ↦ .mask (U i \ V i)) :=
  a.len.mask fun _ r j ↦ (((a.pull r).mem j).conj ((b.pull r).mem j).neg).iff fun _ ↦ mem_sdiff.symm

end

private theorem directedAcyclicGraph_aux_fold (S : Finset (Fin n))
    (l : List (Finset (Fin n) × Fin n)) (x : Fin n) :
    x ∈ l.foldl (fun X p ↦ X \ p.1) S ↔ x ∈ S ∧ ∀ p ∈ l, x ∉ p.1 := by
  induction l generalizing S with
  | nil => simp
  | cons p l ih => simp [ih,and_assoc]

private theorem directedAcyclicGraph_aux_decrease (S : Finset (Fin n))
    (l : List (Finset (Fin n) × Fin n)) (sub : ∀ p ∈ l, p.1.Nonempty ∧ p.1 ⊆ S)
    (dis : l.Pairwise (fun p q ↦ Disjoint p.1 q.1)) :
    let L := l.scanl (fun X p ↦ X \ p.1) S
    L.Pairwise (fun U V ↦ V ⊂ U) ∧ ∀ U ∈ L, U ⊆ S := by
  induction l generalizing S with
  | nil => simp
  | cons p l ih =>
    obtain ⟨ne,hp⟩ := sub p List.mem_cons_self
    obtain ⟨hd,dis⟩ := List.pairwise_cons.mp dis
    obtain ⟨pair,hsub⟩ := ih (S \ p.1) (by
      intro q hq
      obtain ⟨a,b⟩ := sub q (List.mem_cons_of_mem _ hq)
      exact ⟨a,fun x hx ↦ mem_sdiff.mpr ⟨b hx,disjoint_left.mp (hd q hq).symm hx⟩⟩) dis
    simp only [List.scanl_cons,List.pairwise_cons,List.forall_mem_cons]
    exact ⟨⟨fun U hu ↦ Finset.ssubset_of_subset_of_ssubset (hsub U hu)
      (sdiff_ssubset hp ne),pair⟩,Subset.refl _,fun U hu ↦ (hsub U hu).trans (sdiff_subset ..)⟩

private theorem directedAcyclicGraph_aux_valid (C : Chain n) (h : C.Admissible Γ cC) :
    C.Valid Γ := by
  let S := C.S \ (C.S' ∪ C.Q)
  let L := S.sort (· ≤ ·)
  have mem (p) : p ∈ C.pieces ↔ (C.Q ≠ ∅ ∧ p = (C.Q,C.c)) ∨
      ∃ x ∈ S, ({x},x) = p := by
    unfold Chain.pieces emissions
    split <;> simp [*,S]
  have sub (p) (hp : p ∈ C.pieces) : Center Γ p.1 p.2 ∧ p.1 ⊆ C.S \ C.S' := by
    rcases (mem p).mp hp with ⟨ne,rfl⟩|⟨x,hx,rfl⟩
    · exact ⟨h.2.2.2.2.resolve_left ne,inter_subset_left⟩
    refine ⟨⟨singleton_nonempty _,?_⟩,singleton_subset_iff.mpr ?_⟩
    · intro v hv
      obtain rfl : v = x := mem_singleton.mp hv
      constructor <;> apply (radiiWithFewCrossings_aux_le (by norm_num) _ _).mpr <;>
        rw [(δ Γ).self] <;> norm_num
    simpa [S] using (show x ∈ C.S ∧ x ∉ C.S' from by simp [S] at hx; tauto)
  refine ⟨?_,fun p hp ↦ (sub p hp).1,(directedAcyclicGraph_aux_decrease _ _
    (fun p hp ↦ ⟨(sub p hp).1.1,(sub p hp).2.trans (sdiff_subset ..)⟩) ?_).1⟩
  · rw [Chain.stages,List.getLast?_scanl]
    congr 1
    ext x
    rw [directedAcyclicGraph_aux_fold]
    constructor
    · rintro ⟨hx,none⟩
      by_contra out
      by_cases q : x ∈ C.Q
      · exact none _ ((mem _).mpr (.inl ⟨nonempty_iff_ne_empty.mp ⟨_,q⟩,rfl⟩)) q
      have a : x ∈ S := by simp [S,hx,out,q]
      exact none _ ((mem _).mpr (.inr ⟨x,a,rfl⟩)) (mem_singleton_self _)
    intro hx
    exact ⟨h.2.2.1.1 hx,fun p hp hh ↦ (mem_sdiff.mp ((sub p hp).2 hh)).2 hx⟩
  · have pair : (L.map fun x ↦ (({x} : Finset (Fin n)),x)).Pairwise
        (fun p q ↦ Disjoint p.1 q.1) := by
      rw [List.pairwise_map]
      exact (sort_nodup S (· ≤ ·)).imp (by intro u v h; simpa using h)
    unfold Chain.pieces emissions
    split
    · exact pair
    simp only [List.singleton_append,List.pairwise_cons,List.forall_mem_map]
    refine ⟨?_,pair⟩
    intro x hx
    have h := mem_sort (r := (· ≤ ·)) |>.mp hx
    simp at h
    simpa using h.2.2

/-- Membership in stage j can be computed by testing the first j emissions. -/
private theorem directedAcyclicGraph_aux_at (C : Chain n) (j : Fin C.stages.length) (x) :
    x ∈ C.stages.get j ↔ x ∈ C.S ∧
      ∀ i : Fin C.pieces.length, i.val < j.val → x ∉ (C.pieces.get i).1 := by
  unfold Chain.stages at j ⊢
  rw [List.get_eq_getElem,List.getElem_scanl,directedAcyclicGraph_aux_fold]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    apply h
    have he : i.val < (C.pieces.take j.val).length := by simp [hi]
    simpa using List.getElem_mem (l := C.pieces.take j.val) he
  intro h p hp
  obtain ⟨i,ei⟩ := List.mem_iff_get.mp hp
  have hi := i.isLt
  simp only [List.length_take,lt_min_iff] at hi
  rw [← ei,List.get_eq_getElem,List.getElem_take]
  exact h ⟨i.val,hi.2⟩ hi.1

private theorem directedAcyclicGraph_aux_sorted (S : Finset (Fin n)) :
    (List.finRange n).filter (fun x ↦ decide (x ∈ S)) = S.sort (· ≤ ·) := by
  rw [← Fin.sort_univ]
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
    ((pairwise_sort _ _).filter _) (pairwise_sort _ _)
  apply (List.perm_ext_iff_of_nodup ((sort_nodup _ _).filter _) (sort_nodup _ _)).mpr
  simp

private def directedAcyclicGraph_aux_raw (C : Chain n) : Value :=
  .pair (.pair (.mask C.S) (.mask C.S')) (.pair (.mask C.Y) (.idx C.c.val))

private def directedAcyclicGraph_aux_record (p : Finset (Fin n) × Fin n) : Value :=
  .pair (.mask p.1) (.idx p.2.val)

private def directedAcyclicGraph_aux_triples (l : List (Finset (Fin n))) :=
  ((l ×ˢ l) ×ˢ (l ×ˢ List.finRange n)).map fun p ↦
    (⟨p.1.1,p.1.2,p.2.1,p.2.2⟩ : Chain n)

private def directedAcyclicGraph_aux_eligible (Γ : Network Unit n m) (C : Chain n) : Bool :=
  decide (C.S' ⊂ C.S ∧ C.Q ⊆ Shared.Flow.Orders.near (δ Γ) C.c)

private def directedAcyclicGraph_aux_chains (Γ : Network Unit n m) (cC : ℕ+) :=
  (directedAcyclicGraph_aux_triples (directedAcyclicGraph_aux_main Γ cC)).filter
    (directedAcyclicGraph_aux_eligible Γ)

private theorem directedAcyclicGraph_aux_chains_mem (C : Chain n) :
    C ∈ directedAcyclicGraph_aux_chains Γ cC ↔ C.Admissible Γ cC := by
  have eq : C.Q ⊆ Shared.Flow.Orders.near (δ Γ) C.c ↔
      C.Q = ∅ ∨ Center Γ C.Q C.c := by
    by_cases h : C.Q = ∅
    · simp [h]
    rw [or_iff_right h,Center,and_iff_right (nonempty_iff_ne_empty.mpr h)]
    simp only [Finset.subset_iff,Shared.Flow.Orders.near,mem_filter,mem_univ,true_and,
      radiiWithFewCrossings_aux_le (by norm_num : (1:ℚ)/4 < 1)]
  have triples : C ∈ directedAcyclicGraph_aux_triples (directedAcyclicGraph_aux_main Γ cC) ↔
      CNSet Γ cC C.S ∧ CNSet Γ cC C.S' ∧ CNSet Γ cC C.Y := by
    constructor
    · intro h
      obtain ⟨⟨⟨s,t⟩,⟨y,c⟩⟩,hp,rfl⟩ := List.mem_map.mp h
      simpa [List.mem_product,directedAcyclicGraph_aux_main_mem,and_assoc] using hp
    rintro ⟨hs,ht,hy⟩
    exact List.mem_map.mpr ⟨((C.S,C.S'),C.Y,C.c),by
      simp [List.mem_product,directedAcyclicGraph_aux_main_mem,hs,ht,hy],rfl⟩
  rw [directedAcyclicGraph_aux_chains,List.mem_filter,triples,directedAcyclicGraph_aux_eligible,
    decide_eq_true_eq,eq,Chain.Admissible]
  tauto

section
variable {Ω : Type} {E : Env Ω} {N M' : Ω → ℕ} {H : ∀ i, Network Unit (N i) (M' i)}
  {C : ∀ i, Chain (N i)}

private theorem directedAcyclicGraph_aux_piecesSP
    (hc : SP E (fun i ↦ directedAcyclicGraph_aux_raw (C i))) :
    SP E (fun i ↦ .list directedAcyclicGraph_aux_record (C i).pieces) := by
  have q : SP E (fun i ↦ .mask (C i).Q) :=
    (directedAcyclicGraph_aux_diff hc.fst.fst hc.fst.snd).inter hc.snd.fst
  let S i := (C i).S \ ((C i).S' ∪ (C i).Q)
  have s : SP E (fun i ↦ .mask (S i)) :=
    directedAcyclicGraph_aux_diff hc.fst.fst (hc.fst.snd.union q)
  have sort : SP E (fun i ↦ .list (fun x ↦ .idx x.val) ((S i).sort (· ≤ ·))) := by
    refine (directedAcyclicGraph_aux_filter (p := fun i x ↦ decide (x ∈ S i)) s.len.finRange
      (fun _ r hx ↦ (s.pull r).mem hx)).congr fun i ↦ ?_
    rw [directedAcyclicGraph_aux_sorted]
  have head : SP E (fun i ↦ .list directedAcyclicGraph_aux_record
      (if (C i).Q = ∅ then [] else [((C i).Q,(C i).c)])) := by
    have test := (q.subset q.len.empty).iff (B := fun i ↦ (C i).Q = ∅) (by simp)
    have emit := (q.both hc.snd.snd).singleton (e := fun _ ↦ directedAcyclicGraph_aux_record)
      (a := fun i ↦ ((C i).Q,(C i).c))
    refine (test.ite (Run.nil E (fun i ↦ @directedAcyclicGraph_aux_record (N i))) emit).congr fun i ↦ ?_
    split <;> rfl
  refine head.append (Q := fun _ _ ↦ True) ?_
  refine sort.listMap ?_
  intro D r x
  have single := ((s.len.pull r).empty.insert x).both x
  exact single.congr fun _ ↦ by simp [directedAcyclicGraph_aux_record]

private theorem directedAcyclicGraph_aux_stagesSP
    (hc : SP E (fun i ↦ directedAcyclicGraph_aux_raw (C i))) :
    SP E (fun i ↦ .list .mask (C i).stages) := by
  have ps := directedAcyclicGraph_aux_piecesSP hc
  have count : SP E (fun i ↦ .idx (C i).stages.length) :=
    (ps.len.add (Run.one E)).congr fun i ↦ by simp [Chain.stages]
  refine count.vec fun D r j ↦ (hc.fst.fst.len.pull r).mask ?_
  intro F t x
  have test := (ps.len.pull (t.trans r)).all
    (R := fun i a ↦ a.val < i.1.2.val → i.2 ∉ ((C i.1.1).pieces.get a).1) (by
      intro G u a
      have pair := (ps.pull (u.trans (t.trans r))).listGet (i := fun i ↦ i.2) a
      exact (a.lt (j.pull (u.trans t))).imp (pair.fst.mem (x.pull u)).neg)
  exact (((hc.fst.fst.pull (t.trans r)).mem x).conj test).iff fun _ ↦
    (directedAcyclicGraph_aux_at ..).symm

private theorem directedAcyclicGraph_aux_outputSP
    (hc : SP E (fun i ↦ directedAcyclicGraph_aux_raw (C i))) :
    SP E (fun i ↦ (C i).output) :=
  hc.fst.both (hc.snd.both ((directedAcyclicGraph_aux_stagesSP hc).both
    (directedAcyclicGraph_aux_piecesSP hc)))

private theorem directedAcyclicGraph_aux_chainsSP (cC : ℕ+)
    (main : SP E (fun i ↦ .list .mask (directedAcyclicGraph_aux_main (H i) cC)))
    (data : SP E (fun i ↦ Menu.distances (δ (H i)))) :
    SP E (fun i ↦ .list Chain.output (directedAcyclicGraph_aux_chains (H i) cC)) := by
  have trips : SP E (fun i ↦ .list directedAcyclicGraph_aux_raw
      (directedAcyclicGraph_aux_triples (directedAcyclicGraph_aux_main (H i) cC))) := by
    simp only [directedAcyclicGraph_aux_triples,Value.list_map]
    exact (main.product main).product (main.product data.len.finRange)
  have filtered : SP E (fun i ↦ .list directedAcyclicGraph_aux_raw
      (directedAcyclicGraph_aux_chains (H i) cC)) := by
    refine directedAcyclicGraph_aux_filter trips ?_
    intro D r c
    have q := (directedAcyclicGraph_aux_diff c.fst.fst c.fst.snd).inter c.snd.fst
    have t := ((Menu.nearCode data).pull r).get c.snd.snd
    exact ((c.fst.snd.subset c.fst.fst).conj (c.fst.fst.subset c.fst.snd).neg).conj (q.subset t)
  exact filtered.len.vec fun _ r j ↦
    directedAcyclicGraph_aux_outputSP ((filtered.pull r).listGet (i := fun i ↦ i.2) j)

end

private structure directedAcyclicGraph_aux_Input where
  n : ℕ
  m : ℕ
  Γ : Network Unit n m
  lengths : IP.Fractions m
  eq : lengths.val = Γ.ℓ

private def directedAcyclicGraph_aux_size (i : directedAcyclicGraph_aux_Input) := i.n + i.m

private def directedAcyclicGraph_aux_src (i : directedAcyclicGraph_aux_Input) :=
  i.Γ.input i.lengths

private theorem directedAcyclicGraph_aux_words :
    Time directedAcyclicGraph_aux_size (fun i ↦ (directedAcyclicGraph_aux_src i).words) := by
  have hn : Time directedAcyclicGraph_aux_size (fun i ↦ i.n) :=
    Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hm : Time directedAcyclicGraph_aux_size (fun i ↦ i.m) :=
    Small.base.mono fun _ ↦ Nat.le_add_left ..
  unfold directedAcyclicGraph_aux_src Network.input Value.endpoints
  exact WordCost.pair (hn.add (.const 1)) (WordCost.pair (WordCost.fractions hm)
    (WordCost.vec hm (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
      (WordCost.index (hn.pull Sigma.fst)))))

private def directedAcyclicGraph_aux_out (Γ : Network Unit n m) (cC : ℕ+) : Value :=
  .pair (.ofList .mask (directedAcyclicGraph_aux_main Γ cC))
    (.ofList Chain.output (directedAcyclicGraph_aux_chains Γ cC))

private theorem directedAcyclicGraph_aux_correct (Γ : Network Unit n m) (cC : ℕ+) :
    DirectedAcyclicGraph Γ cC (directedAcyclicGraph_aux_out Γ cC) := by
  have nd : (directedAcyclicGraph_aux_main Γ cC).Nodup := List.nodup_dedup _
  refine ⟨_,_,nd,directedAcyclicGraph_aux_main_mem,?_,?_,?_,
    directedAcyclicGraph_aux_chains_mem,fun C hc ↦ directedAcyclicGraph_aux_valid C
      ((directedAcyclicGraph_aux_chains_mem C).mp hc),rfl⟩
  · exact (directedAcyclicGraph_aux_main_mem _).mpr
      ⟨[],by simp,by simp,fun _ ↦ true,by simp⟩
  · exact (directedAcyclicGraph_aux_main_mem _).mpr
      ⟨[],by simp,by simp,fun _ ↦ false,by simp⟩
  unfold directedAcyclicGraph_aux_chains directedAcyclicGraph_aux_triples
  apply List.Nodup.filter
  apply List.Nodup.map _ ((nd.product nd).product (nd.product (List.nodup_finRange _)))
  rintro ⟨⟨s,t⟩,y,c⟩ ⟨⟨s',t'⟩,y',c'⟩ eq
  simp at eq ⊢
  tauto

/-- Lemma N.1 (The directed acyclic graph of c_N-sets). For fixed positive cC,
construct all main stages and private chains in strongly polynomial time. The
program sees the graph and its lengths alone, including when n = 0. -/
theorem directedAcyclicGraph (cC : ℕ+) :
    ∃ (q : Program) (d₁ d₂ : ℕ), ∀ (n m : ℕ) (Γ : Network Unit n m),
      ∀ lengths : IP.Fractions m, lengths.val = Γ.ℓ →
        StrongRun q d₁ d₂ (n + m) (Γ.input lengths) (DirectedAcyclicGraph Γ cC) := by
  let E := Certificates.make directedAcyclicGraph_aux_size directedAcyclicGraph_aux_src
    directedAcyclicGraph_aux_words
  have arg : SP E directedAcyclicGraph_aux_src := Run.arg E
  have w : SP E (fun i ↦ .rats i.Γ.ℓ) :=
    arg.snd.fst.fractionValues.congr fun i ↦ by rw [i.eq]
  have main := directedAcyclicGraph_aux_mainSP (H := fun i ↦ i.Γ) cC arg.fst arg.snd.snd w
  have table := directedAcyclicGraph_aux_table (H := fun i ↦ i.Γ) arg.fst arg.snd.snd w
  have out : SP E (fun i ↦ directedAcyclicGraph_aux_out i.Γ cC) :=
    main.both (directedAcyclicGraph_aux_chainsSP cC main table)
  obtain ⟨q,t,run,ht,e,hb⟩ := Seed.Integral.simulated (out.integer fun _ ↦ rfl)
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨.code q,d,e,?_⟩
  intro n m Γ lengths eq
  let i : directedAcyclicGraph_aux_Input := ⟨n,m,Γ,lengths,eq⟩
  exact ⟨t i,_,.code (run i),(Seed.Integral.noCalls (run i)).1,hd i,
    hb i (start (Γ.input lengths)).width (le_max_right _ _),
    directedAcyclicGraph_aux_correct Γ cC⟩

end GroupOptimization.DeltaModularIP.OrderedPartitions
