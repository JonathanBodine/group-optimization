import GroupOptimization.GroupConstrainedIP.Lemmas.FlowCycleProjection
import GroupOptimization.GroupConstrainedIP.Lemmas.ShortMoves

/-!
# Removing a zero-gain subcollection

Pair the cycle moves at the zero assignment by Lemma 4.4. Every
cycle contains an ordinary arc, so the unique optimum arc counts
force the short subcollection to contain every cycle.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.FlowCycles
open Graphic GainGraphs Ports ResiduePatterns IP Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] {n e k : ℕ}
  {P : TableGraph G n e k} {A : TableAssignment G e k}

namespace Inventory

variable {D : Inventory P A}

private def origin (P : TableGraph G n e k) : TableAssignment G e k := ⟨0,0,0,0⟩

/-- Pair the increments of each cycle with their positions in the splitting
lists. Zero transfers get separate positions, outside the cycle count. -/
theorem fewCycles [Fintype G] (valid : P.Valid) (hl : P.lo = 0)
    (hc : ∀ i, 0 < P.price.val i)
    (hz : ∀ j i, 0 ≤ ((P.table j).row i).c)
    (hs : Function.Injective (fun ji : Fin k × Fin 3 ↦ P.terminals ji.1 ji.2))
    (ha : ResidualFlow P A) (ht : totalLabel P A = P.target)
    (uniq : ∀ B, ResidualFlow P B → totalLabel P B = P.target → P.cost B ≤ P.cost A → B.x = A.x)
    (Z : Cycles D.graph D.active) : Z.count < Fintype.card G := by
  have nn : 0 ≤ A.x := hl ▸ ha.2.1
  let U := Fin Z.count ⊕ D.Token
  let u := Fintype.equivFin U
  let N := Fintype.card U
  have belongs (t) (ht : t ∈ D.active) : ∃ i, t ∈ (Z.cycle i).arcs := by
    obtain ⟨i,_,hi⟩ := Z.arc_iff.mp (show t ∈ Z.arcs univ by rwa [Z.all])
    exact ⟨i,hi⟩
  let tag (t : D.Token) : Fin N :=
    if h : t ∈ D.active then u (.inl (belongs t h).choose) else u (.inr t)
  have active (t : D.Token) (i) : tag t = u (.inl i) ↔ t ∈ (Z.cycle i).arcs := by
    constructor
    · intro h
      unfold tag at h
      split at h
      · rename_i ht
        rw [← Sum.inl.inj (u.injective h)]
        exact (belongs t ht).choose_spec
      · cases u.injective h
    intro h
    unfold tag
    rw [dif_pos (Z.mem h)]
    have eq : (belongs t (Z.mem h)).choose = i := by
      by_contra he
      exact disjoint_left.mp (Z.apart he) (List.mem_toFinset.mpr (belongs t (Z.mem h)).choose_spec)
        (List.mem_toFinset.mpr h)
    rw [eq]
  have extra (s t : D.Token) : tag s = u (.inr t) ↔ s ∉ D.active ∧ s = t := by
    by_cases h : s ∈ D.active <;> simp [tag,h]
    exact ⟨Sum.inr.inj,congrArg _⟩
  let pool (b : Fin N) := D.active.filter fun t ↦ tag t = b
  have stationary (t : D.Token) : pool (u (.inr t)) = ∅ := by
    ext; simp [pool,extra]; tauto
  have single (i) : pool (u (.inl i)) = Z.arcs {i} := by
    ext t
    simp [pool,active,Z.arc_iff]
    exact fun h ↦ Z.mem h
  have one {s t : D.Token} (h : tag s = tag t) (same : ∀ l, s ∈ (Z.cycle l).arcs →
      t ∈ (Z.cycle l).arcs → s = t) : s = t := by
    obtain ⟨b,hb⟩ := u.surjective (tag t)
    cases b with
    | inl l => exact same l ((active _ _).mp (h.trans hb.symm)) ((active _ _).mp hb.symm)
    | inr a => exact ((extra _ _).mp (h.trans hb.symm)).2.trans ((extra _ _).mp hb.symm).2.symm
  let attach (j) : Fin (D.parts j).n ↪ Fin N := ⟨fun a ↦ tag (D.transfer j a),by
    intro a b h
    have eq := one h (fun _ ha hb ↦ congrArg (D.transfer j) (transfer_once Z ha hb))
    simpa [transfer] using eq⟩
  let dx (b) := D.counts (pool b)
  let dq (b) := D.traces (pool b)
  have trace (b j) : dq b j = ∑ i with attach j i = b, (D.parts j).step i := by
    refine sum_subset (s₁ := D.used (pool b) j) ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).2).2⟩
    · intro i hi hn
      by_contra h
      exact hn (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨(D.active_transfer j i).mpr h,(mem_filter.mp hi).2⟩⟩)
  have count (b i) : dx b i = ∑ a : Fin (A.x i).toNat, if tag (D.arc i a) = b then (1:ℤ) else 0 := by
    simp [dx,counts,stock,pool]
  have total : (∑ b, dx b) = A.x := by
    ext i
    simp only [Polyhedra.Vec, Finset.sum_apply]
    simp only [count]
    rw [sum_comm]
    simp [Int.toNat_of_nonneg (nn i)]
  have live (l : Fin Z.count) : dx (u (.inl l)) ≠ 0 := by
    obtain ⟨i,a,ha⟩ := ordinary Z hs l
    have hm : a ∈ D.stock (pool (u (.inl l))) i := mem_filter.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨D.active_arc ..,(active _ l).mpr ha⟩⟩
    intro h
    have hz : ((D.stock (pool (u (.inl l))) i).card : ℤ) = 0 := congrFun h i
    exact (Nat.ne_of_gt (card_pos.mpr ⟨_,hm⟩)) (by omega)
  have moves : ∃ M : Moves P (.inl 0) 0 0 (origin P) A, M.count = N ∧
      ∀ (s : Finset (Fin M.count)), (∑ i ∈ s, M.dx i) = A.x → Z.count ≤ s.card := by
    let M : Moves P (.inl 0) 0 0 (origin P) A :=
      ⟨N,dx,fun _ ↦ 0,dq,fun j ↦ (D.parts j).toChanges,attach,
        fun j ↦ (D.parts j).split,?_,?_,?_,?_,?_,by simp [Polyhedra.ConformalTo],?_⟩
    refine ⟨M,rfl,?_⟩
    · intro s h
      have need (l) : u (.inl l) ∈ s := by
        by_contra hn
        have eq : ∑ b ∈ univ \ s, dx b = 0 := add_right_cancel
          ((sum_sdiff (subset_univ s) (f := dx)).trans (total.trans ((zero_add _).trans h).symm))
        apply live l
        ext i
        have z := congrFun eq i
        simp only [Polyhedra.Vec, Finset.sum_apply] at z
        exact le_antisymm ((single_le_sum (f := fun b ↦ dx b i)
          (fun b _ ↦ Int.natCast_nonneg _) (mem_sdiff.mpr ⟨mem_univ _,hn⟩)).trans z.le)
          (Int.natCast_nonneg _)
      simpa using Fintype.card_le_of_injective (fun i ↦ (⟨u (.inl i),need i⟩ : s))
        (fun _ _ h ↦ Sum.inl.inj (u.injective (congrArg Subtype.val h)))
    · intro j i
      rw [trace,sum_filter]
      simp
    · intro b j h
      by_contra hn
      apply h
      rw [trace]
      exact sum_eq_zero fun i hi ↦ (hn ⟨i,(mem_filter.mp hi).2⟩).elim
    · intro j i h
      have tag0 : attach j i = u (.inr (D.transfer j i)) :=
        (extra _ _).mpr ⟨fun hm ↦ ((D.active_transfer j i).mp hm) h,rfl⟩
      rw [tag0]
      refine ⟨?_,rfl,?_,?_⟩
      · ext; simp [dx,stationary,counts,stock]
      · ext j : 1; simp [dq,stationary,traces,used]
      · rintro j' ⟨i',he⟩
        have eq := ((extra _ _).mp he).2
        exact (congrArg Sigma.fst (Sum.inr.inj eq)).symm
    · intro b
      refine ⟨rfl,?_⟩
      change boundary P.D.tail P.D.head (D.counts (pool b)) +
        ∑ j, send (P.terminals j) (D.traces (pool b) j) = 0
      rw [← D.tokens_net]
      obtain ⟨l,rfl⟩ := u.surjective b
      cases l with
      | inl l => rw [single]; exact Z.net _
      | inr t => simp [stationary]
    · change (∑ b, dx b) = A.x - 0 ∧ _
      simp only [origin,sub_zero,total]
      refine ⟨trivial,fun b ↦ ⟨fun i ↦ ?_,fun i ↦ ?_⟩⟩
      · have le := (D.counts_le (pool b) i).trans (Int.toNat_of_nonneg (nn i)).le
        have he : 0 ≤ dx b i := Int.natCast_nonneg _
        exact ⟨fun h ↦ le_antisymm (le.trans h.le) he,mul_nonneg he (nn i)⟩
      · have bound : (D.stock (pool b) i).card ≤ 1 := by
          apply card_le_one.mpr
          intro a ha c hc
          have h : tag (D.arc i a) = tag (D.arc i c) :=
            (mem_filter.mp (mem_filter.mp ha).2).2.trans (mem_filter.mp (mem_filter.mp hc).2).2.symm
          have eq := one h (fun _ ha hb ↦ congrArg (D.arc i) (arc_once Z ha hb))
          simpa [arc] using eq
        simpa [dx,counts] using (Int.ofNat_le.mpr bound)
    · change (∑ b, dq b) = A.q - 0
      rw [sub_zero]
      ext j : 1
      simp only [Polyhedra.Vec,ResiduePatterns.Triple,Finset.sum_apply,trace]
      exact (sum_fiberwise univ (attach j) _).trans (D.parts j).trace
  obtain ⟨M,_,need⟩ := moves
  have base : ResidualFlow P (origin P) := by
    refine ⟨⟨rfl,?_⟩,hl.le,nn.trans ha.2.2.1,fun j ↦ (D.parts j).split.1⟩
    change boundary P.D.tail P.D.head 0 + ∑ j, send (P.terminals j) 0 = 0
    simp
  have cheapest : ∀ φ B, Ordinary P (.inl 0) φ B → P.cost (origin P) ≤ P.cost B := by
    intro φ B hB
    have pos : 0 ≤ B.x := hl ▸ hB.2.1
    have hcost : 0 ≤ P.cost B := by
      apply add_nonneg
      · refine sum_nonneg fun i _ ↦ ?_
        rw [zsmul_eq_mul]
        exact mul_nonneg (by exact_mod_cast pos i) (hc i).le
      · refine sum_nonneg fun j _ ↦ ?_
        obtain ⟨i,hi⟩ := hB.2.2.2 j
        simpa [hi] using hz j i
    simpa [origin,TableGraph.cost,evaluate] using hcost
  obtain ⟨s,B,le,hb,hg,cost⟩ := M.shortApplication ⟨valid,trivial⟩ base ha cheapest ht
  have ok : ResidualFlow P B := ⟨⟨rfl,hb.1.1.2⟩,hb.1.2⟩
  refine lt_of_le_of_lt (need s ?_) le
  have he := hb.2.1.symm.trans (uniq _ ok hg cost)
  simpa [origin] using he

end Inventory

def extras (X : TableAssignment G e k) := univ.filter fun j ↦ X.q j = 0 ∧ X.h j ≠ 0

theorem extraBound [Fintype G] (ha : ResidualFlow P A) (ht : totalLabel P A = P.target)
    (hz : ∀ j, (P.table j).offers 0 0 0 ∧ ∀ i, 0 ≤ ((P.table j).row i).c)
    (opt : ∀ B, ResidualFlow P B → totalLabel P B = P.target → P.cost B ≤ P.cost A →
      (extras A).card ≤ (extras B).card) : (extras A).card < Fintype.card G := by
  obtain ⟨t,hs,he,hc⟩ := Decomposition.short_subsum A.h (extras A)
  let s := extras A \ t
  have sumZero : ∑ i ∈ s, A.h i = 0 := by
    have h := sum_sdiff hs (f := A.h)
    rw [he] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  let B : TableAssignment G e k := ⟨A.x,A.q,fun j ↦ if j ∈ s then 0 else A.h j,
    fun j ↦ if j ∈ s then 0 else A.c j⟩
  have safe : ResidualFlow P B := by
    refine ⟨ha.1,ha.2.1,ha.2.2.1,?_⟩
    intro j
    by_cases hj : j ∈ s
    · have eq := (mem_filter.mp (mem_sdiff.mp hj).1).2.1
      simpa [B,hj,eq] using (hz j).1
    · simpa [B,hj] using ha.2.2.2 j
  have total : totalLabel P B = P.target := by
    have eq : ∑ j, B.h j = ∑ j, A.h j := by
      rw [← sum_sdiff (subset_univ s) (f := B.h),← sum_sdiff (subset_univ s) (f := A.h),sumZero]
      congr 1
      · exact sum_congr rfl fun j hj ↦ by simp [B,(mem_sdiff.mp hj).2]
      · exact sum_eq_zero fun j hj ↦ by simp [B,hj]
    unfold totalLabel
    rw [eq]
    exact ht
  have cheaper : P.cost B ≤ P.cost A := by
    refine add_le_add le_rfl (sum_le_sum ?_)
    intro j _
    obtain ⟨i,hi⟩ := ha.2.2.2 j
    have pos := (hz j).2 i
    rw [hi] at pos
    dsimp only [B]
    split
    · exact pos
    · exact le_rfl
  have sub : extras B ⊆ t := by
    intro j hj
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hj
    by_contra h
    by_cases h' : j ∈ s
    · exact h2 (by simp [B,h'])
    · exact h' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1,by simpa [B,h'] using h2⟩,h⟩)
  exact lt_of_le_of_lt ((opt B safe total cheaper).trans (card_le_card sub)) hc

end GroupOptimization.GroupConstrainedIP.FlowCycles
