import GeneralDeltaIP.AstraRegular.GridLevels

/-! # The size and degree of weighted incidence patterns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {T : Type}

structure PathEdges (F : Set (Set T)) (n : ℕ) (p : Fin (n+1) → T) : Prop where
  inj : Injective p
  mem : ∀ i, p i ∈ ⋃₀ F
  pairs : ∀ i : Fin n, ∃ D ∈ F, ∀ j, p j ∈ D ↔ j = i.castSucc ∨ j = i.succ

def LongPath : Prop :=
  ∀ n k : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
    ∀ {T : Type} [Fintype T] (F : Set (Set T)),
    ConnectedEdges F → (∀ v, (adjacentTypes F v).ncard ≤ k) → m ≤ (⋃₀ F).ncard →
    ∃ p, PathEdges F n p

def PathGrid (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] {l n : ℕ} (U : Space 𝕜 E)
    (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
    (w : E → Bits 𝕜 E) (p : Fin (n+1) → T),
    Levels U Y F r c w → PathEdges F n p → n+1 ≤ l → ¬ OmitBoth n U

end

section

namespace Incidence

theorem range_bound {I E : Type} [Fintype I] (f : I → E) :
    (Set.range f).ncard ≤ Nat.card I := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective

variable {E T : Type} {U : Space 𝕜 E} {Y : Set E} {F : Set (Set T)} {l : ℕ}
    {r : T × Fin l → E} {c : Set T → Fin l → E} {w : E → Bits 𝕜 E}

theorem read_iff (tab : Levels U Y F r c w) {D : Set T} (d : D ∈ F) {a : T} (ha : a ∈ D)
    (i j : Fin l) : w (r (a,i)) (c D j) ≠ 0 ↔ i ≤ j := by
  obtain ⟨v,live,read⟩ := tab.bit a (Set.subset_sUnion_of_mem d ha) D d
  rw [read]
  simp [live,ha]

theorem rows (tab : Levels U Y F r c w) {D : Set T} (d : D ∈ F) :
    Distinct (fun i x ↦ w x i) (Y ∪ Set.range (c D))
      (r '' (D ×ˢ (Set.univ : Set (Fin l)))) := by
  constructor
  · rintro _ ⟨⟨a,i⟩,⟨ha,_⟩,rfl⟩
    exact ⟨c D i,.inr (Set.mem_range_self i),((read_iff tab d ha i i).mpr le_rfl)⟩
  rintro _ ⟨⟨a,i⟩,⟨ha,_⟩,rfl⟩ _ ⟨⟨b,j⟩,⟨hb,_⟩,rfl⟩ eq
  have same := tab.tag a (Set.subset_sUnion_of_mem d ha) b (Set.subset_sUnion_of_mem d hb)
    i j (fun e he ↦ eq e (.inl he))
  have time : i = j := le_antisymm
    ((read_iff tab d ha i j).mp ((eq _ (.inr (Set.mem_range_self j))).trans_ne
      ((read_iff tab d hb j j).mpr le_rfl)))
    ((read_iff tab d hb j i).mp ((eq _ (.inr (Set.mem_range_self i))).symm.trans_ne
      ((read_iff tab d ha i i).mpr le_rfl)))
  rw [same,time]

end Incidence

theorem edgeSize_of_rows (rows : RowDensity 𝕜) : EdgeSize 𝕜 := by
  intro n a sparse E T _ _ l U Y F r c w exc tab small pos D d
  have sub : D ×ˢ (Set.univ : Set (Fin l)) ⊆ levelSet F l :=
    fun _ h ↦ ⟨Set.subset_sUnion_of_mem d h.1,h.2⟩
  have off : Disjoint (r '' levelSet F l) (Y ∪ Set.range (c D)) := by
    refine Set.disjoint_union_right.mpr ⟨tab.off,Set.disjoint_left.mpr ?_⟩
    rintro _ mem ⟨j,rfl⟩
    exact tab.ext D d j mem
  have bound := rows n a sparse U _ _ _ w exc tab.basis tab.axes (Set.image_mono sub) off
    (Incidence.rows tab d)
  rw [(tab.inj.mono sub).ncard_image,Set.ncard_prod,Set.ncard_univ,Nat.card_fin] at bound
  have sz := Incidence.range_bound (c D)
  rw [Nat.card_fin] at sz
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ _ := bound
    _ ≤ a * (l+l) := Nat.mul_le_mul_left _ ((Set.ncard_union_le _ _).trans (Nat.add_le_add small sz))
    _ = 2*a*l := by ring

end

section

namespace Incidence


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {w : E → Bits 𝕜 E} {B : Set E}
    {n a k : ℕ}

/-- A column indexed by a pair has its own private row and a nonempty
prefix of the common rows. The two tests recover both indices. -/
theorem columns (col : ColumnDensity 𝕜) (sparse : Sparse 𝕜 n a) (exc : OmitBoth n U)
    (basis : IsBasis U B) (axes : Axes U B w)
    (x y : Fin k → E) (p : Fin k × Fin k → E)
    (subx : ∀ i, x i ∈ B) (suby : ∀ i, y i ∈ B)
    (common : ∀ i j h, w (x i) (p (j,h)) ≠ 0 ↔ i ≤ h)
    (privateRow : ∀ i j h, w (y i) (p (j,h)) ≠ 0 ↔ i = j) :
    k*k ≤ a * (k+k) := by
  let R := Set.range x ∪ Set.range y
  let A := B \ (B \ R)
  have left (i) : x i ∈ A := ⟨subx i,fun h ↦ h.2 (.inl (Set.mem_range_self i))⟩
  have right (i) : y i ∈ A := ⟨suby i,fun h ↦ h.2 (.inr (Set.mem_range_self i))⟩
  have recover (i j : Fin k × Fin k) (same : ∀ e ∈ A, w e (p i) = w e (p j)) : i = j := by
    rcases i with ⟨d,h⟩
    rcases j with ⟨b,l⟩
    refine Prod.ext ((privateRow d b l).mp ?_) (le_antisymm ?_ ?_)
    · exact (same _ (right d)).symm.trans_ne ((privateRow d d h).mpr rfl)
    · exact (common h b l).mp ((same _ (left h)).symm.trans_ne ((common h d h).mpr le_rfl))
    · exact (common l d h).mp ((same _ (left l)).trans_ne ((common l b l).mpr le_rfl))
  have distinct : Distinct w A (Set.range p) := by
    constructor
    · rintro _ ⟨⟨i,h⟩,rfl⟩
      exact ⟨x h,left h,((common h i h).mpr le_rfl)⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ same
    exact congrArg p (recover i j same)
  have inj : Function.Injective p := fun i j eq ↦ recover i j (fun _ _ ↦ by rw [eq])
  have retain := axes.retained basis (show B \ R ⊆ B from Set.sdiff_subset)
  have bound := col n a sparse _ A _ w (paddedExclusion n U (B \ R) exc).1
    retain.1 retain.2 distinct
  have card : A.ncard ≤ k+k := by
    have sub : A ⊆ R := fun _ h ↦ by_contra fun miss ↦ h.2 ⟨h.1,miss⟩
    have small := (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (range_bound x) (range_bound y)))
    rwa [Nat.card_fin] at small
  rw [Set.ncard_range_of_injective inj,Nat.card_prod,Nat.card_fin] at bound
  exact bound.trans (Nat.mul_le_mul_left _ card)

end Incidence

end

section

namespace Incidence


variable {T : Type} [Fintype T] {F : Set (Set T)} {k : ℕ}

private theorem cover_size (P : Set (Set T)) (small : ∀ D ∈ P, D.ncard ≤ k) :
    (⋃₀ P).ncard ≤ k * P.ncard := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert D P fresh _ ih =>
    rw [Set.sUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.mul_succ,Nat.add_comm _ k]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small D (Set.mem_insert _ _))
      (ih (fun C c ↦ small C (Set.mem_insert_of_mem _ c))))

theorem incident (v : T) (small : ∀ D ∈ F, D.ncard ≤ k)
    (many : k^2 < (adjacentTypes F v).ncard) :
    ∃ (D : Fin (k+1) → Set T) (u : Fin (k+1) → T),
      (∀ i, D i ∈ F) ∧ (∀ i, v ∈ D i) ∧ (∀ i, u i ∈ D i) ∧
        ∀ i j, u i ∈ D j → i = j := by
  let candidates := {P : Set (Set T) | P ⊆ {D ∈ F | v ∈ D} ∧ adjacentTypes F v ⊆ ⋃₀ P}
  have existsCover : candidates.Nonempty := by
    refine ⟨{D ∈ F | v ∈ D},Set.Subset.rfl,?_⟩
    rintro x ⟨_,D,d,hv,hx⟩
    exact ⟨D,⟨d,hv⟩,hx⟩
  obtain ⟨P,⟨sub,cov⟩,least⟩ := Set.exists_min_image candidates Set.ncard
    candidates.toFinite existsCover
  have enough : k+1 ≤ P.ncard := by
    by_contra! few
    have bd := cover_size P (k := k) (fun D d ↦ small D (sub d).1)
    rw [pow_two] at many
    exact many.not_ge ((Set.ncard_le_ncard cov).trans (bd.trans
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ few))))
  have witness (D : Set T) (d : D ∈ P) : ∃ u ∈ D, ∀ B ∈ P, u ∈ B → D = B := by
    have miss : ¬ adjacentTypes F v ⊆ ⋃₀ (P \ {D}) := by
      intro cover
      have bound := least (P \ {D}) ⟨Set.sdiff_subset.trans sub,cover⟩
      rw [Set.ncard_sdiff_singleton_of_mem d] at bound
      omega
    obtain ⟨u,hu,out⟩ := Set.not_subset.mp miss
    have unique (B : Set T) (b : B ∈ P) (ub : u ∈ B) : D = B := by
      by_contra ne
      exact out ⟨B,⟨b,Ne.symm ne⟩,ub⟩
    obtain ⟨B,b,ub⟩ := cov hu
    exact ⟨u,by rw [unique B b ub]; exact ub,unique⟩
  obtain ⟨Q,inc,size⟩ := Set.exists_subset_card_eq enough
  let g := (Fintype.equivFinOfCardEq
    (show Fintype.card Q = k+1 by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size])).symm
  have mem (i) := inc (g i).property
  choose u hit uniq using fun i ↦ witness _ (mem i)
  exact ⟨fun i ↦ (g i).val,u,fun i ↦ (sub (mem i)).1,fun i ↦ (sub (mem i)).2,hit,
    fun i j h ↦ g.injective (Subtype.ext (uniq i _ (mem j) h))⟩

end Incidence

end

section

theorem degree_of_size (col : ColumnDensity 𝕜) (size : EdgeSize 𝕜) : Degree 𝕜 := by
  intro n a _ sparse E T _ _ l U Y F r c w exc tab small levels v
  by_contra! many
  have edge := size n a sparse U Y F r c w exc tab small (by omega)
  obtain ⟨D,u,mem,centered,hit,unique⟩ := Incidence.incident v edge many
  let k := 2*a+1
  let level : Fin k → Fin l := Fin.castLE levels
  let first : Fin l := ⟨0,by omega⟩
  have isOn (i : Fin k) : u i ∈ ⋃₀ F := Set.subset_sUnion_of_mem (mem i) (hit i)
  have used : v ∈ ⋃₀ F := Set.subset_sUnion_of_mem (mem 0) (centered 0)
  have bound : k*k ≤ a*(k+k) := by
    apply Incidence.columns col sparse exc tab.basis tab.axes
      (fun i ↦ r (v,level i)) (fun i ↦ r (u i,first))
      (fun p ↦ c (D p.1) (level p.2))
    · exact fun i ↦ ⟨(v,level i),⟨used,Set.mem_univ _⟩,rfl⟩
    · exact fun i ↦ ⟨(u i,first),⟨isOn i,Set.mem_univ _⟩,rfl⟩
    · exact fun i j h ↦ Incidence.read_iff tab (mem j) (centered j) (level i) (level h)
    intro i j h
    change w (r (u i,first)) (c (D j) (level h)) ≠ 0 ↔ i = j
    have low : first ≤ level h := Nat.zero_le _
    have iff : u i ∈ D j ↔ i = j := ⟨unique i j,fun eq ↦ eq ▸ hit i⟩
    obtain ⟨v,live,read⟩ := tab.bit _ (isOn i) _ (mem j)
    rw [read,ite_eq_left low]
    exact live.trans iff
  have lt : a*(k+k) < k*k := by
    calc
      _ = 2*a*k := by ring
      _ < k*k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  exact lt.not_ge bound

end

section

namespace Paths

variable {T : Type} {F : Set (Set T)} {v x y : T} {i j : ℕ} {D : Set T}

/-- Reachability in at most the given number of steps. -/
def ball (F : Set (Set T)) (v : T) : ℕ → Set T
  | 0 => {v}
  | i+1 => {x | ∃ y ∈ ball F v i, x ∈ insert y (adjacentTypes F y)}

theorem grow (h : x ∈ ball F v i) : x ∈ ball F v (i+1) :=
  ⟨x,h,Set.mem_insert _ _⟩

theorem mono (le : i ≤ j) : ball F v i ⊆ ball F v j := by
  induction j, le using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact fun _ h ↦ grow (ih h)

theorem step (h : x ∈ ball F v i) (d : D ∈ F) (xd : x ∈ D) (yd : y ∈ D) :
    y ∈ ball F v (i+1) := by
  by_cases same : y = x
  · exact same.symm ▸ grow h
  exact ⟨x,h,.inr ⟨same,D,d,xd,yd⟩⟩

theorem inside (start : v ∈ ⋃₀ F) (i : ℕ) : ball F v i ⊆ ⋃₀ F := by
  induction i with
  | zero => exact Set.singleton_subset_iff.mpr start
  | succ i ih =>
    rintro x ⟨y,hy,(rfl|⟨_,D,d,_,xd⟩)⟩
    · exact ih hy
    exact ⟨D,d,xd⟩

theorem bound [Fintype T] {k : ℕ} (degree : ∀ v, (adjacentTypes F v).ncard ≤ k)
    (v : T) (i : ℕ) : (ball F v i).ncard ≤ (k+1)^i := by
  induction i with
  | zero => simp [ball]
  | succ i ih =>
    let near := fun x ↦ (insert x (adjacentTypes F x)).toFinset
    have count (x) (_ : x ∈ (ball F v i).toFinset) : (near x).card ≤ k+1 := by
      unfold near
      rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (degree x) _)
    have cover : (ball F v (i+1)).toFinset ⊆ (ball F v i).toFinset.biUnion near := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := Set.mem_toFinset.mp hx
      exact mem_biUnion.mpr ⟨y,Set.mem_toFinset.mpr hy,Set.mem_toFinset.mpr hxy⟩
    have h := (card_le_card cover).trans (card_biUnion_le_card_mul _ near _ count)
    simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
    rw [pow_succ]
    exact h.trans (Nat.mul_le_mul_right _ ih)

structure AtDistance (F : Set (Set T)) (v : T) (i : ℕ) (x : T) : Prop where
  reached : x ∈ ball F v i
  new : ∀ j < i, x ∉ ball F v j

theorem AtDistance.near (a : AtDistance F v i x) (b : AtDistance F v j y)
    (d : D ∈ F) (xd : x ∈ D) (yd : y ∈ D) : j ≤ i+1 :=
  le_of_not_gt fun gt ↦ b.new _ gt (step a.reached d xd yd)

theorem AtDistance.previous (h : AtDistance F v (i+1) x) :
    ∃ y, AtDistance F v i y ∧ ∃ D ∈ F, y ∈ D ∧ x ∈ D := by
  obtain ⟨y,hy,edge⟩ := h.reached
  rcases edge with rfl|⟨_,D,d,yd,xd⟩
  · exact (h.new _ (Nat.lt_succ_self _) hy).elim
  exact ⟨y,⟨hy,fun j lt mem ↦ h.new _ (Nat.succ_lt_succ lt) (step mem d yd xd)⟩,
    D,d,yd,xd⟩

/-- Follow predecessors, storing the vertex at each distance. -/
theorem AtDistance.trace (h : AtDistance F v i x) :
    ∃ p : ℕ → T, p i = x ∧ (∀ j ≤ i, AtDistance F v j (p j)) ∧
      ∀ j < i, ∃ D ∈ F, p j ∈ D ∧ p (j+1) ∈ D := by
  induction i generalizing x with
  | zero =>
    refine ⟨fun _ ↦ x,rfl,?_,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
    intro j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ i ih =>
    obtain ⟨y,prev,D,d,yd,xd⟩ := h.previous
    obtain ⟨p,last,dist,edges⟩ := ih prev
    let q := fun j ↦ if j ≤ i then p j else x
    have same (j : ℕ) (le : j ≤ i) : q j = p j := ite_eq_left le
    have endpt : q (i+1) = x := ite_eq_right (by omega)
    refine ⟨q,endpt,?_,?_⟩
    · intro j hj
      rcases lt_or_eq_of_le hj with lt|rfl
      · rw [same j (by omega)]
        exact dist _ (by omega)
      rwa [endpt]
    intro j hj
    rw [same j (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [same (j+1) lt]
      exact edges j lt
    rw [endpt,last]
    exact ⟨D,d,yd,xd⟩

/-- All vertices of an edge have distances differing by at most one. Thus
the edge witnessing a step cannot contain a third vertex of the path. -/
theorem AtDistance.path (h : AtDistance F v i x) (start : v ∈ ⋃₀ F) :
    ∃ p, PathEdges F i p := by
  obtain ⟨p,_,dist,edges⟩ := h.trace
  let q := fun j : Fin (i+1) ↦ p j.val
  have atD (j : Fin (i+1)) : AtDistance F v j.val (q j) := dist _ (Nat.le_of_lt_succ j.isLt)
  refine ⟨q,?_,fun j ↦ inside start _ (atD j).reached,?_⟩
  · intro a b eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact ((atD b).new _ lt (eq ▸ (atD a).reached)).elim
    · exact same
    exact ((atD a).new _ gt (eq.symm ▸ (atD b).reached)).elim
  intro a
  obtain ⟨D,d,left,right⟩ := edges a.val a.isLt
  change q a.castSucc ∈ D at left
  change q a.succ ∈ D at right
  refine ⟨D,d,fun j ↦ ⟨fun hit ↦ ?_,?_⟩⟩
  · have hi := (atD a.castSucc).near (atD j) d left hit
    have lo := (atD j).near (atD a.succ) d hit right
    change j.val ≤ a.val+1 at hi
    change a.val+1 ≤ j.val+1 at lo
    rw [Fin.ext_iff,Fin.ext_iff]
    change j.val = a.val ∨ j.val = a.val+1
    omega
  rintro (rfl|rfl)
  · exact left
  exact right

end Paths

theorem longPath : LongPath := by
  intro n k hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨(k+1)^i+1,by omega,?_⟩
  intro T _ F conn degree many
  obtain ⟨v,start⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < (⋃₀ F).ncard by omega)
  have proper : Paths.ball F v i ⊂ ⋃₀ F := by
    refine ⟨Paths.inside start i,fun le ↦ ?_⟩
    have := (Set.ncard_le_ncard le).trans (Paths.bound degree v i)
    omega
  have root : v ∈ Paths.ball F v i := Paths.mono (Nat.zero_le i)
    (show v ∈ Paths.ball F v 0 from rfl)
  obtain ⟨D,d,⟨x,xd,hx⟩,⟨y,yd,out⟩⟩ := conn _ proper ⟨v,root⟩
  have last : Paths.AtDistance F v (i+1) y :=
    ⟨Paths.step hx d xd yd,fun _ lt h ↦ out (Paths.mono (Nat.le_of_lt_succ lt) h)⟩
  exact last.path start

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
