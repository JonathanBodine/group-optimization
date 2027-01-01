import GeneralDeltaIP.AstraRegular.GridWindow

/-! # Weighted dependencies and coding proper subsets of strands -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type} [Fintype E]

def response (x : Bits 𝕜 E) (S : Set E) : 𝕜 := ∑ e ∈ S.toFinset, x e

def quiet (w : E → Bits 𝕜 E) (W : Set E) (v : Bits 𝕜 E) (S : Set E) : Prop :=
  ∀ r ∈ W, response (w r * v) S = 0

def silent (w : E → Bits 𝕜 E) (W S : Set E) : Prop :=
  ∃ v : Bits 𝕜 E, (∀ i ∈ S, v i ≠ 0) ∧ quiet w W v S

def MinimalSum (w : E → Bits 𝕜 E) (W C : Set E) : Prop :=
  silent w W C ∧ ∀ S ⊂ C, S.Nonempty → ¬ silent w W S

def FullSums (w : E → Bits 𝕜 E) (W : Set E) (Q : Set (Set E)) : Prop :=
  ∀ S ⊆ ⋃₀ Q, silent w W S → ∀ C ∈ Q, S ∩ C = ∅ ∨ C ⊆ S

def ResponseLaws (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (B : Set E) (w : E → Bits 𝕜 E) (S : Set E),
    (Dep U S ↔ ∃ v : Bits 𝕜 E, (∀ i ∈ S, v i ≠ 0) ∧ ∀ x ∈ U, response (x * v) S = 0) ∧
    (IsBasis U B → Axes U B w → (Dep U S ↔ silent w B S))

def sumBudget (𝕜 : Type) [Fintype 𝕜] (t : ℕ) := Fintype.card 𝕜 ^ (t + Fintype.card 𝕜 ^ t)

def BadLimit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits 𝕜 E) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ),
    RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
    {C ∈ Q | ¬ MinimalSum w W C}.ncard ≤ sumBudget 𝕜 t

def LastStrand (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits 𝕜 E) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ),
    RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
    (∀ C ∈ Q, MinimalSum w W C) → FullSums w W Q

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {B D S : Set E} {w : E → Bits 𝕜 E}

/-- Pinning a subset of a coordinate basis retains every other axis. -/
theorem Axes.retained (axes : Axes U B w) (basis : IsBasis U B) (sub : D ⊆ B) :
    IsBasis (center U D) (B \ D) ∧ Axes (center U D) (B \ D) w := by
  have pin := Outside.pin_rank U D (B \ D)
  rw [Set.union_comm,Set.union_sdiff_cancel sub] at pin
  have all := Outside.pin_rank U D Set.univ
  rw [Set.univ_union] at all
  have ind := Capacity.sub_ind basis.1 sub
  have span : rk U B = rk U Set.univ := basis.2
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard B D
  rw [Set.inter_eq_right.mpr sub] at count
  have := basis.1
  refine ⟨⟨by omega,by unfold Spans; omega⟩,?_⟩
  rintro r ⟨hr,off⟩
  refine ⟨⟨(axes r hr).1,LinearMap.mem_ker.mpr ?_⟩,fun i hi ↦ (axes r hr).2 i hi.1⟩
  funext i
  have ne : i.val ≠ r := fun eq ↦ off (eq ▸ i.property)
  exact ((axes r hr).2 i (sub i.property)).trans (ite_eq_right ne)

theorem response_eq_dot (x v : Bits 𝕜 E) (S : Set E) :
    response (x * v) S = x ⬝ᵥ (S.indicator v) := by
  have eq : S.toFinset = univ.filter (fun i ↦ i ∈ S) := by ext; simp
  rw [response,eq,sum_filter,dotProduct]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]

theorem dep_iff_response (U : Space 𝕜 E) (S : Set E) :
    Dep U S ↔ ∃ v : Bits 𝕜 E, (∀ i ∈ S, v i ≠ 0) ∧ ∀ x ∈ U, response (x * v) S = 0 := by
  constructor
  · intro dep
    obtain ⟨y,hy,support⟩ := dep.word
    refine ⟨y,fun i ↦ (support i).mpr, fun x hx ↦ ?_⟩
    have eq : S.indicator y = y := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi]
      simp [hi,show y i = 0 from not_ne_iff.mp (mt (support i).mp hi)]
    rw [response_eq_dot,eq]
    exact mem_dual.mp hy x hx
  rintro ⟨v,nz,vanish⟩
  refine ⟨_,mem_dual.mpr (fun x hx ↦ (response_eq_dot x v S).symm.trans (vanish x hx)),?_⟩
  ext i
  by_cases hi : i ∈ S
  · simp [activeOn,hi,nz i hi]
  simp [activeOn,hi]

theorem response_expand (basis : IsBasis U B) (axes : Axes U B w) {x : Bits 𝕜 E}
    (hx : x ∈ U) (S : Set E) (v : Bits 𝕜 E) :
    response (x * v) S = ∑ r ∈ B.toFinset, x r * response (w r * v) S := by
  conv => lhs; rw [basis.expand axes hx]
  simp only [response,Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem responseLaws : ResponseLaws 𝕜 := by
  intro E _ U B w S
  refine ⟨dep_iff_response U S,fun basis axes ↦ ?_⟩
  rw [dep_iff_response]
  refine ⟨?_,?_⟩
  · rintro ⟨v,nz,vanish⟩
    exact ⟨v,nz,fun r hr ↦ vanish _ (axes r hr).1⟩
  rintro ⟨v,nz,h⟩
  refine ⟨v,nz,fun x hx ↦ ?_⟩
  rw [response_expand basis axes hx S]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [h i (Set.mem_toFinset.mp hi),mul_zero]

end

section

variable [Fintype 𝕜]

namespace Bad


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y W C S T : Set E}
    {P Q : Set (Set E)} {t : ℕ} {f : E → ℕ} {w : E → Bits 𝕜 E}
    {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜}
    {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ}

omit [Fintype 𝕜] in
theorem union (x : Bits 𝕜 E) (dis : Disjoint S T) :
    response x (S ∪ T) = response x S + response x T := by
  unfold response
  rw [← Finset.sum_union (Set.disjoint_toFinset.mpr dis)]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext
  simp

omit [Fintype 𝕜] in
theorem equal_on (x y : Bits 𝕜 E) (S : Set E) (eq : ∀ i ∈ S, x i = y i) :
    response x S = response y S :=
  Finset.sum_congr rfl (fun i hi ↦ eq i (Set.mem_toFinset.mp hi))

theorem after {v : Bits 𝕜 E} (tab : RowTable U X Y P t f w z H) {r : E} (hr : r ∈ ordinary X Y P)
    (sub : S ⊆ ⋃₀ P) (late : ∀ e ∈ S, f e < f r) : response (w r * v) S = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have mem := Set.mem_toFinset.mp he
  rw [Pi.mul_apply,tab.bit r hr e (sub mem),ite_eq_right,zero_mul]
  exact fun h ↦ (late e mem).not_gt h

theorem strand (laws : ResponseLaws 𝕜) (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (c : C ∈ P) : silent w W C := by
  obtain ⟨D,d,early⟩ := win.early
  by_cases eq : C = D
  · subst C
    exact ⟨1,fun _ _ ↦ one_ne_zero,fun r hr ↦
      after tab (win.rows hr) (Set.subset_sUnion_of_mem d) (early r hr)⟩
  obtain ⟨v,nz,both⟩ := ((laws U _ _ _).2 tab.first tab.axes).mp
    (tab.bundle.pair C c D d eq)
  refine ⟨v,fun i hi ↦ nz i (.inl hi),fun r hr ↦ ?_⟩
  have before := after (v := v) tab (win.rows hr) (Set.subset_sUnion_of_mem d) (early r hr)
  have h := both r (.inr (win.rows hr))
  rwa [union _ (tab.bundle.apart C c D d eq),before,add_zero] at h

def column (H : E → RowType 𝕜 t → 𝕜) (a : RowType 𝕜 t) : Bits 𝕜 E := fun e ↦ H e a

def code (X : Set E) (w : E → Bits 𝕜 E) (H : E → RowType 𝕜 t → 𝕜) (S : Set E) (v : Bits 𝕜 E) :
    (X → 𝕜) × (RowType 𝕜 t → 𝕜) :=
  (fun r ↦ response (w r * v) S, fun a ↦ response (column H a * v) S)

theorem same (laws : ResponseLaws 𝕜) (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (sub : S ⊆ ⋃₀ Q) (inc : T ⊆ ⋃₀ Q)
    {v u : Bits 𝕜 E} (sv : ∀ i ∈ S, v i ≠ 0) (tu : ∀ i ∈ T, u i ≠ 0)
    (left : quiet w W v S) (right : quiet w W u T) (dis : Disjoint S T)
    (eq : code X w H S v = code X w H T u) : Dep U (S ∪ T) := by
  apply ((laws U _ _ _).2 tab.first tab.axes).mpr
  let m (i : E) := if i ∈ S then v i else -u i
  refine ⟨m,?_,?_⟩
  · rintro i (h|h)
    · simpa [m,h] using sv i h
    simp [m,Set.disjoint_right.mp dis h,tu i h]
  intro r hr
  have s : response (w r * m) S = response (w r * v) S :=
    equal_on _ _ S fun i hi ↦ by simp [m,hi]
  have t' : response (w r * m) T = -response (w r * u) T := by
    unfold response
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [m, Set.disjoint_right.mp dis (Set.mem_toFinset.mp hi)]
  rw [union _ dis,s,t',← sub_eq_add_neg,sub_eq_zero]
  rcases hr with hx | ho
  · exact congrFun (congrArg Prod.fst eq) ⟨r,hx⟩
  by_cases inside : r ∈ W
  · rw [left r inside,right r inside]
  have qp := Set.sUnion_mono win.sub
  rcases win.before r ho inside with first | last
  · have agrees (e : E) (he : e ∈ ⋃₀ Q) : w r e = column H (z r) e := by
      simp only [tab.bit r ho e (qp he),column, ite_eq_left (first e he)]
    rw [equal_on _ (column H (z r) * v) S (fun i hi ↦ by simp [agrees i (sub hi)]),
        equal_on _ (column H (z r) * u) T (fun i hi ↦ by simp [agrees i (inc hi)])]
    exact congrFun (congrArg Prod.snd eq) (z r)
  rw [after tab ho (sub.trans qp) (fun e he ↦ last e (sub he)),
    after tab ho (inc.trans qp) (fun e he ↦ last e (inc he))]

end Bad

end

section

theorem badLimit_of_laws [Fintype 𝕜] (laws : ResponseLaws 𝕜) : BadLimit 𝕜 := by
  intro E _ U X Y P Q t f w z H W Z σ tab win
  let bad := {C ∈ Q | ¬ MinimalSum w W C}
  have witness (C : bad) : ∃ S ⊂ C.val, S.Nonempty ∧ silent w W S := by
    by_contra none
    exact C.property.2 ⟨Bad.strand laws tab win (win.sub C.property.1),
      fun S ss ne silentS ↦ none ⟨S,ss,ne,silentS⟩⟩
  choose S strict ne quiet using witness
  unfold silent at quiet
  choose v nz h using quiet
  have inside (C : bad) : S C ⊆ ⋃₀ Q :=
    (strict C).1.trans (Set.subset_sUnion_of_mem C.property.1)
  have inj : Function.Injective (fun C ↦ Bad.code X w H (S C) (v C)) := by
    intro C D same
    apply Subtype.ext
    by_contra diff
    have c := win.sub C.property.1
    have d := win.sub D.property.1
    have dis := tab.bundle.apart C c D d diff
    have dep := Bad.same laws tab win (inside C) (inside D) (nz C) (nz D) (h C) (h D)
      (dis.mono (strict C).1 (strict D).1) same
    have sub := (Set.union_subset (inside C) (inside D)).trans (Set.sUnion_mono win.sub)
    rcases tab.bundle.whole _ sub dep C c with empty | full
    · obtain ⟨i,hi⟩ := ne C
      exact empty.subset ⟨.inl hi,(strict C).1 hi⟩
    exact (strict C).2 fun i hi ↦ (full hi).resolve_right
      (fun hit ↦ Set.disjoint_left.mp dis hi ((strict D).1 hit))
  have bound := Fintype.card_le_of_injective _ inj
  change bad.ncard ≤ sumBudget 𝕜 t
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine bound.trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    ← Nat.card_eq_fintype_card (α := X), Nat.card_coe_set_eq, tab.left, sumBudget, pow_add]
  simp [RowType]

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
