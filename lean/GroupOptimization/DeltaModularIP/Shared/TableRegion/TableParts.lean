import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableMetric

/-! # Separating distant mark groups by pairs of colors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut TableCluster PotentialTable

variable {F V W I C : Type} {T : Relations.Rel F V} {k m n : ℕ}
    {own : V → W} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} {j : C × C} {x y z : W} {u v : V} {B : Set W}

/-- No two sites of one color have a common neighbor, including themselves. -/
structure Coloring (near : W → W → Prop) (col : W → C) : Prop where
  self : ∀ x, near x x
  swap : ∀ {x y}, near x y → near y x
  unique : ∀ {x y z}, near x y → near x z → col y = col z → y = z

def used (ok : Set W) (col : W → C) (j : C × C) :=
  {x ∈ ok | col x = j.1 ∨ col x = j.2}

def rep (ok : Set W) (near : W → W → Prop) (col : W → C) (j : C × C) (x : W) :=
  if h : ∃ y ∈ ok, col y = j.1 ∧ near x y then h.choose else x

def cluster (F : Type) (own : V → W) (ok : Set W) (near : W → W → Prop)
    (col : W → C) (j : C × C) (y : W) : Set (F ⊕ V) :=
  Sum.inr '' {v | own v ∈ used ok col j ∧ rep ok near col j (own v) = y}

def flexible (ok deep : Set W) (near : W → W → Prop) (col : W → C) (j : C × C) :=
  rep ok near col j '' (used ok col j ∩ deep)

def neighborhood (near : W → W → Prop) (deep : Set W) :=
  {y | ∃ x ∈ deep, near x y}

def skipped (ok : Set W) (near : W → W → Prop) (col : W → C) (D : C × C → Set W) :=
  ⋃ j, used ok col j ∩ (rep ok near col j ⁻¹' D j)

end GroupOptimization.DeltaModularIP.Shared.TableRegion

end

/-! # Representatives for the clusters of a color pair -/

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open TableCluster PotentialTable

variable {W C : Type} {ok : Set W} {near : W → W → Prop} {col : W → C}
    {j : C × C} {x y : W}

theorem rep_near (color : Coloring near col) (ok : Set W) (j : C × C) (x : W) :
    near x (rep ok near col j x) := by
  unfold rep
  split
  · rename_i h
    exact h.choose_spec.2.2
  exact color.self x

theorem rep_eq_of_first (color : Coloring near col) (hy : y ∈ ok)
    (first : col y = j.1) (adj : near x y) : rep ok near col j x = y := by
  unfold rep
  split
  · rename_i h
    exact color.unique h.choose_spec.2.2 adj (h.choose_spec.2.1.trans first.symm)
  rename_i h
  exact (h ⟨y,hy,first,adj⟩).elim

theorem sameCluster :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations TableEdit TableCut in
    ∀ {W C : Type} (ok : Set W) (near : W → W → Prop) (col : W → C),
      Coloring near col → ∀ (j : C × C) (x y : W), x ∈ used ok col j → y ∈ used ok col j →
        (rep ok near col j x = rep ok near col j y ↔ near x y) := by
  intro W C ok near col color j x y hx hy
  constructor
  · intro eq
    have left := rep_near color ok j x
    have right := rep_near color ok j y
    rw [← eq] at right
    rcases hx.2 with a|a
    · rw [rep_eq_of_first color hx.1 a (color.self x)] at right
      exact color.swap right
    rcases hy.2 with b|b
    · rw [eq,rep_eq_of_first color hy.1 b (color.self y)] at left
      exact left
    have same := color.unique (color.swap left) (color.swap right) (a.trans b.symm)
    exact same ▸ color.self x
  intro adj
  rcases hx.2 with a|a
  · exact (rep_eq_of_first color hx.1 a (color.self x)).trans
      (rep_eq_of_first color hx.1 a (color.swap adj)).symm
  rcases hy.2 with b|b
  · exact (rep_eq_of_first color hy.1 b adj).trans
      (rep_eq_of_first color hy.1 b (color.self y)).symm
  rw [color.unique (color.self x) adj (a.trans b.symm)]

theorem clusterLayout :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations TableEdit TableCut in
    ∀ {F V W C : Type} (own : V → W) (ok : Set W)
      (near : W → W → Prop) (col : W → C) (j : C × C),
      Layout (physical F V) (cluster F own ok near col j) := by
  intro F V W C own ok near col j
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨e,rfl⟩ h
    obtain ⟨_,_,_,eq⟩ := Set.mem_iUnion.mp h
    exact Sum.inr_ne_inl eq
  intro x y ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  obtain rfl := Sum.inr.inj eq
  exact ne (hu.2.symm.trans hv.2)

end GroupOptimization.DeltaModularIP.Shared.TableRegion

/-! # A basis test for separated mark positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut TableCluster PotentialTable

variable {F V W I C : Type} {T : Relations.Rel F V} {k m n : ℕ}
    {own : V → W} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} {j : C × C} {x y z : W} {u v : V} {B : Set W}

def lists (F : Type) (own : V → W) (ok deep : Set W) (near : W → W → Prop)
    (S T : Set (F ⊕ V)) :=
  S ⊆ Sum.inr '' (own ⁻¹' (ok ∩ neighborhood near deep)) ∧
  T ⊆ Sum.inr '' (own ⁻¹' ok) ∧ Disjoint S T ∧
  ∀ u v, Sum.inr u ∈ S ∪ T → Sum.inr v ∈ S ∪ T → near (own u) (own v) → u = v

/-- Bound the size of a common square basis on the two separated lists.
The remaining equations are exposed using physical pins only. -/
def Test (T : Relations.Rel F V) (own : V → W) (ok deep : Set W)
    (near : W → W → Prop) (k : ℕ) :=
  ∀ A B H m, lists F own ok deep near A B → A.ncard = m → B.ncard = m →
    Shows T (physical F V) A B m H → m ≤ k

def Local (own : V → W) (ok deep : Set W) (near : W → W → Prop) (B : Set W)
    (p : I → F) (f : Chart I (F ⊕ V)) {H : Type} (t : F → H) :=
  (∀ i e, entry f i (.inl e) ≠ 0 → t (p i) = t e) ∧
  ∀ i l u v, t (p i) = t (p l) →
    own u ∈ ok ∩ deep → own u ∉ B → own v ∈ ok → own v ∉ B →
    entry f i (.inr u) ≠ 0 → entry f l (.inr v) ≠ 0 → near (own u) (own v)

def localCost (k n : ℕ) := mergeBudget (4*k) n + 1

end GroupOptimization.DeltaModularIP.Shared.TableRegion

end

/-! # Checking a separated choice of marks by the two lists test -/

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open TableCluster

theorem testBound :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations TableEdit TableCut PotentialTable in
    ∀ {F V W C : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
      (own : V → W) (ok deep : Set W) (near : W → W → Prop) (col : W → C) (k : ℕ),
        Coloring near col → Test T own ok deep near k → ∀ j,
          Bounded T (physical F V) (cluster F own ok near col j) (flexible ok deep near col j) k := by
  intro F V W C _ _ T own ok deep near col k coloring test j A B H m allowed
  refine test A B H m ?_
  have marked : A ∪ B ⊆ ⋃ i, cluster F own ok near col j i := by
    refine Set.union_subset ?_ allowed.2.1
    intro e he
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp (allowed.1 he)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have active (u : V) (hu : Sum.inr u ∈ A ∪ B) : own u ∈ used ok col j := by
    obtain ⟨_,v,hv,eq⟩ := Set.mem_iUnion.mp (marked hu)
    obtain rfl := Sum.inr.inj eq
    exact hv.1
  refine ⟨?_,?_,allowed.2.2.1,?_⟩
  · intro e he
    obtain ⟨i,⟨x,⟨hx,hd⟩,rfl⟩,u,⟨hu,eq⟩,rfl⟩ := Set.mem_iUnion₂.mp (allowed.1 he)
    exact ⟨u,⟨hu.1,x,hd,(sameCluster ok near col coloring j x (own u) hx hu).mp eq.symm⟩,rfl⟩
  · intro e he
    obtain ⟨_,u,hu,rfl⟩ := Set.mem_iUnion.mp (allowed.2.1 he)
    exact ⟨u,hu.1.1,rfl⟩
  intro u v hu hv adj
  have eq := (sameCluster ok near col coloring j (own u) (own v)
    (active u hu) (active v hv)).mpr adj
  have one := Set.ncard_le_one_iff_subsingleton.mp (allowed.2.2.2 (rep ok near col j (own v)))
  exact Sum.inr.inj (one ⟨hu,u,⟨active u hu,eq⟩,rfl⟩ ⟨hv,v,⟨active v hv,rfl⟩,rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.TableRegion

/-! # Localization of the physical summands of a potential display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut TableCluster PotentialTable

variable {F V W I C : Type} {T : Relations.Rel F V} {k m n : ℕ}
    {own : V → W} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} {j : C × C} {x y z : W} {u v : V} {B : Set W}

variable {H : Type} {t : F → H}

def Supports (T : Relations.Rel F V) (t : F → H) :=
  ∀ h, ∀ z ∈ T, ∃ y ∈ T, phys F V y = (t ⁻¹' {h}).indicator (phys F V z)

def meets (T : Relations.Rel F V) (t : F → H) (h : H) (v : V) :=
  ∃ z ∈ T, (∀ e, t e ≠ h → z (.inl e) = 0) ∧ z (.inr v) ≠ 0

def Localized (T : Relations.Rel F V) (t : F → H) (own : V → W)
    (ok deep : Set W) (near : W → W → Prop) (B : Set W) :=
  Supports T t ∧ ∀ h u v,
    own u ∈ ok ∩ deep → own u ∉ B → own v ∈ ok → own v ∉ B →
    meets T t h u → meets T t h v → near (own u) (own v)

end GroupOptimization.DeltaModularIP.Shared.TableRegion

end

/-! # From localized rows to localized physical summands -/

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open Relations TableEdit Finset
open scoped Classical

variable {I E F V H : Type} [Fintype I]

private theorem expand (f : Chart I E) (x : Bits I) (e : E) :
    f x e = ∑ i, x i * entry f i e := by
  have sum : (∑ i, x i • (Pi.single i 1 : Bits I)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ i, x i • (Pi.single i 1 : Bits I)) e := by rw [sum]
    _ = _ := by simp [map_sum,Finset.sum_apply,entry]

private theorem detect {p : I → F} {f : Chart I (F ⊕ V)} {t : F → H} {h : H} {v : V}
    (ident : Identity (Sum.inl ∘ p) f) (hit : meets (LinearMap.range f) t h v) :
    ∃ i, t (p i) = h ∧ entry f i (.inr v) ≠ 0 := by
  obtain ⟨_,⟨x,rfl⟩,off,live⟩ := hit
  by_contra! miss
  apply live
  rw [expand]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases eq : t (p i) = h
  · rw [miss i eq,mul_zero]
  have zero : x i = 0 := (ident x i).symm.trans (off _ eq)
  rw [zero,zero_mul]

theorem toParts :
    open Matrix Module Binary Function Cap Saturation in
    open TableCut TableCluster PotentialTable in
    ∀ {F V W I H : Type} [Fintype I] (own : V → W) (ok deep : Set W)
      (near : W → W → Prop) (B : Set W) (p : I → F) (f : Chart I (F ⊕ V)) (t : F → H),
      Identity (Sum.inl ∘ p) f → Local own ok deep near B p f t →
        Localized (LinearMap.range f) t own ok deep near B := by
  intro F V W I H _ own ok deep near B p f t ident loc
  constructor
  · rintro h _ ⟨x,rfl⟩
    let y := ((t ∘ p) ⁻¹' {h}).indicator x
    refine ⟨f y,⟨y,rfl⟩,?_⟩
    funext e
    change f y (.inl e) = _
    by_cases he : t e = h
    · rw [Set.indicator_of_mem (show e ∈ t ⁻¹' {h} from he)]
      change f y (.inl e) = f x (.inl e)
      rw [expand,expand f x]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases zero : entry f i (.inl e) = 0
      · simp [zero]
      have hi : i ∈ (t ∘ p) ⁻¹' {h} := (loc.1 i e zero).trans he
      rw [show y i = x i from Set.indicator_of_mem hi x]
    rw [Set.indicator_of_notMem (show e ∉ t ⁻¹' {h} from he),expand]
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases zero : entry f i (.inl e) = 0
    · simp [zero]
    have hi : i ∉ (t ∘ p) ⁻¹' {h} := fun eq ↦ he ((loc.1 i e zero).symm.trans eq)
    rw [show y i = 0 from Set.indicator_of_notMem hi x,zero_mul]
  intro h u v hu bu hv bv a b
  obtain ⟨i,hi,live⟩ := detect ident a
  obtain ⟨j,hj,live'⟩ := detect ident b
  exact loc.2 i j u v (hi.trans hj.symm) hu bu hv bv live live'

end GroupOptimization.DeltaModularIP.Shared.TableRegion

/-! # Counting exceptional sites in all color tests -/

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open Function Finset
open scoped Classical

/-- A representative has at most one preimage of each color. -/
private theorem per_test {W C : Type} [Fintype W] [Fintype C] (ok : Set W)
    (near : W → W → Prop) (col : W → C) (j : C × C) (D : Set W)
    (coloring : Coloring near col) :
    (used ok col j ∩ (rep ok near col j ⁻¹' D)).ncard ≤ D.ncard * 2 := by
  let S := used ok col j ∩ (rep ok near col j ⁻¹' D)
  let colors : Set C := {j.1,j.2}
  have close (x : W) : near (rep ok near col j x) x := by
    unfold rep
    split
    next h => exact coloring.swap h.choose_spec.2.2
    exact coloring.self x
  let code (x : S) : D × colors := (⟨_,x.property.2⟩,⟨col x, x.property.1.2⟩)
  have inj : Injective code := by
    intro x y eq
    have same : rep ok near col j x = rep ok near col j y :=
      congrArg (fun z : D × colors ↦ z.1.val) eq
    exact Subtype.ext (coloring.unique (close x) (same.symm ▸ close y)
      (congrArg (fun z : D × colors ↦ z.2.val) eq))
  have le := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at le
  have two : colors.ncard ≤ 2 := by
    by_cases eq : j.1 = j.2
    · simp [colors,eq]
    exact (Set.ncard_pair eq).le
  exact le.trans (Nat.mul_le_mul_left _ two)

theorem fewSkipped :
    open Matrix Module Binary Cap Saturation in
    open Relations TableEdit TableCut TableCluster PotentialTable in
    ∀ {W C : Type} [Fintype W] [Fintype C] (ok : Set W) (near : W → W → Prop)
      (col : W → C) (D : C × C → Set W) (k : ℕ), Coloring near col →
      (∀ j, (D j).ncard ≤ 2*k) → (skipped ok near col D).ncard ≤ Fintype.card (C × C) * (4*k) := by
  intro W C _ _ ok near col D k coloring bound
  let S := fun j ↦ used ok col j ∩ (rep ok near col j ⁻¹' D j)
  have small (j) : (S j).ncard ≤ 4*k := by
    have le := per_test ok near col j (D j) coloring
    have := bound j
    unfold S
    omega
  have total (T : Set (C × C)) : (⋃ j ∈ T, S j).ncard ≤ T.ncard * (4*k) := by
    induction T,Set.toFinite T using Set.Finite.induction_on with
    | empty => simp
    | @insert j T fresh _ ih =>
      rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,add_mul,one_mul,add_comm]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small j) ih)
  simpa [skipped,S] using total Set.univ

end GroupOptimization.DeltaModularIP.Shared.TableRegion
