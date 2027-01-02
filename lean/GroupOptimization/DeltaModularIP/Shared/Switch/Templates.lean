import GroupOptimization.Combinatorics.PairRamsey
import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableMetric

/-! # Independent toggles from two large tables on the same rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}

/-- In each disjoint column pair the difference is a different unit
on the selected rows. -/
def Units (A : I → Bits V) (a : R → I) (x : R × Bool → V) :=
  Injective x ∧ ∀ i j, A (a i) (x (j,false)) - A (a i) (x (j,true)) = if i = j then 1 else 0

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Restricting a system of unit differences a second time -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}

theorem Units.comp {A : I → Bits V} {a : R → I} {x : R × Bool → V}
    (h : Units A a x) {b : J → R} (inj : Injective b) :
    Units A (a ∘ b) (x ∘ Prod.map b id) := by
  constructor
  · exact h.1.comp (inj.prodMap injective_id)
  intro i j
  change A (a (b i)) (x (b j,false)) - A (a (b i)) (x (b j,true)) = _
  simpa only [inj.eq_iff] using h.2 (b i) (b j)

theorem twoLists_of_one (one : (
    ∀ s : ℕ, ∃ n : ℕ, ∀ {I V : Type} [Fintype I] (A : I → Bits V),
      n ≤ Fintype.card I → Injective A →
        ∃ (a : Fin s → I) (x : Fin s × Bool → V), Injective a ∧ Units A a x)) :
    ∀ {R : Type} [Fintype R], ∃ n : ℕ, ∀ {I V W : Type} [Fintype I]
      (A : I → Bits V) (B : I → Bits W), n ≤ Fintype.card I → Injective A → Injective B →
        ∃ (a : R → I) (x : R × Bool → V) (y : R × Bool → W),
          Injective a ∧ Units A a x ∧ Units B a y := by
  intro R _
  obtain ⟨m,second⟩ := one (Fintype.card R)
  obtain ⟨n,first⟩ := one m
  refine ⟨n,?_⟩
  intro I V W _ A B size ai bi
  obtain ⟨a,x,inj,ha⟩ := first A size ai
  obtain ⟨b,y,inb,hb⟩ := second (B ∘ a) (by simp) (bi.comp inj)
  let e := Fintype.equivFin R
  exact ⟨a ∘ b ∘ e,_,_,inj.comp (inb.comp e.injective),
    ha.comp (inb.comp e.injective),hb.comp e.injective⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # A bipartite array of independently switchable coefficients -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}

abbrev Rect (p q : ℕ) := Fin p × Fin q
abbrev Axis (p q : ℕ) := Fin p ⊕ Fin q

def applyRows [Fintype V] (A : R → Bits V) : Bits V →ₗ[ZMod 2] Bits R :=
  LinearMap.pi fun r ↦ (dotProductBilin (ZMod 2) (ZMod 2)) (A r)

/-- The input variables remain as separate labels alongside the readings. -/
def frame [Fintype V] (A : R → Bits V) : Space (V ⊕ R) :=
  LinearMap.range ({
    toFun := fun x ↦ Sum.elim x (applyRows A x)
    map_add' := by intro x y; ext (i|i) <;> simp
    map_smul' := by intro c x; ext (i|i) <;> simp
  } : Bits V →ₗ[ZMod 2] Bits (V ⊕ R))

def toggle (A : Rect p q → Bits (Axis p q)) (b c : Bits (Rect p q))
    (e : Rect p q) : Bits (Axis p q) :=
  A e + Pi.single (.inl e.1) (b e) + Pi.single (.inr e.2) (c e)

def Freely (U : Space E) (p q : ℕ) :=
  ∃ A : Rect p q → Bits (Axis p q),
    ∀ b c, HasMinor U (frame (toggle A b c))

def Bipartite (n : ℕ) := Subdivision.tension (ZMod 2)
  (Sum.inl ∘ (Prod.fst : Rect n n → Fin n)) (Sum.inr ∘ Prod.snd)

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Grounded branches and independently movable vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

def Even [Fintype V] (A : I → Bits V) := ∀ i, ∑ v, A i v = 0

def system [Fintype V] (a z : E → V) (A : I → Bits V) : Space (E ⊕ I) :=
  LinearMap.range ({
    toFun := fun u ↦ Sum.elim (diff (ZMod 2) a z u) (applyRows A u)
    map_add' := by intro x y; ext (i|i) <;> simp
    map_smul' := by intro c x; ext (i|i) <;> simp
  } : Bits V →ₗ[ZMod 2] Bits (E ⊕ I))

def Star (a z : E → V) (t : V → Option J) :=
  Surjective t ∧ (∀ j, Tied a z (t ⁻¹' {j})) ∧
    ∀ j, Bridge a z (t ⁻¹' {some j}) (t ⁻¹' {none})

def grouped [Fintype V] (A : I → Bits V) (t : V → Option J) (i : I) (j : J) :=
  ∑ v, if t v = some j then A i v else 0

def Movable (a z : E → V) (x : R → V) (g : R → J) :=
  ∃ t : V → Option J, ∀ b : R → Bool, ∃ t' : V → Option J,
    Star a z t' ∧ (∀ v, v ∉ Set.range x → t' v = t v) ∧
    ∀ i, t' (x i) = if b i then some (g i) else none

abbrev Ends (p q : ℕ) := Rect p q ⊕ Rect p q

def branch (p q : ℕ) : Ends p q → Axis p q :=
  Sum.map Prod.fst Prod.snd

def both (x y : R × Bool → V) : (R ⊕ R) × Bool → V :=
  fun h ↦ Sum.elim (fun i ↦ x (i,h.2)) (fun i ↦ y (i,h.2)) h.1

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # A uniform bound on rows individually distinguished by two disjoint sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

def Mobile (a z : E → V) (S : Set V) (h : ℕ) :=
  ∀ {R J : Type} [Fintype R] [Fintype J],
    Fintype.card R + Fintype.card J ≤ h → ∀ (f : R → V) (g : R → J),
      Injective f → Set.range f ⊆ S → Movable a z f g

def restrictions (A : I → Bits V) (X : Set V) (i : I) :=
  restrictCoords (ZMod 2) X (A i)

def Rich (A : I → Bits V) (S : Set V) :=
  ∃ X Y : Set V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧
    Injective (restrictions A X) ∧ Injective (restrictions A Y)

def DistinctLimit (m h n : ℕ) :=
  ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V)
    (A : I → Bits V) (S : Set V), Even A → Mobile a z S h →
    ¬ HasMinor (system a z A) (Clique.gradient m) → Rich A S → Fintype.card I ≤ n

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Correcting an interior array by a bounded number of template rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {S T X Y : Set V} {D : Set I} {b : I → Bits V}

def Split (A : I → Bits V) (D : Set I) (S X Y : Set V) :=
  X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧
    Set.InjOn (restrictions A X) D ∧ Set.InjOn (restrictions A Y) D

def Best (A : I → Bits V) (D : Set I) (S X Y : Set V) :=
  Split A D S X Y ∧ X.ncard ≤ D.ncard ∧ Y.ncard ≤ D.ncard ∧
    ∀ D' X' Y', Split A D' S X' Y' → D'.ncard ≤ D.ncard

def SmallCorrection (A : I → Bits V) (S : Set V) (k : ℕ) :=
  ∃ U : Space (↥S), finrank (ZMod 2) U ≤ k ∧
    ∀ i, ∃ x ∈ U, wt (restrictions A S i - x) ≤ 1

def SparseLimit (m h k : ℕ) :=
  ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V)
    (A : I → Bits V) (S : Set V), Even A → Mobile a z S h →
    ¬ HasMinor (system a z A) (Clique.gradient m) → SmallCorrection A S k

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Rows of a largest split family are templates away from its witnesses -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations
open scoped Classical

variable {I V : Type} {A : I → Bits V} {D : Set I} {X Z : Set V} {i : I}

/-- At most one old row can agree with the new one on the current coordinates.
One extra coordinate therefore suffices to preserve injectivity. -/
private theorem enlarge (inj : Set.InjOn (restrictions A X) D)
    (sep : ∀ j ∈ D, ∃ v ∈ Z, A i v ≠ A j v) :
    ∃ P ⊆ Z, P.Subsingleton ∧ Set.InjOn (restrictions A (X ∪ P)) (insert i D) := by
  have extra : ∃ P ⊆ Z, P.Subsingleton ∧ ∀ j ∈ D, restrictions A X i = restrictions A X j →
      ∃ v ∈ P, A i v ≠ A j v := by
    by_cases hit : ∃ j ∈ D, restrictions A X i = restrictions A X j
    · obtain ⟨j,hj,eq⟩ := hit
      obtain ⟨v,hv,diff⟩ := sep j hj
      refine ⟨{v},Set.singleton_subset_iff.mpr hv,Set.subsingleton_singleton,?_⟩
      intro k hk same
      obtain rfl := inj hj hk (eq.symm.trans same)
      exact ⟨v,rfl,diff⟩
    · exact ⟨∅,Set.empty_subset _,Set.subsingleton_empty,fun j hj eq ↦
        (hit ⟨j,hj,eq⟩).elim⟩
  obtain ⟨P,sub,small,dist⟩ := extra
  have shrink {j k : I} (eq : restrictions A (X ∪ P) j = restrictions A (X ∪ P) k) :
      restrictions A X j = restrictions A X k := by
    funext v
    exact congrFun eq ⟨v.val,.inl v.property⟩
  have off {j : I} (hj : j ∈ D) (eq : restrictions A (X ∪ P) i = restrictions A (X ∪ P) j) :
      False := by
    obtain ⟨v,hv,diff⟩ := dist j hj (shrink eq)
    exact diff (congrFun eq ⟨v,.inr hv⟩)
  refine ⟨P,sub,small,?_⟩
  rintro j (rfl | hj) k (rfl | hk) eq
  · rfl
  · exact (off hk eq).elim
  · exact (off hj eq.symm).elim
  · exact inj hj hk (shrink eq)

/-- Two discrepancies with every old row would let both witnesses grow disjointly. -/
theorem templates :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (D : Set I)
      (S X Y : Set V), Best A D S X Y →
        ∀ i, ∃ j ∈ D, {v ∈ S \ (X ∪ Y) | A i v ≠ A j v}.ncard ≤ 1 := by
  intro I V _ _ A D S X Y best i
  obtain ⟨⟨xs,ys,dis,ix,iy⟩,_,_,maximal⟩ := best
  by_contra! far
  let Z := S \ (X ∪ Y)
  have sep (P : Set V) (small : P.Subsingleton) (j : I) (hj : j ∈ D) :
      ∃ v ∈ Z \ P, A i v ≠ A j v := by
    by_contra! agree
    have sub : {v ∈ Z | A i v ≠ A j v} ⊆ P := by
      intro v hv
      by_contra out
      exact hv.2 (agree v ⟨hv.1,out⟩)
    exact (far j hj).not_ge (Set.ncard_le_one_iff_subsingleton.mpr
      (fun _ hx _ hy ↦ small (sub hx) (sub hy)))
  have first (j : I) (hj : j ∈ D) : ∃ v ∈ Z, A i v ≠ A j v := by
    obtain ⟨v,hv,diff⟩ := sep ∅ Set.subsingleton_empty j hj
    exact ⟨v,hv.1,diff⟩
  have out : i ∉ D := by
    intro hi
    obtain ⟨_,_,diff⟩ := first i hi
    exact diff rfl
  obtain ⟨P,hp,small,left⟩ := enlarge ix first
  obtain ⟨Q,hq,_,right⟩ := enlarge iy (sep P small)
  have le := maximal (insert i D) (X ∪ P) (Y ∪ Q) ⟨
    Set.union_subset xs (fun _ hv ↦ (hp hv).1),
    Set.union_subset ys (fun _ hv ↦ (hq hv).1.1),?_,left,right⟩
  · rw [Set.ncard_insert_of_notMem out] at le
    omega
  · apply Set.disjoint_left.mpr
    rintro v (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp dis hx hy
    · exact (hq hy).1.2 (.inl hx)
    · exact (hp hx).2 (.inr hy)
    · exact (hq hy).2 hx

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # A bound for independent pairs whose three readings are almost singletons -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

def SparseOn (U : Space V) (x : Bits V) := ∃ a ∈ U, wt (x - a) ≤ 1

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Reversing an invertible block of exterior readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

abbrev PairIndex (J : Type) := J × Bool
abbrev StripLabels (J : Type) := PairIndex J ⊕ J

def pairRows (A : PairIndex J → Bits V) : StripLabels J → Bits V :=
  Sum.elim A (fun j ↦ A (j,false) + A (j,true))

def strip [Fintype V] (a z : E → V) (A : PairIndex J → Bits V)
    (M : Bits (PairIndex J) →ₗ[ZMod 2] Bits (PairIndex J)) :
    Space ((E ⊕ StripLabels J) ⊕ PairIndex J) :=
  LinearMap.range ({
    toFun := fun v ↦ Sum.elim
      (Sum.elim (diff (ZMod 2) a z v.1)
        (Sum.elim v.2 (fun i ↦ v.2 (i,false) + v.2 (i,true))))
      (applyRows A v.1 + M v.2)
    map_add' := by intro x y; ext ((e|i)|r) <;> simp; cases i <;> simp; abel; abel
    map_smul' := by intro c x; ext ((e|i)|r) <;> simp [mul_add]; cases i <;> simp [mul_add]
  } : (Bits V × Bits (PairIndex J)) →ₗ[ZMod 2]
    Bits ((E ⊕ StripLabels J) ⊕ PairIndex J))

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Independent columns and a nonsingular choice of exterior switches -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

def Independent (A : I → Bits V) (x : J → V) :=
  LinearIndependent (ZMod 2) (fun j i ↦ A i (x j))

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Contracting a graph while retaining arbitrary extra vertex readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

def collect [Fintype V] (A : I → Bits V) (q : V → W) (i : I) (w : W) :=
  ∑ v, if q v = w then A i v else 0

structure Model (a z : E → V) (l r : F → W) (q : V → W) : Prop where
  onto : Surjective q
  cells : ∀ w, Tied a z (q ⁻¹' {w})
  simple : Distinct l r
  edges : ∀ e, Bridge a z (q ⁻¹' {l e}) (q ⁻¹' {r e})

def Fixed (q : V → W) (X : Set V) :=
  ∀ v ∈ X, ∀ u, q u = q v → u = v

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Summing readings over a partition of the vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Matrix Relations Finset
open scoped Classical

theorem collectRows :
    open Module Binary Function Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {I V W : Type} [Fintype V] [Fintype W] (A : I → Bits V) (q : V → W),
      (∀ u, applyRows (collect A q) u = applyRows A (u ∘ q)) ∧ (Even A → Even (collect A q)) := by
  intro I V W _ _ A q
  constructor
  · intro u
    funext i
    change collect A q i ⬝ᵥ u = A i ⬝ᵥ (u ∘ q)
    rw [dotProduct,dotProduct]
    simp only [collect,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_eq_single_of_mem (q v) (mem_univ _)]
    · simp
    intro w _ ne
    simp [ne.symm]
  intro even i
  unfold collect
  rw [sum_comm]
  refine Eq.trans ?_ (even i)
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_eq_single_of_mem (q v) (mem_univ _)]
  · simp
  intro w _ ne
  simp [ne.symm]

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Releasing independent pairs of boundary strip variables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

def foot (J : Type) (l : F → W) (o : W) : F ⊕ StripLabels J → W ⊕ PairIndex J :=
  Sum.elim (Sum.inl ∘ l) (Sum.elim (fun _ ↦ .inl o) (fun j ↦ .inr (j,false)))

def tip (J : Type) (r : F → W) : F ⊕ StripLabels J → W ⊕ PairIndex J :=
  Sum.elim (Sum.inl ∘ r) (Sum.elim Sum.inr (fun j ↦ .inr (j,true)))

def fold (J : Type) (o : W) : W ⊕ PairIndex J → W := Sum.elim id (fun _ ↦ o)

def scheme (a z : E → V) (l r : F → W) (o : W) (q : V → W)
    (x : PairIndex J → V) (u : Bits (PairIndex J) → V → W ⊕ PairIndex J) :=
  (∀ b, Model a z (foot J l o) (tip J r) (u b)) ∧
  (∀ b, fold J o ∘ u b = q) ∧
  (∀ b v, v ∉ Set.range x → u b v = u 0 v) ∧
  ∀ b i, u b (x i) = if b i = 0 then Sum.inl o else Sum.inr i

def stripMap [Fintype V] [Fintype J] (A : PairIndex J → Bits V)
    (u : Bits (PairIndex J) → V → W ⊕ PairIndex J) (b : Bits (PairIndex J)) :=
  applyRows (fun i ↦ collect A (u b) i ∘ Sum.inr)

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Potentials at the paired vertices relative to their common base -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Subdivision Matrix

variable {F W J : Type}

private def relative (o : W) (p : Bits W) (y : Bits (PairIndex J)) : Bits (W ⊕ PairIndex J) :=
  (p ∘ fold J o) + Sum.elim (0 : Bits W) y

private theorem relative_diff (l r : F → W) (o : W) (p : Bits W) (y : Bits (PairIndex J)) :
    diff (ZMod 2) (foot J l o) (tip J r) (relative o p y) =
      Sum.elim (diff (ZMod 2) l r p) (Sum.elim y (fun j ↦ y (j,false) + y (j,true))) := by
  funext e
  rcases e with e | (i | j)
  · change p (r e) + 0 - (p (l e) + 0) = p (r e) - p (l e)
    simp
  · change p o + y i - (p o + 0) = y i
    simp
  change p o + y (j,true) - (p o + y (j,false)) = y (j,false) + y (j,true)
  rw [add_sub_add_left_eq_sub]
  exact (show ∀ a b : ZMod 2, a - b = b + a by decide) _ _

private theorem relative_rows [Fintype W] [Fintype J] (A : PairIndex J → Bits (W ⊕ PairIndex J))
    (o : W) (p : Bits W) (y : Bits (PairIndex J)) :
    applyRows A (relative o p y) =
      applyRows (collect A (fold J o)) p + applyRows (fun i ↦ A i ∘ Sum.inr) y := by
  rw [relative,map_add,(collectRows A (fold J o)).1]
  congr 1
  funext i
  change A i ⬝ᵥ Sum.elim (0 : Bits W) y = (A i ∘ Sum.inr) ⬝ᵥ y
  simp [dotProduct,Fintype.sum_sum_type]

/-- Splitting off the relative potentials yields the strip coordinates and
the additional row readings without imposing any restriction on the potentials. -/
theorem borderSpace :
    open Finset Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    open BoxGrid in
    ∀ {F W J : Type} [Fintype W] [Fintype J]
      (A : PairIndex J → Bits (W ⊕ PairIndex J)) (l r : F → W) (o : W),
        system (foot J l o) (tip J r) A =
          strip l r (collect A (fold J o)) (applyRows (fun i ↦ A i ∘ Sum.inr)) := by
  intro F W J _ _ A l r o
  have calcRead (p : Bits W) (y : Bits (PairIndex J)) :=
    congrArg₂ Sum.elim (relative_diff l r o p y) (relative_rows A o p y)
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    let p := v ∘ Sum.inl
    let y : Bits (PairIndex J) := fun i ↦ v (.inr i) - p o
    have recov : relative o p y = v := by
      funext i
      rcases i with w | j
      · exact add_zero (v (.inl w))
      · exact add_sub_cancel (p o) (v (.inr j))
    refine ⟨(p,y),?_⟩
    have eq := calcRead p y
    rw [recov] at eq
    exact eq.symm
  rintro ⟨⟨p,y⟩,rfl⟩
  exact ⟨relative o p y,calcRead p y⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Turning physical pins on equations into extra readings on the graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
variable {F : Type} {a z : E → V} {T : Relations.Rel F V} {H : Set (F ⊕ V)}
    {piv : I → F} {f : TableEdit.Chart I (F ⊕ V)}

open PotentialTable TableEdit TableCut

def rows (f : Chart I (F ⊕ V)) (i : I) := marks F V (entry f i)

def charted (T : Relations.Rel F V) (H : Set (F ⊕ V)) (p : I → F)
    (f : Chart I (F ⊕ V)) :=
  H ⊆ physical F V ∧ Injective p ∧ Identity (Sum.inl ∘ p) f ∧
    LinearMap.range f = Block.center T H

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Separating the two geometric cases from the reading argument -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

def Border (a z : E → V) (X : Set V) (x : PairIndex J → V) (h : ℕ) :=
  ∃ (F W : Type) (_ : Fintype F) (_ : Fintype W)
    (l r : F → W) (o : W) (q : V → W) (u : Bits (PairIndex J) → V → W ⊕ PairIndex J),
    Fixed q X ∧ Mobile l r (q '' X) h ∧ scheme a z l r o q x u

def Flexible (a z : E → V) (X Y : Set V) (h n s : ℕ) :=
  (∃ Z ⊆ Y, n < Set.ncard Z ∧ Mobile a z (X ∪ Z) h) ∨
    ∃ x : PairIndex (Fin s) → V, Injective x ∧ Set.range x ⊆ Y ∧ Border a z X x h

open PotentialTable TableEdit TableCut

def Obstruction (m h n s : ℕ) :=
  ∀ {F V E : Type} [Fintype F] [Fintype V] [Fintype E] (a z : E → V)
    (T : Relations.Rel F V) (X Y : Set V) (H : Set (F ⊕ V)),
    Faithful T → EvenMarks T → ¬ HasMinor (display a z T) (Clique.gradient m) →
    Disjoint X Y → Shows T (physical F V) (Sum.inr '' X) (Sum.inr '' Y) Y.ncard H →
      ¬ Flexible a z X Y h n s

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Choosing one vector from each pair and toggling a diagonal -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Finset Matrix Function
open scoped Classical

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module (ZMod 2) V]

private theorem replace_one (a b : I → V) (i : I)
    (same : ∀ j, j ≠ i → a j = b j)
    (ind : LinearIndependent (ZMod 2) (fun j ↦ if j = i then a j - b j else a j)) :
    LinearIndependent (ZMod 2) a ∨ LinearIndependent (ZMod 2) b := by
  let d := fun j ↦ if j = i then a j - b j else a j
  have relation (v : I → V) (off : ∀ j, j ≠ i → v j = a j)
      (dep : ¬ LinearIndependent (ZMod 2) v) :
      ∃ c : I → ZMod 2, c i = 1 ∧ ∑ j, c j • v j = 0 := by
    obtain ⟨c,zero,j,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
    refine ⟨c,?_,zero⟩
    by_contra bad
    have ci := (by decide : ∀ t : ZMod 2, t ≠ 1 → t = 0) _ bad
    have van : ∑ k, c k • d k = 0 := by
      refine Eq.trans (sum_congr rfl ?_) zero
      intro k _
      by_cases h : k = i
      · simp [h,ci]
      simp [d,h,off k h]
    exact nz (Fintype.linearIndependent_iff.mp ind c van j)
  by_contra! fail
  obtain ⟨c,ci,ca⟩ := relation a (fun _ _ ↦ rfl) fail.1
  obtain ⟨e,ei,eb⟩ := relation b (fun j h ↦ (same j h).symm) fail.2
  let r := fun j ↦ if j = i then (1 : ZMod 2) else c j - e j
  have van : ∑ j, r j • d j = 0 := by
    calc
      _ = ∑ j, (c j • a j - e j • b j) := by
        refine sum_congr rfl fun j _ ↦ ?_
        by_cases h : j = i
        · simp [r,d,h,ci,ei]
        simp [r,d,h,sub_smul,same j h]
      _ = 0 := by rw [sum_sub_distrib,ca,eb,sub_zero]
  have := Fintype.linearIndependent_iff.mp ind r van i
  simp [r] at this

theorem alternatives :
    open Module Binary Cap Saturation in
    open Replication in
    ∀ {I V : Type} [Fintype I] [AddCommGroup V] [Module (ZMod 2) V] (u v : I → V),
      LinearIndependent (ZMod 2) (fun i ↦ u i - v i) →
        ∃ b : I → Bool, LinearIndependent (ZMod 2) (fun i ↦ if b i then u i else v i) := by
  intro I V _ _ _ u v ind
  let mixed (S : Finset I) (b : I → Bool) :=
    fun i ↦ if i ∈ S then (if b i then u i else v i) else u i - v i
  have choose (S : Finset I) : ∃ b, LinearIndependent (ZMod 2) (mixed S b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ false,by simpa [mixed] using ind⟩
    | @insert i S fresh ih =>
      obtain ⟨b,hb⟩ := ih
      let a := update b i true
      let c := update b i false
      have same (j) (ne : j ≠ i) : mixed (insert i S) a j = mixed (insert i S) c j := by
        simp [mixed,a,c,ne]
      have eq : (fun j ↦ if j = i then mixed (insert i S) a j - mixed (insert i S) c j
          else mixed (insert i S) a j) = mixed S b := by
        funext j
        by_cases ne : j = i
        · simp [ne,mixed,a,c,fresh]
        simp [ne,mixed,a]
      rcases replace_one _ _ i same (eq.symm ▸ hb) with ha|hc
      · exact ⟨a,ha⟩
      exact ⟨c,hc⟩
  obtain ⟨b,hb⟩ := choose univ
  exact ⟨b,by simpa [mixed] using hb⟩

theorem diagonal :
    open Module Binary Cap Saturation in
    open Replication in
    ∀ {I : Type} [Fintype I] (A : I → Bits I),
      ∃ b : Bits I, Surjective (fun x : Bits I ↦ fun i ↦ A i ⬝ᵥ x + b i * x i) := by
  intro I _ A
  have units : LinearIndependent (ZMod 2)
      (fun i ↦ (A i + Pi.single i 1) - A i) := by
    simp only [add_sub_cancel_left]
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    simpa [Finset.sum_apply,Pi.single_apply] using congrFun zero i
  obtain ⟨b,ind⟩ := alternatives (fun i ↦ A i + Pi.single i 1) A units
  let M : Matrix I I (ZMod 2) := Matrix.of fun i ↦ if b i then A i + Pi.single i 1 else A i
  have onto : Surjective (fun x ↦ x ᵥ* M) :=
    Finite.injective_iff_surjective.mp (vecMul_injective_iff.mpr ind)
  have surj : Surjective (fun x ↦ M *ᵥ x) := by
    apply Finite.injective_iff_surjective.mp
    intro x y eq
    funext i
    obtain ⟨v,hv⟩ := onto (Pi.single i 1)
    have h := congrArg (fun z ↦ v ⬝ᵥ z) eq
    change v ⬝ᵥ M *ᵥ x = v ⬝ᵥ M *ᵥ y at h
    change v ᵥ* M = _ at hv
    rwa [dotProduct_mulVec,dotProduct_mulVec,hv,single_dotProduct,single_dotProduct,
      one_mul,one_mul] at h
  refine ⟨fun i ↦ if b i then 1 else 0,?_⟩
  convert surj using 1
  funext x i
  change _ = (if b i then A i + Pi.single i 1 else A i) ⬝ᵥ x
  cases h : b i <;> simp [h,add_dotProduct,single_dotProduct]

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Stabilizing two tables on a rectangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Relations
open scoped Classical

private theorem constant_sample {C : Type} [Fintype C] [Nonempty C] (m : ℕ)
    (f : Fin (Fintype.card C * m) → C) :
    ∃ a : Fin m ↪o Fin (Fintype.card C * m), ∃ c, ∀ i, f (a i) = c := by
  have size : (univ : Finset C).card * m ≤
      (univ : Finset (Fin (Fintype.card C * m))).card := by simp
  obtain ⟨c,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq large
  exact ⟨S.orderEmbOfFin num,c,fun i ↦ (mem_filter.mp (sub (S.orderEmbOfFin_mem num i))).2⟩

/-- First freeze the entire left table as the second index varies.
Then freeze the right table restricted to the selected second indices. -/
theorem rectangle :
    open Matrix Module Binary Function Cap Saturation in
    open Replication in
    ∀ m : ℕ, ∃ p q : ℕ, ∀ (A : Fin p → Fin q → Bits (Fin p))
      (B : Fin p → Fin q → Bits (Fin q)),
        ∃ (a : Fin m → Fin p) (b : Fin m → Fin q)
          (X Y : Fin m → Bits (Fin m)), Injective a ∧ Injective b ∧
          (∀ i j l, A (a i) (b j) (a l) = X i l) ∧
          (∀ i j l, B (a i) (b j) (b l) = Y j l) := by
  intro m
  let p := Fintype.card (Fin m → Bits (Fin m)) * m
  let q := Fintype.card (Fin p → Bits (Fin p)) * m
  refine ⟨p,q,?_⟩
  intro A B
  obtain ⟨b,U,left⟩ := constant_sample m (fun j i ↦ A i j)
  obtain ⟨a,Y,right⟩ := constant_sample m (fun i j l ↦ B i (b j) (b l))
  exact ⟨a,b,fun i l ↦ U (a i) (a l),Y,a.injective,b.injective,
    fun i j l ↦ congrFun (congrFun (left j) (a i)) (a l),
    fun i j l ↦ congrFun (congrFun (right i) j) l⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Covering all sparse words by the supports of a sparse basis -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Function Module Submodule
open scoped Classical

private theorem union_bound {V : Type} [Fintype V] (B : Set (Bits V)) (k : ℕ)
    (small : ∀ x ∈ B, wt x ≤ k) :
    (⋃ x ∈ B, support x).ncard ≤ B.ncard * k := by
  induction B, Set.toFinite B using Set.Finite.induction_on with
  | empty => simp
  | @insert x B hx _ ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem hx, Nat.succ_mul, add_comm (B.ncard * k)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small x (Set.mem_insert _ _))
      (ih fun y hy ↦ small y (Set.mem_insert_of_mem _ hy)))

/-- A coordinate vanishing on a basis of sparse words vanishes on every sparse word. -/
theorem cover :
    open Finset Matrix Binary Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {V : Type} [Fintype V] (U : Space V) (k : ℕ),
      ∃ S : Set V, S.ncard ≤ k * finrank (ZMod 2) U ∧
        ∀ x ∈ U, wt x ≤ k → support x ⊆ S := by
  intro V _ U k
  let T := {x : Bits V | x ∈ U ∧ wt x ≤ k}
  obtain ⟨B,sub,_,spans,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) (id : Bits V → Bits V)) (Set.empty_subset T)
  rw [Set.image_id, Set.image_id] at spans
  have rank : B.ncard ≤ finrank (ZMod 2) U := by
    have hi : LinearIndependent (ZMod 2) (Subtype.val : B → Bits V) := ind
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← finrank_span_eq_card hi,
      Subtype.range_coe]
    exact Submodule.finrank_mono (span_le.mpr fun _ h ↦ (sub h).1)
  refine ⟨⋃ x ∈ B, support x, ?_, ?_⟩
  · rw [Nat.mul_comm k]
    exact (union_bound B k fun _ h ↦ (sub h).2).trans (Nat.mul_le_mul_right k rank)
  intro x hx light v hv
  by_contra miss
  have zero : span (ZMod 2) B ≤ LinearMap.ker (LinearMap.proj v : Bits V →ₗ[ZMod 2] ZMod 2) := by
    apply span_le.mpr
    intro y hy
    exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ miss (Set.mem_biUnion hy ne))
  exact hv (LinearMap.mem_ker.mp (zero (spans ⟨hx,light⟩)))

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Extracting disjoint column pairs that act as unit vectors -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Function Relations
open scoped Classical

variable {s n : ℕ} {I V : Type}

private def pos (p : Fin s × Bool) : Fin (2*s+1) :=
  ⟨2*p.1.val + (if p.2 then 1 else 0),by split <;> omega⟩

private theorem pos_inj : Injective (pos (s := s)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  cases u <;> cases v <;> simp [pos,Fin.ext_iff] <;> omega

private theorem extract (A : I → Bits V) (a : Fin n → V) (b : Fin n → I) (r : Bits V)
    (diag : ∀ i, A (b i) (a i) - r (a i) = 1)
    (off : ∀ i j, i < j → A (b i) (a j) = r (a j))
    (f : Fin (2*s+1) ↪o Fin n) (u v : ZMod 2)
    (same : ∀ i j, i < j → r (a (f i)) = u ∧ A (b (f j)) (a (f i)) = v) :
    ∃ (c : Fin s → I) (x : Fin s × Bool → V), Injective c ∧ Units A c x := by
  have ne (i) : A (b i) (a i) ≠ r (a i) := by
    intro eq
    have h := diag i
    rw [eq,sub_self] at h
    exact zero_ne_one h
  have ia : Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (ne i (by rw [eq]; exact off i j h)).elim
    · exact h
    exact (ne j (by rw [← eq]; exact off j i h)).elim
  have ib : Injective b := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (ne j (by rw [← eq]; exact off i j h)).elim
    · exact h
    exact (ne i (by rw [eq]; exact off j i h)).elim
  let l (i : Fin s) := pos (i,false)
  let h (i : Fin s) := pos (i,true)
  have lt (i) : l i < h i := by simp [l,h,pos,Fin.lt_def]
  have apart (i j) (ij : i < j) : h i < l j := by
    simp [l,h,pos,Fin.lt_def]
    omega
  have upper (i) : h i < Fin.last (2*s) := by
    simp [h,pos,Fin.lt_def]
    omega
  have eq (i) : r (a (f (l i))) = r (a (f (h i))) :=
    (same _ _ (lt i)).1.trans (same _ _ (upper i)).1.symm
  refine ⟨fun i ↦ b (f (l i)),a ∘ f ∘ pos,?_,ia.comp (f.injective.comp pos_inj),?_⟩
  · intro i j hij
    exact congrArg Prod.fst (pos_inj (f.injective (ib hij)))
  intro i j
  change A (b (f (l i))) (a (f (l j))) - A (b (f (l i))) (a (f (h j))) = _
  rcases lt_trichotomy i j with ij|rfl|ji
  · have lo := (lt i).trans (apart i j ij)
    rw [ite_eq_right ij.ne,off _ _ (f.strictMono lo),off _ _ (f.strictMono (lo.trans (lt j))),
      eq j,sub_self]
  · rw [ite_eq_left rfl,off _ _ (f.strictMono (lt i)),← eq i,diag]
  have hi := apart j i ji
  rw [ite_eq_right ji.ne.symm,(same _ _ ((lt j).trans hi)).2,(same _ _ hi).2,sub_self]

theorem oneList :
    open Matrix Module Binary Cap Saturation in
    open Replication in
    ∀ s : ℕ, ∃ n : ℕ, ∀ {I V : Type} [Fintype I] (A : I → Bits V),
      n ≤ Fintype.card I → Injective A →
        ∃ (a : Fin s → I) (x : Fin s × Bool → V), Injective a ∧ Units A a x := by
  intro s
  obtain ⟨n,ramsey⟩ := DirectedPaths.pairRamsey 4 (2*s+1) (by decide)
  refine ⟨2^n,?_⟩
  intro I V _ A large inj
  have size : 2^n < 2 * (univ.image A).card := by
    rw [card_image_of_injective _ inj,card_univ]
    have := Nat.one_le_pow n 2 (by decide)
    omega
  obtain ⟨a,d,r,_,hd,diag,off⟩ := Block.Stair.triangular n _ size
  choose b hb using fun i ↦ (show ∃ t, A t = d i by
    obtain ⟨t,_,ht⟩ := mem_image.mp (hd i)
    exact ⟨t,ht⟩)
  let code : (ZMod 2 × ZMod 2) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨S,card,c,same⟩ := ramsey n le_rfl (fun i j _ ↦ code (r (a i),d j (a i)))
  let f := S.orderEmbOfFin card
  refine extract A a b r (by simpa only [hb] using diag) (by simpa only [hb] using off)
    f (code.symm c).1 (code.symm c).2 ?_
  intro i j lt
  have h : code (r (a (f i)),d (f j) (a (f i))) = c :=
    same _ (S.orderEmbOfFin_mem card i) _ (S.orderEmbOfFin_mem card j) (f.strictMono lt)
  rw [hb]
  exact Prod.mk.inj (code.eq_symm_apply.mpr h)

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Exchanging the two ends of independently movable pairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Finset
open scoped Classical

/-- In the reference assignment only the second endpoint of each pair
belongs to its named branch. Flipping a pair replaces that contribution
by the first endpoint's contribution, leaving every other site fixed. -/
theorem exchange :
    open Matrix Module Binary Function Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {E V I J R : Type} [Fintype V] [Fintype R] (a z : E → V) (A : I → Bits V)
      (x : R × Bool → V) (g : R → J), Injective x → Movable a z x (g ∘ Prod.fst) →
        ∃ B : I → Bits J, ∀ b : Bits R, ∃ t, Star a z t ∧
          ∀ i j, grouped A t i j = B i j +
            ∑ h, if g h = j then b h * (A i (x (h,false)) - A i (x (h,true))) else 0 := by
  rintro E V I J R _ _ a z A x g inj ⟨base,move⟩
  obtain ⟨ref,_,fixed,initial⟩ := move Prod.snd
  refine ⟨grouped A ref,fun b ↦ ?_⟩
  let pick : R × Bool → Bool := fun p ↦ if b p.1 = 0 then p.2 else !p.2
  obtain ⟨t,star,same,chosen⟩ := move pick
  refine ⟨t,star,fun i j ↦ ?_⟩
  let changeAt (v : V) :=
    (if t v = some j then A i v else 0) - (if ref v = some j then A i v else 0)
  have restrict : (∑ p, changeAt (x p)) = grouped A t i j - grouped A ref i j := by
    rw [grouped,grouped,← sum_sub_distrib]
    refine Fintype.sum_of_injective x inj _ _ ?_ (fun _ ↦ rfl)
    intro v off
    rw [same v off,fixed v off,sub_self]
  rw [add_comm,← sub_eq_iff_eq_add,← restrict,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (b h) with bit|bit <;>
    by_cases branch : g h = j <;>
      simp [changeAt,chosen,initial,pick,bit,branch]

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Removing the sparse errors of a binary triangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Function Module Binary
open scoped Classical

variable {V : Type} [Fintype V]

private theorem weight_three {u v w : Bits V} (hu : wt u ≤ 1) (hv : wt v ≤ 1)
    (hw : wt w ≤ 1) : wt (u + v - w) ≤ 3 := by
  have sub : support (u + v - w) ⊆ support u ∪ support v ∪ support w := by
    intro i hi
    by_contra bad
    simp only [Set.mem_union,mem_support,not_or,not_not] at bad
    exact hi (by simp [bad.1.1,bad.1.2,bad.2])
  have size := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (support u) (support v)
  unfold wt at *
  omega

/-- Any error that survives outside the cover has odd parity there. -/
private theorem outside_one {U : Space V} {S : Set V} {x a : Bits V}
    (ha : a ∈ U) (light : wt (x-a) ≤ 1) (out : x ∉ U ⊔ Pair.onSet ⊤ S) :
    ∑ i : ↥(Sᶜ : Set V), (x-a) i = 1 := by
  have miss : ¬ support (x-a) ⊆ S := by
    intro sub
    exact out (Submodule.mem_sup.mpr ⟨a,ha,x-a,Pair.mem_onSet.mpr ⟨Submodule.mem_top,sub⟩,
      add_sub_cancel a x⟩)
  obtain ⟨i,hi,off⟩ := Set.not_subset.mp miss
  rw [Fintype.sum_eq_single (⟨i,off⟩ : ↥(Sᶜ : Set V))]
  · exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hi
  · intro j ne
    exact by_contra fun nz ↦ ne (Subtype.ext (Set.ncard_le_one_iff_subsingleton.mp light nz hi))

theorem reduceTriangle :
    open Finset Matrix Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {V : Type} [Fintype V] (U : Space V),
      ∃ W : Space V, finrank (ZMod 2) W ≤ 4 * finrank (ZMod 2) U ∧
        ∀ x y, SparseOn U x → SparseOn U y → SparseOn U (x+y) →
          x ∈ W ∨ y ∈ W ∨ x+y ∈ W := by
  intro V _ U
  obtain ⟨S,small,covers⟩ := cover U 3
  refine ⟨U ⊔ Pair.onSet ⊤ S,?_,?_⟩
  · have dim : finrank (ZMod 2) (Pair.onSet ⊤ S) ≤ S.ncard := by
      rw [Pair.onSet,← finrank_sectionSpace_eq_finrank_inf_ker,
        ← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
      simpa only [finrank_pi] using (sectionSpace (⊤ : Space V) S).finrank_le
    rw [show 4 * finrank (ZMod 2) U =
      finrank (ZMod 2) U + 3 * finrank (ZMod 2) U by omega]
    exact (Nat.le_add_right _ _).trans
      ((Submodule.finrank_sup_add_finrank_inf_eq U (Pair.onSet ⊤ S)).le.trans
        (Nat.add_le_add_left (dim.trans small) _))
  rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩ ⟨c,hc,hz⟩
  have mem : (x-a) + (y-b) - (x+y-c) ∈ U := by
    rw [show (x-a) + (y-b) - (x+y-c) = c - (a+b) by abel]
    exact U.sub_mem hc (U.add_mem ha hb)
  have sub := covers _ mem (weight_three hx hy hz)
  have zero : ∑ i : ↥(Sᶜ : Set V), ((x-a) i + (y-b) i - (x+y-c) i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by_contra fun nz ↦ i.property (sub nz)
  by_contra! bad
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,outside_one ha hx bad.1,
    outside_one hb hy bad.2.1,outside_one hc hz bad.2.2] at zero
  exact (by decide : (1 : ZMod 2) + 1 - 1 ≠ 0) zero

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Applying an invertible change of row coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Binary Matrix Function Finset
open scoped Classical

theorem onto :
    open Module Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V),
      LinearIndependent (ZMod 2) A ↔ Surjective (applyRows A) := by
  intro I V _ _ A
  have pairing (c : Bits I) (x : Bits V) :
      (∑ i, c i • A i) ⬝ᵥ x = c ⬝ᵥ applyRows A x := by
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
    rfl
  constructor
  · intro ind y
    change y ∈ LinearMap.range (applyRows A)
    rw [← dual_dual (LinearMap.range (applyRows A))]
    refine mem_dual.mpr fun c hc ↦ ?_
    have rel : ∑ i, c i • A i = 0 := by
      apply dotProduct_eq_zero
      intro x
      rw [pairing,dotProduct_comm]
      exact mem_dual.mp hc _ ⟨x,rfl⟩
    rw [show c = 0 from funext (Fintype.linearIndependent_iff.mp ind _ rel),zero_dotProduct]
  intro surj
  refine Fintype.linearIndependent_iff.mpr fun c rel i ↦ ?_
  obtain ⟨x,hx⟩ := surj (Pi.single i 1)
  have h := pairing c x
  rw [rel,zero_dotProduct,hx,dotProduct_single,mul_one] at h
  exact h.symm

private theorem by_columns {I V : Type} [Fintype V] (A C : I → Bits V)
    (M : Bits I →ₗ[ZMod 2] Bits I)
    (eq : ∀ v, M (fun i ↦ C i v) = fun i ↦ A i v) (x : Bits V) :
    M (applyRows C x) = applyRows A x := by
  have cols (B : I → Bits V) : applyRows B x = ∑ v, x v • (fun i ↦ B i v) := by
    funext i
    rw [Finset.sum_apply]
    exact dotProduct_comm (B i) x
  rw [cols,cols,map_sum]
  exact sum_congr rfl fun v _ ↦ by rw [map_smul,eq]

theorem exchangeRows :
    open Module Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (S : Set V)
      (M : Bits I →ₗ[ZMod 2] Bits I), Bijective M →
      Even A → LinearIndependent (ZMod 2) (restrictions A S) →
        ∃ C, Even C ∧ LinearIndependent (ZMod 2) (restrictions C S) ∧
          ∀ x, M (applyRows C x) = applyRows A x := by
  intro I V _ _ A S M bij even ind
  let e := LinearEquiv.ofBijective M bij
  let C (i : I) (v : V) := e.symm (fun j ↦ A j v) i
  have cols (v : V) : M (fun i ↦ C i v) = fun i ↦ A i v :=
    e.apply_symm_apply _
  have eq := by_columns A C M cols
  refine ⟨C,?_,?_,eq⟩
  · have zero : applyRows A 1 = 0 := by
      funext i
      change A i ⬝ᵥ (1 : Bits V) = 0
      simpa [dotProduct] using even i
    have vanish := bij.1 ((eq 1).trans (zero.trans (map_zero M).symm))
    intro i
    have h : C i ⬝ᵥ (1 : Bits V) = 0 := congrFun vanish i
    simpa [dotProduct] using h
  apply (onto _).mpr
  intro y
  obtain ⟨x,hx⟩ := (onto _).mp ind (M y)
  exact ⟨x,bij.1 ((by_columns (restrictions A S) (restrictions C S) M
    (fun v ↦ cols v.val) x).trans hx)⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Independent representatives of disjoint pairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Module

theorem transversal :
    open Finset Matrix Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {V J : Type} [Fintype V] [Fintype J] (W : Space V) (x : J × Bool → Bits V),
      LinearIndependent (ZMod 2) x →
      (∀ i, x (i,false) ∈ W ∨ x (i,true) ∈ W ∨ x (i,false) + x (i,true) ∈ W) →
        Fintype.card J ≤ finrank (ZMod 2) W := by
  intro V J _ _ W x ind hit
  have pick (i : J) : ∃ d : Bool → ZMod 2, (∃ b, d b = 1) ∧
      (∑ b, d b • x (i,b)) ∈ W := by
    rcases hit i with h|h|h
    · exact ⟨Pi.single false 1,⟨false,by simp⟩,by simpa [Fintype.sum_bool] using h⟩
    · exact ⟨Pi.single true 1,⟨true,by simp⟩,by simpa [Fintype.sum_bool] using h⟩
    exact ⟨1,⟨false,rfl⟩,by simpa [Fintype.sum_bool,add_comm] using h⟩
  choose d live mem using pick
  let y (i : J) : W := ⟨_,mem i⟩
  have independent : LinearIndependent (ZMod 2) y := by
    refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
    have h : ∑ t : J × Bool, (c t.1 * d t.1 t.2) • x t = 0 := by
      have eq := congrArg W.subtype zero
      rw [Fintype.sum_prod_type]
      simpa only [map_sum,map_smul,map_zero,y,Submodule.subtype_apply,
        Finset.smul_sum,mul_smul] using eq
    obtain ⟨b,hb⟩ := live i
    have van := Fintype.linearIndependent_iff.mp ind (fun t ↦ c t.1 * d t.1 t.2) h (i,b)
    simpa [hb] using van
  exact independent.fintype_card_le_finrank

theorem triangleCount :
    open Finset Matrix Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {V J : Type} [Fintype V] [Fintype J] (U : Space V) (x : J × Bool → Bits V),
      LinearIndependent (ZMod 2) x →
      (∀ i, SparseOn U (x (i,false)) ∧ SparseOn U (x (i,true)) ∧
        SparseOn U (x (i,false) + x (i,true))) →
          Fintype.card J ≤ 4 * finrank (ZMod 2) U := by
  intro V J _ _ U x ind sparse
  obtain ⟨W,bound,hit⟩ := reduceTriangle U
  refine (transversal W x ind ?_).trans bound
  intro i
  obtain ⟨a,b,c⟩ := sparse i
  exact hit _ _ a b c

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Correct the exceptional columns and subtract template rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {S T X Y : Set V} {D : Set I} {b : I → Bits V}

private def spread (S B : Set V) : Bits (↥B) →ₗ[ZMod 2] Bits (↥S) where
  toFun x v := if h : v.val ∈ B then x ⟨_,h⟩ else 0
  map_add' x y := by ext v; by_cases h : v.val ∈ B <;> simp [h]
  map_smul' c x := by ext v; by_cases h : v.val ∈ B <;> simp [h]

theorem repair_of_templates (give : (
    ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (D : Set I)
      (S X Y : Set V), Best A D S X Y →
        ∀ i, ∃ j ∈ D, {v ∈ S \ (X ∪ Y) | A i v ≠ A j v}.ncard ≤ 1)) :
    ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (D : Set I)
      (S X Y : Set V), Best A D S X Y → SmallCorrection A S (3*D.ncard) := by
  intro I V _ _ A D S X Y best
  let R := restrictions A S '' D
  let U := Submodule.span (ZMod 2) R
  let B := X ∪ Y
  let f := spread S B
  have dim : finrank (ZMod 2) U ≤ D.ncard :=
    (finrank_span_le_ncard _ (Set.toFinite R)).trans Set.ncard_image_le
  have size : finrank (ZMod 2) (LinearMap.range f) ≤ X.ncard + Y.ncard := by
    apply (LinearMap.finrank_range_le f).trans
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact Set.ncard_union_le _ _
  refine ⟨U ⊔ LinearMap.range f,?_,?_⟩
  · refine ((Nat.le_add_right _ _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range f))).trans ?_
    refine (Nat.add_le_add dim size).trans ?_
    have := best.2.1
    have := best.2.2.1
    omega
  intro i
  obtain ⟨j,hj,few⟩ := give A D S X Y best i
  let x : Bits (↥B) := fun v ↦ A i v - A j v
  have inU : restrictions A S j ∈ U := Submodule.subset_span ⟨j,hj,rfl⟩
  refine ⟨restrictions A S j + f x,Submodule.mem_sup.mpr
    ⟨_,inU,_,⟨x,rfl⟩,rfl⟩,?_⟩
  rw [wt,← Set.ncard_image_of_injective (f := (Subtype.val : S → V)) _ Subtype.val_injective]
  apply le_trans _ few
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨v,hv,rfl⟩
  change A i v - (A j v + f x v) ≠ 0 at hv
  by_cases mem : v.val ∈ B
  · simp [f,spread,x,mem] at hv
  refine ⟨⟨v.property,mem⟩,?_⟩
  simpa [f,spread,mem,sub_eq_zero] using hv

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Extracting a square array and switching its columns independently -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Matrix Module Function Submodule
open scoped Classical

private theorem columns_of_rows {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (ZMod 2)) (ind : LinearIndependent (ZMod 2) M.row)
    (eq : Fintype.card I = Fintype.card J) : LinearIndependent (ZMod 2) M.col := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
    ← rank_eq_finrank_span_cols,rank_eq_finrank_span_row,finrank_span_eq_card ind,eq]

theorem basisColumns :
    open Finset Binary Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {V I J : Type} [Fintype V] [Fintype I] [Fintype J] (A : I → Bits V)
      (Y : Set V) (x : J → V), LinearIndependent (ZMod 2) (restrictions A Y) →
      Fintype.card I = Y.ncard → Injective x → Set.range x ⊆ Y →
        ∃ f : J → I, Injective f ∧ Independent (A ∘ f) x := by
  intro V I J _ _ _ A Y x ind size inj sub
  let g : J → Y := fun j ↦ ⟨x j,sub (Set.mem_range_self _)⟩
  have ig : Injective g := fun _ _ eq ↦ inj (congrArg Subtype.val eq)
  let M : Matrix I Y (ZMod 2) := Matrix.of (restrictions A Y)
  have full := columns_of_rows M ind (by
    rw [← Nat.card_eq_fintype_card (α := ↥Y),Nat.card_coe_set_eq,size])
  let N := M.submatrix id g
  have cols : LinearIndependent (ZMod 2) N.col := full.comp g ig
  obtain ⟨B,_,_,spans,rows⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) N.row) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at spans
  have same : span (ZMod 2) (Set.range (N.row ∘ (Subtype.val : B → I))) =
      span (ZMod 2) (Set.range N.row) := by
    rw [Set.range_comp,Subtype.range_coe]
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr spans)
  have hr : LinearIndependent (ZMod 2) (N.row ∘ (Subtype.val : B → I)) := rows
  have eq : Fintype.card J = Fintype.card B := by
    rw [← finrank_span_eq_card cols,← finrank_span_eq_card hr,same,
      ← N.rank_eq_finrank_span_cols,N.rank_eq_finrank_span_row]
  let e := Fintype.equivOfCardEq eq
  let f := (Subtype.val : B → I) ∘ e
  exact ⟨f,Subtype.val_injective.comp e.injective,
    columns_of_rows (N.submatrix f id) (hr.comp e e.injective) rfl⟩

theorem pickSquare :
    open Finset Binary Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {I V : Type} [Fintype I] (A : I → Bits V) (x : I → V)
      (f : Bits I → (Bits I →ₗ[ZMod 2] Bits I)), Independent A x →
      (∀ b i j, f b (Pi.single j 1) i = f 0 (Pi.single j 1) i + b j * A i (x j)) →
        ∃ b, Bijective (f b) := by
  intro I V _ A x f ind toggle
  let c (b : Bits I) (j : I) := f b (Pi.single j 1)
  have diff : (fun j ↦ c 1 j - c 0 j) = (fun j i ↦ A i (x j)) := by
    funext j i
    simp only [c,Pi.sub_apply,toggle 1,Pi.one_apply,one_mul,add_sub_cancel_left]
  obtain ⟨b,chosen⟩ := alternatives (c 1) (c 0) (by rw [diff]; exact ind)
  let s : Bits I := fun i ↦ if b i then 1 else 0
  have eq : c s = (fun j ↦ if b j then c 1 j else c 0 j) := by
    funext j i
    cases h : b j <;> simp [c,toggle s,toggle 1,s,h]
  rw [← eq] at chosen
  have inj : Injective (f s) := by
    intro u v same
    have van : ∑ i, (u-v) i • c s i = 0 := by
      have units : ∑ i, (u-v) i • (Pi.single i 1 : Bits I) = u-v := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      simpa only [map_sum,map_smul,c,map_sub,same,sub_self] using congrArg (f s) units
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp chosen (u-v) van))
  exact ⟨s,inj,Finite.injective_iff_surjective.mp inj⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Trimming each list of distinguishing coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Function

variable {I V : Type} {A : I → Bits V} {X : Set V} {D : Set I}

private theorem add_row {i : I} (inj : Set.InjOn (restrictions A X) D)
    (new : ∀ j ∈ D, restrictions A X i ≠ restrictions A X j) :
    Set.InjOn (restrictions A X) (insert i D) := by
  rintro j (rfl|hj) l (rfl|hl) eq
  · rfl
  · exact (new _ hl eq).elim
  · exact (new _ hj eq.symm).elim
  exact inj hj hl eq

private theorem trim [Fintype I] [Fintype V] (inj : Set.InjOn (restrictions A X) D) :
    ∃ Y ⊆ X, Y.ncard ≤ D.ncard ∧ Set.InjOn (restrictions A Y) D := by
  induction D, Set.toFinite D using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.empty_subset _,by simp,Set.injOn_empty _⟩
  | @insert i D fresh _ ih =>
    obtain ⟨Y,sub,size,old⟩ := ih (inj.mono (Set.subset_insert _ _))
    rw [Set.ncard_insert_of_notMem fresh]
    by_cases hit : ∃ j ∈ D, restrictions A Y i = restrictions A Y j
    · obtain ⟨j,hj,eq⟩ := hit
      have ne : restrictions A X i ≠ restrictions A X j := by
        intro h
        exact fresh ((inj (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hj) h).symm ▸ hj)
      obtain ⟨v,diff⟩ := Function.ne_iff.mp ne
      have back {k l} (h : restrictions A (insert v.val Y) k = restrictions A (insert v.val Y) l) :
          restrictions A Y k = restrictions A Y l :=
        funext fun u ↦ congrFun h ⟨u.val,Set.mem_insert_of_mem _ u.property⟩
      refine ⟨insert v.val Y,Set.insert_subset v.property sub,
        (Set.ncard_insert_le ..).trans (Nat.add_le_add_right size _),
        add_row (fun _ hk _ hl h ↦ old hk hl (back h)) ?_⟩
      intro l hl h
      have same := old hj hl (eq.symm.trans (back h))
      subst l
      exact diff (congrFun h ⟨v.val,Set.mem_insert _ _⟩)
    exact ⟨Y,sub,Nat.le_succ_of_le size,add_row old (fun j hj h ↦ hit ⟨j,hj,h⟩)⟩

theorem choose :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (S : Set V),
      ∃ D X Y, Best A D S X Y := by
  intro I V _ _ A S
  let candidates := {D : Set I | ∃ X Y, Split A D S X Y}
  have empty : ∅ ∈ candidates :=
    ⟨∅,∅,Set.empty_subset _,Set.empty_subset _,by simp,Set.injOn_empty _,Set.injOn_empty _⟩
  obtain ⟨D,⟨X,Y,xs,ys,off,ix,iy⟩,best⟩ :=
    Set.exists_max_image candidates Set.ncard candidates.toFinite ⟨_,empty⟩
  obtain ⟨X',sx,nx,hx⟩ := trim ix
  obtain ⟨Y',sy,ny,hy⟩ := trim iy
  exact ⟨D,X',Y',⟨sx.trans xs,sy.trans ys,off.mono sx sy,hx,hy⟩,nx,ny,
    fun D' U V h ↦ best D' ⟨U,V,h⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # The rows on a spanning set of marked labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Binary Relations Function Module TableEdit TableCut
open scoped Classical

theorem freeRows :
    open Finset Matrix Cap Saturation in
    open Replication in
    open PotentialTable in
    ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I]
      (T : Relations.Rel F V) (H : Set (F ⊕ V)) (p : I → F) (f : Chart I (F ⊕ V)),
      charted T H p f → EvenMarks T → Even (rows f) := by
  rintro F V I _ _ _ T H p f ⟨_,_,_,eq⟩ even i
  have mem : entry f i ∈ Block.center T H := by
    rw [← eq]
    exact ⟨_,rfl⟩
  exact even _ mem.1

theorem rowsIndependent :
    open Finset Matrix Cap Saturation in
    open Replication in
    open PotentialTable in
    ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I]
      (T : Relations.Rel F V) (H : Set (F ⊕ V)) (p : I → F) (f : Chart I (F ⊕ V)),
      charted T H p f →
        Fintype.card I = finrank (ZMod 2) (Block.center T H) ∧
        ∀ X : Set V, Spans (Block.center T H) (Sum.inr '' X) →
          LinearIndependent (ZMod 2) (restrictions (rows f) X) := by
  rintro F V I _ _ _ T H p f ⟨_,_,ident,eq⟩
  have inj : Injective f := by
    intro x y same
    funext i
    rw [← ident x i,← ident y i,same]
  constructor
  · rw [← eq,LinearMap.finrank_range_of_inj inj,finrank_pi]
  intro X spans
  let S : Set (F ⊕ V) := Sum.inr '' X
  let W := Block.center T H
  have ker : W ⊓ LinearMap.ker (restrictCoords (ZMod 2) S) = ⊥ := by
    have dim := finrank_map_add_finrank_inf_ker W (restrictCoords (ZMod 2) S)
    change finrank (ZMod 2) (W.map (restrictCoords (ZMod 2) S)) = finrank (ZMod 2) W at spans
    rw [spans] at dim
    exact Submodule.finrank_eq_zero.mp (Nat.add_eq_left.mp dim)
  let r := (restrictCoords (ZMod 2) X).comp ((marks F V).comp f)
  refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
  have sum : (∑ j, c j • (Pi.single j 1 : Bits I)) = c := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have read : r c = 0 := by
    rw [← sum,map_sum]
    simp only [map_smul]
    exact zero
  have mem : f c ∈ W ⊓ LinearMap.ker (restrictCoords (ZMod 2) S) := by
    refine ⟨eq.le (show f c ∈ LinearMap.range f from ⟨c,rfl⟩),LinearMap.mem_ker.mpr ?_⟩
    funext e
    obtain ⟨_,v,hv,rfl⟩ := e
    exact congrFun read ⟨v,hv⟩
  rw [ker,Submodule.mem_bot] at mem
  exact congrFun (inj (mem.trans (map_zero f).symm)) i

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # A strip switch changes only its own column -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Finset Matrix
open scoped Classical

theorem changes :
    open Module Binary Function Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {E F V W J : Type} [Fintype V] [Fintype J] (a z : E → V) (l r : F → W)
      (o : W) (q : V → W) (x : PairIndex J → V)
      (u : Bits (PairIndex J) → V → W ⊕ PairIndex J), Injective x → scheme a z l r o q x u →
        ∀ (A : PairIndex J → Bits V) b i j,
          stripMap A u b (Pi.single j 1) i =
            stripMap A u 0 (Pi.single j 1) i + b j * A i (x j) := by
  rintro E F V W J _ _ a z l r o q x u inj ⟨_,_,fixed,chosen⟩ A b i j
  change (collect A (u b) i ∘ Sum.inr) ⬝ᵥ Pi.single j 1 =
    (collect A (u 0) i ∘ Sum.inr) ⬝ᵥ Pi.single j 1 + _
  rw [dotProduct_single,dotProduct_single,mul_one,mul_one,Function.comp_apply,
    Function.comp_apply,add_comm,← sub_eq_iff_eq_add]
  let changeAt (v : V) :=
    (if u b v = Sum.inr j then A i v else 0) - (if u 0 v = Sum.inr j then A i v else 0)
  have restrict : (∑ k, changeAt (x k)) =
      collect A (u b) i (.inr j) - collect A (u 0) i (.inr j) := by
    rw [collect,collect,← sum_sub_distrib]
    refine Fintype.sum_of_injective x inj _ _ ?_ ?_
    · intro v off
      rw [fixed b v off,sub_self]
    intro k
    by_cases h : b k = 0 <;> simp [changeAt,chosen,h]
  rw [← restrict,Fintype.sum_eq_single j]
  · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (b j) with bit|bit <;>
      simp [changeAt,chosen,bit]
  intro k ne
  by_cases bit : b k = 0 <;> simp [changeAt,chosen,bit,ne]

end GroupOptimization.DeltaModularIP.Shared.Switch
