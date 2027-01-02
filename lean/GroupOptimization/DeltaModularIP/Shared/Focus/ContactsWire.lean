import GroupOptimization.DeltaModularIP.Shared.Device.Cut

/-! # The center of a partition and the readings seen in each block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

/-- The interface allows one center reading to be seen by several blocks.
A word can be removed on a block while keeping every reading precisely
when all the readings seen in that block vanish. -/
structure View (U : Space E) (Z : Space M) (p : E → C)
    (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  image : U.map f = Z
  cover : ∀ j, ∃ c, j ∈ q c
  remove : ∀ x ∈ U, ∀ c, Set.EqOn (f x) 0 (q c) ↔
    (fiber p c).indicator x ∈ U ⊓ LinearMap.ker f

def seen (q : C → Set M) (A : Set C) : Set M := {i | ∃ c ∈ A, i ∈ q c}

def ports (U : Space E) (D R : Set E) : Set R :=
  {j | ∀ x ∈ U, Set.EqOn x 0 D → x j.val = 0}

def units (M : Type) (i : M) : Set M := {i}

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Vanishing on a collection of center readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem View.zero (h : View U Z p q f) (hx : x ∈ U) (off : f x = 0) (c : C) :
    (fiber p c).indicator x ∈ U ⊓ LinearMap.ker f :=
  (h.remove x hx c).mp fun _ _ ↦ congrFun off _

theorem View.off (h : View U Z p q f) (hx : x ∈ U) (c : C)
    (off : Set.EqOn x 0 (fiber p c)) : Set.EqOn (f x) 0 (q c) := by
  apply (h.remove x hx c).mpr
  have eq : (fiber p c).indicator x = 0 := by
    funext i
    by_cases hi : i ∈ fiber p c
    · rw [Set.indicator_of_mem hi,off hi]
    exact Set.indicator_of_notMem hi _
  rw [eq]
  exact Submodule.zero_mem _

theorem wholeView :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ x ∈ U, ∀ A : Set C,
        Set.EqOn (f x) 0 (seen q A) ↔ (p ⁻¹' A).indicator x ∈ U ⊓ LinearMap.ker f := by
  intro E M C _ _ _ U Z p q f h x hx A
  constructor
  · intro off
    let B := univ.filter fun c ↦ c ∈ A
    have parts (c : C) (hc : c ∈ B) :
        (fiber p c).indicator x ∈ U ⊓ LinearMap.ker f :=
      (h.remove x hx c).mp (fun i hi ↦ off ⟨c,(mem_filter.mp hc).2,hi⟩)
    have split : (p ⁻¹' A).indicator x = ∑ c ∈ B, (fiber p c).indicator x := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : p i ∈ A
      · rw [sum_eq_single_of_mem (p i) (by simp [B,hi])]
        · rw [Set.indicator_of_mem (show i ∈ p ⁻¹' A from hi),
            Set.indicator_of_mem (show i ∈ fiber p (p i) from rfl)]
        exact fun c _ ne ↦ Set.indicator_of_notMem (show i ∉ fiber p c from Ne.symm ne) x
      rw [Set.indicator_of_notMem (show i ∉ p ⁻¹' A from hi) x]
      refine (sum_eq_zero fun c hc ↦ Set.indicator_of_notMem ?_ x).symm
      exact fun eq ↦ hi ((show p i = c from eq).symm ▸ (mem_filter.mp hc).2)
    rw [split]
    exact Submodule.sum_mem _ parts
  intro small i hi
  obtain ⟨c,hc,hit⟩ := hi
  apply (h.remove x hx c).mpr _ hit
  have eq : (fiber p c).indicator x = (fiber p c).indicator ((p ⁻¹' A).indicator x) := by
    funext e
    by_cases he : p e = c <;> simp [fiber,he,hc]
  rw [eq]
  exact h.zero small.1 (LinearMap.mem_ker.mp small.2) c

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Recovering the equations when the center is a graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}
    {V : Type} {G : Mark.Ends M V}

def Model (U : Space E) (p : E → C) :=
  ∃ (V : Type) (_ : Fintype V) (A : Space E) (g : Bits E →ₗ[ZMod 2] Bits V),
    U = A ⊓ LinearMap.ker g ∧ Pair.Cells A p g

def Partitions [Fintype E] (U : Space E) (P : Set E → Prop) :=
  ∃ (C : Type) (_ : Fintype C) (p : E → C), Partition U P 2 p ∧ Model U p

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Graph presentation by minimal tests on a partition into small shores -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U W R : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

/-- The direct sum, on the original labels, of the supported sections in all blocks.
We require closure of a word under all selections of blocks, including the full set. -/
def pieces (W : Space E) (p : E → C) : Space E where
  carrier := {x | ∀ B : Set C, (p ⁻¹' B).indicator x ∈ W}
  add_mem' hx hy B := by
    convert W.add_mem (hx B) (hy B) using 1
    ext i
    by_cases h : p i ∈ B <;> simp [h]
  zero_mem' B := by simp
  smul_mem' a x hx B := by
    convert W.smul_mem a (hx B) using 1
    ext i
    by_cases h : p i ∈ B <;> simp [h]

/-- Index the list by the actual elementary words, keeping all repetitions of edge ends. -/
abbrev ListIndex (A : Space E) := {z : Bits E // Pair.Elementary A z}

def tests [Fintype E] (A : Space E) : Bits E →ₗ[ZMod 2] Bits (ListIndex A) :=
  LinearMap.pi fun z ↦ dotProductBilin (ZMod 2) (ZMod 2) z.val

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Independent local readings with a common linear consistency test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}
    {V : Type} {G : Mark.Ends M V}
    {B : Type} {g : (C → Bits M) →ₗ[ZMod 2] Bits B}

def isolate (c : C) (z : Bits M) : C → Bits M := fun i ↦ if i = c then z else 0

def Use (q : C → Set M) (g : (C → Bits M) →ₗ[ZMod 2] Bits B) :=
  ∀ x y : C → Bits M, (∀ c, Set.EqOn (x c) (y c) (q c)) → g x = g y

def Accept (Z : Space M) (q : C → Set M) (g : (C → Bits M) →ₗ[ZMod 2] Bits B) :=
  ∀ x : C → Bits M, (∀ c, x c ∈ Z) →
    (g x = 0 ↔ ∃ z ∈ Z, ∀ c, Set.EqOn (x c) z (q c))

def Contact [Fintype B] (Z : Space M) (g : (C → Bits M) →ₗ[ZMod 2] Bits B) :=
  ∀ c, ∃ W : Set B, Nat.card W ≤ 3 ∧ ∀ z ∈ Z,
    let y := g (isolate c z)
    support y ⊆ W ∧ ∑ j, y j = 0

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Reassembling unions of blocks through a one-reading center -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem merge :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ {J : Type} (d : C → J),
        View U Z (d ∘ p) (fun j ↦ seen q (fiber d j)) f := by
  intro E M C _ _ _ U Z p q f h J d
  refine ⟨h.image,?_,?_⟩
  · intro j
    obtain ⟨c,hc⟩ := h.cover j
    exact ⟨d c,c,rfl,hc⟩
  exact fun x hx j ↦ wholeView U Z p q f h x hx (fiber d j)

theorem View.maps (h : View U Z p q f) (hx : x ∈ U) : f x ∈ Z :=
  h.image ▸ (show f x ∈ U.map f from ⟨_,hx,rfl⟩)

theorem View.lift (h : View U Z p q f) {z : Bits M} (hz : z ∈ Z) :
    ∃ x ∈ U, f x = z := by
  rw [← h.image] at hz
  exact hz

theorem View.same (h : View U Z p q f) (hx : x ∈ U) (hy : y ∈ U)
    (eq : Set.EqOn x y (fiber p c)) : Set.EqOn (f x) (f y) (q c) := by
  have z := h.off (U.sub_mem hx hy) c (fun i hi ↦ sub_eq_zero.mpr (eq hi))
  rw [map_sub] at z
  exact fun i hi ↦ sub_eq_zero.mp (z hi)

variable {a : E → M}

theorem View.action (h : View U Z a (units M) f) (hx : x ∈ U) (B : Set M)
    (keep : (a ⁻¹' B).indicator x ∈ U) :
    f ((a ⁻¹' B).indicator x) = B.indicator (f x) := by
  funext j
  by_cases hj : j ∈ B
  · rw [Set.indicator_of_mem hj]
    apply h.same keep hx (c := j) _ (show j ∈ units M j from rfl)
    intro i hi
    exact Set.indicator_of_mem (show i ∈ a ⁻¹' B by change a i ∈ B; rwa [show a i = j from hi]) x
  rw [Set.indicator_of_notMem hj]
  apply h.off keep j _ (show j ∈ units M j from rfl)
  intro i hi
  exact Set.indicator_of_notMem (show i ∉ a ⁻¹' B from fun h ↦ hj ((show a i = j from hi) ▸ h)) _

theorem seen_units (B : Set M) : seen (units M) B = B := by
  ext i
  simp [seen,units]

theorem View.keep [Fintype E] [Fintype M] (h : View U Z a (units M) f)
    (hx : x ∈ U) (B : Set M) (keep : B.indicator (f x) ∈ Z) :
    (a ⁻¹' B).indicator x ∈ U := by
  obtain ⟨y,hy,image⟩ := h.lift keep
  have first := wholeView _ _ _ _ _ h (x-y) (U.sub_mem hx hy) B
  have last := wholeView _ _ _ _ _ h y hy Bᶜ
  rw [seen_units,map_sub,image] at first
  rw [seen_units,image] at last
  have u := (first.mp (fun i hi ↦ by simp [hi])).1
  have v := (last.mp (fun i hi ↦ Set.indicator_of_notMem hi _)).1
  have eq : (a ⁻¹' B).indicator (x-y) + (y-(a ⁻¹' Bᶜ).indicator y) = (a ⁻¹' B).indicator x := by
    funext i
    by_cases hi : a i ∈ B <;> simp [hi]
  exact eq ▸ U.add_mem u (U.sub_mem hy v)

theorem combined :
    ∀ {E M I C : Type} [Fintype E] [Fintype M] [Fintype I] [Fintype C]
      (U : Space E) (Z : Space M) (X : Space I) (p : E → M) (a : M → C)
      (q : C → Set I) (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits M →ₗ[ZMod 2] Bits I),
      View U Z p (units M) f → View Z X a q g → View U X (a ∘ p) q (g.comp f) := by
  intro E M I C _ _ _ _ U Z X p a q f g h l
  refine ⟨?_,l.cover,?_⟩
  · rw [Submodule.map_comp,h.image,l.image]
  intro x hx c
  have test := l.remove _ (h.maps hx) c
  rw [LinearMap.comp_apply,test]
  change _ ↔ (p ⁻¹' fiber a c).indicator x ∈ _
  constructor
  · rintro ⟨mem,dead⟩
    have keep := h.keep hx _ mem
    exact ⟨keep,LinearMap.mem_ker.mpr (by
      rw [LinearMap.comp_apply,h.action hx _ keep]; exact dead)⟩
  rintro ⟨mem,dead⟩
  rw [← h.action hx _ mem]
  exact ⟨h.maps mem,dead⟩

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # The consistency test for a cographic center -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}
    {V : Type} {G : Mark.Ends M V}
    {B : Type} {g : (C → Bits M) →ₗ[ZMod 2] Bits B}

def owner (H : Set V) (i : M) (v w : V) : V ⊕ M :=
  if v ∈ H then Sum.inl v else if w ∈ H then Sum.inl w else Sum.inr i

def first (G : Mark.Ends M V) (H : Set V) (i : M) :=
  owner H i (G.tail i) (G.head i)

def last (G : Mark.Ends M V) (H : Set V) (i : M) :=
  owner H i (G.head i) (G.tail i)

def packet (G : Mark.Ends M V) (H : Set V) (c : V ⊕ M) : Set M :=
  {i | first G H i = c ∨ last G H i = c}

/-- Every selected vertex is the center of a three-edge star. -/
def Stars (G : Mark.Ends M V) (H : Set V) :=
  ∀ v ∈ H, ∃ e a, Injective e ∧ Mark.IsStar G e v a

def values (a : M → C) : (C → Bits M) →ₗ[ZMod 2] Bits M where
  toFun x i := x (a i) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For unselected vertices check the ordinary graph balance.
On an edge with two selected ends check that they give the same bit.
On all other edges the two owners already coincide. -/
def test [Fintype M] (G : Mark.Ends M V) (H : Set V) :
    ((V ⊕ M) → Bits M) →ₗ[ZMod 2] Bits (V ⊕ M) :=
  LinearMap.pi fun c ↦ Sum.elim
    (fun v ↦ if v ∈ H then 0 else
      (dotProductBilin (ZMod 2) (ZMod 2) (G.diff (Pi.single v 1))).comp (values (first G H)))
    (fun i ↦ (LinearMap.proj i).comp (values (first G H) - values (last G H))) c

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # The two kinds of consistency equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark

variable {M V : Type} {G : Ends M V} {H : Set V} {v : V} {i : M}
    {x y : (V ⊕ M) → Bits M} {z : Bits M}

theorem test_vertex [Fintype M] (x : (V ⊕ M) → Bits M) (v : V) :
    test G H x (.inl v) = if v ∈ H then 0 else
      G.diff (Pi.single v 1) ⬝ᵥ values (first G H) x := by
  by_cases hv : v ∈ H <;> simp [test,hv]

theorem test_edge [Fintype M] (x : (V ⊕ M) → Bits M) (i : M) :
    test G H x (.inr i) = x (first G H i) i - x (last G H i) i := rfl

theorem use_test [Fintype M] (G : Mark.Ends M V) (H : Set V) :
    Use (packet G H) (test G H) := by
  intro x y eq
  have same : values (first G H) x = values (first G H) y :=
    funext fun i ↦ eq _ (show i ∈ packet G H (first G H i) from Or.inl rfl)
  funext c
  cases c with
  | inl v => rw [test_vertex,test_vertex,same]
  | inr i =>
    rw [test_edge,test_edge]
    exact congrArg₂ (· - ·) (congrFun same i)
      (eq _ (show i ∈ packet G H (last G H i) from Or.inr rfl))

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Testing balances at unassigned vertices and at the shared edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark

variable {M V : Type} {G : Ends M V} {H : Set V} {v : V} {i : M}
    {x y : (V ⊕ M) → Bits M} {z : Bits M}

theorem uses_first (i : M) : i ∈ packet G H (first G H i) := Or.inl rfl

theorem uses_last (i : M) : i ∈ packet G H (last G H i) := Or.inr rfl

theorem test_agree [Fintype M] (hx : test G H x = 0) (c : V ⊕ M) :
    Set.EqOn (x c) (values (first G H) x) (packet G H c) := by
  rintro i (rfl|rfl)
  · rfl
  have eq := congrFun hx (Sum.inr i)
  rw [test_edge,Pi.zero_apply,sub_eq_zero] at eq
  exact eq.symm

theorem balanced [Fintype M] [Fintype V] :
    z ∈ dual (tension G) ↔ ∀ v : V, G.diff (Pi.single v 1) ⬝ᵥ z = 0 := by
  constructor
  · exact fun h v ↦ mem_dual.mp h _ ⟨_,rfl⟩
  intro test
  apply mem_dual.mpr
  rintro _ ⟨u,rfl⟩
  have expand : u = ∑ v, u v • (Pi.single v 1 : Bits V) := by
    funext v
    rw [Finset.sum_apply,Fintype.sum_eq_single v]
    · simp
    intro i ne
    rw [Pi.smul_apply,Pi.single_eq_of_ne ne.symm,smul_zero]
  rw [expand,map_sum,sum_dotProduct]
  exact sum_eq_zero fun v _ ↦ by rw [map_smul,smul_dotProduct,test v,smul_zero]

theorem test_accept [Fintype M] [Fintype V] :
    Accept (dual (tension G)) (packet G H) (test G H) := by
  intro x cycles
  constructor
  · intro hx
    refine ⟨values (first G H) x,balanced.mpr ?_,test_agree hx⟩
    intro v
    by_cases hv : v ∈ H
    · have good := balanced.mp (cycles (.inl v)) v
      refine Eq.trans ?_ good
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ packet G H (.inl v)
      · rw [test_agree hx (.inl v) hi]
      have ht : G.tail i ≠ v := by
        intro e
        apply hi
        exact .inl (by simp [first,owner,e,hv])
      have hh : G.head i ≠ v := by
        intro e
        apply hi
        exact .inr (by simp [last,owner,e,hv])
      have zero : G.diff (Pi.single v 1) i = 0 := by
        change (Pi.single v 1 : Bits V) (G.head i) - (Pi.single v 1 : Bits V) (G.tail i) = _
        rw [Pi.single_eq_of_ne ht,Pi.single_eq_of_ne hh,sub_self]
      rw [zero,zero_mul,zero_mul]
    have off := congrFun hx (Sum.inl v)
    rwa [test_vertex,ite_eq_right hv,Pi.zero_apply] at off
  rintro ⟨w,hw,same⟩
  have eq : values (first G H) x = w := funext fun i ↦ same _ (uses_first i)
  funext c
  cases c with
  | inl v => simp [test_vertex,eq,balanced.mp hw v]
  | inr i => rw [test_edge,same _ (uses_first i),same _ (uses_last i),sub_self]; rfl

theorem wireTest :
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {M V : Type} [Fintype M] [Fintype V] (G : Mark.Ends M V) (H : Set V),
      Use (packet G H) (test G H) ∧ Accept (dual (Mark.tension G)) (packet G H) (test G H) := fun G H ↦ ⟨use_test G H,test_accept⟩

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Rank and size of the visible readings in a block -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Relations Block Function Module
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D R : Set E}

/-- Every word zero on the block is zero at its ports. Rank-nullity
therefore bounds the second projection by the block projection. -/
theorem portRank :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E : Type} [Fintype E] (U : Space E) (D R : Set E), Simplifies U R →
      finrank (ZMod 2) (project (project U R) (ports U D R)) ≤
        finrank (ZMod 2) (project U D) := by
  intro E _ U D R _
  let f := (restrictCoords (ZMod 2) (ports U D R)).comp (restrictCoords (ZMod 2) R)
  have sub : U ⊓ LinearMap.ker (restrictCoords (ZMod 2) D) ≤ U ⊓ LinearMap.ker f := by
    rintro x ⟨hx,zero⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
    exact i.property x hx (fun j hj ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨j,hj⟩)
  have left := finrank_map_add_finrank_inf_ker U f
  have right := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) D)
  have le := Submodule.finrank_mono sub
  rw [project,project,project,← Submodule.map_comp]
  change finrank (ZMod 2) (U.map f) ≤ _
  omega

theorem port_count (hr : Simplifies U R) {n : ℕ}
    (rank : finrank (ZMod 2) (project U D) ≤ n) : (ports U D R).ncard < 2^n := by
  rw [← Nat.card_coe_set_eq]
  exact (simpleBound _ hr.simple _).trans_le
    (Nat.pow_le_pow_right (by decide) ((portRank U D R hr).trans rank))

theorem portSmall (U : Space E) (D R : Set E) (hr : Simplifies U R)
    (rank : finrank (ZMod 2) (project U D) ≤ 1) : (ports U D R).Subsingleton :=
  Set.ncard_le_one_iff_subsingleton.mp (by have := port_count hr rank; omega)

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # The three nonzero directions of a represented binary plane -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Relations Block Function Module
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D R : Set E}

omit [Fintype E] in
private theorem sum_port (hr : Simplifies U R) (represented : Wing.Shows U D Set.univ)
    {i j : R} (hi : i ∈ ports U D R) (hj : j ∈ ports U D R) (ne : i ≠ j) :
    ∃ k ∈ ports U D R, k ≠ i ∧ k ≠ j ∧ ∀ x ∈ U, x k.val = x i.val + x j.val := by
  have diff : ∃ x ∈ U, x i.val ≠ x j.val := by
    by_contra! all
    exact ne (Subtype.ext (hr.distinct _ i.property _ j.property all))
  obtain ⟨y,hy,ny⟩ := diff
  let col : E → (Bits E →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  let a := col i.val + col j.val
  have reads : Wing.Reads U D a := by
    intro x hx off
    change x i.val + x j.val = 0
    have zero : Set.EqOn x 0 D := fun u hu ↦ off u hu
    rw [hi x hx zero,hj x hx zero,zero_add]
  have nz : a y ≠ 0 := (by decide : ∀ b c : ZMod 2, b ≠ c → b+c ≠ 0) _ _ ny
  obtain ⟨v,_,readV⟩ := represented a reads ⟨y,hy,nz⟩
  obtain ⟨w,hw,copy⟩ := (hr.cover v).resolve_left (fun all ↦ nz ((readV _ hy).symm.trans (all _ hy)))
  let k : R := ⟨w,hw⟩
  have eq (x) (hx : x ∈ U) : x k.val = x i.val + x j.val := (copy _ hx).symm.trans (readV _ hx)
  refine ⟨k,?_,?_,?_,eq⟩
  · exact fun x hx off ↦ (eq x hx).trans (reads x hx (fun _ hl ↦ off hl))
  · intro same
    obtain ⟨x,hx,live⟩ := hr.live _ j.property
    have e := eq _ hx
    rw [same] at e
    exact live (add_left_cancel (e.symm.trans (add_zero _).symm))
  · intro same
    obtain ⟨x,hx,live⟩ := hr.live _ i.property
    have e := eq _ hx
    rw [same] at e
    exact live (add_right_cancel (e.symm.trans (zero_add _).symm))

/-- Two distinct ports force their sum, exhausting the three possible readings. -/
theorem portShape :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E : Type} [Fintype E] (U : Space E) (D R : Set E), Simplifies U R →
      finrank (ZMod 2) (project U D) ≤ 2 →
      (finrank (ZMod 2) (project U D) ≤ 1 ∨ Wing.Shows U D Set.univ) →
      Device.Shape (project U R) (ports U D R) := by
  intro E _ U D R hr rank state
  rcases state with low | represented
  · exact .inl (portSmall U D R hr low)
  by_cases small : (ports U D R).Subsingleton
  · exact .inl small
  obtain ⟨i,hi,j,hj,ne⟩ := Set.not_subsingleton_iff.mp small
  obtain ⟨k,hk,ki,kj,eq⟩ := sum_port hr represented hi hj ne
  let e : Fin 3 → R := ![i,j,k]
  have inj : Injective e := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [e] at h ⊢ <;> grind
  have sub : Set.range e ⊆ ports U D R := by
    rintro _ ⟨u,rfl⟩
    fin_cases u
    · exact hi
    · exact hj
    · exact hk
  have card : (Set.range e).ncard = 3 := by rw [Set.ncard_range_of_injective inj,Nat.card_fin]
  have le := port_count hr rank
  have ran := Set.eq_of_subset_of_ncard_le sub (by omega)
  refine .inr ⟨e,inj,ran,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_project.mp hz
  change x i.val + x j.val + x k.val = 0
  rw [eq _ hx,CharTwo.add_self_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Endpoints of the readings seen by a block in a graphic center -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Module Relations
open scoped Classical

private theorem prescribe {M : Type} [Fintype M] {Z : Space M} (four : InternalFour Z)
    {i j : M} (ne : i ≠ j) (x y : ZMod 2) : ∃ z ∈ Z, z i = x ∧ z j = y := by
  let S : Set M := {i,j}
  have size : Nat.card S = 2 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_eq_two.mpr ⟨i,j,ne,rfl⟩
  have full : project Z S = ⊤ := by
    have total := Set.ncard_add_ncard_compl S
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := M)] at total
    have large := four.1
    have lower := (four.2 S).1.trans (cutOrder_le_finrank_project Z S)
    have upper := (project Z S).finrank_le
    rw [finrank_pi,← Nat.card_eq_fintype_card] at upper
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,← Nat.card_eq_fintype_card]
    omega
  have hit : (fun k : S ↦ if k.val = i then x else y) ∈ project Z S := by
    rw [full]
    exact Submodule.mem_top
  obtain ⟨z,hz,eq⟩ := mem_project.mp hit
  exact ⟨z,hz,by simpa using congrFun eq ⟨i,.inl rfl⟩,
    by simpa [ne.symm] using congrFun eq ⟨j,.inr rfl⟩⟩

theorem triangleTest :
    open Finset Matrix Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {M : Type} [Fintype M] (Z : Space M) (e : Fin 3 → M), InternalFour Z →
      Injective e → (∀ z ∈ Z, Device.parity e z = 0) → Triangle Z e := by
  intro M _ Z e four inj parity
  have sum (z) (hz : z ∈ Z) : z (e 2) = z (e 0) + z (e 1) :=
    (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ (parity z hz)
  refine ⟨inj,fun x y z ↦ ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,rfl,rfl,rfl⟩
    exact sum u hu
  rintro rfl
  obtain ⟨u,hu,hx,hy⟩ := prescribe four (inj.ne (by decide : (0 : Fin 3) ≠ 1)) x y
  exact ⟨u,hu,hx,hy,by rw [sum u hu,hx,hy]⟩

theorem graphContacts :
    open Finset Matrix Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {M V : Type} [Fintype M] [Fintype V] (G : Mark.Ends M V) (S : Set M),
      InternalFour (Mark.tension G) → Device.Shape (Mark.tension G) S →
        ∃ T : Set V, Nat.card T ≤ 3 ∧ ∀ i ∈ S, G.head i ∈ T ∧ G.tail i ∈ T := by
  intro M V _ _ G S four shape
  rcases shape with small | ⟨e,inj,rfl,parity⟩
  · by_cases hit : S.Nonempty
    · obtain ⟨i,hi⟩ := hit
      refine ⟨{G.head i,G.tail i},?_,?_⟩
      · rw [Nat.card_coe_set_eq]
        apply (Set.ncard_insert_le _ _).trans
        rw [Set.ncard_singleton]
        decide
      intro j hj
      rw [small hj hi]
      simp
    exact ⟨∅,by simp,fun i hi ↦ (hit ⟨i,hi⟩).elim⟩
  obtain ⟨a,ainj,h₀,h₁,h₂⟩ := Mark.cycle G e (triangleTest _ e four inj parity)
  refine ⟨Set.range a,?_,?_⟩
  · rw [Nat.card_coe_set_eq,Set.ncard_range_of_injective ainj,Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have ends {i : M} {j k : Fin 3} (h : Mark.Meets G i (a j) (a k)) :
      G.head i ∈ Set.range a ∧ G.tail i ∈ Set.range a := by
    rcases h with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · exact ⟨⟨k,hh.symm⟩,⟨j,ht.symm⟩⟩
    exact ⟨⟨j,hh.symm⟩,⟨k,ht.symm⟩⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ends h₀
  · exact ends h₁
  exact ends h₂

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Cut bounds for views of a partition -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Module Binary Relations Pair Device.Cuts
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    {U : Space E} {Z : Space M} {f : Bits E →ₗ[ZMod 2] Bits M}

private theorem mem_sides (whole : (
    open Finset Matrix Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ x ∈ U, ∀ A : Set C,
        Set.EqOn (f x) 0 (seen q A) ↔ (p ⁻¹' A).indicator x ∈ U ⊓ LinearMap.ker f)) {p : E → C} {q : C → Set M}
    (view : View U Z p q f) (A : Set C) {x : Bits E} (hx : x ∈ U)
    (zero : Set.EqOn (f x) 0 (seen q A)) : x ∈ sides U (p ⁻¹' A) := by
  have h := ((whole U Z p q f view x hx A).mp zero).1
  refine Submodule.mem_sup.mpr ⟨_,mem_onSet.mpr ⟨h,Set.support_indicator_subset⟩,
    _,mem_onSet.mpr ⟨U.sub_mem hx h,?_⟩,add_sub_cancel _ _⟩
  intro i hi hiA
  exact hi (sub_eq_zero.mpr (Set.indicator_of_mem hiA x).symm)

theorem viewOrder_of_parts (whole : (
    open Finset Matrix Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ x ∈ U, ∀ A : Set C,
        Set.EqOn (f x) 0 (seen q A) ↔ (p ⁻¹' A).indicator x ∈ U ⊓ LinearMap.ker f)) :
    open Finset Matrix Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ A : Set C,
        cutOrder U (p ⁻¹' A) ≤ finrank (ZMod 2) (project Z (seen q A)) := by
  intro E M C _ _ _ U Z p q f view A
  let g := (restrictCoords (ZMod 2) (seen q A)).comp f
  have sub : U ⊓ LinearMap.ker g ≤ sides U (p ⁻¹' A) := by
    rintro x ⟨hx,hz⟩
    exact mem_sides whole view A hx fun i hi ↦ congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩
  have bound := Submodule.finrank_mono sub
  have dim := finrank_map_add_finrank_inf_ker U g
  have order := Device.Cuts.rank U (p ⁻¹' A)
  rw [← view.image,project,← Submodule.map_comp]
  change _ ≤ finrank (ZMod 2) (U.map g)
  linarith!

private theorem lift_side (whole : (
    open Finset Matrix Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ x ∈ U, ∀ A : Set C,
        Set.EqOn (f x) 0 (seen q A) ↔ (p ⁻¹' A).indicator x ∈ U ⊓ LinearMap.ker f)) {p : E → M}
    (view : View U Z p (units M) f) (A : Set M) :
    onSet Z A ≤ (onSet U (p ⁻¹' A)).map f := by
  intro z hz
  obtain ⟨hit,sub⟩ := mem_onSet.mp hz
  rw [← view.image] at hit
  obtain ⟨x,hx,rfl⟩ := hit
  have zero : Set.EqOn (f x) 0 (seen (units M) Aᶜ) := by
    rintro i ⟨j,hj,hij⟩
    change i = j at hij
    subst j
    exact by_contra fun nz ↦ hj (sub nz)
  obtain ⟨hu,hk⟩ := (whole U Z p (units M) f view x hx Aᶜ).mp zero
  refine ⟨_,mem_onSet.mpr ⟨U.sub_mem hx hu,?_⟩,?_⟩
  · intro i hi
    by_contra hn
    exact hi (sub_eq_zero.mpr (Set.indicator_of_mem (show i ∈ p ⁻¹' Aᶜ from hn) x).symm)
  · rw [map_sub,LinearMap.mem_ker.mp hk,sub_zero]

theorem unitOrder_of_parts (whole : (
    open Finset Matrix Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ x ∈ U, ∀ A : Set C,
        Set.EqOn (f x) 0 (seen q A) ↔ (p ⁻¹' A).indicator x ∈ U ⊓ LinearMap.ker f)) :
    open Finset Matrix Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (Z : Space M)
      (p : E → M) (f : Bits E →ₗ[ZMod 2] Bits M), View U Z p (units M) f →
      ∀ A : Set M, cutOrder U (p ⁻¹' A) ≤ cutOrder Z A := by
  intro E M _ _ U Z p f view A
  have sub : sides Z A ≤ (sides U (p ⁻¹' A)).map f := by
    rw [sides,sides,Submodule.map_sup]
    exact sup_le_sup (lift_side whole view A) (lift_side whole view Aᶜ)
  have ker : U ⊓ LinearMap.ker f ≤ sides U (p ⁻¹' A) ⊓ LinearMap.ker f := by
    rintro x ⟨hx,hz⟩
    exact ⟨mem_sides whole view A hx (fun i _ ↦ congrFun (LinearMap.mem_ker.mp hz) i),hz⟩
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_mono ker
  have dim := finrank_map_add_finrank_inf_ker U f
  rw [view.image] at dim
  have := finrank_map_add_finrank_inf_ker (sides U (p ⁻¹' A)) f
  have := Device.Cuts.rank U (p ⁻¹' A)
  have := Device.Cuts.rank Z A
  linarith!

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Coalescing blocks that see the same single reading -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Block

theorem coalesce_of_parts (mrg : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ {J : Type} (d : C → J),
        View U Z (d ∘ p) (fun j ↦ seen q (fiber d j)) f)) (ord : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (Z : Space M)
      (p : E → M) (f : Bits E →ₗ[ZMod 2] Bits M), View U Z p (units M) f →
      ∀ A : Set M, cutOrder U (p ⁻¹' A) ≤ cutOrder Z A)) (small : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) →
      ∀ A : Set C, (seen q A).ncard ≤ 10 → P (p ⁻¹' A)))
    (many : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) → 11 ≤ Fintype.card M)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) →
      (∀ c, (q c).Subsingleton) →
        ∃ a : E → M, View U Z a (units M) f ∧ Tangle Z 10 (fun A ↦ P (a ⁻¹' A)) := by
  intro E M C _ _ _ U Z p q f view P tangle fibers single
  have size := many U Z p q f view P tangle fibers
  obtain ⟨m⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card M by omega)
  have choose (c : C) : ∃ i : M, ∀ j ∈ q c, j = i := by
    by_cases h : (q c).Nonempty
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ hj ↦ single c hj hi⟩
    exact ⟨m,fun j hj ↦ (h ⟨j,hj⟩).elim⟩
  choose d hd using choose
  have cover (i : M) : seen q (fiber d i) = {i} := by
    ext j
    constructor
    · rintro ⟨c,hc,hj⟩
      exact (hd c j hj).trans hc
    rintro (rfl : j = i)
    obtain ⟨c,hc⟩ := view.cover j
    exact ⟨c,(hd c j hc).symm,hc⟩
  have merged := mrg U Z p q f view d
  rw [show (fun i ↦ seen q (fiber d i)) = units M from funext cover] at merged
  have bound := ord U Z (d ∘ p) f merged
  refine ⟨d ∘ p,merged,?_,?_,?_⟩
  · intro A ha
    exact tangle.orient _ ((bound A).trans ha)
  · intro A B D ha hb hd pa pb pd eq
    apply tangle.avoid _ _ _ ((bound A).trans ha) ((bound B).trans hb)
      ((bound D).trans hd) pa pb pd
    rw [← Set.preimage_union,← Set.preimage_union,eq,Set.preimage_univ]
  · intro i
    apply small U Z p q f view P tangle fibers (fiber d i)
    rw [cover,Set.ncard_singleton]
    decide

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Possible outputs of an isolated packet -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Relations Mark Finset Function
open scoped Classical

namespace Wire

variable {M V : Type} [Fintype M] {G : Ends M V} {H : Set V}
    {x : (V ⊕ M) → Bits M} {z : Bits M} {c : V ⊕ M}

/-- An edge can contribute at its unselected ends, or on the edge itself
if both ends are selected. -/
def Place (G : Ends M V) (H : Set V) (i : M) : V ⊕ M → Prop
  | .inl u => u ∉ H ∧ Incident G i u
  | .inr j => i = j ∧ G.tail i ∈ H ∧ G.head i ∈ H

theorem locate {d : V ⊕ M} (hit : d ∈ support (test G H (isolate c z))) :
    ∃ i ∈ packet G H c, Place G H i d := by
  rw [mem_support] at hit
  cases d with
  | inl u =>
    rw [test_vertex] at hit
    split at hit
    · exact (hit rfl).elim
    next hu =>
      obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero hit
      refine ⟨i,Or.inl ?_,hu,?_⟩
      · by_contra ne
        exact nz (by simp [values,isolate,ne])
      by_contra h
      simp only [Incident,not_or] at h
      exact nz (by simp [Ends.diff,h.1,h.2])
  | inr i =>
    rw [test_edge] at hit
    refine ⟨i,?_,rfl,?_⟩
    · by_contra h
      change ¬ (first G H i = c ∨ last G H i = c) at h
      exact hit (by simp [isolate,(not_or.mp h).1,(not_or.mp h).2])
    by_contra h
    have eq : first G H i = last G H i := by
      unfold first last owner
      split_ifs <;> grind
    exact hit (by rw [eq,sub_self])

omit [Fintype M] in
theorem selected {v : V} {i : M} (hi : i ∈ packet G H (.inl v)) :
    v ∈ H ∧ Incident G i v := by
  simp only [packet,Set.mem_ofPred_eq,first,last,owner,Incident] at *
  split_ifs at hi <;> grind

omit [Fintype M] in
theorem unselected {j i : M} (hi : i ∈ packet G H (.inr j)) :
    i = j ∧ G.tail i ∉ H ∧ G.head i ∉ H := by
  simp only [packet,Set.mem_ofPred_eq,first,last,owner] at hi
  split_ifs at hi <;> grind

omit [Fintype M] in
theorem place_star {v a : V} {i : M} {d : V ⊕ M} (hv : v ∈ H)
    (meet : Meets G i v a) (hd : Place G H i d) :
    d = if a ∈ H then .inr i else .inl a := by
  unfold Meets at meet
  cases d <;> simp only [Place,Incident] at hd <;> split <;> grind

end Wire

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Cancellation of the two endpoint contributions of each wire -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Relations Mark Finset Function
open scoped Classical

namespace Wire

variable {M V : Type} [Fintype M] {G : Ends M V} {H : Set V}
    {x : (V ⊕ M) → Bits M} {z : Bits M} {c : V ⊕ M}

/-- Use the local flow at a selected vertex, where it has zero balance. -/
def localFlow (G : Ends M V) (H : Set V) (x : (V ⊕ M) → Bits M) (v : V) : Bits M :=
  if v ∈ H then x (.inl v) else values (first G H) x

omit [Fintype M] in
private theorem term (i : M) (v : V) :
    G.diff (Pi.single v 1) i * localFlow G H x v i =
      (if G.head i = v then x (last G H i) i else 0) -
      (if G.tail i = v then x (first G H i) i else 0) := by
  change ((Pi.single v 1 : Bits V) (G.head i) - (Pi.single v 1 : Bits V) (G.tail i)) * _ = _
  rw [sub_mul]
  congr 1
  · by_cases h : G.head i = v
    · subst v
      by_cases hv : G.head i ∈ H
      · simp [localFlow,last,owner,hv]
      simp [localFlow,last,first,owner,hv,values]
    simp [h]
  · by_cases h : G.tail i = v
    · subst v
      by_cases hv : G.tail i ∈ H
      · simp [localFlow,first,owner,hv]
      simp [localFlow,hv,values]
    simp [h]

theorem parity [Fintype V] (G : Ends M V) (H : Set V)
    (flows : ∀ c, x c ∈ dual (tension G)) : ∑ j, test G H x j = 0 := by
  have vertex (v : V) : test G H x (.inl v) = G.diff (Pi.single v 1) ⬝ᵥ localFlow G H x v := by
    rw [test_vertex,localFlow]
    split
    · exact (mem_dual.mp (flows (.inl v)) _ ⟨_,rfl⟩).symm
    rfl
  rw [Fintype.sum_sum_type]
  simp only [vertex,dotProduct,term,test_edge]
  rw [sum_comm,← sum_add_distrib]
  exact sum_eq_zero fun i _ ↦ by simp [sum_sub_distrib]

end Wire

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Three contacts suffice for each packet of the cographic center -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Relations Mark Finset Function
open scoped Classical

namespace Wire

variable {M V : Type} [Fintype M] {G : Ends M V} {H : Set V}
    {x : (V ⊕ M) → Bits M} {z : Bits M} {c : V ⊕ M}

omit [Fintype M] in
theorem bound (stars : Stars G H) (c : V ⊕ M) :
    ∃ W : Set (V ⊕ M), Nat.card W ≤ 3 ∧ ∀ i ∈ packet G H c, ∀ d, Place G H i d → d ∈ W := by
  cases c with
  | inl v =>
    by_cases hv : v ∈ H
    · obtain ⟨e,a,_,star⟩ := stars v hv
      let r : Fin 3 → V ⊕ M := fun k ↦ if a k ∈ H then .inr (e k) else .inl (a k)
      refine ⟨Set.range r,(Nat.card_le_card_of_surjective (Set.rangeFactorization r)
        Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _),?_⟩
      intro i hi d hd
      obtain ⟨k,rfl⟩ := star.2.2.2 i (selected hi).2
      exact ⟨k,(place_star hv (star.2.2.1 k) hd).symm⟩
    exact ⟨∅,by simp,fun _ hi ↦ (hv (selected hi).1).elim⟩
  | inr j =>
    let r : Fin 2 → V ⊕ M := ![.inl (G.tail j),.inl (G.head j)]
    refine ⟨Set.range r,(Nat.card_le_card_of_surjective (Set.rangeFactorization r)
      Set.rangeFactorization_surjective).trans (by rw [Nat.card_fin]; decide),?_⟩
    intro i hi d hd
    obtain ⟨rfl,out,_⟩ := unselected hi
    cases d with
    | inl u =>
      rcases hd.2 with eq | eq
      · exact ⟨0,congrArg Sum.inl eq⟩
      exact ⟨1,congrArg Sum.inl eq⟩
    | inr k => exact (out hd.2.1).elim

end Wire

theorem wireContacts :
    open Matrix Module Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {M V : Type} [Fintype M] [Fintype V] (G : Mark.Ends M V) (H : Set V), Stars G H →
      Contact (dual (Mark.tension G)) (test G H) := by
  intro M V _ _ G H stars c
  obtain ⟨W,size,cover⟩ := Wire.bound stars c
  refine ⟨W,size,?_⟩
  intro z hz
  refine ⟨?_,Wire.parity G H ?_⟩
  · intro d hd
    obtain ⟨i,hi,place⟩ := Wire.locate hd
    exact cover i hi d place
  intro d
  unfold isolate
  split
  · exact hz
  exact Submodule.zero_mem _

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Evaluating equations on lifts of vertex potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Relations Binary Matrix
open scoped Classical

theorem evaluation :
    open Finset Module Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C V : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype V]
      (U : Space E) (G : Mark.Ends M V) (p : E → C) (q : C → Set M)
      (f : Bits E →ₗ[ZMod 2] Bits M),
      View U (Mark.tension G) p q f →
        let A := dual (U ⊓ LinearMap.ker f)
        ∃ g : Bits E →ₗ[ZMod 2] Bits V,
          dual U = A ⊓ LinearMap.ker g ∧
          ∀ x ∈ A, ∀ y ∈ U, ∀ z : Bits V, f y = G.diff z → x ⬝ᵥ y = g x ⬝ᵥ z := by
  intro E M C V _ _ _ _ U G p q f view
  have lift (i : V) : ∃ y ∈ U, f y = G.diff (Pi.single i 1) := by
    change G.diff (Pi.single i 1) ∈ U.map f
    rw [view.image]
    exact ⟨_,rfl⟩
  choose v mem val using lift
  let g := LinearMap.pi (fun i ↦ dotProductBilin (ZMod 2) (ZMod 2) (v i))
  have eval (x) (hx : x ∈ dual (U ⊓ LinearMap.ker f)) (y) (hy : y ∈ U)
      (z : Bits V) (eq : f y = G.diff z) : x ⬝ᵥ y = g x ⬝ᵥ z := by
    let w := ∑ i, z i • v i
    have hw : w ∈ U := U.sum_mem fun i _ ↦ U.smul_mem _ (mem i)
    have expand : (∑ i, z i • (Pi.single i 1 : Bits V)) = z := by
      funext i
      rw [Finset.sum_apply,Fintype.sum_eq_single i]
      · simp
      intro j ne
      rw [Pi.smul_apply,Pi.single_eq_of_ne ne.symm,smul_zero]
    have back : f w = G.diff z := by
      unfold w
      simp only [map_sum,map_smul,val]
      simp only [← map_smul G.diff,← map_sum G.diff,expand]
    have diff : y - w ∈ U ⊓ LinearMap.ker f :=
      ⟨U.sub_mem hy hw,LinearMap.mem_ker.mpr (by rw [map_sub,eq,back,sub_self])⟩
    have same := mem_dual.mp hx _ diff
    rw [sub_dotProduct,sub_eq_zero] at same
    rw [dotProduct_comm,same,dotProduct_comm (g x)]
    simp only [w,sum_dotProduct,smul_dotProduct,smul_eq_mul]
    rfl
  refine ⟨g,le_antisymm ?_ ?_,eval⟩
  · intro x hx
    refine ⟨dual_antitone inf_le_left hx,LinearMap.mem_ker.mpr ?_⟩
    exact funext fun i ↦ mem_dual.mp hx _ (mem i)
  rintro x ⟨hx,zero⟩
  refine mem_dual.mpr fun y hy ↦ ?_
  have tension : f y ∈ Mark.tension G := view.image ▸ (show f y ∈ U.map f from ⟨y,hy,rfl⟩)
  obtain ⟨z,hz⟩ := tension
  rw [dotProduct_comm,eval x hx y hy z hz.symm,LinearMap.mem_ker.mp zero,zero_dotProduct]

end GroupOptimization.DeltaModularIP.Shared.Focus
