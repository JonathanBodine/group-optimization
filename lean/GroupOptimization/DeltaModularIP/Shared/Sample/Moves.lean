import GroupOptimization.DeltaModularIP.Shared.Track.Cells
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Simultaneous sampling for finite lists of arbitrary length -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

def many (p : X × X → Prop) :=
  ∀ n : ℕ, ∃ f : Fin n → X, ∀ i j, i < j → p (f i,f j)

/-- Any finite collection of pair observations in the ultrafilter
is realized simultaneously on arbitrarily long ordered lists. -/
structure Series (X : Type) where
  pair : Ultrafilter (X × X)
  spread : ∀ {p : X × X → Prop}, (∀ᶠ x in pair, p x) → many p

def Series.one (G : Series X) := G.pair.map Prod.fst

end GroupOptimization.DeltaModularIP.Shared.Sample

end

/-! # Moving positions in a sequence of samples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

/-- A role is moving if it selects different coordinates on different samples. -/
def moves (G : Series X) (i : X → ℤ) :=
  ∀ᶠ z : X × X in G.pair, i z.1 ≠ i z.2

def fixed (G : Series X) (i : X → ℤ) :=
  ∀ᶠ z : X × X in G.pair, i z.1 = i z.2

end GroupOptimization.DeltaModularIP.Shared.Sample

end

/-! # The two marginals of an ordered sample agree -/

namespace GroupOptimization.DeltaModularIP.Shared.Sample

open Filter

theorem Series.triple {X : Type} (G : Series X) {p : X × X → Prop}
    (h : ∀ᶠ z in G.pair, p z) : ∃ x y z, p (x,y) ∧ p (x,z) ∧ p (y,z) := by
  obtain ⟨f,hit⟩ := G.spread h 3
  exact ⟨f 0,f 1,f 2,hit 0 1 (by decide),hit 0 2 (by decide),hit 1 2 (by decide)⟩

theorem project :
    open Finset Function in
    open scoped Classical in
    open Relations in
    ∀ {X : Type} (G : Series X) (p : X → Prop),
      ((∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in G.pair, p z.1) ∧
      ((∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in G.pair, p z.2) := by
  intro X G p
  have left : (∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in G.pair, p z.1 := Iff.rfl
  refine ⟨left,left.trans ?_⟩
  constructor
  · intro h
    by_contra bad
    have miss : ∀ᶠ z : X × X in G.pair, ¬p z.2 := Ultrafilter.eventually_not.mpr bad
    obtain ⟨_,_,_,xy,_,yz⟩ := G.triple (h.and miss)
    exact xy.2 yz.1
  intro h
  by_contra bad
  have miss : ∀ᶠ z : X × X in G.pair, ¬p z.1 := Ultrafilter.eventually_not.mpr bad
  obtain ⟨_,_,_,xy,_,yz⟩ := G.triple (h.and miss)
  exact yz.2 xy.1

theorem stable :
    open Finset Function in
    open scoped Classical in
    open Relations in
    ∀ {X I : Type} [Finite I] (G : Ultrafilter X) (f : X → I), ∃ i, ∀ᶠ x in G, f x = i := by
  intro X I _ G f
  by_contra bad
  have avoid : ∀ᶠ x in G, ∀ i, f x ≠ i :=
    eventually_all.mpr fun i ↦ Ultrafilter.eventually_not.mpr fun h ↦ bad ⟨i,h⟩
  obtain ⟨x,h⟩ := avoid.exists
  exact h (f x) rfl

end GroupOptimization.DeltaModularIP.Shared.Sample

/-! # Bounded local offsets stabilize -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

theorem boundedDiff (U : Ultrafilter X)
    (i j : X → ℤ) (d : ℤ) (small : ∀ᶠ x in U, |i x - j x| ≤ d) :
    ∃ t : ℤ, ∀ᶠ x in U, i x = j x + t := by
  let f (x : X) : Option (Fin (2*d.natAbs+1)) :=
    if h : |i x - j x| ≤ d then some ⟨(i x - j x + d).toNat,by
      rw [abs_le] at h
      omega⟩ else none
  obtain ⟨c,hc⟩ := stable U f
  obtain ⟨y,hy,ey⟩ := (small.and hc).exists
  refine ⟨i y - j y,?_⟩
  filter_upwards [small,hc] with x hx ex
  have e := ex.trans ey.symm
  simp only [f,dite_eq_left hx,dite_eq_left hy,Option.some.injEq] at e
  have ev := congrArg Fin.val e
  dsimp only at ev
  rw [abs_le] at hx hy
  omega

end GroupOptimization.DeltaModularIP.Shared.Sample

end

/-! # A moving position stays far from other samples and both ends -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

theorem separation :
    ∀ {X : Type} (G : Series X) (i j : X → ℤ), moves G i → ∀ d : ℤ,
      (∀ᶠ z : X × X in G.pair, d < |i z.1 - j z.2|) ∧
      (∀ᶠ z : X × X in G.pair, d < |i z.2 - j z.1|) := by
  intro X G i j move d
  constructor
  · by_contra bad
    have h := Ultrafilter.eventually_not.mpr bad
    obtain ⟨t,e⟩ := boundedDiff G.pair (fun z ↦ i z.1) (fun z ↦ j z.2) d
      (h.mono fun _ a ↦ le_of_not_gt a)
    obtain ⟨x,y,z,xy,xz,yz⟩ := G.triple (move.and e)
    exact xy.1 (xz.2.trans yz.2.symm)
  by_contra bad
  have h := Ultrafilter.eventually_not.mpr bad
  obtain ⟨t,e⟩ := boundedDiff G.pair (fun z ↦ i z.2) (fun z ↦ j z.1) d
    (h.mono fun _ a ↦ le_of_not_gt a)
  obtain ⟨x,y,z,xy,xz,yz⟩ := G.triple (move.and e)
  exact yz.1 (xy.2.trans xz.2.symm)

theorem interior :
    ∀ {X : Type} (G : Series X) (i n : X → ℤ), moves G i → fixed G n →
      (∀ᶠ x in G.one, 0 ≤ i x ∧ i x ≤ n x) →
      ∀ d : ℤ, ∀ᶠ x in G.one, d < i x ∧ i x + d < n x := by
  intro X G i n move fix bound d
  apply (project G _).1.mpr
  filter_upwards [(project G _).1.mp bound,fix,(separation G i (fun _ ↦ 0) move d).1,
    (separation G i n move d).1] with z h hz left right
  simp only [sub_zero,abs_of_nonneg h.1] at left
  rw [← hz,abs_of_nonpos (sub_nonpos.mpr h.2)] at right
  exact ⟨left,by omega⟩

end GroupOptimization.DeltaModularIP.Shared.Sample

end

/-! # Finite lists preserving prescribed observations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

theorem both :
    ∀ {X : Type} (G : Series X) {p : X → Prop}, (∀ᶠ x in G.one, p x) →
      ∀ᶠ z : X × X in G.pair, p z.1 ∧ p z.2 := by
  intro X G p h
  exact ((project G p).1.mp h).and ((project G p).2.mp h)

theorem lists :
    ∀ {X : Type} (G : Series X) {p : X → Prop} {q : X × X → Prop},
      (∀ᶠ x in G.one, p x) → (∀ᶠ z in G.pair, q z) → ∀ t : ℕ,
      ∃ f : Fin t → X, (∀ i, p (f i)) ∧ ∀ i j, i < j → q (f i,f j) := by
  intro X G p q single pair t
  obtain ⟨f,good⟩ := G.spread ((both G single).and pair) (t+1)
  exact ⟨fun i ↦ f i.castSucc,fun i ↦ (good _ _ i.castSucc_lt_last).1.1,
    fun _ _ h ↦ (good _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)).2⟩

end GroupOptimization.DeltaModularIP.Shared.Sample

end

namespace GroupOptimization.DeltaModularIP.Shared.Sample

open Filter
open scoped Classical

theorem splitMany :
    open Finset Function in
    open Relations in
    ∀ {X : Type} {p q : X × X → Prop}, many (fun z ↦ p z ∨ q z) → many p ∨ many q := by
  intro X p q both
  by_cases yes : many p
  · exact .inl yes
  right
  obtain ⟨n, bad⟩ := not_forall.mp yes
  intro m
  obtain ⟨r, select⟩ := Track.thin (max n m) 2
  obtain ⟨f, h⟩ := both r
  let col (i j) := decide (p (f i, f j))
  obtain ⟨e, same⟩ := select le_rfl (by decide : Fintype.card Bool ≤ 2) col
  let l := Fin.castLE (le_max_left n m)
  let u := Fin.castLE (le_max_right n m)
  refine ⟨f ∘ e ∘ u, ?_⟩
  intro i j ij
  apply (h (e (u i)) (e (u j)) (e.strictMono ij)).resolve_left
  intro found
  apply bad
  refine ⟨f ∘ e ∘ l, ?_⟩
  intro a b ab
  exact of_decide_eq_true ((same (l a) (l b) (u i) (u j) ab ij).trans (decide_eq_true found))

private theorem enlarge {X : Type} {p q : X × X → Prop} (hp : many p)
    (imp : ∀ z, p z → q z) : many q := by
  intro n
  obtain ⟨f, h⟩ := hp n
  exact ⟨f, fun i j ij ↦ imp _ (h i j ij)⟩

private theorem impossible {X : Type} {p : X × X → Prop} (h : ∀ z, ¬p z) : ¬many p := by
  intro all
  obtain ⟨f, hf⟩ := all 2
  exact h _ (hf 0 1 (by decide))

theorem realize :
    open Finset Function in
    open Relations in
    ∀ {X : Type} {p : X × X → Prop}, many p → ∃ G : Series X, ∀ᶠ z in G.pair, p z := by
  intro X p hp
  let F : Filter (X × X) :=
    { sets := {S | ¬many (fun z ↦ p z ∧ z ∉ S)}
      univ_sets := impossible (fun _ h ↦ h.2 (Set.mem_univ _))
      sets_of_superset := by
        intro S T h sub big
        exact h (enlarge big (fun _ w ↦ ⟨w.1, fun mem ↦ w.2 (sub mem)⟩))
      inter_sets := by
        intro S T hs ht big
        have union : many (fun z ↦ (p z ∧ z ∉ S) ∨ (p z ∧ z ∉ T)) :=
          enlarge big fun z h ↦ by
            by_cases inside : z ∈ S
            · exact .inr ⟨h.1, fun mem ↦ h.2 ⟨inside, mem⟩⟩
            · exact .inl ⟨h.1, inside⟩
        exact (splitMany union).elim hs ht }
  have proper : F.NeBot := by
    apply neBot_iff.mpr
    intro eq
    have bad : (∅ : Set (X × X)) ∈ F := by rw [eq]; simp
    exact bad (enlarge hp fun _ h ↦ ⟨h, Set.notMem_empty _⟩)
  have good {q : X × X → Prop} (event : ∀ᶠ z in Ultrafilter.of F, q z) : many q := by
    by_contra small
    have miss : ∀ᶠ z in F, ¬q z := by
      intro big
      exact small (enlarge big fun _ h ↦ by_contra h.2)
    obtain ⟨_, hit, no⟩ := (event.and (miss.filter_mono (Ultrafilter.of_le F))).exists
    exact no hit
  have keep : ∀ᶠ z in F, p z := impossible (fun _ h ↦ h.2 h.1)
  exact ⟨⟨Ultrafilter.of F, good⟩, keep.filter_mono (Ultrafilter.of_le F)⟩

end GroupOptimization.DeltaModularIP.Shared.Sample

/-! # Distinguishing rows by reversing a triangular sample -/

namespace GroupOptimization.DeltaModularIP.Shared.Sample

open Function

theorem distinguish :
    open Finset Filter in
    open scoped Classical in
    open Relations in
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : I → Bits J) (n : ℕ),
      2^n ≤ (Set.range A).ncard →
      ∃ (f : Fin n → I) (g : Fin n → J), Injective (A ∘ f) ∧ Injective g ∧
        ∀ i j, i < j → A (f i) (g i) ≠ A (f j) (g i) := by
  classical
  intro I J _ _ A n large
  rw [Set.ncard_eq_toFinset_card'] at large
  have size : 2^n < 2 * (Set.range A).toFinset.card := by
    have : 0 < 2^n := by positivity
    omega
  obtain ⟨g,d,r,_,mem,diag,off⟩ := Block.Stair.triangular n _ size
  choose f hf using fun i ↦ (show ∃ a, A a = d i from Set.mem_toFinset.mp (mem i))
  have ne (i) : d i (g i) ≠ r (g i) := by
    intro eq
    have h := diag i
    rw [eq, sub_self] at h
    exact zero_ne_one h
  have diff (i j) (lt : i < j) : d i ≠ d j := by
    intro eq
    exact ne j (by rw [← eq]; exact off i j lt)
  have row : Injective (A ∘ f) := by
    intro i j eq
    simp only [comp_apply, hf] at eq
    exact le_antisymm (le_of_not_gt fun lt ↦ diff j i lt eq.symm)
      (le_of_not_gt fun lt ↦ diff i j lt eq)
  have col : Injective g := by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (ne i (by rw [eq]; exact off i j lt)).elim
    · exact same
    exact (ne j (by rw [← eq]; exact off j i gt)).elim
  refine ⟨f ∘ Fin.rev, g ∘ Fin.rev, row.comp Fin.rev_injective, col.comp Fin.rev_injective, ?_⟩
  intro i j lt
  simp only [comp_apply, hf, off _ _ (Fin.rev_lt_rev.mpr lt)]
  exact ne i.rev

end GroupOptimization.DeltaModularIP.Shared.Sample
