import GroupOptimization.Combinatorics.PairRamsey
import GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal
import GroupOptimization.DeltaModularIP.Shared.Gain.WireQuotient
import Mathlib.Data.Finset.Sort

/-! # Odd port cycles force negative physical walks

A sheet on a balanced region colors exactly one literal over each
site. Both the unused-site edge and every transition join distinct
colors. An adjacent permutation would therefore have even support.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {D : Digraph (State V)} {U : Type} {E : U → U → Prop} {A : Finset U}

theorem Displays.symmetric (h : Displays f D) (e : Edge D x y) : Edge D y x := by
  rcases e with rfl | e
  · exact Or.inl (mate_twice _).symm
  exact Or.inr (by simpa only [mate_twice] using h.2 e)

theorem Covers.even_of_coloring (h : Covers E A) (w : U → ℕ)
    (alt : ∀ x ∈ A, ∀ y ∈ A, E x y → w x + w y = 1) : Even A.card := by
  obtain ⟨σ,bij,ok⟩ := h
  have sum : ∑ x ∈ A, w (σ x) = ∑ x ∈ A, w x := by
    exact sum_bij (fun x _ ↦ σ x) (fun _ m ↦ bij.1 m)
      (fun _ m _ n e ↦ bij.2.1 m n e) (fun _ m ↦ by obtain ⟨x,hx,eq⟩ := bij.2.2 m; exact ⟨x,hx,eq⟩) (fun _ _ ↦ rfl)
  refine ⟨∑ x ∈ A, w x,?_⟩
  calc
    _ = ∑ _x ∈ A, 1 := by simp
    _ = ∑ x ∈ A, (w x + w (σ x)) := sum_congr rfl fun x h ↦
      (alt _ h _ (bij.1 h) (ok _ h)).symm
    _ = _ := by rw [sum_add_distrib,sum]

theorem noOddSheet :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
      ∀ S, Flexible (Edge D) S → Negative f (sites S) := by
  intro V I _ f D showD S flex
  by_contra good
  obtain ⟨A,_,coh,select,close⟩ := Gain.balancedSheets (lift (Set.range f)) (both (sites S))
    (both_stable f _) good
  have rev (v : State V) (hv : v ∈ S) : mate v ∈ A ↔ v ∉ A :=
    ⟨fun m h ↦ coh.1 _ h (mate_distinct _) m,
      fun h ↦ (select v (both_sites _ hv)).resolve_left h⟩
  have even : Even S.card := by
    apply flex.2.2.1.even_of_coloring (fun x ↦ if x ∈ A then 1 else 0)
    intro x hx y hy edge
    have eq : x ∈ A ↔ mate y ∈ A := by
      rcases edge with rfl|e
      · rw [mate_twice]
      have mem : mate y ∈ both (sites S) := both_stable f _ y (both_sites _ hy)
      have step := lift_edge (showD.1 e)
      exact ⟨fun hit ↦ close x hit _ mem step,fun hit ↦ close _ hit x (both_sites _ hx)
        ((lift (Set.range f)).symm step)⟩
    rw [rev y hy] at eq
    by_cases mem : y ∈ A <;> simp [eq,mem]
  exact Nat.not_even_iff_odd.mpr flex.2.1 even

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Distinct odd remnants have disjoint physical supports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {D : Digraph (State V)} {U : Type} {E : U → U → Prop} {A : Finset U}

variable {B : Finset (Finset (State V))}

theorem Remnants.separate (h : Remnants (Edge D) S B) {L M : Finset (State V)}
    (m : L ∈ B) (n : M ∈ B) (diff : L ≠ M) : Disjoint (sites L) (sites M) := by
  obtain ⟨dis,miss⟩ := h.2.1 L m M n diff
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,eq⟩ := mem_image.mp hw
  rcases mate_cases eq with rfl|e
  · exact disjoint_left.mp dis hx hy
  exact miss x hx y hy (Or.inl e)

theorem Remnants.size [Fintype V] (h : Remnants (Edge D) S B) (showD : Displays f D)
    (pack : (lift (Set.range f)).Pack univ k) : B.card ≤ k := by
  let e := (Fintype.equivFin B).symm
  have bound := negative_limit pack (Fintype.card B) (fun i ↦ sites (e i).val)
    (fun i ↦ noOddSheet f D showD _ (h.1 _ (e i).property).2)
    (fun i j ne ↦ h.separate (e i).property (e j).property
      (fun same ↦ ne (e.injective (Subtype.ext same))))
  simpa using bound

theorem round_ports (odd : (
    ∀ {U : Type} (E : U → U → Prop), (∀ ⦃x y⦄, E x y → E y x) → ∀ A,
      Covers E A → ∃ B, Remnants E A B)) :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
      ∀ p, (lift (Set.range f)).Pack univ p → ∀ A, Covers (Edge D) A →
        ∃ X ⊆ A, X.card ≤ p ∧ Pairs (Edge D) (A \ X) := by
  intro V I _ f D showD p pack S cover
  obtain ⟨B,h⟩ := odd _ (fun _ _ e ↦ showD.symmetric e) S cover
  obtain ⟨X,sub,le,matched⟩ := h.defects
  refine ⟨X,sub,le.trans (h.size showD pack),?_⟩
  convert matched using 1
  congr 2
  exact Subsingleton.elim ..

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Physical linkage from a symmetric linkage in the directed lift

Adjoin the mate edge at each site as an unused-site option. Completing
a partial successor map on paths gives a permutation, in place of
extremizing a fractional matching. Only odd remnants can cost ports.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem portRounding :
    open DirectedPaths in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
      ∀ p, (lift (Set.range f)).Pack univ p → ∀ A, Covers (Edge D) A →
        ∃ X ⊆ A, X.card ≤ p ∧ Pairs (Edge D) (A \ X) := round_ports oddRemnants

theorem regularLinkage :
    open DirectedPaths in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
      ∀ p, (lift (Set.range f)).Pack univ p → ∀ S, Sheet S →
        Joins D S (S.image mate) S.card → Routes D S p := by
  intro V I _ f D sub p pack S sheet joins
  obtain ⟨X,le,size,matching⟩ := portRounding f D sub p pack _ (linkCover _ _ sheet joins)
  obtain ⟨n,P,count,paths,dis⟩ := tracePairs f D sub S X sheet le matching
  exact ⟨n,P,by omega,paths,dis⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Physical paths with unused terminals

The subset retained for the symmetric cover has size between the
requested order and twice that order, independently of the pool size.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {D : Digraph (State V)} {U : Type} {E : U → U → Prop} {A : Finset U}

theorem loose_permutation [Fintype V] (h : Displays f D) (j : Joins D S (S.image mate) k) :
    ∃ T ⊆ S, k ≤ T.card ∧ T.card ≤ 2*k ∧ Covers (Edge D) (available T) := by
  obtain ⟨X,Y,sx,sy,nx,ny,cov⟩ := LooseCover.exact_size j
  obtain ⟨Z,sub,size,cover⟩ := alignHoles _ (fun _ _ e ↦ h.symmetric e)
    univ X Y (subset_univ _) (subset_univ _) cov
  have upper : Z.card ≤ X.card + Y.card := by
    let : DecidableEq (State V) := Classical.typeDecidableEq _
    exact (card_le_card sub).trans (card_union_le X Y)
  have allowed : Z ⊆ S.image mate := by
    let : DecidableEq (State V) := Classical.typeDecidableEq _
    intro x hx
    exact (mem_union.mp (sub hx)).elim (@sx _) (@sy _)
  have twice (A : Finset (State V)) : (A.image mate).image mate = A := by
    simp [image_image,Function.comp_def,mate_twice]
  have count : (Z.image mate).card = Z.card :=
    card_image_of_injective _ (Function.LeftInverse.injective (g := mate) mate_twice)
  refine ⟨Z.image mate, ?_, by omega, by omega, ?_⟩
  · exact (image_mono mate allowed).trans (twice S).subset
  unfold available
  rw [twice]
  convert cover using 1
  congr 2
  exact Subsingleton.elim ..

theorem looseLinkage :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
      ∀ p, (lift (Set.range f)).Pack univ p → ∀ S n, Sheet S →
        Joins D S (S.image mate) n →
          ∃ T ⊆ S, n ≤ T.card ∧ Routes D T p := by
  intro V I _ f D h p pack S n sheet joins
  obtain ⟨T,sub,size,_,cov⟩ := loose_permutation h joins
  obtain ⟨X,le,cost,matching⟩ := portRounding f D h p pack _ cov
  have small : Sheet T := fun x hx m ↦ sheet _ (sub hx) (sub m)
  obtain ⟨k,P,count,paths,dis⟩ := tracePairs f D h T X small le matching
  exact ⟨T,sub,size,k,P,by omega,paths,dis⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Interpreting exposed ports as terminals and defects

An uncovered port contributes a terminal precisely when its mate
belongs to a requested pool. The other uncovered ports are charged
to the two original defect sets.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.BalancePorts

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {D : Digraph (State V)}
  {A B X Y Z : Finset (State V)} {n p : ℕ}

theorem no_loop (showD : Displays f D) (x) : ¬ Edge D x x := by
  rintro (eq | e)
  · exact mate_distinct x eq.symm
  obtain ⟨i, step⟩ := showD.1 e
  have same : x.1 = (mate x).1 := rfl
  rcases step with ⟨a, b⟩ | ⟨a, b⟩
  · rw [b, a] at same
    exact (f i).diff same
  rw [b, a] at same
  exact (f i).diff same.symm

theorem mate_inj : Function.Injective (mate (V := V)) :=
  Function.LeftInverse.injective (g := mate) mate_twice

theorem port_size (A : Finset (State V)) : (A.image mate).card = A.card :=
  card_image_of_injective _ mate_inj

theorem separate (dis : Disjoint A B) : Disjoint (A.image mate) (B.image mate) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, eq⟩ := mem_image.mp hy
  exact disjoint_left.mp dis ha (mate_inj eq ▸ hb)

theorem source_size {T : Finset (State V)} (sub : A ⊆ T)
    (h : n ≤ (A.image mate \ Z).card) :
    n ≤ (T.filter (fun x ↦ mate x ∉ Z) ∩ A).card := by
  refine h.trans (card_le_card_of_injOn mate ?_ mate_inj.injOn)
  intro x m
  obtain ⟨a, b⟩ := mem_sdiff.mp m
  obtain ⟨y, hy, rfl⟩ := mem_image.mp a
  rw [mate_twice]
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub hy, b⟩, hy⟩

variable [Fintype V]

theorem missing (A X : Finset (State V)) (x) :
    x ∉ available A \ X ↔ x ∈ A.image mate ∨ x ∈ X := by
  simp only [available, mem_sdiff, mem_univ, true_and]
  tauto

theorem trace (showD : Displays f D) (sheet : Sheet (A ∪ B))
    (pairs : Pairs (Edge D) Z) (hx : X.card ≤ p) (hy : Y.card ≤ p)
    (rest : ∀ x, x ∉ Z → x ∉ A.image mate → x ∉ B.image mate → x ∈ X ∨ x ∈ Y) :
    Routes D ((A ∪ B).filter fun x ↦ mate x ∉ Z) (2*p) := by
  let S := (A ∪ B).filter fun x ↦ mate x ∉ Z
  have allowed : Z ⊆ available S := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun h ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hy).2 hx
  have cost : available S \ Z ⊆ X ∪ Y := by
    intro x h
    obtain ⟨a, b⟩ := mem_sdiff.mp h
    have out : x ∉ (A ∪ B).image mate := by
      intro m
      obtain ⟨y, hy, rfl⟩ := mem_image.mp m
      exact (mem_sdiff.mp a).2 (mem_image_of_mem mate (mem_filter.mpr ⟨hy, b⟩))
    rw [image_union, mem_union, not_or] at out
    exact mem_union.mpr (rest _ b out.1 out.2)
  have small := (card_le_card cost).trans (card_union_le ..)
  have matched : Pairs (Edge D) (available S \ (available S \ Z)) := by
    rwa [Finset.sdiff_sdiff_eq_self allowed]
  have sh : Sheet S := fun x m h ↦ sheet _ (mem_filter.mp m).1 (mem_filter.mp h).1
  obtain ⟨k, P, bound, reg, dis⟩ := tracePairs f D showD S _ sh sdiff_subset matched
  change Routes D S _
  exact ⟨k, P, by omega, reg, dis⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.BalancePorts

/-! # Counting exposed states

At each site represented in R, adding the missing mates of its exposed
states completes the two states of that site. In particular, every odd
part has an exposed state, which stays exposed in the residual set if
the part is closed under the matching edges.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.BarrierCount

open Finset DirectedPaths
open scoped Classical

variable {V : Type} {D : Digraph (State V)} {R T : Finset (State V)}

theorem count (R : Finset (State V)) :
    (sites R).card * 2 = R.card + (exposed R).card := by
  have eq : both (sites R) = R ∪ (exposed R).image mate := by
    ext x
    rw [in_both,mem_union]
    constructor
    · intro hit
      by_cases mem : x ∈ R
      · exact .inl mem
      obtain ⟨y,hy,same⟩ := mem_image.mp hit
      have eq := (mate_cases same.symm).resolve_left (fun e ↦ mem (e.symm ▸ hy))
      exact .inr (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,eq ▸ mem⟩,eq.symm⟩)
    rintro (mem | hit)
    · exact mem_image_of_mem _ mem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
    exact mem_image.mpr ⟨y,(mem_filter.mp hy).1,rfl⟩
  have off : Disjoint R ((exposed R).image mate) := by
    apply disjoint_left.mpr
    intro x hx hit
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
    exact (mem_filter.mp hy).2 hx
  have h := congrArg Finset.card eq
  rw [card_union_of_disjoint off,BalancePorts.port_size] at h
  simpa [both] using h

theorem odd_part (odd : Odd T.card) (sub : T ⊆ R)
    (closed : ∀ x ∈ T, ∀ y ∈ R, Edge D x y → y ∈ T) :
    ∃ x ∈ T, x ∈ exposed R := by
  have pos : 0 < (exposed T).card := by
    obtain ⟨k,hk⟩ := odd
    have := count T
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨mem,out⟩ := mem_filter.mp hx
  exact ⟨x,mem,mem_filter.mpr ⟨sub mem,fun hit ↦ out (closed x mem _ hit (.inl rfl))⟩⟩

theorem stay (closed : ∀ x ∈ T, ∀ y ∈ R, Edge D x y → y ∈ T) {x z : State V}
    (mem : x ∈ T) (path : Relation.ReflTransGen (fun a b ↦ Edge D a b ∧ b ∈ R) x z) :
    z ∈ T := by
  induction path with
  | refl => exact mem
  | tail _ step ih => exact closed _ ih _ step.2 step.1

end GroupOptimization.DeltaModularIP.Shared.Flow.BarrierCount

/-! # One exposed representative per odd part

The unrepresented sites consume two removed states each. Every exposed
state consumes one, and the representatives selected in the odd parts
are omitted from the obstruction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset DirectedPaths
open scoped Classical

namespace BarrierCount

private noncomputable def residual {U : Type} (A X : Finset U) := A \ X

variable {V : Type} [Fintype V] {D : Digraph (State V)}
    {S X Y : Finset (State V)} {B : Finset (Finset (State V))}

theorem select (bar : Barrier (Edge D) (available S) X B) :
    ∃ Y, Chosen D (available S \ X) Y ∧ Y.card = B.card := by
  have eq : available S \ X = residual (available S) X := by ext; simp [residual]
  rw [eq]
  choose pick mem openAt using fun T : B ↦
    odd_part (bar.2.1 T T.property).2.1 (bar.2.1 T T.property).1 (bar.2.1 T T.property).2.2
  have unique (T U : B) (hit : pick U ∈ T.val) : T = U := by
    by_contra ne
    exact disjoint_left.mp (bar.2.2 T T.property U U.property (fun eq ↦ ne (Subtype.ext eq)))
      hit (mem U)
  have inj : Function.Injective pick := fun T U eq ↦ unique T U (eq ▸ mem T)
  refine ⟨univ.image pick,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨T,_,rfl⟩ := mem_image.mp hx
    exact openAt T
  · intro x hx z hz path
    obtain ⟨T,_,rfl⟩ := mem_image.mp hx
    obtain ⟨U,_,rfl⟩ := mem_image.mp hz
    exact congrArg pick (unique T U (stay (bar.2.1 T T.property).2.2 (mem T) path))
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]

theorem cost (sub : X ⊆ available S) (chosen : Y ⊆ exposed (available S \ X)) :
    (obstructed (available S \ X) Y).card + Y.card ≤ S.card + X.card := by
  let R := available S \ X
  have all : (univ : Finset (State V)).card = Fintype.card V * 2 := by simp [State]
  have avail := card_sdiff_add_card_eq_card (subset_univ (S.image mate))
  rw [BalancePorts.port_size,all] at avail
  have res : R.card + X.card = (available S).card := card_sdiff_add_card_eq_card sub
  have dead := card_sdiff_add_card_eq_card (subset_univ (sites R))
  rw [card_univ] at dead
  have size := count R
  have left : (exposed R \ Y).card + Y.card = (exposed R).card :=
    card_sdiff_add_card_eq_card chosen
  have upper : (obstructed R Y).card ≤ (univ \ sites R).card + (exposed R \ Y).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  change (obstructed R Y).card + Y.card ≤ _
  change (available S).card + S.card = _ at avail
  omega

end BarrierCount

theorem barrierSize :
    open Function in
    ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S X : Finset (State V))
      (B : Finset (Finset (State V))), Sheet S → Barrier (Edge D) (available S) X B →
      let R := available S \ X
      ∃ Y, Chosen D R Y ∧ (obstructed R Y).card + B.card ≤ S.card + X.card := by
  intro V _ D S X B _ bar
  obtain ⟨Y,chosen,num⟩ := BarrierCount.select bar
  refine ⟨Y,chosen,?_⟩
  rw [← num]
  exact BarrierCount.cost bar.1 chosen.1

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Disjoint marked segments with a single choice of direction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {I V : Type} {t : ℕ}

def forward (L : Fin t → List (State V)) : Finset (State V) :=
  univ.biUnion fun i ↦ (L i).toFinset

/-- Every contact with the segments is a departure in the original
reading or an arrival in the reverse reading. -/
def exterior (D : Digraph (State V)) (W : Finset (State V)) : Digraph (State V) :=
  ⟨fun x y ↦ D.Adj x y ∧ mate x ∉ W ∧ y ∉ W⟩

structure Segments (f : I → Dart V) (R A : Finset V) (b n : ℕ)
    (L : Fin t → List (State V)) (S : Fin t → Finset (State V)) : Prop where
  paths : PhysicalPaths (inside f R) L
  safe : SafePaths f R b 3 L
  sheet : Sheet (forward L)
  onPath : ∀ i, S i ⊆ (L i).toFinset
  marks : ∀ i, sites (S i) ⊆ A
  size : ∀ i, n ≤ (S i).card

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # The remaining obstruction for the physical feedback bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

/-- A sufficiently large square fence on one sheet, with the stated
robustness for each surviving center, violates a packing bound. -/
def NoBoard : Prop :=
  ∀ p a : ℕ, ∃ b s : ℕ, 2 ≤ s ∧ ∀ {I V : Type} [Fintype V] [Fintype I]
    (f : I → Dart V) (R : Finset V), (lift (Set.range f)).Pack univ p →
    Limited (Values f) a → Persistent f R b → ¬ Board f R b 78 s

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # A rectangular mesh with disjoint physical cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open Relation

variable {V I : Type} {h w : ℕ}

/-- All positions after the start lie in the given physical region. -/
abbrev Transit (f : I → Dart V) (A : Set V) : State V → State V → Prop :=
  ReflTransGen (fun x y ↦ (directed f).Adj x y ∧ y.1 ∈ A)

def Connect (f : I → Dart V) (A : Set V) (x y : State V) : Prop :=
  x.1 ∈ A ∧ Transit f A x y

/-- The rectangular grid, downward in the columns and alternating
between increasing and decreasing columns along the rows.
The two extra truth values specialize the earlier board formula
to all horizontal rows and no wraparound edges. -/
def lattice (h w : ℕ) : Digraph (Fin h × Fin w) where
  Adj x y :=
    (x.2 = y.2 ∧ x.1.val + 1 = y.1.val) ∨
    (x.1 = y.1 ∧ True ∧
      ((x.1.val % 2 = 0 ∧ x.2.val + 1 = y.2.val) ∨
       (x.1.val % 2 = 1 ∧ y.2.val + 1 = x.2.val))) ∨
    (x.1.val + 1 = h ∧ y.1.val = 0 ∧ False)

/-- A step of the rectangular grid travels entirely in the physical
cell of the target after leaving the root of the source. -/
structure Mesh (f : I → Dart V) (h w : ℕ) where
  cell : Fin h × Fin w → Set V
  root : Fin h × Fin w → State V
  mem : ∀ i, (root i).1 ∈ cell i
  separate : ∀ ⦃v i j⦄, v ∈ cell i → v ∈ cell j → i = j
  step : ∀ ⦃i j⦄, (lattice h w).Adj i j → Transit f (cell j) (root i) (root j)
  /-- In the opposite reading the target root is left immediately.
  This keeps an exterior path off the top boundary of a protected region. -/
  retreat : ∀ ⦃i j⦄, (lattice h w).Adj i j →
    Transit f (insert (root i).1 (cell j \ {(root j).1})) (mate (root j)) (mate (root i))

def FixedMesh {f : I → Dart V} (M : Mesh f h w) (R : Finset V) (b c : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Center f (R \ X) T →
    (univ.filter fun j ↦ ∃ i, M.root (i,j) ∉ T).card ≤ c * X.card

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Ordered subsets of ports closed under an exterior pairing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {k m w : ℕ}

/-- Adjacent pairs carry one label. The first half reads forwards then
backwards, and the second half repeats it. -/
def lane (k : ℕ) (i : Fin (8*k)) : ℕ :=
  let j := i.val % (4*k)
  min j (4*k - 1 - j) / 2

abbrev Ports (m w : ℕ) := (Fin m × Bool) ↪ (Bool × Fin w)

def inLane (a : Bool → Fin (8*k) → Fin w) (l : ℕ) (z : Bool × Fin w) : Prop :=
  ∃ i, lane k i = l ∧ a z.1 i = z.2

structure Selection (M : Ports m w) (a : Bool → Fin (8*k) → Fin w) : Prop where
  ordered : ∀ d, StrictMono (a d)
  covered : ∀ d i, ∃ x, M x = (d, a d i)
  closed : ∀ j l, inLane a l (M (j,false)) ↔ inLane a l (M (j,true))

def mixedEnds (M : Ports m w) :=
  univ.filter fun j ↦ (M (j,false)).1 ≠ (M (j,true)).1

def pureEnds (M : Ports m w) (d : Bool) :=
  univ.filter fun j ↦ (M (j,false)).1 = d ∧ (M (j,true)).1 = d

def sideEnds (M : Ports m w) (d : Bool) :=
  univ.filter fun x ↦ (M x).1 = d

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Interior tracks and exterior pairings at two ordered lists of ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {I V : Type} {k m w : ℕ}

abbrev Terminals (V : Type) (w : ℕ) := Bool × Fin w → State V

def terminals (τ : Terminals V w) (d : Bool) : Finset (State V) :=
  univ.image fun j ↦ τ (d,j)

def Separated (τ : Terminals V w) := Function.Injective (fun i ↦ (τ i).1)

/-- All contacts with the protected region occur at ports, with
outgoing readings on departure and incoming readings on arrival. -/
def External (W : Set V) (τ : Terminals V w) (D : Digraph (State V)) : Prop :=
  ∀ ⦃x y⦄, D.Adj x y → (x.1 ∈ W → ∃ i, x = τ i) ∧ (y.1 ∈ W → ∃ i, y = mate (τ i))

/-- Both port classes can be linked to their own mates in the same exterior. -/
def Switches (D : Digraph (State V)) (τ : Terminals V w) (n : ℕ) : Prop :=
  ∀ d, Joins D (terminals τ d) ((terminals τ d).image mate) n

/-- The exterior pairs ports, using disjoint physical sets. The order
of a pair records one of its two possible readings. -/
structure OutsidePairs (f : I → Dart V) (W : Set V) (τ : Terminals V w) (M : Ports m w)
    (X : Fin m → Set V) : Prop where
  disjoint : Pairwise fun i j ↦ Disjoint (X i) (X j)
  step : ∀ i, Connect f (X i) (τ (M (i,false))) (mate (τ (M (i,true))))
  only : ∀ i, ∀ v ∈ X i, v ∈ W → ∃ d, v = (τ (M (i,d))).1

/-- The input at the top uses the mate of the outgoing reading.
The output at the bottom uses the outgoing reading itself. -/
def Interior (f : I → Dart V) (W : Set V) (τ : Terminals V w) (k : ℕ) : Prop :=
  ∀ a : Bool → Fin (8*k) → Fin w, (∀ d, StrictMono (a d)) →
    ∃ Y : Fin (8*k) → Set V, Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
      (∀ i, Y i ⊆ W) ∧
      (∀ i, Connect f (Y i) (mate (τ (false,a false i))) (τ (true,a true i))) ∧
      ∀ i d j, (τ (d,j)).1 ∈ Y i → a d i = j

def Network (f : I → Dart V) (k q : ℕ) : Prop :=
  ∃ w : ℕ, ∃ (W : Set V) (τ : Terminals V w) (D : Digraph (State V)),
    Separated τ ∧ Interior f W τ k ∧ Displays f D ∧ External W τ D ∧ Switches D τ q

def MeshNetwork : Prop :=
  ∀ a k q : ℕ, 0 < k → ∃ b s : ℕ, 2 ≤ s ∧ ∀ {V I : Type} [Fintype V] [Fintype I]
    (f : I → Dart V) (R : Finset V), Limited (Values f) a → Persistent f R b →
    ∀ M : Mesh f (2*s) s, FixedMesh M R b 78 → Network f k q

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Clearing the reachable part of an exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I : Type}

/-- A nontrivial trip from x, returning to x or proceeding to y. -/
def Advance (f : I → Dart V) (A : Set V) (x y : State V) : Prop :=
  ∃ z, x ≠ z ∧ Connect f A x z ∧ (Connect f A z x ∨ Connect f A z y)

def openSites (W : Set V) (X : Finset V) : Set V := {v | v ∉ W ∧ v ∉ X}

def approach (f : I → Dart V) (W : Set V) (T : Finset (State V))
    (X : Finset V) (x : State V) : Prop :=
  ∃ t ∈ T, t.1 ∉ X ∧ Transit f (openSites W X) t x

def outsideGraph {w : ℕ} (f : I → Dart V) (W : Set V)
    (τ : Terminals V w) : Digraph (State V) :=
  ⟨fun x y ↦ (directed f).Adj x y ∧
    (x.1 ∈ W → ∃ i, x = τ i) ∧ (y.1 ∈ W → ∃ i, y = mate (τ i))⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Directed connections in a physical region

Transit restricts only the sites entered by a step. A connection
also contains its starting site, so reversing all steps and taking
mates stays in the same region. Such connections are precisely
directed walks supported in that region.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Relation

variable {I V : Type} {f : I → Dart V} {A B : Set V} {x y z : State V}

theorem move_mono (h : Transit f A x y) (le : A ⊆ B) : Transit f B x y := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail ⟨edge.1, le edge.2⟩

theorem Connect.mono (h : Connect f A x y) (le : A ⊆ B) : Connect f B x y :=
  ⟨le h.1, move_mono h.2 le⟩

theorem Connect.refl (f : I → Dart V) (h : x.1 ∈ A) : Connect f A x x :=
  ⟨h, .refl⟩

theorem Connect.trans (h : Connect f A x y) (k : Connect f A y z) : Connect f A x z :=
  ⟨h.1, h.2.trans k.2⟩

theorem Connect.last (h : Connect f A x y) : y.1 ∈ A := by
  obtain ⟨hx, path⟩ := h
  cases path with
  | refl => exact hx
  | tail _ edge => exact edge.2

private theorem flip_arc (edge : (directed f).Adj x y) :
    (directed f).Adj (mate y) (mate x) := by
  obtain ⟨i, step⟩ := edge
  refine ⟨i, ?_⟩
  rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  exact Or.inl (by simp only [mate_twice, and_self])

theorem Connect.flip (h : Connect f A x y) : Connect f A (mate y) (mate x) := by
  obtain ⟨hx, path⟩ := h
  induction path with
  | refl => exact ⟨hx, .refl⟩
  | tail _ edge ih => exact ⟨edge.2, ih.2.head ⟨flip_arc edge.1, ih.1⟩⟩

private theorem connect_list (L : List (State V)) (ne : L ≠ [])
    (chain : L.IsChain (directed f).Adj) (ok : ∀ v ∈ L, v.1 ∈ A) :
    Connect f A (L.head ne) (L.getLast ne) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    cases L with
    | nil => exact Connect.refl f (ok a (by simp))
    | cons b L =>
      obtain ⟨edge, tail⟩ := List.isChain_cons_cons.mp chain
      have rest := ih (by simp) tail (fun v hv ↦ ok v (List.mem_cons_of_mem _ hv))
      exact ⟨ok a (by simp), rest.2.head ⟨edge, rest.1⟩⟩

theorem connect_of_walk (p : DirWalk (directed f)) (ok : ∀ v ∈ p.verts, v.1 ∈ A) :
    Connect f A p.start p.finish :=
  connect_list p.verts p.nonempty p.chain ok

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Protected rectangles and their ordered boundary ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

structure Panel (h w m n : ℕ) where
  top : ℕ
  left : ℕ
  vertical : top + m ≤ h
  horizontal : left + n ≤ w
  even : top % 2 = 0
  tall : 2 ≤ m

namespace Panel

def atRow (P : Panel h w m n) (i : Fin m) : Fin h :=
  ⟨P.top + i.val, by have := P.vertical; omega⟩

def atCol (P : Panel h w m n) (j : Fin n) : Fin w :=
  ⟨P.left + j.val, by have := P.horizontal; omega⟩

def index (P : Panel h w m n) (i : Fin m × Fin n) : Fin h × Fin w :=
  (P.atRow i.1,P.atCol i.2)

def upper (P : Panel h w m n) : Fin m := ⟨0,by have := P.tall; omega⟩

def lower (P : Panel h w m n) : Fin m := ⟨m-1,by have := P.tall; omega⟩

def ports (P : Panel h w m n) (M : Mesh f h w) : Terminals V n
  | (false,j) => mate (M.root (P.index (P.upper,j)))
  | (true,j) => M.root (P.index (P.lower,j))

/-- On the top row only the roots are kept. This leaves the whole
incoming portion of each top cell available to the exterior. -/
def region (P : Panel h w m n) (M : Mesh f h w) (A : Set (Fin m × Fin n)) : Set V :=
  {v | ∃ i ∈ A, v ∈ M.cell (P.index i) ∧
    (i.1.val = 0 → v = (M.root (P.index i)).1)}

def zone (P : Panel h w m n) (M : Mesh f h w) := P.region M Set.univ

/-- Only sites on connections between roots require protection.
A contact with this set has access to a root in each direction. -/
def room (P : Panel h w m n) (M : Mesh f h w) : Set V :=
  {v | ∃ i j, ∃ x : State V, x.1 = v ∧
    Connect f (P.zone M) (M.root (P.index i)) x ∧
    Connect f (P.zone M) x (M.root (P.index j))}

def strip (P : Panel h w m n) (M : Mesh f h w) : Set V :=
  {v | ∃ (i : Fin h) (j : Fin n), v ∈ M.cell (i,P.atCol j)}

end Panel

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Two orders of first contact with protected regions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {I V : Type} {t w : ℕ}

/-- Fix two exterior starts and walks in both directions through the
surviving center. Away from any specified protected region, each walk
can continue back to a start from any earlier, unspoiled region. -/
structure Trips (f : I → Dart V) (W : Fin t → Set V) (τ : Fin t → Terminals V w)
    (Y : Fin t → Finset V) (E : Fin t → Finset (Fin t))
    (u : Bool → State V) (P : Bool → DirWalk (directed f)) : Prop where
  start : ∀ d, (P d).start = u d
  finish : ∀ d, (P d).finish = mate (u (!d))
  safe : ∀ d i, ∀ x ∈ (P d).verts, x.1 ∉ Y i
  entry : ∀ d i, approach f (W i) (terminals (τ i) d) (Y i) (u d)
  through : ∀ d i, u d ≠ mate (u (!d)) ∧
    Connect f (openSites (W i) (Y i)) (mate (u (!d))) (u d)
  turn : ∀ i j, j ∉ E i → ∀ x : State V, x.1 ∈ W j →
    (∀ d, u d ≠ x) ∧ ∃ e, Connect f (openSites (W i) (Y i)) x (u e)

def Arrangement (f : I → Dart V) (k l t : ℕ) : Prop :=
  ∃ w, ∃ (W : Fin t → Set V) (τ : Fin t → Terminals V w),
    Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
    (∀ i, Separated (τ i) ∧ Interior f (W i) (τ i) k) ∧
    ∀ Y : Fin t → Finset V, (∀ i, (Y i).card ≤ l) →
      ∃ E u P, (∀ i, (E i).card ≤ l+1) ∧ Trips f W τ Y E u P

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Ordering pairs by their smaller endpoint on one line -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

open Finset

variable {m w n : ℕ} {M : Ports m w} {d : Bool} {x y z : Fin w}

/-- Coordinates of one pair, irrespective of the original order of the ports. -/
def Paired (M : Ports m w) (d : Bool) (x y : Fin w) : Prop :=
  ∃ j s, M (j, s) = (d, x) ∧ M (j, !s) = (d, y)

theorem Paired.symm (h : Paired M d x y) : Paired M d y x := by
  obtain ⟨j, s, a, b⟩ := h
  exact ⟨j, !s, b, by simpa using a⟩

theorem Paired.unique (h : Paired M d x y) (g : Paired M d x z) : y = z := by
  obtain ⟨i, s, a, b⟩ := h
  obtain ⟨j, t, c, e⟩ := g
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (M.injective (a.trans c.symm))
  exact (Prod.mk.inj (b.symm.trans e)).2

structure Line (M : Ports m w) (d : Bool) (n : ℕ) where
  lo : Fin n → Fin w
  hi : Fin n → Fin w
  ordered : StrictMono lo
  lt : ∀ i, lo i < hi i
  paired : ∀ i, Paired M d (lo i) (hi i)

theorem Line.ne (L : Line M d n) (i j) : L.hi i ≠ L.lo j := by
  intro eq
  have p : Paired M d (L.lo j) (L.lo i) := eq ▸ (L.paired i).symm
  have rev := p.unique (L.paired j)
  have := L.lt i
  have := L.lt j
  omega

theorem Line.inj (L : Line M d n) : Function.Injective L.hi := by
  intro i j eq
  have p : Paired M d (L.hi j) (L.lo i) := eq ▸ (L.paired i).symm
  exact L.ordered.injective (p.unique (L.paired j).symm)

theorem normalize (M : Ports m w) (d : Bool) :
    Nonempty (Line M d (pureEnds M d).card) := by
  let low (j) := min (M (j, false)).2 (M (j, true)).2
  have lower (j) (hj : j ∈ pureEnds M d) :
      ∃ s y, M (j, s) = (d, low j) ∧ M (j, !s) = (d, y) ∧ low j < y := by
    obtain ⟨left, right⟩ := (mem_filter.mp hj).2
    have ne : (M (j, false)).2 ≠ (M (j, true)).2 := by
      intro eq
      have bad := M.injective (Prod.ext (left.trans right.symm) eq)
      simp at bad
    rcases lt_or_gt_of_ne ne with lt | gt
    · refine ⟨false, (M (j, true)).2, Prod.ext left ?_, Prod.ext right rfl, ?_⟩ <;>
        simp [low, min_eq_left lt.le, lt]
    refine ⟨true, (M (j, false)).2, Prod.ext right ?_, Prod.ext left rfl, ?_⟩ <;>
      simp [low, min_eq_right gt.le, gt]
  let S := (pureEnds M d).image low
  have size : S.card = (pureEnds M d).card := by
    apply card_image_iff.mpr
    intro i hi j hj eq
    obtain ⟨s, _, a, _⟩ := lower i hi
    obtain ⟨t, _, b, _⟩ := lower j hj
    rw [eq] at a
    exact (Prod.mk.inj (M.injective (a.trans b.symm))).1
  let lo := S.orderEmbOfFin size
  have pair (i) : ∃ y, lo i < y ∧ Paired M d (lo i) y := by
    have mem : lo i ∈ S := S.orderEmbOfFin_mem size i
    obtain ⟨j, hj, eq⟩ := mem_image.mp mem
    obtain ⟨s, y, left, right, lt⟩ := lower j hj
    rw [← eq]
    exact ⟨y, lt, j, s, left, right⟩
  choose hi lt paired using pair
  exact ⟨⟨lo, hi, lo.strictMono, lt, paired⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

/-! # A common relative order for all pairs on one line

If no two pairs are separated, every lower endpoint precedes every
upper endpoint. The upper endpoints are then increasing for crossings
and decreasing for nestings.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

open Finset DirectedPaths

variable {m w n : ℕ} {M : Ports m w} {d : Bool}

def Line.Uniform (L : Line M d n) : Prop :=
  (∀ i j, i < j → L.hi i < L.lo j) ∨
  (∀ i j, L.lo i < L.hi j) ∧ (StrictMono L.hi ∨ StrictAnti L.hi)

private def color (L : Line M d n) (i j : Fin n) : Fin 3 :=
  if L.hi i < L.lo j then 0 else if L.hi i < L.hi j then 1 else 2

private theorem uniform (L : Line M d n) (c : Fin 3)
    (same : ∀ i j, i < j → color L i j = c) : L.Uniform := by
  by_cases sep : c = 0
  · left
    intro i j lt
    have h := (same i j lt).trans sep
    unfold color at h
    split_ifs at h <;> omega
  have cross (i j) (lt : i < j) : L.lo j < L.hi i := by
    have h := same i j lt
    have ne := L.ne i j
    unfold color at h
    split_ifs at h <;> omega
  right
  constructor
  · intro i j
    rcases le_or_gt i j with le | gt
    · exact (L.ordered.monotone le).trans_lt (L.lt _)
    exact cross j i gt
  by_cases inc : c = 1
  · left
    intro i j lt
    have h := (same i j lt).trans inc
    unfold color at h
    split_ifs at h <;> omega
  right
  intro i j lt
  have h := same i j lt
  have ne := L.inj.ne lt.ne
  unfold color at h
  split_ifs at h <;> omega

theorem homogeneous (t : ℕ) : ∃ u : ℕ, ∀ {m w n : ℕ} {M : Ports m w} {d : Bool},
    u ≤ n → Line M d n → ∃ L : Line M d t, L.Uniform := by
  obtain ⟨u, large⟩ := pairRamsey 3 t (by decide)
  refine ⟨u, ?_⟩
  intro m w n M d size P
  obtain ⟨S, card, c, same⟩ := large n size (fun i j _ ↦ color P i j)
  let f := S.orderEmbOfFin card
  let L : Line M d t := ⟨P.lo ∘ f, P.hi ∘ f, P.ordered.comp f.strictMono,
    fun i ↦ P.lt _, fun i ↦ P.paired _⟩
  refine ⟨L, uniform L c ?_⟩
  exact fun i j lt ↦ same _ (S.orderEmbOfFin_mem card i) _
    (S.orderEmbOfFin_mem card j) (f.strictMono lt)

end GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

/-! # Identifying a protected site by its physical cell -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

theorem Mesh.injective (M : Mesh f h w) : Function.Injective (fun a ↦ (M.root a).1) :=
  fun i j h ↦ M.separate (M.mem i) (by rw [show (M.root i).1 = (M.root j).1 from h]; exact M.mem j)

namespace Panel

theorem atCol_inj (P : Panel h w m n) : Function.Injective P.atCol :=
  fun _ _ eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem atRow_inj (P : Panel h w m n) : Function.Injective P.atRow :=
  fun _ _ eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem index_inj (P : Panel h w m n) : Function.Injective P.index :=
  fun _ _ eq ↦ Prod.ext (P.atRow_inj (congrArg Prod.fst eq)) (P.atCol_inj (congrArg Prod.snd eq))

theorem diff (P : Panel h w m n) : P.upper ≠ P.lower := by
  have := P.tall
  simp [upper,lower,Fin.ext_iff]
  omega

theorem separated (P : Panel h w m n) (M : Mesh f h w) : Separated (P.ports M) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ eq
  have pos (b : Bool) (r : Fin n) : (P.ports M (b,r)).1 =
      (M.root (P.index (if b then P.lower else P.upper,r))).1 := by cases b <;> rfl
  simp only [pos] at eq
  obtain ⟨rows,rfl⟩ := Prod.mk.inj (P.index_inj (M.injective eq))
  cases d <;> cases e <;> simp_all [diff,Ne.symm P.diff]

theorem in_strip (P : Panel h w m n) (M : Mesh f h w) :
    P.zone M ⊆ P.strip M := by
  rintro _ ⟨⟨i,j⟩,_,hv,_⟩
  exact ⟨P.atRow i,j,hv⟩

theorem in_zone (P : Panel h w m n) (M : Mesh f h w) :
    P.room M ⊆ P.zone M := by
  rintro _ ⟨i,j,x,rfl,_,hx⟩
  exact hx.1

theorem root_in (P : Panel h w m n) (M : Mesh f h w) (i : Fin m × Fin n) :
    (M.root (P.index i)).1 ∈ P.zone M :=
  ⟨i,Set.mem_univ _,M.mem _,fun _ ↦ rfl⟩

end Panel

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Clean rows and two exterior ends of a column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

def Mesh.line (M : Mesh f h w) (v : Fin w) : Set V :=
  {x | ∃ i, x ∈ M.cell (i,v)}

def Mesh.level (M : Mesh f h w) (r : Fin h) : Set V :=
  {x | ∃ j, x ∈ M.cell (r,j)}

def Mesh.foot (M : Mesh f h w) (pos : 2 ≤ h) (v : Fin w) : Bool → State V
  | false => mate (M.root (⟨0,by omega⟩,v))
  | true => M.root (⟨h-1,by omega⟩,v)

def Panel.Padded (P : Panel h w m n) (l : ℕ) : Prop :=
  2*(l+1) ≤ P.top ∧ P.top + m + 2*(l+1) ≤ h ∧ l < n

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Travel along intervals of the mesh

Each forward step uses its destination cell. In the mate reading
a step back up the column avoids the root it leaves. Consequently
the first cell of that trip need only be available off its root.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Mesh

open DirectedPaths

private theorem interval {n : ℕ} {i k : Fin n} (le : i ≤ k)
    (P : Fin n → Prop) (start : P i)
    (next : ∀ r s, i ≤ r → s ≤ k → r.val + 1 = s.val → P r → P s) : P k := by
  suffices ∀ x : Fin n, i ≤ x → x ≤ k → P x from this k le le_rfl
  intro x low high
  induction hx : x.val generalizing x with
  | zero =>
    have eq : x = i := by omega
    exact eq.symm ▸ start
  | succ a ih =>
    by_cases eq : x = i
    · exact eq.symm ▸ start
    let r : Fin n := ⟨a, by omega⟩
    have hr : r.val = a := rfl
    have left : i ≤ r := by omega
    exact next r x left high hx.symm (ih r left (by omega) hr)

variable {I V : Type} {f : I → Dart V} {h w : ℕ}

theorem down (M : Mesh f h w) {i k : Fin h} {j : Fin w} {A : Set V}
    (le : i ≤ k) (ok : ∀ r, i < r → r ≤ k → M.cell (r,j) ⊆ A) :
    Transit f A (M.root (i,j)) (M.root (k,j)) := by
  apply interval le (fun x ↦ Transit f A (M.root (i,j)) (M.root (x,j))) .refl
  intro r s lo hi adj path
  have e : (lattice h w).Adj (r,j) (s,j) := Or.inl ⟨rfl, adj⟩
  exact path.trans (move_mono (M.step e) (ok s (by omega) hi))

theorem across (M : Mesh f h w) {i : Fin h} {j l : Fin w} {A : Set V}
    (dir : (i.val % 2 = 0 ∧ j ≤ l) ∨ (i.val % 2 = 1 ∧ l ≤ j))
    (ok : ∀ t, M.cell (i,t) ⊆ A) : Transit f A (M.root (i,j)) (M.root (i,l)) := by
  rcases dir with ⟨even, le⟩ | ⟨odd, le⟩
  · apply interval le (fun x ↦ Transit f A (M.root (i,j)) (M.root (i,x))) .refl
    intro r s _ _ adj path
    have e : (lattice h w).Adj (i,r) (i,s) :=
      Or.inr (Or.inl ⟨rfl, trivial, Or.inl ⟨even, adj⟩⟩)
    exact path.trans (move_mono (M.step e) (ok s))
  apply interval le (fun x ↦ Transit f A (M.root (i,x)) (M.root (i,l))) .refl
  intro r s _ _ adj path
  have e : (lattice h w).Adj (i,s) (i,r) :=
    Or.inr (Or.inl ⟨rfl, trivial, Or.inr ⟨odd, adj⟩⟩)
  exact (move_mono (M.step e) (ok r)).trans path

theorem up (M : Mesh f h w) {i k : Fin h} {j : Fin w} {A : Set V}
    (le : i ≤ k) (ok : ∀ r, i ≤ r → r < k → M.cell (r,j) ⊆ A)
    (before : M.cell (k,j) \ {(M.root (k,j)).1} ⊆ A) :
    Transit f A (mate (M.root (k,j))) (mate (M.root (i,j))) := by
  apply interval le (fun x ↦ Transit f A (mate (M.root (x,j))) (mate (M.root (i,j)))) .refl
  intro r s lo hi adj path
  have e : (lattice h w).Adj (r,j) (s,j) := Or.inl ⟨rfl, adj⟩
  refine (move_mono (M.retreat e) ?_).trans path
  exact Set.insert_subset (ok r lo (by omega) (M.mem _)) (by
    rcases hi.eq_or_lt with rfl | lt
    · exact before
    exact Set.sdiff_subset.trans (ok s (by omega) lt))

end GroupOptimization.DeltaModularIP.Shared.Flow.Mesh

/-! # Clean rows and columns in a mesh

Every line meeting the deletion set owns a distinct deleted site.
Within a block of consecutive row pairs, choosing the same offset
in each pair gives one candidate per pair of the prescribed parity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

theorem dirty_bound {J V : Type} [Fintype J] (A : J → Set V)
    (sep : Pairwise fun i j ↦ Disjoint (A i) (A j)) (Y : Finset V) :
    (univ.filter fun j ↦ ¬ Disjoint (A j) (Y : Set V)).card ≤ Y.card := by
  let dirty := univ.filter fun j ↦ ¬ Disjoint (A j) (Y : Set V)
  have hit (j : dirty) : ∃ x : Y, x.val ∈ A j := by
    obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp (mem_filter.mp j.property).2
    exact ⟨⟨x, hy⟩, hx⟩
  choose site mem using hit
  have inj : Function.Injective site := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (sep (fun h ↦ ne (Subtype.ext h))) (mem i) (eq.symm ▸ mem j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective site inj

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

private theorem clear_line (A : Fin n → Set V)
    (sep : Pairwise fun i j ↦ Disjoint (A i) (A j)) (Y : Finset V) (small : Y.card < n) :
    ∃ j, Disjoint (A j) (Y : Set V) := by
  by_contra! hit
  have bound := dirty_bound A sep Y
  exact small.not_ge (by simpa [hit] using bound)

theorem Mesh.column_disjoint (M : Mesh f h w) :
    Pairwise fun i j ↦ Disjoint (M.line i) (M.line j) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨u, left⟩ ⟨v, right⟩
  exact ne (congrArg Prod.snd (M.separate left right))

theorem Mesh.clearRow (M : Mesh f h w) {Y : Finset V} {l : ℕ} (cost : Y.card ≤ l)
    (o : ℕ) (endok : o + 2*(l+1) ≤ h) (d : ℕ) (hd : d ≤ 1) :
    ∃ r : Fin h, o ≤ r.val ∧ r.val < o + 2*(l+1) ∧ r.val % 2 = d ∧
      Disjoint (M.level r) (Y : Set V) := by
  let a := if o % 2 = d then 0 else 1
  have ha : a ≤ 1 := by unfold a; split <;> omega
  let row (i : Fin (l+1)) : Fin h := ⟨o + 2*i.val + a, by omega⟩
  have sep : Pairwise fun i j ↦ Disjoint (M.level (row i)) (M.level (row j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro x ⟨u, left⟩ ⟨v, right⟩
    have eq : (row i).val = (row j).val := congrArg Fin.val (congrArg Prod.fst (M.separate left right))
    simp only [row] at eq
    omega
  obtain ⟨i, clean⟩ := clear_line (fun i ↦ M.level (row i)) sep Y (by omega)
  refine ⟨row i, ?_, ?_, ?_, clean⟩ <;> simp only [row, a] <;> split <;> omega

theorem Panel.clearColumn (P : Panel h w m n) (M : Mesh f h w)
    {Y : Finset V} {l : ℕ} (cost : Y.card ≤ l) (wide : l < n) :
    ∃ j : Fin n, Disjoint (M.line (P.atCol j)) (Y : Set V) :=
  clear_line (fun j ↦ M.line (P.atCol j))
    (fun _ _ ne ↦ M.column_disjoint (P.atCol_inj.ne ne)) Y (cost.trans_lt wide)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Splitting a list at marked positions

Cut at the first mark, then at the last mark needed in the current
interval. This leaves all further marks available to the next interval.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.MarkedSegments

open Finset
open scoped Classical

variable {V : Type} {A : Finset V} {M : List (State V)} {n : ℕ}

noncomputable def marks (A : Finset V) (M : List (State V)) :=
  M.filter fun x ↦ decide (x.1 ∈ A)

theorem mem_marks {x : State V} : x ∈ marks A M ↔ x ∈ M ∧ x.1 ∈ A := by simp [marks]

theorem length_marks (sub : A ⊆ used M) : A.card ≤ (marks A M).length := by
  have incl : A ⊆ (marks A M).toFinset.image Prod.fst := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub hv))
    exact mem_image.mpr ⟨x, List.mem_toFinset.mpr (mem_marks.mpr ⟨hx, hv⟩), rfl⟩
  exact (card_le_card incl).trans (card_image_le.trans (List.toFinset_card_le _))

private theorem first (pos : 0 < (marks A M).length) :
    ∃ U x W, M = U ++ x :: W ∧ x.1 ∈ A ∧
      (marks A M).length = (marks A W).length + 1 := by
  induction M with
  | nil => simp [marks] at pos
  | cons y M ih =>
    by_cases hit : y.1 ∈ A
    · exact ⟨[], y, M, rfl, hit, by simp [marks, hit]⟩
    have eq : marks A (y :: M) = marks A M := by simp [marks, hit]
    rw [eq] at pos
    obtain ⟨U, x, W, split, hx, len⟩ := ih pos
    exact ⟨y :: U, x, W, by rw [split]; rfl, hx, eq ▸ len⟩

structure Block (A : Finset V) (n : ℕ) (L : List (State V)) : Prop where
  ne : L ≠ []
  start : (L.head ne).1 ∈ A
  stop : (L.getLast ne).1 ∈ A
  many : n ≤ (marks A L).length

theorem split (pos : 0 < n) (enough : n ≤ (marks A M).length) :
    ∃ U L W, M = U ++ L ++ W ∧ Block A n L ∧
      (marks A M).length = (marks A W).length + n := by
  induction n generalizing M with
  | zero => omega
  | succ n ih =>
    obtain ⟨U, x, W, eq, hx, len⟩ := first (pos.trans_le enough)
    by_cases hn : n = 0
    · subst n
      exact ⟨U, [x], W, by simp [eq], ⟨by simp, hx, hx, by simp [marks, hx]⟩, len⟩
    obtain ⟨P, K, T, split, block, count⟩ := ih (M := W) (by omega) (by omega)
    refine ⟨U, x :: (P ++ K), T, by simp [eq, split], ⟨by simp, hx, ?_, ?_⟩, by omega⟩
    · have ne : P ++ K ≠ [] := by simp [block.ne]
      simpa [List.getLast_cons ne, List.getLast_append_of_ne_nil _ block.ne] using block.stop
    have h := block.many
    simp [marks, hx] at h ⊢
    omega

end GroupOptimization.DeltaModularIP.Shared.Flow.MarkedSegments

/-! # Disjoint intervals of a physically simple trail -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.MarkedSegments

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {A R : Finset V}
    {M K : List (State V)} {n : ℕ}

private theorem restrict (walk : Trail f R M) (sub : K <:+: M) : Trail f R K :=
  ⟨walk.1.infix sub, (sub.sublist.map Prod.fst).nodup walk.2.1,
    fun x hx ↦ walk.2.2 x (sub.subset hx)⟩

private theorem separate {U W : List (State V)} (walk : Trail f R (U ++ K ++ W)) :
    Disjoint (used K) (used W) := by
  have nd := walk.2.1
  rw [List.map_append, List.map_append, List.nodup_append'] at nd
  exact disjoint_left.mpr fun _ hk hw ↦
    nd.2.2 (List.mem_append_right _ (List.mem_toFinset.mp hk)) (List.mem_toFinset.mp hw)

theorem intervals (t : ℕ) (pos : 0 < n) (walk : Trail f R M)
    (size : t*n ≤ (marks A M).length) :
    ∃ L : Fin t → List (State V),
      (∀ i, Block A n (L i) ∧ Trail f R (L i) ∧ ∀ x ∈ L i, x ∈ M) ∧
      Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j)) := by
  induction t generalizing M with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨U, K, W, rfl, block, count⟩ := split (A := A) (M := M) pos (by omega)
    have front : K <:+: U ++ K ++ W := ⟨U, W, by simp⟩
    have tail : W <:+: U ++ K ++ W := ⟨U ++ K, [], by simp⟩
    obtain ⟨L, ok, dis⟩ := ih (restrict walk tail) (by omega)
    have apart (i) : Disjoint (used K) (used (L i)) := by
      apply (separate walk).mono_right
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, (ok i).2.2 x hx, rfl⟩)
    refine ⟨Fin.cons K L, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨block, restrict walk front, fun _ hx ↦ front.subset hx⟩
      | succ i =>
        exact ⟨(ok i).1, (ok i).2.1, fun x hx ↦ tail.subset ((ok i).2.2 x hx)⟩
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · exact apart _
    · exact (apart _).symm
    exact dis (fun eq ↦ ne (congrArg Fin.succ eq))

end GroupOptimization.DeltaModularIP.Shared.Flow.MarkedSegments

/-! # Trimming a path to its first crossing

Scan until the first arrival in the reverse reading of the sheet.
When unwinding, prepend earlier vertices only up to the last visit
to the forward reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Trim

open DirectedPaths Finset

variable {V : Type} {D : Digraph (State V)} {W : Finset (State V)}

private theorem scan (sheet : Sheet W) (x : State V) (L : List (State V))
    (chain : (x :: L).IsChain D.Adj) (nd : (x :: L).Nodup)
    (before : mate x ∉ W) (last : mate ((x :: L).getLast (by simp)) ∈ W) :
    ∃ p : DirPath (exterior D W), p.verts ⊆ x :: L ∧
      (p.start ∈ W ∨ p.start = x) ∧ mate p.finish ∈ W := by
  induction L generalizing x with
  | nil => exact (before last).elim
  | cons y L ih =>
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nd
    by_cases arrive : mate y ∈ W
    · have outside : y ∉ W := fun h ↦ sheet _ h arrive
      have edge : (exterior D W).Adj x y := ⟨step, before, outside⟩
      have ne : x ≠ y := fun e ↦ fresh (List.mem_cons.mpr (Or.inl e))
      refine ⟨⟨⟨[x, y], by simp, by simpa using edge⟩, by simp [ne]⟩,
        ?_, Or.inr rfl, arrive⟩
      intro v hv
      simp at hv
      rcases hv with rfl | rfl <;> simp
    obtain ⟨p, sub, first, finish⟩ := ih y tail nodup arrive last
    by_cases stop : p.start ∈ W
    · exact ⟨p, fun _ h ↦ List.mem_cons_of_mem _ (sub h), Or.inl stop, finish⟩
    have same := first.resolve_left stop
    have edge : (exterior D W).Adj x p.start :=
      ⟨by rwa [same], before, stop⟩
    have next : ([x] ++ p.verts).IsChain (exterior D W).Adj := by
      refine List.IsChain.append (by simp) p.chain ?_
      simpa [List.head?_eq_some_head p.nonempty, DirPath.start, DirWalk.start] using edge
    have unique : (x :: p.verts).Nodup :=
      List.nodup_cons.mpr ⟨fun h ↦ fresh (sub h), p.nodup⟩
    refine ⟨⟨⟨x :: p.verts, by simp, next⟩, unique⟩, ?_, Or.inr rfl, ?_⟩
    · intro v hv
      exact List.mem_cons.mpr ((List.mem_cons.mp hv).imp_right (fun h ↦ sub h))
    change mate (([x] ++ p.verts).getLast _) ∈ W
    rw [List.getLast_append_of_ne_nil _ p.nonempty]
    exact finish

theorem clip (sheet : Sheet W) (p : DirPath D)
    (start : p.start ∈ W) (finish : mate p.finish ∈ W) :
    ∃ q : DirPath (exterior D W), q.verts ⊆ p.verts ∧ q.start ∈ W ∧ mate q.finish ∈ W := by
  obtain ⟨⟨L, ne, chain⟩, nd⟩ := p
  cases L with
  | nil => contradiction
  | cons x L =>
    obtain ⟨q, sub, first, last⟩ := scan sheet x L chain nd (sheet _ start) finish
    exact ⟨q, sub, first.elim id (fun e ↦ by rw [e]; exact start), last⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Trim

/-! # Exterior requests with inherited access to a center

Every path of the original linkage retained inside the center supplies
two accessible terminals, using the center's closure under taking mates.
Only the two terminals of each exceptional path can fail.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

namespace Trim

variable {I V : Type} {f : I → Dart V} {R X : Finset V} {T : Finset (State V)}
  {n b : ℕ} {D : Digraph (State V)}

private theorem trivial_entry (cen : Center f (R \ X) T) {v : State V} (mem : v ∈ T) :
    ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X) := by
  have free : v ∉ both X := fun h ↦
    (mem_sdiff.mp (in_both.mp (sites_sub.mp cen.sub mem))).2 (in_both.mp h)
  exact ⟨v, mem, ⟨[v], by simp, by simp⟩, rfl, rfl, by simpa [DirWalk.Avoids] using free⟩

theorem entry (P : Linkage (inside f R) n) (Q : Linkage D n)
    (anchor : Anchored f R b 4 P) (sub : ∀ i, (Q.paths i).verts ⊆ (P.paths i).verts) :
    Entry f R b 8 (Q.starts ∪ Q.ends.image mate) := by
  intro X small T cen
  let bad := univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x ∉ T
  have count : bad.card ≤ 4 * X.card := anchor X small T cen
  let A := bad.image fun i ↦ (Q.paths i).start
  let B := bad.image fun i ↦ mate (Q.paths i).finish
  have size : (A ∪ B).card ≤ 8 * X.card := by
    have left : A.card ≤ bad.card := card_image_le
    have right : B.card ≤ bad.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  refine (card_le_card ?_).trans size
  intro v hv
  obtain ⟨port, fail⟩ := mem_filter.mp hv
  have missing : v ∉ T := fun h ↦ fail (trivial_entry cen h)
  rcases mem_union.mp port with left | right
  · obtain ⟨i, _, rfl⟩ := mem_image.mp left
    have hit : i ∈ bad := mem_filter.mpr ⟨mem_univ _, _, sub i (List.head_mem _), missing⟩
    exact mem_union_left _ (mem_image_of_mem _ hit)
  obtain ⟨w, hw, rfl⟩ := mem_image.mp right
  obtain ⟨i, _, rfl⟩ := mem_image.mp hw
  have hit : i ∈ bad := mem_filter.mpr ⟨mem_univ _, _, sub i (List.getLast_mem _),
    fun h ↦ missing (cen.stable _ h)⟩
  exact mem_union_right _ (mem_image_of_mem _ hit)

private theorem joins {U : Type} [DecidableEq U] {G : Digraph U}
    (P : Linkage G n) (g : U → U) (inv : Function.Involutive g) :
    Joins G (P.starts ∪ P.ends.image g) ((P.starts ∪ P.ends.image g).image g) n := by
  unfold Joins
  have eq : (fun a b : U ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq U) := Subsingleton.elim _ _
  rw [eq]
  refine ⟨P, subset_union_left, fun y hy ↦ ?_⟩
  exact mem_image.mpr ⟨g y, mem_union_right _ (mem_image_of_mem _ hy), inv y⟩

end Trim

theorem trimRequest :
    open Matrix in
    ∀ {I V : Type} (f : I → Dart V) (R : Finset V) (b n : ℕ)
      (W H : Finset (State V)), Sheet W → H ⊆ W →
      ∀ P : Linkage (inside f R) n, P.starts ⊆ H → P.ends ⊆ H.image mate →
      Anchored f R b 4 P →
      (∀ i, ∀ x ∈ (P.paths i).verts, x ∈ W → x ∈ H) →
      (∀ i, ∀ x ∈ (P.paths i).verts, mate x ∈ W → mate x ∈ H) →
        ∃ T ⊆ H, Entry f R b 8 T ∧ Joins (exterior (inside f R) W) T (T.image mate) n := by
  intro I V f R b n W H sheet incl P starts ends anchor contact reverse
  have paths (i : Fin n) : ∃ q : DirPath (exterior (inside f R) W),
      q.verts ⊆ (P.paths i).verts ∧ q.start ∈ W ∧ mate q.finish ∈ W := by
    refine Trim.clip sheet _ (incl (starts (mem_image_of_mem _ (mem_univ i)))) ?_
    obtain ⟨x, hx, eq⟩ := mem_image.mp (ends (mem_image_of_mem _ (mem_univ i)))
    rw [← eq, mate_twice]
    exact incl hx
  choose q sub first last using paths
  let Q : Linkage (exterior (inside f R) W) n :=
    ⟨q, fun i j ne _ hi hj ↦ P.disjoint ne (sub i hi) (sub j hj)⟩
  refine ⟨Q.starts ∪ Q.ends.image mate, ?_, Trim.entry P Q anchor sub,
    Trim.joins Q mate mate_twice⟩
  · intro x hx
    rcases mem_union.mp hx with left | right
    · obtain ⟨i, _, rfl⟩ := mem_image.mp left
      exact contact i _ (sub i (List.head_mem _)) (first i)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp right
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact reverse i _ (sub i (List.getLast_mem _)) (last i)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # A common labelling for the four possible endpoint orders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

variable {k : ℕ}

theorem lane_piece (i : Fin (8*k)) :
    lane k i = if i.val < 2*k then i.val/2
      else if i.val < 4*k then (4*k-1-i.val)/2
      else if i.val < 6*k then (i.val-4*k)/2
      else (8*k-1-i.val)/2 := by
  have := i.isLt
  unfold lane
  by_cases h : i.val < 4*k
  · rw [Nat.mod_eq_of_lt h]
    dsimp only
    split_ifs <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : 4*k ≤ i.val),Nat.mod_eq_of_lt (by omega : i.val-4*k < 4*k)]
  dsimp only
  split_ifs <;> omega

theorem lane_rev (i : Fin (8*k)) : lane k i.rev = lane k i := by
  have := i.isLt
  rw [lane_piece,lane_piece,Fin.val_rev]
  split_ifs <;> omega

theorem lane_half (i j : Fin (8*k)) (eq : i.val + 4*k = j.val) : lane k i = lane k j := by
  have := j.isLt
  rw [lane_piece,lane_piece]
  split_ifs <;> omega

theorem lane_pair (i j : Fin (8*k)) (eq : i.val / 2 = j.val / 2) : lane k i = lane k j := by
  have hi := i.isLt
  have hj := j.isLt
  rw [lane_piece,lane_piece]
  split_ifs <;> omega

theorem lane_covers (i : Fin k) : ∃ j : Fin (8*k), lane k j = i.val := by
  have := i.isLt
  refine ⟨⟨2*i.val,by omega⟩,?_⟩
  rw [lane_piece]
  simp only
  split_ifs <;> omega

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Physical separation at the upper and lower sides of a panel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

namespace Panel

theorem beyond (P : Panel h w m n) (M : Mesh f h w) {r : Fin h}
    (outside : r.val < P.top ∨ P.top + m ≤ r.val) (u : Fin w) :
    Disjoint (M.cell (r,u)) (P.room M) := by
  apply Set.disjoint_left.mpr
  intro z hz inRoom
  obtain ⟨⟨i,j⟩,_,hz',_⟩ := P.in_zone M inRoom
  have eq : r = P.atRow i := congrArg Prod.fst (M.separate hz hz')
  rw [eq] at outside
  simp only [atRow] at outside
  omega

theorem incoming (P : Panel h w m n) (M : Mesh f h w) (j : Fin n) :
    Disjoint (M.cell (P.index (P.upper,j)) \ {(M.root (P.index (P.upper,j))).1})
      (P.room M) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hz,ne⟩ inRoom
  obtain ⟨i,_,hz',special⟩ := P.in_zone M inRoom
  obtain rfl := P.index_inj (M.separate hz' hz)
  exact ne (special rfl)

end Panel

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Counting the two classes of terminal readings

Separation makes the two classes disjoint and their union a sheet.
An embedding of the paired ends into these terminals can leave at
most the total defect count unused in either class.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.MatchExterior

open Finset
open scoped Classical

variable {V : Type} {w m n b : ℕ} {τ : Terminals V w} {S : Finset (State V)}

theorem distinct (sep : Separated τ) : Function.Injective τ :=
  fun _ _ e ↦ sep (congrArg Prod.fst e)

theorem opposite (sep : Separated τ) {i j} : mate (τ i) ≠ τ j := by
  intro eq
  have physical := congrArg Prod.fst eq
  have same : i = j := sep physical
  subst j
  exact mate_distinct _ eq

theorem index {x} (hx : x ∈ terminals τ false ∪ terminals τ true) : ∃ a, τ a = x := by
  rcases mem_union.mp hx with h | h <;> obtain ⟨j, _, eq⟩ := mem_image.mp h
  · exact ⟨(false, j), eq⟩
  exact ⟨(true, j), eq⟩

theorem pools (sep : Separated τ) :
    Disjoint (terminals τ false) (terminals τ true) ∧
    Sheet (terminals τ false ∪ terminals τ true) := by
  constructor
  · apply disjoint_left.mpr
    intro x a b
    obtain ⟨i, _, rfl⟩ := mem_image.mp a
    obtain ⟨j, _, eq⟩ := mem_image.mp b
    exact Bool.noConfusion (congrArg Prod.fst (distinct sep eq))
  intro x hx hm
  obtain ⟨i, rfl⟩ := index hx
  obtain ⟨j, eq⟩ := index hm
  exact opposite sep eq.symm

theorem count (sep : Separated τ) (M : Ports m w) (mem : ∀ x, τ (M x) ∈ S)
    (cost : S.card ≤ 2*m + b) (d : Bool) (many : n+b ≤ (S ∩ terminals τ d).card) :
    n ≤ (sideEnds M d).card := by
  let g := τ ∘ M
  let T := univ.image g
  have sub : T ⊆ S := image_subset_iff.mpr fun x _ ↦ mem x
  have size : T.card = 2*m := by
    rw [show T = univ.image g from rfl, card_image_of_injective _ ((distinct sep).comp M.injective)]
    simp [Nat.mul_comm]
  have budget : (S \ T).card ≤ b := by
    rw [card_sdiff_of_subset sub]
    omega
  have incl : S ∩ terminals τ d ⊆ (S \ T) ∪ (sideEnds M d).image g := by
    intro y hy
    obtain ⟨h, ht⟩ := mem_inter.mp hy
    by_cases seen : y ∈ T
    · obtain ⟨x, _, rfl⟩ := mem_image.mp seen
      obtain ⟨j, _, eq⟩ := mem_image.mp ht
      have side : (M x).1 = d := congrArg Prod.fst (distinct sep eq.symm)
      exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, side⟩, rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h, seen⟩)
  have bound := (card_le_card incl).trans ((card_union_le _ _).trans
    (add_le_add budget card_image_le))
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.MatchExterior

/-! # Moving between clean columns outside a protected panel -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Panel

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

private theorem crossBuffer (P : Panel h w m n) (M : Mesh f h w)
    {l : ℕ} {Y : Finset V} (bound : Y.card ≤ l)
    (o : ℕ) (endok : o + 2*(l+1) ≤ h)
    (outside : ∀ i : Fin h, o ≤ i.val → i.val < o + 2*(l+1) →
      i.val < P.top ∨ P.top + m ≤ i.val) (x y : Fin w) :
    ∃ i : Fin h, o ≤ i.val ∧ i.val < o + 2*(l+1) ∧
      Connect f (openSites (P.room M) Y) (M.root (i,x)) (M.root (i,y)) := by
  obtain ⟨i, lo, hi, parity, row⟩ :=
    M.clearRow bound o endok (if x ≤ y then 0 else 1) (by split <;> omega)
  have ok (t : Fin w) : M.cell (i,t) ⊆ openSites (P.room M) Y :=
    fun _ hz ↦ ⟨Set.disjoint_left.mp (P.beyond M (outside i lo hi) t) hz,
      Set.disjoint_left.mp row ⟨t,hz⟩⟩
  refine ⟨i, lo, hi, ok x (M.mem _), M.across ?_ ok⟩
  split at parity <;> omega

private theorem openColumn (P : Panel h w m n) (M : Mesh f h w)
    {Y : Finset V} {v : Fin w} (clean : Disjoint (M.line v) (Y : Set V))
    {i : Fin h} (outside : i.val < P.top ∨ P.top + m ≤ i.val) :
    M.cell (i,v) ⊆ openSites (P.room M) Y :=
  fun _ hz ↦ ⟨Set.disjoint_left.mp (P.beyond M outside v) hz,
    Set.disjoint_left.mp clean ⟨i,hz⟩⟩

theorem leaveDown (P : Panel h w m n) (M : Mesh f h w) (pos : 2 ≤ h)
    {l : ℕ} (pad : P.Padded l) {Y : Finset V} (bound : Y.card ≤ l)
    {v : Fin w} (clean : Disjoint (M.line v) (Y : Set V)) {r : Fin h} {u : Fin w}
    (below : r.val + 1 = P.top + m) (safe : Disjoint (M.line u) (Y : Set V)) :
    Transit f (openSites (P.room M) Y) (M.root (r,u)) (M.foot pos v true) := by
  obtain ⟨i, lo, _, bridge⟩ :=
    P.crossBuffer M bound (P.top + m) pad.2.1 (fun _ hi _ ↦ .inr hi) u v
  unfold Mesh.foot
  refine .trans (M.down (by omega) ?_) (.trans bridge.2 (M.down ?_ ?_))
  · intro j hj _
    exact P.openColumn M safe (by omega)
  · simp only [Fin.le_def]
    omega
  · intro j hj _
    exact P.openColumn M clean (by omega)

theorem leaveUp (P : Panel h w m n) (M : Mesh f h w) (pos : 2 ≤ h)
    {l : ℕ} (pad : P.Padded l) {Y : Finset V} (bound : Y.card ≤ l)
    {v : Fin w} (clean : Disjoint (M.line v) (Y : Set V)) {r : Fin h} {u : Fin w}
    (above : r.val = P.top) (safe : Disjoint (M.line u) (Y : Set V))
    (enter : Disjoint (M.cell (r,u) \ {(M.root (r,u)).1}) (P.room M)) :
    Transit f (openSites (P.room M) Y) (mate (M.root (r,u))) (M.foot pos v false) := by
  have len := pad.1
  have tall := P.vertical
  obtain ⟨i, _, hi, bridge⟩ :=
    P.crossBuffer M bound 0 (by omega) (by intros; omega) v u
  unfold Mesh.foot
  refine .trans (M.up (by omega) ?_ ?_) (.trans bridge.flip.2 (M.up ?_ ?_ ?_))
  · intro j _ hj
    exact P.openColumn M safe (by omega)
  · exact fun _ hz ↦ ⟨Set.disjoint_left.mp enter hz, Set.disjoint_left.mp safe ⟨r,hz.1⟩⟩
  · exact Nat.zero_le i.val
  · intro j _ hj
    exact P.openColumn M clean (by omega)
  · exact fun _ hz ↦ P.openColumn M clean (by omega) hz.1

end GroupOptimization.DeltaModularIP.Shared.Flow.Panel

/-! # Access to both ends of a clean column from the panel ports -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Panel

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

theorem entry (P : Panel h w m n) (M : Mesh f h w) (pos : 2 ≤ h)
    {l : ℕ} (pad : P.Padded l) {Y : Finset V} (bound : Y.card ≤ l)
    {v : Fin w} (clean : Disjoint (M.line v) (Y : Set V)) (d : Bool) :
    approach f (P.room M) (terminals (P.ports M) d) Y (M.foot pos v d) := by
  obtain ⟨j, safe⟩ := P.clearColumn M bound pad.2.2
  refine ⟨P.ports M (d,j), mem_image.mpr ⟨j, mem_univ _, rfl⟩, ?_⟩
  have free (i : Fin m) : (M.root (P.index (i,j))).1 ∉ Y :=
    Set.disjoint_left.mp safe ⟨P.atRow i, M.mem (P.index (i,j))⟩
  cases d with
  | false =>
    exact ⟨free P.upper, P.leaveUp M pos pad bound clean (r := P.atRow P.upper)
      rfl safe (P.incoming M j)⟩
  | true =>
    refine ⟨free P.lower, P.leaveDown M pos pad bound clean (r := P.atRow P.lower) ?_ safe⟩
    have := P.tall
    simp only [atRow, lower]
    omega

end GroupOptimization.DeltaModularIP.Shared.Flow.Panel

/-! # Returning to a segment in the opposite reading

The lift forgets the direction of the segment. From the last
state of the return we may retrace it to the first, then follow
the segment in either direction to the mate of that last state.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PlainReturn

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {R : Finset V} {S W : Finset (State V)}
  {L M : List (State V)}

theorem on_used {x : State V} (m : x ∈ L) : x.1 ∈ used L :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, m, rfl⟩)

private theorem from_head (ne : L ≠ []) (chain : L.IsChain (directed f).Adj)
    (sub : used L ⊆ R) :
    ∀ x ∈ L, ∃ k, (lift (Set.range f)).Walk (both R) k (L.head ne) x := by
  let G := lift (Set.range f)
  have mem (v) (hv : v ∈ L) : v ∈ both R := in_both.mpr (sub (on_used hv))
  have ch : L.IsChain (fun u v ↦ G.adj u v ∧ v ∈ both R) :=
    chain.imp_of_mem_imp fun _ v _ hv e ↦ ⟨lift_edge e, mem v hv⟩
  apply ch.induction (fun v ↦ ∃ k, G.Walk (both R) k (L.head ne) v) L
  · rintro u v ⟨e, hv⟩ ⟨k, path⟩
    exact ⟨k+1, path.trans (.step path.right e (.here hv))⟩
  exact fun _ ↦ ⟨0, .here (mem _ (List.head_mem ne))⟩

theorem negative (ne : L ≠ []) (chain : L.IsChain (inside f R).Adj)
    (sub : S ⊆ L.toFinset) (route : RegularPath (exterior (inside f R) W) S M) :
    Negative f (used L ∪ used M) := by
  obtain ⟨arc, _, hm, first, last⟩ := route
  have seg := from_head (f := f) (R := used L ∪ used M) ne
    (chain.imp fun _ _ e ↦ e.2.2) subset_union_left
  obtain ⟨a, out⟩ := seg _ (List.mem_toFinset.mp (sub first))
  obtain ⟨b, back⟩ := seg _ (List.mem_toFinset.mp (sub last))
  obtain ⟨c, ret⟩ := from_head (f := f) (R := used L ∪ used M) hm
    (arc.imp fun _ _ e ↦ e.1.2.2) subset_union_right _ (List.getLast_mem hm)
  exact ⟨c+a+b, M.getLast hm, mate_distinct _, _, le_rfl,
    (ret.symm.trans out.symm).trans back⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.PlainReturn

/-! # Packing the segment returns

The exterior graph prevents arrivals at original readings and
departures at their mates. A return can therefore meet a segment
only at its own chosen terminals. The unions of the paired supports
give disjoint negative sets.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset PlainReturn
open scoped Classical

variable {V : Type} {D : Digraph (State V)} {W S : Finset (State V)} {M : List (State V)}

private theorem contact (route : RegularPath (exterior D W) S M)
    {x y : State V} (hx : x ∈ M) (hy : y ∈ W) (same : y.1 = x.1) : y ∈ S := by
  obtain ⟨chain, _, ne, first, last⟩ := route
  rcases mate_cases same with rfl | rfl
  · exact chain.induction (fun v ↦ v ∈ W → v ∈ S) M
      (fun _ _ e _ m ↦ (e.2.2 m).elim) (fun _ _ ↦ first) _ hx hy
  have rev : M.reverse.IsChain (fun v w ↦ (exterior D W).Adj w v) :=
    List.isChain_reverse.mpr chain
  exact rev.induction (fun v ↦ mate v ∈ W → mate v ∈ S) M.reverse
    (fun _ _ e _ m ↦ (e.2.1 m).elim) (fun _ _ ↦ by rwa [List.head_reverse])
    _ (List.mem_reverse.mpr hx) hy

private theorem off_segment {t : ℕ} {L : Fin t → List (State V)} {i j : Fin t}
    (route : RegularPath (exterior D (forward L)) S M) (onPath : S ⊆ (L i).toFinset)
    (apart : Disjoint (used (L i)) (used (L j))) : Disjoint (used M) (used (L j)) := by
  apply disjoint_left.mpr
  intro v hv hj
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨y, hy, same⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  have mem : y ∈ forward L := mem_biUnion.mpr ⟨j, mem_univ _, List.mem_toFinset.mpr hy⟩
  have hi : y ∈ L i := List.mem_toFinset.mp (onPath (contact route hx mem same))
  exact disjoint_left.mp apart (on_used hi) (on_used hy)

theorem plainReturn :
    open Matrix in
    open DirectedPaths in
    ∀ {I V : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
      (p t : ℕ) (L : Fin t → List (State V)), PhysicalPaths (inside f R) L →
      (lift (Set.range f)).Pack univ p →
      ∀ S : Fin t → Finset (State V), (∀ i, S i ⊆ (L i).toFinset) →
        Samples (exterior (inside f R) (forward L)) S → t ≤ p := by
  intro I V _ f R p t L paths pack S sub samples
  obtain ⟨M, route, dis⟩ := samples
  apply negative_limit pack t (fun i ↦ used (L i) ∪ used (M i))
  · intro i
    exact negative (paths.1 i).1 (paths.1 i).2.1 (sub i) (route i)
  intro i j ne
  have cross := off_segment (route i) (sub i) (paths.2 ne)
  have back := off_segment (route j) (sub j) (paths.2 ne.symm)
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨paths.2 ne, back.symm⟩, disjoint_union_right.mpr ⟨cross, dis ne⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Travel on a spare column and within an unprotected strip -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

theorem Mesh.foot_mem (M : Mesh f h w) (pos : 2 ≤ h) (v : Fin w) (d : Bool) :
    (M.foot pos v d).1 ∈ M.line v := by
  cases d
  · exact ⟨⟨0,by omega⟩, M.mem _⟩
  exact ⟨⟨h-1,by omega⟩, M.mem _⟩

theorem Mesh.getThrough (M : Mesh f h w) (pos : 2 ≤ h) {v : Fin w}
    (free : M.line v ⊆ A) (d : Bool) :
    M.foot pos v d ≠ mate (M.foot pos v (!d)) ∧
    Connect f A (mate (M.foot pos v (!d))) (M.foot pos v d) := by
  let i : Fin h := ⟨0,by omega⟩
  let j : Fin h := ⟨h-1,by omega⟩
  have hi : i < j := by change 0 < h-1; omega
  have diff : (M.root (i,v)).1 ≠ (M.root (j,v)).1 := fun eq ↦
    hi.ne (congrArg Prod.fst (M.injective eq))
  have step : Connect f A (M.root (i,v)) (M.root (j,v)) :=
    ⟨free ⟨i,M.mem _⟩,M.down hi.le (fun r _ _ _ hz ↦ free ⟨r,hz⟩)⟩
  cases d
  · exact ⟨fun eq ↦ diff (show (M.foot pos v false).1 = (mate (M.foot pos v true)).1 from congrArg Prod.fst eq),step.flip⟩
  change M.root (j,v) ≠ mate (mate (M.root (i,v))) ∧
    Connect f A (mate (mate (M.root (i,v)))) (M.root (j,v))
  rw [mate_twice]
  exact ⟨fun eq ↦ diff (congrArg Prod.fst eq.symm),step⟩

namespace Panel

theorem channel (P : Panel h w m n) (M : Mesh f h w) (j : Fin n) :
    M.line (P.atCol j) ⊆ P.strip M := by
  rintro x ⟨r,hx⟩
  exact ⟨r,j,hx⟩

theorem off_strip (P : Panel h w m n) (M : Mesh f h w) (late : P.left + n ≤ v.val) :
    Disjoint (M.line v) (P.strip M) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,hz⟩ ⟨r,j,hz'⟩
  have eq : v = P.atCol j := congrArg Prod.snd (M.separate hz hz')
  rw [eq] at late
  simp only [atCol] at late
  omega

theorem strip_gap (P Q : Panel h w m n) (M : Mesh f h w)
    (gap : P.left + n ≤ Q.left) : Disjoint (P.strip M) (Q.strip M) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,u,hz⟩ ⟨r,v,hz'⟩
  have eq : P.atCol u = Q.atCol v := congrArg Prod.snd (M.separate hz hz')
  have := congrArg Fin.val eq
  simp only [atCol] at this
  omega

theorem within (P : Panel h w m n) (M : Mesh f h w) :
    P.room M ⊆ P.strip M := (P.in_zone M).trans (P.in_strip M)

theorem toLower (P : Panel h w m n) (M : Mesh f h w) (a : Fin m × Fin n) :
    Connect f (P.strip M) (M.root (P.index a)) (M.root (P.index (P.lower,a.2))) := by
  have le : P.atRow a.1 ≤ P.atRow P.lower := by
    simp only [atRow,lower,Fin.mk_le_mk]
    omega
  exact ⟨P.in_strip M (P.root_in M a), M.down le (fun i _ _ _ hz ↦ ⟨i,a.2,hz⟩)⟩

theorem fromUpper (P : Panel h w m n) (M : Mesh f h w) (a : Fin m × Fin n) :
    Connect f (P.strip M) (M.root (P.index (P.upper,a.2))) (M.root (P.index a)) := by
  have le : P.atRow P.upper ≤ P.atRow a.1 := by
    simp [atRow,upper]
  exact ⟨P.in_strip M (P.root_in M _), M.down le (fun i _ _ _ hz ↦ ⟨i,a.2,hz⟩)⟩

end Panel

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Leaving a second, undeleted rectangle in either reading -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

namespace Panel

theorem turn (P Q : Panel h w m n) (M : Mesh f h w) (pos : 2 ≤ h)
    {l : ℕ} (pad : P.Padded l) {Y : Finset V} (bound : Y.card ≤ l)
    (clean : Disjoint (M.line v) (Y : Set V))
    (aligned : Q.top = P.top) (apart : Disjoint (Q.strip M) (P.strip M))
    (free : Disjoint (Q.strip M) (Y : Set V)) (hx : x.1 ∈ Q.room M) :
    ∃ e, Connect f (openSites (P.room M) Y) x (M.foot pos v e) := by
  have away := apart.mono_right (P.within M)
  have useStrip : Q.strip M ⊆ openSites (P.room M) Y :=
    fun _ hz ↦ ⟨Set.disjoint_left.mp away hz,Set.disjoint_left.mp free hz⟩
  obtain ⟨a,b,z,eq,lead,trail⟩ := hx
  rcases mate_cases eq.symm with rfl | rfl
  · have reach := ((trail.mono (Q.in_strip M)).trans (Q.toLower M b)).mono useStrip
    have low : (Q.atRow Q.lower).val + 1 = P.top + m := by
      have := Q.tall
      simp only [atRow,lower]
      omega
    exact ⟨true,reach.1,reach.2.trans (P.leaveDown M pos pad bound clean low
      (free.mono_left (Q.channel M b.2)))⟩
  have reach := (((Q.fromUpper M a).trans (lead.mono (Q.in_strip M))).mono useStrip).flip
  have high : (Q.atRow Q.upper).val = P.top := by simp [atRow,upper,aligned]
  refine ⟨false,reach.1,reach.2.trans (P.leaveUp M pos pad bound clean high
    (free.mono_left (Q.channel M a.2)) ?_)⟩
  apply away.mono_left
  intro t ht
  exact ⟨Q.atRow Q.upper,a.2,ht.1⟩

end Panel

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Matching the orders on two lines

A mixed pair has exactly one port on either line. Sort pairs by
their position on the first line and use Erdős–Szekeres on the
second line to find a common order up to reversal.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.MixedOrder

open DirectedPaths Finset
open scoped Classical

variable {m w n : ℕ}

theorem positions (M : Ports m w) :
    ∃ p : Bool → ↥(mixedEnds M) → Fin w, (∀ d, Function.Injective (p d)) ∧
      (∀ d j, ∃ b, M (j.val, b) = (d, p d j)) ∧
      (∀ j b, p (M (j.val, b)).1 j = (M (j.val, b)).2) := by
  have ne (j : mixedEnds M) := (mem_filter.mp j.property).2
  have side (d : Bool) (j : mixedEnds M) : ∃ b, (M (j.val, b)).1 = d := by
    by_cases h : (M (j.val, false)).1 = d
    · exact ⟨false, h⟩
    refine ⟨true, ?_⟩
    have diff := ne j
    cases d <;> cases hl : (M (j.val, false)).1 <;>
      cases hr : (M (j.val, true)).1 <;> simp_all
  choose b hb using side
  let p (d) (j : mixedEnds M) := (M (j.val, b d j)).2
  have eq (d) (j : mixedEnds M) : M (j.val, b d j) = (d, p d j) :=
    Prod.ext (hb d j) rfl
  refine ⟨p, ?_, fun d j ↦ ⟨b d j, eq d j⟩, ?_⟩
  · intro d i j same
    have h : M (i.val, b d i) = M (j.val, b d j) := by rw [eq, eq, same]
    exact Subtype.ext (congrArg Prod.fst (M.injective h))
  intro j a
  let d := (M (j.val, a)).1
  have same : b d j = a := by
    have h : (M (j.val, b d j)).1 = (M (j.val, a)).1 := hb _ _
    generalize b d j = c at h ⊢
    cases c <;> cases a
    · rfl
    · exact (ne j h).elim
    · exact (ne j h.symm).elim
    · rfl
  change (M (j.val, b d j)).2 = _
  rw [same]

theorem ordered {U : Type} [Fintype U] (p : Bool → U → Fin w)
    (inj : ∀ d, Function.Injective (p d)) (pos : 0 < n)
    (size : (n-1)*(n-1) < Fintype.card U) :
    ∃ g : Fin n → U, ∀ d, StrictMono (p d ∘ g) ∨ StrictAnti (p d ∘ g) := by
  let A := univ.image (p false)
  have large : (n-1)*(n-1) < A.card := by
    rwa [show A.card = Fintype.card U by
      unfold A
      rw [card_image_of_injective _ (inj false), card_univ]]
  have lift (i) : ∃ x, p false x = A.orderEmbOfFin rfl i := by
    obtain ⟨x, _, eq⟩ := mem_image.mp (A.orderEmbOfFin_mem rfl i)
    exact ⟨x, eq⟩
  choose a ha using lift
  have mono : StrictMono (p false ∘ a) := by
    intro i j lt
    simp only [Function.comp_apply, ha]
    exact (A.orderEmbOfFin rfl).strictMono lt
  have ai : Function.Injective a := fun _ _ h ↦ mono.injective (congrArg (p false) h)
  have seq : ∃ S : Finset (Fin A.card), n ≤ S.card ∧
      (StrictMonoOn (p true ∘ a) S ∨ StrictAntiOn (p true ∘ a) S) := by
    rcases erdosSzekeres (Fin w) _ _ _ (p true ∘ a) ((inj true).comp ai) large with
      ⟨S, hs, up⟩ | ⟨S, hs, down⟩
    · exact ⟨S, by omega, Or.inl up⟩
    exact ⟨S, by omega, Or.inr down⟩
  obtain ⟨S, hs, trend⟩ := seq
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq hs
  let e := T.orderEmbOfFin card
  have mem (i) : e i ∈ S := sub (T.orderEmbOfFin_mem card i)
  refine ⟨a ∘ e, ?_⟩
  rintro (_ | _)
  · exact Or.inl (mono.comp e.strictMono)
  rcases trend with up | down
  · exact Or.inl fun i j lt ↦ up (mem i) (mem j) (e.strictMono lt)
  exact Or.inr fun i j lt ↦ down (mem i) (mem j) (e.strictMono lt)

end GroupOptimization.DeltaModularIP.Shared.Flow.MixedOrder

/-! # Selecting mixed pairs with matching lane labels

Read a decreasing subsequence backwards. Reversal preserves the
lane at every index, so both sides are increasing with identical
lane labels on paired ports. Injectivity of the port map rules out
any further pairs meeting the selected positions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

private theorem sort_lane {k w : ℕ} (p : Fin (8*k) → Fin w)
    (trend : StrictMono p ∨ StrictAnti p) :
    ∃ a : Fin (8*k) → Fin w, StrictMono a ∧
      ∀ l y, (∃ i, lane k i = l ∧ a i = y) ↔ ∃ i, lane k i = l ∧ p i = y := by
  rcases trend with up | down
  · exact ⟨p, up, fun _ _ ↦ Iff.rfl⟩
  refine ⟨fun i ↦ p i.rev, fun _ _ lt ↦ down (Fin.rev_lt_rev.mpr lt), ?_⟩
  intro l y
  constructor
  · rintro ⟨i, label, eq⟩
    exact ⟨i.rev, (lane_rev i).trans label, eq⟩
  rintro ⟨i, label, eq⟩
  exact ⟨i.rev, (lane_rev i).trans label, by simpa using eq⟩

theorem mixedOrder :
    open Matrix in
    ∀ k : ℕ, 0 < k → ∃ u : ℕ, ∀ {m w : ℕ} (M : Ports m w), u ≤ (mixedEnds M).card →
      ∃ a : Bool → Fin (8*k) → Fin w, Selection M a := by
  intro k pos
  refine ⟨(8*k-1)*(8*k-1)+1, ?_⟩
  intro m w M big
  obtain ⟨p, inj, port, label⟩ := MixedOrder.positions M
  obtain ⟨g, trend⟩ := MixedOrder.ordered (n := 8*k) p inj (by omega)
    (by rw [Fintype.card_coe]; exact big)
  choose a mono same using fun d ↦ sort_lane (p d ∘ g) (trend d)
  have occurs (j : Fin m) (b : Bool) (l : ℕ) :
      inLane a l (M (j, b)) ↔ ∃ i, lane k i = l ∧ (g i).val = j := by
    unfold inLane
    rw [same]
    constructor
    · rintro ⟨i, laneEq, posEq⟩
      obtain ⟨c, eq⟩ := port (M (j, b)).1 (g i)
      have hit : M ((g i).val, c) = M (j, b) := eq.trans (Prod.ext rfl posEq)
      exact ⟨i, laneEq, congrArg Prod.fst (M.injective hit)⟩
    rintro ⟨i, laneEq, rfl⟩
    exact ⟨i, laneEq, label _ _⟩
  refine ⟨a, mono, ?_, fun j l ↦ (occurs j false l).trans (occurs j true l).symm⟩
  intro d i
  obtain ⟨j, _, eq⟩ := (same d (lane k i) (a d i)).mp ⟨i, rfl, rfl⟩
  obtain ⟨b, hb⟩ := port d (g j)
  exact ⟨((g j).val, b), hb.trans (Prod.ext rfl eq)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Listing the endpoints of uniform families in increasing order

Separated pairs occupy adjacent positions. The two blocks of endpoints
in the other cases match by a half shift or by a full reversal.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

variable {m w k : ℕ} {M : Ports m w} {d : Bool}

/-- Every selected position has an equally labelled partner on this line. -/
def Complete (M : Ports m w) (d : Bool) (a : Fin (8*k) → Fin w) : Prop :=
  StrictMono a ∧ ∀ i, ∃ j, lane k j = lane k i ∧ Paired M d (a i) (a j)

private theorem adjacent (L : Line M d (4*k))
    (sep : ∀ i j, i < j → L.hi i < L.lo j) :
    ∃ a : Fin (8*k) → Fin w, Complete M d a := by
  let q (i : Fin (8*k)) : Fin (4*k) := ⟨i.val / 2, by omega⟩
  let a (i : Fin (8*k)) := if i.val % 2 = 0 then L.lo (q i) else L.hi (q i)
  refine ⟨a, ?_, ?_⟩
  · intro i j lt
    by_cases eq : q i = q j
    · have same : i.val / 2 = j.val / 2 := congrArg Fin.val eq
      have even : i.val % 2 = 0 := by omega
      have odd : j.val % 2 ≠ 0 := by omega
      simpa [a, even, odd, eq] using L.lt (q j)
    have le : q i < q j := by
      have ne : i.val / 2 ≠ j.val / 2 := fun e ↦ eq (Fin.ext e)
      exact Fin.mk_lt_mk.mpr (by omega)
    have hi : a i ≤ L.hi (q i) := by unfold a; split <;> first | exact le_rfl | exact (L.lt _).le
    have lo : L.lo (q j) ≤ a j := by unfold a; split <;> first | exact le_rfl | exact (L.lt _).le
    exact hi.trans_lt ((sep _ _ le).trans_le lo)
  intro i
  by_cases even : i.val % 2 = 0
  · let j : Fin (8*k) := ⟨i.val + 1, by omega⟩
    have eq : j.val / 2 = i.val / 2 := by dsimp [j]; omega
    have same : q j = q i := Fin.ext eq
    have odd : j.val % 2 ≠ 0 := by dsimp [j]; omega
    exact ⟨j, lane_pair j i eq, by simpa [a, even, odd, same] using L.paired (q i)⟩
  let j : Fin (8*k) := ⟨i.val - 1, by omega⟩
  have eq : j.val / 2 = i.val / 2 := by dsimp [j]; omega
  have same : q j = q i := Fin.ext eq
  have other : j.val % 2 = 0 := by dsimp [j]; omega
  exact ⟨j, lane_pair j i eq, by simpa [a, even, other, same] using (L.paired (q i)).symm⟩

private theorem blocks (L : Line M d (4*k)) (bound : ∀ i j, L.lo i < L.hi j)
    (order : StrictMono L.hi ∨ StrictAnti L.hi) :
    ∃ a : Fin (8*k) → Fin w, Complete M d a := by
  classical
  let a (i : Fin (8*k)) := if h : i.val < 4*k then L.lo ⟨i, h⟩ else
    if inc : StrictMono L.hi then L.hi ⟨i.val - 4*k, by omega⟩
    else L.hi ⟨8*k - 1 - i.val, by omega⟩
  refine ⟨a, ?_, ?_⟩
  · intro i j lt
    unfold a
    split_ifs with hi hj inc inc' hj
    all_goals first
      | exact bound _ _
      | apply L.ordered; omega
      | omega
      | apply inc'; simp only [Fin.mk_lt_mk]; omega
      | apply (order.resolve_left inc'); simp only [Fin.mk_lt_mk]; omega
  intro i
  by_cases inc : StrictMono L.hi
  · by_cases low : i.val < 4*k
    · let j : Fin (8*k) := ⟨i.val + 4*k, by omega⟩
      have high : ¬ j.val < 4*k := by dsimp [j]; omega
      refine ⟨j, (lane_half i j rfl).symm, ?_⟩
      simp only [a, dite_eq_left low, dite_eq_right high, dite_eq_left inc]
      simpa [j] using L.paired ⟨i.val, low⟩
    let j : Fin (8*k) := ⟨i.val - 4*k, by omega⟩
    have small : j.val < 4*k := by dsimp [j]; omega
    refine ⟨j, lane_half j i (by dsimp [j]; omega), ?_⟩
    simp only [a, dite_eq_right low, dite_eq_left small, dite_eq_left inc]
    exact (L.paired _).symm
  refine ⟨i.rev, lane_rev i, ?_⟩
  unfold a
  simp only [dite_eq_right inc, Fin.val_rev]
  split_ifs with low high <;> try omega
  · have eq : 8*k - 1 - (8*k - (i.val + 1)) = i.val := by omega
    simp only [eq]
    exact L.paired _
  have eq : 8*k - 1 - i.val = 8*k - (i.val + 1) := by omega
  simp only [eq]
  exact (L.paired _).symm

theorem serialize (L : Line M d (4*k)) (shape : L.Uniform) :
    ∃ a : Fin (8*k) → Fin w, Complete M d a := by
  rcases shape with sep | ⟨bound, order⟩
  · exact adjacent L sep
  exact blocks L bound order

end GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

/-! # Selecting equally labelled pairs on both lines

Each selected port has a partner of the same label on its own line.
Injectivity of the original ports identifies that partner uniquely,
so closure holds for every original pair.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open PureOrder

private theorem selection {m w k : ℕ} {M : Ports m w} {a : Bool → Fin (8*k) → Fin w}
    (all : ∀ d, Complete M d (a d)) : Selection M a := by
  refine ⟨fun d ↦ (all d).1, ?_, ?_⟩
  · intro d i
    obtain ⟨_, _, j, s, left, _⟩ := (all d).2 i
    exact ⟨(j, s), left⟩
  intro j l
  have step (s : Bool) : inLane a l (M (j, s)) → inLane a l (M (j, !s)) := by
    rintro ⟨i, label, pos⟩
    obtain ⟨t, same, q, r, left, right⟩ := (all (M (j, s)).1).2 i
    rw [pos] at left
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (M.injective left)
    rw [right]
    exact ⟨t, same.trans label, rfl⟩
  exact ⟨step false, step true⟩

theorem pureOrder :
    open Finset Matrix in
    open scoped Classical in
    ∀ k : ℕ, 0 < k → ∃ u : ℕ, ∀ {m w : ℕ} (M : Ports m w),
      (∀ d, u ≤ (pureEnds M d).card) →
      ∃ a : Bool → Fin (8*k) → Fin w, Selection M a := by
  intro k _
  obtain ⟨u, find⟩ := homogeneous (4*k)
  refine ⟨u, ?_⟩
  intro m w M large
  have one (d : Bool) : ∃ a : Fin (8*k) → Fin w, Complete M d a := by
    obtain ⟨P⟩ := normalize M d
    obtain ⟨L, shape⟩ := find (large d) P
    exact serialize L shape
  choose a complete using one
  exact ⟨a, selection complete⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Finding an eligible earlier visit in two lists

In each list the last block to receive its first visit among the
exceptional blocks must exclude all the other exceptional blocks.
Hence at most m + 1 blocks can fail for either list.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

namespace Visit

variable {U : Type} {t : ℕ} (W : Fin t → Set U)

def Earlier (L : List U) (i j : Fin t) : Prop :=
  ∃ P x Q, L = P ++ x :: Q ∧ x ∈ W j ∧ ∀ z ∈ P ++ [x], z ∉ W i

theorem latest (dis : Pairwise fun i j ↦ Disjoint (W i) (W j)) (L : List U)
    (B : Finset (Fin t)) (ne : B.Nonempty) (hit : ∀ i ∈ B, ∃ x ∈ L, x ∈ W i) :
    ∃ i ∈ B, ∀ j ∈ B, j ≠ i → Earlier W L i j := by
  induction L generalizing B with
  | nil =>
    obtain ⟨i, hi⟩ := ne
    simpa using hit i hi
  | cons v L ih =>
    let C := B.filter (fun i ↦ v ∉ W i)
    by_cases some : C.Nonempty
    · have rest (i) (hi : i ∈ C) : ∃ x ∈ L, x ∈ W i := by
        obtain ⟨mem, miss⟩ := mem_filter.mp hi
        obtain ⟨x, hx, hx'⟩ := hit i mem
        exact ⟨x, (List.mem_cons.mp hx).resolve_left (fun e ↦ miss (e ▸ hx')), hx'⟩
      obtain ⟨i, hi, last⟩ := ih C some rest
      obtain ⟨mem, miss⟩ := mem_filter.mp hi
      refine ⟨i, mem, fun j hj diff ↦ ?_⟩
      by_cases atHead : v ∈ W j
      · exact ⟨[], v, L, rfl, atHead, by simpa using miss⟩
      obtain ⟨P, x, Q, eq, found, skip⟩ := last j (mem_filter.mpr ⟨hj, atHead⟩) diff
      refine ⟨v :: P, x, Q, by rw [eq]; rfl, found, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact miss
      exact skip z hz
    have all (i) (hi : i ∈ B) : v ∈ W i := by
      by_contra h
      exact some ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
    obtain ⟨i, hi⟩ := ne
    exact ⟨i, hi, fun j hj diff ↦ (Set.disjoint_left.mp (dis diff) (all j hj) (all i hi)).elim⟩

def Good (E : Fin t → Finset (Fin t)) (L : List U) (i : Fin t) : Prop :=
  (∀ x ∈ L, x ∉ W i) ∨ ∃ j ∉ E i, Earlier W L i j

theorem bound {m : ℕ} (dis : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (E : Fin t → Finset (Fin t)) (cost : ∀ i, (E i).card ≤ m) (L : List U) :
    (univ.filter (fun i ↦ ¬ Good W E L i)).card ≤ m+1 := by
  let B := univ.filter (fun i ↦ ¬ Good W E L i)
  rcases B.eq_empty_or_nonempty with empty | ne
  · change B.card ≤ _
    simp [empty]
  have hit (i) (hi : i ∈ B) : ∃ x ∈ L, x ∈ W i := by
    by_contra! miss
    exact (mem_filter.mp hi).2 (Or.inl miss)
  obtain ⟨i, hi, last⟩ := latest W dis L B ne hit
  have sub : B ⊆ insert i (E i) := by
    intro j hj
    by_cases eq : j = i
    · exact mem_insert.mpr (Or.inl eq)
    refine mem_insert.mpr (Or.inr ?_)
    by_contra ok
    exact (mem_filter.mp hi).2 (Or.inr ⟨j, ok, last j hj eq⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (cost i) 1))

end Visit

theorem earlyVisits {U : Type} {t m : ℕ} (W : Fin t → Set U)
    (dis : Pairwise fun i j ↦ Disjoint (W i) (W j)) (E : Fin t → Finset (Fin t))
    (cost : ∀ i, (E i).card ≤ m) (large : 2*(m+1) < t) (L : Bool → List U) :
    ∃ i, ∀ d, (∀ x ∈ L d, x ∉ W i) ∨
      ∃ j ∉ E i, ∃ P x Q, L d = P ++ x :: Q ∧ x ∈ W j ∧ ∀ z ∈ P ++ [x], z ∉ W i := by
  let B (d : Bool) := univ.filter (fun i ↦ ¬ Visit.Good W E (L d) i)
  have size (d) : (B d).card ≤ m+1 := Visit.bound W dis E cost (L d)
  have lt : (B false ∪ B true).card < (univ : Finset (Fin t)).card := by
    rw [card_univ, Fintype.card_fin]
    refine (card_union_le _ _).trans_lt ?_
    have := size false
    have := size true
    omega
  obtain ⟨i, _, free⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [B, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at free
  exact ⟨i, fun d ↦ by cases d; exact free.1; exact free.2⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Labelling both ends of regular exterior paths

Record the initial state and the mate of the final state. The two
labels on one path differ by physical simplicity, and different paths
use disjoint sets of physical sites.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.MatchExterior

open Finset
open scoped Classical

variable {V : Type} {D : Digraph (State V)} {S : Finset (State V)} {m w : ℕ}
  {τ : Terminals V w} {P : Fin m → List (State V)}

theorem labels (reg : ∀ i, RegularPath D S (P i))
    (dis : Pairwise fun i j ↦ Disjoint (used (P i)) (used (P j)))
    (pool : S ⊆ terminals τ false ∪ terminals τ true) :
    ∃ M : Ports m w, (∀ x, τ (M x) ∈ S) ∧
      ∀ i, ∃ h : P i ≠ [], τ (M (i,false)) = (P i).head h ∧
        mate (τ (M (i,true))) = (P i).getLast h := by
  choose ne ends using fun i ↦ (reg i).2.2
  let g := fun x : Fin m × Bool ↦
    if x.2 then mate ((P x.1).getLast (ne x.1)) else (P x.1).head (ne x.1)
  have mem (x) : g x ∈ S := by
    obtain ⟨i, d⟩ := x
    cases d
    · exact (ends i).1
    exact (ends i).2
  have site (x) : (g x).1 ∈ used (P x.1) := by
    obtain ⟨i, d⟩ := x
    cases d
    · exact PlainReturn.on_used (List.head_mem (ne i))
    exact PlainReturn.on_used (x := (P i).getLast (ne i)) (List.getLast_mem (ne i))
  have diff (i) : g (i,true) ≠ g (i,false) := by
    intro eq
    have physical := congrArg Prod.fst eq
    have same := List.inj_on_of_nodup_map (reg i).2.1
      (List.getLast_mem (ne i)) (List.head_mem (ne i)) physical
    exact mate_distinct _ (eq.trans same.symm)
  have inj : Function.Injective g := by
    rintro ⟨i, d⟩ ⟨j, e⟩ eq
    have ij : i = j := by
      by_contra h
      have m := site (i,d)
      rw [eq] at m
      exact disjoint_left.mp (dis h) m (site (j,e))
    subst j
    cases d <;> cases e
    · rfl
    · exact (diff i eq.symm).elim
    · exact (diff i eq).elim
    rfl
  choose f hf using fun x ↦ index (pool (mem x))
  let M : Ports m w := ⟨f, fun x y e ↦ inj ((hf x).symm.trans ((congrArg τ e).trans (hf y)))⟩
  have label (x) : τ (M x) = g x := hf x
  refine ⟨M, fun x ↦ by rw [label]; exact mem x, fun i ↦ ⟨ne i, label _, ?_⟩⟩
  rw [label]
  exact mate_twice _

end GroupOptimization.DeltaModularIP.Shared.Flow.MatchExterior

/-! # Restricting contacts with the protected region

At an internal site of a path, the entering arc forces an incoming
reading and the leaving arc forces an outgoing one. Separation of
the terminals rules out simultaneous readings at that site.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.MatchExterior

open Finset Relation
open scoped Classical

variable {I V : Type} {f : I → Dart V} {W : Set V} {D : Digraph (State V)}
  {w : ℕ} {τ : Terminals V w} {L : List (State V)}

theorem path_connect (showD : Displays f D) (chain : L.IsChain D.Adj) (ne : L ≠ []) :
    Connect f (used L) (L.head ne) (L.getLast ne) := by
  have ch : L.IsChain (fun x y ↦ (directed f).Adj x y ∧ y.1 ∈ (used L : Set V)) :=
    chain.imp_of_mem_imp fun _ _ _ m e ↦ ⟨showD.1 e, PlainReturn.on_used m⟩
  refine ⟨PlainReturn.on_used (List.head_mem ne), ?_⟩
  exact ch.induction (Transit f (used L) (L.head ne)) L
    (fun _ _ e h ↦ h.tail e) (fun _ ↦ .refl) _ (List.getLast_mem ne)

theorem ends_only (sep : Separated τ) (ext : External W τ D)
    (chain : L.IsChain D.Adj) (ne : L ≠ []) {v : V} (mem : v ∈ used L) (inside : v ∈ W) :
    v = (L.head ne).1 ∨ v = (L.getLast ne).1 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  have left : x.1 = (L.head ne).1 ∨ ∃ i, x = mate (τ i) := by
    apply chain.induction
      (fun y ↦ y.1 ∈ W → y.1 = (L.head ne).1 ∨ ∃ i, y = mate (τ i)) L
      (fun _ _ e _ h ↦ Or.inr ((ext e).2 h)) (fun _ _ ↦ Or.inl rfl) x hx inside
  have rev : L.reverse.IsChain (fun y x ↦ D.Adj x y) := List.isChain_reverse.mpr chain
  have right : x.1 = (L.getLast ne).1 ∨ ∃ i, x = τ i := by
    exact rev.induction (fun y ↦ y.1 ∈ W → y.1 = (L.getLast ne).1 ∨ ∃ i, y = τ i) L.reverse
      (fun _ _ e _ h ↦ Or.inr ((ext e).1 h)) (fun _ _ ↦ Or.inl (by rw [List.head_reverse]))
      x (List.mem_reverse.mpr hx) inside
  rcases left with a | ⟨i, a⟩
  · exact Or.inl a
  rcases right with b | ⟨j, b⟩
  · exact Or.inr b
  exact (opposite sep (a.symm.trans b)).elim

end GroupOptimization.DeltaModularIP.Shared.Flow.MatchExterior

/-! # Disjoint supports for the selected groups of ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wiring

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {W A B : Set V} {x y z : State V} {w m n k p q : ℕ}
    {τ : Terminals V w} {M : Ports m w} {a : Bool → Fin (8*k) → Fin w}
    {X : Fin m → Set V} {Y : Fin (8*k) → Set V} {l r : ℕ}

def group (a : Bool → Fin (8*k) → Fin w) (M : Ports m w) (X : Fin m → Set V)
    (Y : Fin (8*k) → Set V) (l : ℕ) : Set V :=
  {v | (∃ j, inLane a l (M (j,false)) ∧ v ∈ X j) ∨
       (∃ i, lane k i = l ∧ v ∈ Y i)}

theorem lane_unique (sel : Selection M a) {z : Bool × Fin w}
    (h : inLane a l z) (g : inLane a r z) : l = r := by
  obtain ⟨i,li,ai⟩ := h
  obtain ⟨j,lj,aj⟩ := g
  have eq := (sel.ordered _).injective (ai.trans aj.symm)
  subst j
  exact li.symm.trans lj

theorem same_label (sel : Selection M a) (j : Fin m) (d : Bool) :
    inLane a l (M (j,false)) ↔ inLane a l (M (j,d)) := by
  cases d
  · exact Iff.rfl
  exact sel.closed j l

theorem separate (sel : Selection M a) (out : OutsidePairs f W τ M X)
    (dis : Pairwise fun i j ↦ Disjoint (Y i) (Y j)) (sub : ∀ i, Y i ⊆ W)
    (only : ∀ i d j, (τ (d,j)).1 ∈ Y i → a d i = j) (ne : l ≠ r) :
    Disjoint (group a M X Y l) (group a M X Y r) := by
  have cross {v : V} {j i} {l : ℕ} (h : inLane a l (M (j,false)))
      (hx : v ∈ X j) (hy : v ∈ Y i) : l = lane k i := by
    obtain ⟨d,eq⟩ := out.only j v hx (sub i hy)
    apply lane_unique sel ((same_label sel j d).mp h)
    exact ⟨i,rfl,only i _ _ (eq ▸ hy)⟩
  apply Set.disjoint_left.mpr
  rintro v (⟨i,h,x⟩|⟨i,h,x⟩) (⟨j,g,y⟩|⟨j,g,y⟩)
  · have eq : i = j := by_contra fun d ↦ Set.disjoint_left.mp (out.disjoint d) x y
    subst j
    exact ne (lane_unique sel h g)
  · exact ne ((cross h x y).trans g)
  · exact ne (h.symm.trans (cross g y x).symm)
  have eq : i = j := by_contra fun d ↦ Set.disjoint_left.mp (dis d) x y
  subst j
  exact ne (h.symm.trans g)

end GroupOptimization.DeltaModularIP.Shared.Flow.Wiring

end

/-! # A clean exterior column with walks through the center

Each deleted site can meet one column and cause at most 78 further
columns to lose a root from the center. A remaining column beyond
the reserved part has both ends in the center in either reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset DirectedPaths
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w : ℕ}

theorem Mesh.spare (M : Mesh f h w) (pos : 2 ≤ h) {R : Finset V} {b o : ℕ}
    (wide : o + 79*b < w) (persist : Persistent f R b) (fixed : FixedMesh M R b 78)
    {X : Finset V} (cost : X.card ≤ b) :
    ∃ v : Fin w, o ≤ v.val ∧ Disjoint (M.line v) (X : Set V) ∧
      ∃ P : Bool → DirWalk (directed f),
        (∀ d, (P d).start = M.foot pos v d) ∧
        (∀ d, (P d).finish = mate (M.foot pos v (!d))) ∧
        ∀ d, ∀ x ∈ (P d).verts, x.1 ∉ X := by
  obtain ⟨T, center⟩ := persist X cost
  let A := univ.filter fun v : Fin w ↦ v.val < o
  let B := univ.filter fun v ↦ ¬ Disjoint (M.line v) (X : Set V)
  let C := univ.filter fun v ↦ ∃ i, M.root (i,v) ∉ T
  have reserved : A.card ≤ o := by
    rw [← card_range o]
    exact card_le_card_of_injOn Fin.val (fun _ hv ↦ mem_range.mpr (mem_filter.mp hv).2)
      Fin.val_injective.injOn
  have dirty : B.card ≤ X.card := dirty_bound M.line M.column_disjoint X
  have missing : C.card ≤ 78 * X.card := fixed X cost T center
  have room : (A ∪ B ∪ C).card < (univ : Finset (Fin w)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    omega
  obtain ⟨v, _, free⟩ := exists_mem_notMem_of_card_lt_card room
  simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt,
    not_not, not_exists] at free
  have foot (d) : M.foot pos v d ∈ T := by
    cases d
    · exact center.stable _ (free.2 _)
    exact free.2 _
  choose p start finish inside using fun d ↦ center.strong.2 _ (foot d) _
    (center.stable _ (foot (!d)))
  refine ⟨v, free.1.1, free.1.2, fun d ↦ (p d).toDirWalk, start, finish, ?_⟩
  intro d x hx
  exact (mem_sdiff.mp (center.sub (mem_image_of_mem Prod.fst (inside d x hx)))).2

end GroupOptimization.DeltaModularIP.Shared.Flow
