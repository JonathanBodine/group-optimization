import GroupOptimization.DeltaModularIP.Shared.Gain.PanelRead
import GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes
import GroupOptimization.Digraph.Basic
import GroupOptimization.Digraph.Menger
import GroupOptimization.Statements.LinkageWall
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! # Packing and feedback in an ordinary digraph and in the signed lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open Packing BrambleWall

variable {V I : Type}

/-- A transversal for live sets contained in the specified region. -/
def Clears (D : Digraph V) (R : Finset V) (k : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ k ∧ ∀ S ⊆ R, Live D S → ¬ Disjoint S X

def directed (f : I → Dart V) : Digraph (State V) := ⟨fun x y ↦ ∃ i, (f i).Goes x y⟩

def sites (S : Finset (State V)) := S.image Prod.fst

def Sheet (S : Finset (State V)) : Prop := ∀ x ∈ S, mate x ∉ S

def SiteWord (f : I → Dart V) (R : Finset V) : Prop :=
  ∃ E : Finset I, E.Nonempty ∧ ∑ i ∈ E, Values f i = 0 ∧
    ∀ i ∈ E, (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R

def SiteCycle (f : I → Dart V) (R : Finset V) : Prop :=
  ∃ S, Live (directed f) S ∧ sites S = R

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # A persistent self-mate component in the directed lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open Packing BrambleWall

variable {I V : Type}

def both (R : Finset V) : Finset (State V) := R ×ˢ univ

def Negative (f : I → Dart V) (R : Finset V) : Prop :=
  (lift (Set.range f)).Bad (both R)

/-- A strong set containing every cyclic strong set supported in R.
Every arc between its vertices is allowed. -/
structure Center (f : I → Dart V) (R : Finset V) (S : Finset (State V)) : Prop where
  sub : sites S ⊆ R
  live : Live (directed f) S
  strong : SimpleIsStronglyConnectedSet (directed f) S
  stable : ∀ x ∈ S, mate x ∈ S
  covers : ∀ T : Finset (State V), sites T ⊆ R →
    SimpleIsStronglyConnectedSet (directed f) T → Live (directed f) T → T ⊆ S

/-- Even if the initial region is reduced, the same center rule
applies after any bounded deletion in it. -/
def Persistent (f : I → Dart V) (R : Finset V) (t : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ t → ∃ S, Center f (R \ X) S

def SiteClear (f : I → Dart V) (R : Finset V) (k : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ k ∧ ∀ A ⊆ R, SiteCycle f A → ¬ Disjoint A X

def NoCenter : Prop :=
  ∀ p a d : ℕ, 0 < d → ∃ t : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I]
    (f : I → Dart V) (R : Finset V), (lift (Set.range f)).Pack univ p → Degree f d →
    Limited (Values f) a → ¬ Persistent f R t

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Projection of literal walks to physical sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}

@[simp] theorem in_both : x ∈ both R ↔ x.1 ∈ R := by simp [both]

theorem sites_sub : sites S ⊆ R ↔ S ⊆ both R := by
  rw [sites,image_subset_iff]
  exact ⟨fun h _ m ↦ in_both.mpr (h _ m),fun h _ m ↦ in_both.mp (h m)⟩

theorem both_sites (S : Finset (State V)) : S ⊆ both (sites S) :=
  sites_sub.mp le_rfl

theorem sites_mono (h : S ⊆ T) : sites S ⊆ sites T :=
  Finset.image_mono _ h

theorem mate_twice (x : State V) : mate (mate x) = x := by simp [mate]

theorem mate_distinct (x : State V) : mate x ≠ x := by
  rcases x with ⟨v,b⟩
  cases b <;> simp [mate]

theorem both_stable (f : I → Dart V) (R : Finset V) :
    (lift (Set.range f)).Stable (both R) :=
  fun x h ↦ in_both.mpr ((in_both (x := x)).mp h)

theorem lift_edge (e : (directed f).Adj x y) : (lift (Set.range f)).adj x y := by
  obtain ⟨i,e⟩ := e
  exact ⟨_,⟨i,rfl⟩,Or.inl e⟩

private theorem list_walk (L : List (State V)) (ne : L ≠ [])
    (chain : L.IsChain (directed f).Adj) (inside : ∀ w ∈ L, w ∈ S) :
    ∃ k, (lift (Set.range f)).Walk S k (L.head ne) (L.getLast ne) := by
  induction L with
  | nil => simp at ne
  | cons a L ih =>
    cases L with
    | nil => exact ⟨0,.here (inside _ (by simp))⟩
    | cons b L =>
      obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp chain
      obtain ⟨k,h⟩ := ih (by simp) tail (fun w hw ↦ inside w (List.mem_cons_of_mem _ hw))
      exact ⟨k+1,.step (inside a (by simp)) (lift_edge edge) h⟩

theorem negative_of_conflict (strong : SimpleIsStronglyConnectedSet (directed f) S)
    (supp : sites S ⊆ R) (not_sheet : ¬ Sheet S) : Negative f R := by
  unfold Sheet at not_sheet
  push Not at not_sheet
  obtain ⟨x,hx,hm⟩ := not_sheet
  obtain ⟨p,rfl,hp,inside⟩ := strong.2 x hx (mate x) hm
  obtain ⟨k,path⟩ := list_walk p.verts p.nonempty p.chain inside
  exact ⟨k,p.start,mate_distinct _,k,le_rfl,by
    change (lift (Set.range f)).Walk (both R) k p.start (mate p.start)
    rw [← hp]
    exact path.mono (sites_sub.mp supp)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Strong connectivity and liveness under sign reversal

Map a simple path to the mates in reverse order. This keeps the
path simple and directed. For liveness, use the first arc on a path
from a reversed vertex to the mate of an original successor.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Packing BrambleWall DirectedPaths
open scoped Classical

variable {V I : Type} {f : I → Dart V} {S : Finset (State V)}

private theorem mate_inj : Function.Injective (mate (V := V)) :=
  Function.LeftInverse.injective (g := mate) (by intro x; simp [mate])

private theorem reverse_edge {x y} (edge : (directed f).Adj x y) :
    (directed f).Adj (mate y) (mate x) := by
  obtain ⟨i, step⟩ := edge
  refine ⟨i, ?_⟩
  rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  exact Or.inl (by simp [mate])

theorem mate_strong (h : SimpleIsStronglyConnectedSet (directed f) S) :
    SimpleIsStronglyConnectedSet (directed f) (S.image mate) := by
  refine ⟨h.1.image _, ?_⟩
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  obtain ⟨p, rfl, rfl, inside⟩ := h.2 y hy x hx
  have chain : (p.verts.reverse.map mate).IsChain (directed f).Adj := by
    rw [List.isChain_map, List.isChain_reverse]
    exact p.chain.imp_of_mem_imp (fun _ _ _ _ e ↦ reverse_edge e)
  have nd : (p.verts.reverse.map mate).Nodup :=
    List.Nodup.map mate_inj (by simpa using p.nodup)
  let q : DirPath (directed f) := ⟨⟨_, by simp [p.nonempty], chain⟩, nd⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · change (p.verts.reverse.map mate).head _ = _
    rw [List.head_map, List.head_reverse]
    rfl
  · change (p.verts.reverse.map mate).getLast _ = _
    rw [List.getLast_map, List.getLast_reverse]
    rfl
  intro w hw
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
  exact mem_image_of_mem _ (inside z (List.mem_reverse.mp hz))

private theorem first_edge {D : Digraph V} (p : DirPath D) (ne : p.start ≠ p.finish) :
    ∃ y ∈ p.verts, D.Adj p.start y := by
  obtain ⟨⟨L, nonempty, chain⟩, _⟩ := p
  match L with
  | [] => exact (nonempty rfl).elim
  | [_] => exact (ne rfl).elim
  | _ :: y :: _ => exact ⟨y, by simp, (List.isChain_cons_cons.mp chain).1⟩

theorem mate_live (h : SimpleIsStronglyConnectedSet (directed f) S)
    (live : Live (directed f) S) : Live (directed f) (S.image mate) := by
  have strong := mate_strong h
  refine ⟨strong.1, ?_⟩
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, edge⟩ := live.2 x hx
  by_cases eq : x = y
  · subst y
    exact ⟨_, mem_image_of_mem _ hx, reverse_edge edge⟩
  obtain ⟨p, start, finish, inside⟩ := strong.2 _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  obtain ⟨z, hz, adj⟩ := first_edge p (by rw [start, finish]; exact mate_inj.ne eq)
  exact ⟨z, inside z hz, start ▸ adj⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # A simple physical path carrying marks stable under small deletions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open BrambleWall

variable {I V : Type}

/-- A sequence visits every physical site at most once. Empty
segments are harmless, but a marked path with positive order is nonempty. -/
def Trail (f : I → Dart V) (R : Finset V) (L : List (State V)) : Prop :=
  L.IsChain (directed f).Adj ∧ (L.map Prod.fst).Nodup ∧ ∀ x ∈ L, x.1 ∈ R

def used (L : List (State V)) : Finset V := (L.map Prod.fst).toFinset

def Meets (L : List (State V)) (S : Finset (State V)) : Prop :=
  ∃ x ∈ L, x ∈ S

def touched (B : Finset (Finset (State V))) (L : List (State V)) :=
  B.filter (Meets L)

def Eludes (B : Finset (Finset (State V))) (t : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ t → ∃ S ∈ B, Disjoint (sites S) X

structure Cluster (f : I → Dart V) (R : Finset V) (B : Finset (Finset (State V))) : Prop where
  strong : ∀ S ∈ B, SimpleIsStronglyConnectedSet (directed f) S
  inside : ∀ S ∈ B, sites S ⊆ R
  stable : ∀ S ∈ B, ∀ x ∈ S, mate x ∈ S

def Robust (f : I → Dart V) (R A : Finset V) (d : ℕ) : Prop :=
  A.card = d ∧ ∀ X : Finset V, X.card < d → ∀ S, Center f (R \ X) S →
    (A \ sites S).card ≤ X.card

def Marks (f : I → Dart V) (R : Finset V) (d : ℕ) : Prop :=
  ∃ L A, Trail f R L ∧ A ⊆ used L ∧ Robust f R A d

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Removing all cluster members met on a physical path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {L : List (State V)} {B : Finset (Finset (State V))}

theorem mate_cases (e : x.1 = y.1) : x = y ∨ x = mate y := by
  obtain ⟨u,a⟩ := x
  obtain ⟨v,b⟩ := y
  change u = v at e
  subst v
  cases a <;> cases b <;> simp [mate]

theorem stable_full (stable : ∀ x ∈ S, mate x ∈ S) (hx : x.1 ∈ sites S) : x ∈ S := by
  obtain ⟨y,hy,eq⟩ := mem_image.mp hx
  rcases mate_cases eq.symm with rfl|rfl
  · exact hy
  exact stable y hy

theorem Trail.used_sub (h : Trail f R L) : used L ⊆ R := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact h.2.2 _ hx

theorem Trail.enlarge (h : Trail f H L) (le : H ⊆ R) : Trail f R L :=
  ⟨h.1,h.2.1,fun x hx ↦ le (h.2.2 x hx)⟩

theorem Cluster.avoid (cluster : Cluster f R B) (L : List (State V)) :
    Cluster f (R \ used L) (B \ touched B L) := by
  refine ⟨fun S h ↦ cluster.strong S (mem_sdiff.mp h).1,?_,
    fun S h ↦ cluster.stable S (mem_sdiff.mp h).1⟩
  intro S h v hv
  obtain ⟨mem,out⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨cluster.inside S mem hv,?_⟩
  intro seen
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp seen)
  exact out (mem_filter.mpr ⟨mem,x,hx,stable_full (cluster.stable S mem) hv⟩)

theorem Eludes.rest {A : Finset (Finset (State V))} (h : Eludes B (t+k))
    (small : ¬ Eludes A t) : Eludes (B \ A) k := by
  unfold Eludes at small
  push Not at small
  obtain ⟨X,hx,hit⟩ := small
  intro Y hy
  obtain ⟨S,hs,free⟩ := h (X ∪ Y) ((card_union_le ..).trans (Nat.add_le_add hx hy))
  obtain ⟨dx,dy⟩ := disjoint_union_right.mp free
  exact ⟨S,mem_sdiff.mpr ⟨hs,fun a ↦ hit S a dx⟩,dy⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-!
# A dense trail from negative packing alone

Every member is self-mate and strongly connected. Start a new path
inside any member still untouched. The path spends one unit of
negative packing. This avoids keeping a common starting point through
successive extensions, or even requiring pairwise intersection.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {L : List (State V)} {B : Finset (Finset (State V))}

theorem Eludes.widen {A : Finset (Finset (State V))} (h : Eludes A t) (le : A ⊆ B) :
    Eludes B t := by
  intro X hx
  obtain ⟨S,inA,free⟩ := h X hx
  exact ⟨S,le inA,free⟩

private theorem both_mono (h : H ⊆ R) : both H ⊆ both R :=
  fun _ m ↦ in_both.mpr (h (in_both.mp m))

theorem dense_of_negative (neg : (
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (S : Finset (State V)),
      SimpleIsStronglyConnectedSet (directed f) S → (∀ x ∈ S, mate x ∈ S) →
      ∃ L, Trail f (sites S) L ∧ Negative f (used L))) :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
      (B : Finset (Finset (State V))) (p t : ℕ), Cluster f R B →
      (lift (Set.range f)).Pack (both R) p → Eludes B ((p+1)*t) →
        ∃ L, Trail f R L ∧ Eludes (touched B L) t := by
  intro V I _ f R B p t
  induction p generalizing B R with
  | zero =>
    intro cluster pack high
    obtain ⟨S,mem,_⟩ := high ∅ (by simp)
    obtain ⟨L,path,bad⟩ := neg f S (cluster.strong S mem) (cluster.stable S mem)
    exact (pack.zero (both_stable _ _) (Gain.Mirror.Bad.mono bad (both_mono
      (path.used_sub.trans (cluster.inside S mem))))).elim
  | succ p ih =>
    intro cluster pack high
    obtain ⟨S,mem,_⟩ := high ∅ (by simp)
    obtain ⟨L,path,bad⟩ := neg f S (cluster.strong S mem) (cluster.stable S mem)
    have trail := path.enlarge (cluster.inside S mem)
    by_cases big : Eludes (touched B L) t
    · exact ⟨L,trail,big⟩
    have free := pack.sdiff (both_mono trail.used_sub) (both_stable f _) bad
    have smaller : (lift (Set.range f)).Pack (both (R \ used L)) p := by
      let _ : DecidableEq (State V) := fun _ _ ↦ Classical.propDecidable _
      apply free.mono
      intro x h
      rw [in_both,mem_sdiff] at h
      exact mem_sdiff.mpr ⟨in_both.mpr h.1,fun m ↦ h.2 (in_both.mp m)⟩
    rw [Nat.succ_mul (p+1),add_comm] at high
    obtain ⟨K,hK,h⟩ := ih _ _ (cluster.avoid L) smaller (high.rest big)
    exact ⟨K,hK.enlarge sdiff_subset,h.widen (fun _ m ↦
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # State-disjoint linkages between robust physical marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {I V : Type}

def inside (f : I → Dart V) (R : Finset V) : Digraph (State V) :=
  ⟨fun x y ↦ x.1 ∈ R ∧ y.1 ∈ R ∧ (directed f).Adj x y⟩

def Joins (D : Digraph V) (S T : Finset V) (n : ℕ) : Prop :=
  ∃ L : Linkage D n, L.starts ⊆ S ∧ L.ends ⊆ T

def Linked (f : I → Dart V) (R A : Finset V) : Prop :=
  ∀ S T : Finset (State V), Sheet S → Sheet T → sites S ⊆ A → sites T ⊆ A →
    ∀ n : ℕ, n ≤ S.card → n ≤ T.card → Joins (inside f R) S T n

def LongPath : Prop :=
  ∀ p a : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ {V I : Type} [Fintype V] [Fintype I]
    (f : I → Dart V) (R : Finset V), (lift (Set.range f)).Pack univ p →
    Limited (Values f) a → ∀ L A, Trail f R L → A ⊆ used L → A.card = d → Linked f R A →
      Robust f R A d → Persistent f R d → False

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # State-disjoint links between robust marks

A sheet uses distinct physical sites. Deleting fewer states than
the size of either sheet therefore leaves an endpoint from each in
the surviving center. Its paths avoid every deleted state, giving
the separator condition for the directed set version of Menger.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

private theorem joins_of_avoiding {V : Type} [Fintype V] {D : Digraph V}
    {S T : Finset V} {n : ℕ}
    (paths : ∀ X : Finset V, X.card < n → ∃ s ∈ S, ∃ t ∈ T, WalkAvoiding D s t X) :
    Joins D S T n := (setMenger D S T n).mpr paths

variable {V I : Type} {f : I → Dart V} {R A : Finset V} {S U X : Finset (State V)}

theorem Sheet.card_sites (sheet : Sheet S) : (sites S).card = S.card := by
  apply card_image_iff.mpr
  intro x hx y hy eq
  exact (mate_cases eq).resolve_right fun same ↦ sheet y hy (same ▸ hx)

private theorem endpoint (sheet : Sheet S) (sub : sites S ⊆ A) (C : Center f R U)
    (small : (A \ sites U).card < S.card) : ∃ x ∈ S, x ∈ U := by
  by_contra! miss
  have incl : sites S ⊆ A \ sites U := by
    intro v hv
    refine mem_sdiff.mpr ⟨sub hv, ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact fun mem ↦ miss x hx (stable_full C.stable mem)
  exact small.not_ge (sheet.card_sites.symm.trans_le (card_le_card incl))

private theorem center_path (C : Center f (R \ sites X) U)
    {s t} (hs : s ∈ U) (ht : t ∈ U) : WalkAvoiding (inside f R) s t X := by
  obtain ⟨p, start, stop, mem⟩ := C.strong.2 s hs t ht
  have safe (x) (hx : x ∈ p.verts) : x.1 ∈ R ∧ x.1 ∉ sites X :=
    mem_sdiff.mp (C.sub (mem_image_of_mem _ (mem x hx)))
  have chain : p.verts.IsChain (inside f R).Adj :=
    p.chain.imp_of_mem_imp fun a b ha hb edge ↦ ⟨(safe a ha).1, (safe b hb).1, edge⟩
  refine ⟨⟨p.verts, p.nonempty, chain⟩, start, stop, ?_⟩
  exact fun x hx hit ↦ (safe x hx).2 (mem_image_of_mem _ hit)

theorem markedLinks :
    open Matrix in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R A : Finset V) (d : ℕ),
      Persistent f R d → Robust f R A d → Linked f R A := by
  intro V I _ f R A d persist robust S T hs ht sa ta n ns nt
  apply joins_of_avoiding
  intro X small
  have size : (sites X).card < n := card_image_le.trans_lt small
  have lt : (sites X).card < d :=
    size.trans_le (ns.trans (hs.card_sites.symm.trans_le ((card_le_card sa).trans_eq robust.1)))
  obtain ⟨U, C⟩ := persist (sites X) lt.le
  have bound := (robust.2 (sites X) lt U C).trans_lt size
  obtain ⟨s, sm, su⟩ := endpoint hs sa C (bound.trans_le ns)
  obtain ⟨t, tm, tu⟩ := endpoint ht ta C (bound.trans_le nt)
  exact ⟨s, sm, t, tm, center_path C su tu⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # From lift linkages to near-perfect matchings on physical ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I U : Type}

/-- A permutation supported on allowed steps. -/
def Covers (E : U → U → Prop) (A : Finset U) : Prop :=
  ∃ σ : U → U, Set.BijOn σ A A ∧ ∀ x ∈ A, E x (σ x)

/-- A matching covering precisely the specified ports. Values off
the set are irrelevant. -/
def Pairs (E : U → U → Prop) (A : Finset U) : Prop :=
  ∃ σ : U → U, ∀ x ∈ A, σ x ∈ A ∧ E x (σ x) ∧ σ (σ x) = x

/-- Each member of the residual family can leave any one chosen
port exposed. No two residual members can use an edge between them. -/
def Flexible (E : U → U → Prop) (A : Finset U) : Prop :=
  A.Nonempty ∧ Odd A.card ∧ Covers E A ∧ ∀ x ∈ A, Pairs E (A.erase x)

def Remnants (E : U → U → Prop) (A : Finset U) (B : Finset (Finset U)) : Prop :=
  (∀ S ∈ B, S ⊆ A ∧ Flexible E S) ∧
  (∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ E x y) ∧
  Pairs E (A \ B.biUnion id)

/-- An unused physical site can always pair its two ports. -/
def Edge (D : Digraph (State V)) (x y : State V) : Prop :=
  y = mate x ∨ D.Adj x (mate y)

def Displays (f : I → Dart V) (D : Digraph (State V)) : Prop :=
  D ≤ directed f ∧ ∀ ⦃x y⦄, D.Adj x y → D.Adj (mate y) (mate x)

def available [Fintype V] (S : Finset (State V)) : Finset (State V) := univ \ S.image mate

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Rounding a symmetric request to physically disjoint paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I : Type}

/-- The arc chain projects injectively to physical sites. -/
def RegularPath (D : Digraph (State V)) (S : Finset (State V)) (L : List (State V)) : Prop :=
  L.IsChain D.Adj ∧ (L.map Prod.fst).Nodup ∧
    ∃ h : L ≠ [], L.head h ∈ S ∧ mate (L.getLast h) ∈ S

def Routes (D : Digraph (State V)) (S : Finset (State V)) (p : ℕ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → List (State V)), S.card ≤ 2*n+p ∧
    (∀ i, RegularPath D S (P i)) ∧ Pairwise (fun i j ↦ Disjoint (used (P i)) (used (P j)))

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Packing odd paths by matching the two states of each vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Function DirectedPaths
open scoped Classical

variable {V U : Type}

/-- Isolated odd parts left after removing the ports X. -/
def Barrier (R : U → U → Prop) (A X : Finset U) (B : Finset (Finset U)) : Prop :=
  X ⊆ A ∧ (∀ S ∈ B, S ⊆ A \ X ∧ Odd S.card ∧
    ∀ x ∈ S, ∀ y ∈ A \ X, R x y → y ∈ S) ∧
    ∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T

def exposed (R : Finset (State V)) := R.filter (fun u ↦ mate u ∉ R)

def obstructed [Fintype V] (R Y : Finset (State V)) :=
  (univ \ sites R) ∪ sites (exposed R \ Y)

def Chosen (D : Digraph (State V)) (R Y : Finset (State V)) : Prop :=
  Y ⊆ exposed R ∧
  ∀ x ∈ Y, ∀ z ∈ Y,
    Relation.ReflTransGen (fun a b ↦ Edge D a b ∧ b ∈ R) x z → x = z

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # A live set on a single sheet exports a zero-sum word

Choose a permutation of successors inside the live set. A dart
cannot serve two successors, since choosing both orientations would
put opposite literals on the sheet. Its signed contribution is the
difference of the two endpoint atoms in either orientation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset

variable {V : Type} {S : Finset (State V)} {x y z w : State V} {e : Dart V}

private theorem mate_neg (x : State V) : atom (mate x) = -atom x := by
  obtain ⟨v, b⟩ := x
  funext u
  cases b <;> by_cases h : u = v <;> simp [atom, mate, sgn, h]

theorem Dart.Goes.value (g : e.Goes x y) : e.val = atom x - atom y := by
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  rw [mate_neg, mate_neg, neg_sub_neg]
  rfl

private theorem unique_start (sheet : Sheet S) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hw : w ∈ S) (a : e.Goes x y) (b : e.Goes z w) : x = z := by
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (sheet _ hx hw).elim
  · exact (sheet _ hz hy).elim
  rfl

private theorem ends (hx : x ∈ S) (hy : y ∈ S) (a : e.Goes x y) :
    e.tail.1 ∈ sites S ∧ e.head.1 ∈ sites S := by
  classical
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨mem_image_of_mem Prod.fst hx, mem_image_of_mem Prod.fst hy⟩
  exact ⟨mem_image.mpr ⟨_, hy, rfl⟩, mem_image.mpr ⟨_, hx, rfl⟩⟩

theorem sheetWord :
    open Matrix in
    open scoped Classical in
    open Packing BrambleWall in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (S : Finset (State V)),
      Sheet S → Live (directed f) S → SiteWord f (sites S) := by
  classical
  intro V I _ f S sheet live
  obtain ⟨T, sub, ne, g, perm, step⟩ := Packing.permuting_successors live
  have next (x) (hx : x ∈ T) : g x ∈ S :=
    sub (perm ▸ mem_image_of_mem g hx)
  have edge (x) (hx : x ∈ T) : ∃ i, (f i).Goes x (g x) := step x hx
  obtain ⟨x₀, hx₀⟩ := ne
  obtain ⟨i₀, _⟩ := edge x₀ hx₀
  let a (x) := if hx : x ∈ T then (edge x hx).choose else i₀
  have goes (x) (hx : x ∈ T) : (f (a x)).Goes x (g x) := by
    simp only [a, dite_eq_left hx]
    exact (edge x hx).choose_spec
  have inj : Set.InjOn a T := by
    intro x hx y hy eq
    exact unique_start sheet (sub hx) (next x hx) (sub hy) (next y hy)
      (goes x hx) (eq.symm ▸ goes y hy)
  refine ⟨T.image a, ⟨_, mem_image_of_mem a hx₀⟩, ?_, ?_⟩
  · have same : ∑ x ∈ T, atom (g x) = ∑ x ∈ T, atom x := by
      have ig : Set.InjOn g T := card_image_iff.mp (congrArg Finset.card perm)
      rw [← sum_image ig, perm]
    rw [sum_image inj]
    calc
      _ = ∑ x ∈ T, (atom x - atom (g x)) := sum_congr rfl fun x hx ↦ (goes x hx).value
      _ = 0 := by rw [sum_sub_distrib, same, sub_self]
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  exact ends (sub hx) (next x hx) (goes x hx)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Disjoint site words consume disjoint sets of darts -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset

theorem limit_words {I V : Type} [Fintype I] [Fintype V] {a : ℕ} {f : I → Dart V}
    (lim : Limited (Values f) a) : Packing.Limit (SiteWord f) a := by
  classical
  intro n R words apart
  choose E nonempty zero ends using words
  have dis : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj ↦ disjoint_left.mp (apart ne)
      (ends i _ hi).1 (ends j _ hj).1
  have inj : Function.Injective E := by
    intro i j eq
    by_contra ne
    obtain ⟨e, he⟩ := nonempty i
    exact disjoint_left.mp (dis ne) he (eq ▸ he)
  have bound : (univ.image E).card ≤ a := by
    apply lim
    · intro X hX
      obtain ⟨i, _, rfl⟩ := mem_image.mp hX
      exact ⟨nonempty i, zero i⟩
    intro X hX Y hY ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX
    obtain ⟨j, _, rfl⟩ := mem_image.mp hY
    exact dis (fun eq ↦ ne (congrArg E eq))
  simpa [card_image_of_injective _ inj] using bound

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Packing on a single sheet

The underlying vertex determines the literal on a fixed sheet.
Consequently disjoint live sets on that sheet give disjoint site words.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset

theorem Sheet.inj {V : Type} {S : Finset (State V)} (sheet : Sheet S) :
    Set.InjOn (fun x : State V ↦ x.1) S := by
  rintro ⟨u, b⟩ hx ⟨v, c⟩ hy (eq : u = v)
  subst v
  by_cases same : b = c
  · rw [same]
  have opp : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  exact (sheet _ hx hy).elim

theorem sheetLimit :
    open Matrix in
    open scoped Classical in
    open Packing BrambleWall in
    ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (a : ℕ), Limited (Values f) a →
      ∀ S, Sheet S → Limit (fun T ↦ T ⊆ S ∧ Live (directed f) T) a := by
  classical
  intro V I _ _ f a lim S sheet n T live apart
  apply limit_words lim n (fun i ↦ sites (T i))
  · intro i
    exact sheetWord f _ (fun _ hx h ↦ sheet _ ((live i).1 hx) ((live i).1 h)) (live i).2
  intro i j ne
  apply disjoint_left.mpr
  intro v hi hj
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, eq⟩ := mem_image.mp hj
  have same := sheet.inj ((live j).1 hy) ((live i).1 hx) eq
  exact disjoint_left.mp (apart ne) hx (same ▸ hy)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Combining disjoint matchings -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A B : Finset U}

theorem Pairs.join (h : Pairs E A) (k : Pairs E B) (dis : Disjoint A B) :
    Pairs E (A ∪ B) := by
  obtain ⟨σ, left⟩ := h
  obtain ⟨τ, right⟩ := k
  refine ⟨fun x ↦ if x ∈ A then σ x else τ x, ?_⟩
  intro x hx
  rcases mem_union.mp hx with ha | hb
  · obtain ⟨m, e, inv⟩ := left x ha
    simp [ha, m, e, inv]
  obtain ⟨m, e, inv⟩ := right x hb
  have out : x ∉ A := fun hy ↦ disjoint_left.mp dis hy hb
  have out' : τ x ∉ A := fun hy ↦ disjoint_left.mp dis hy m
  simp [out, out', m, e, inv]

theorem Pairs.empty : Pairs E ∅ := ⟨id, by simp⟩

theorem Pairs.edge {x y : U} (e : E x y) (rev : E y x) : Pairs E {x, y} := by
  refine ⟨fun z ↦ if z = x then y else x, ?_⟩
  intro z hz
  by_cases same : x = y
  · subst y
    simp only [insert_eq_of_mem, mem_singleton] at hz
    subst z
    simp [e]
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [same, Ne.symm same, e, rev]

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Pairing successive vertices of a cycle

A cycle is a minimal nonempty invariant set. Its whole vertex set
or the remainder after deleting one vertex has at most one entrance
from its complement. Taking the first two vertices preserves this
property and pairs every even remainder.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Remnants

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {σ : U → U} {S R : Finset U}

private theorem next_pair (closed : ∀ z ∈ S, σ z ∈ S)
    (minimal : ∀ T ⊆ S, T.Nonempty → (∀ z ∈ T, σ z ∈ T) → S ⊆ T)
    (sub : R ⊆ S) (large : 1 < R.card) {x : U} (hx : x ∈ R)
    (entry : ∀ z ∈ S, z ∉ R → σ z ∈ R → σ z = x) :
    σ x ∈ R ∧ σ x ≠ x := by
  by_contra fail
  have trap : ∀ z ∈ insert x (S \ R), σ z ∈ insert x (S \ R) := by
    intro z hz
    have h : z ∈ S := (insert_subset (sub hx) sdiff_subset) hz
    by_cases inside : σ z ∈ R
    · apply mem_insert.mpr
      left
      rcases mem_insert.mp hz with rfl | out
      · exact by_contra fun ne ↦ fail ⟨inside, ne⟩
      exact entry z h (mem_sdiff.mp out).2 inside
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨closed z h, inside⟩)
  have all := minimal _ (insert_subset (sub hx) sdiff_subset) (insert_nonempty ..) trap
  have le : R ⊆ {x} := by
    intro y hy
    exact mem_singleton.mpr ((mem_insert.mp (all (sub hy))).resolve_right
      fun m ↦ (mem_sdiff.mp m).2 hy)
  exact large.not_ge ((card_le_card le).trans_eq (card_singleton _))

private theorem even_pairs (sym : ∀ ⦃x y⦄, E x y → E y x)
    (closed : ∀ z ∈ S, σ z ∈ S) (edges : ∀ z ∈ S, E z (σ z))
    (minimal : ∀ T ⊆ S, T.Nonempty → (∀ z ∈ T, σ z ∈ T) → S ⊆ T)
    (sub : R ⊆ S) (even : Even R.card)
    (entry : ∃ c, ∀ z ∈ S, z ∉ R → σ z ∈ R → σ z = c) : Pairs E R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | nonempty
    · exact Pairs.empty
    obtain ⟨c, hc⟩ := entry
    obtain ⟨x, hx, first⟩ : ∃ x ∈ R, ∀ z ∈ S, z ∉ R → σ z ∈ R → σ z = x := by
      by_cases h : c ∈ R
      · exact ⟨c, h, hc⟩
      obtain ⟨x, hx⟩ := nonempty
      exact ⟨x, hx, fun z hz out m ↦ (h (hc z hz out m ▸ m)).elim⟩
    have large : 1 < R.card := by
      obtain ⟨n, hn⟩ := even
      have := card_pos.mpr nonempty
      omega
    obtain ⟨hy, ne⟩ := next_pair closed minimal sub large hx first
    let P : Finset U := {x, σ x}
    have incl : P ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
    have size : P.card = 2 := card_pair ne.symm
    have parity : Even (R \ P).card := by
      rw [card_sdiff_of_subset incl, size]
      obtain ⟨n, hn⟩ := even
      exact ⟨n-1, by omega⟩
    have rest := ih (R \ P) (sdiff_ssubset incl (insert_nonempty ..))
      (sdiff_subset.trans sub) parity (by
        refine ⟨σ (σ x), ?_⟩
        intro z hz out m
        obtain ⟨inR, notP⟩ := mem_sdiff.mp m
        by_cases rz : z ∈ R
        · have zp : z ∈ P := by_contra fun h ↦ out (mem_sdiff.mpr ⟨rz, h⟩)
          simp only [P, mem_insert, mem_singleton] at zp
          rcases zp with rfl | eq
          · exact (notP (by simp [P])).elim
          rw [eq]
        exact (notP (by rw [first z hz rz inR]; simp [P])).elim)
    have pair : Pairs E P := Pairs.edge (edges x (sub hx)) (sym (edges x (sub hx)))
    simpa only [union_sdiff_of_subset incl] using pair.join rest disjoint_sdiff

theorem cycle_cases (sym : ∀ ⦃x y⦄, E x y → E y x)
    (ne : S.Nonempty) (perm : Set.BijOn σ S S) (edges : ∀ z ∈ S, E z (σ z))
    (minimal : ∀ T ⊆ S, T.Nonempty → (∀ z ∈ T, σ z ∈ T) → S ⊆ T) :
    Pairs E S ∨ Flexible E S := by
  have closed : ∀ z ∈ S, σ z ∈ S := fun _ hz ↦ perm.mapsTo hz
  rcases Nat.even_or_odd S.card with even | odd
  · obtain ⟨c, _⟩ := ne
    exact Or.inl (even_pairs sym closed edges minimal le_rfl even
      ⟨c, fun _ hz out ↦ (out hz).elim⟩)
  refine Or.inr ⟨ne, odd, ⟨σ, perm, edges⟩, fun x hx ↦ ?_⟩
  apply even_pairs sym closed edges minimal (erase_subset _ _)
  · rw [card_erase_of_mem hx]
    obtain ⟨n, hn⟩ := odd
    exact ⟨n, by omega⟩
  refine ⟨σ x, fun z hz out _ ↦ ?_⟩
  by_cases h : z = x
  · rw [h]
  exact (out (mem_erase.mpr ⟨h, hz⟩)).elim

end GroupOptimization.DeltaModularIP.Shared.Flow.Remnants

/-! # Combining matchings with the residual family

An allowed edge between two flexible sets closes their two exposed
vertices. A whole matched set can then be added without changing the
other residual sets.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A S T : Finset U} {B : Finset (Finset U)}

theorem Flexible.connect (sym : ∀ ⦃x y⦄, E x y → E y x) (hs : Flexible E S)
    (ht : Flexible E T) (dis : Disjoint S T) {x y : U} (hx : x ∈ S) (hy : y ∈ T)
    (e : E x y) : Pairs E (S ∪ T) := by
  have rest := (hs.2.2.2 x hx).join (ht.2.2.2 y hy)
    (dis.mono (erase_subset ..) (erase_subset ..))
  have apart : Disjoint (S.erase x ∪ T.erase y) {x, y} := by
    apply disjoint_left.mpr
    intro z hz h
    rcases mem_union.mp hz with hS | hT <;>
      rcases (show z = x ∨ z = y by simpa using h) with rfl | rfl
    · exact notMem_erase _ _ hS
    · exact disjoint_left.mp dis (mem_erase.mp hS).2 hy
    · exact disjoint_left.mp dis hx (mem_erase.mp hT).2
    exact notMem_erase _ _ hT
  have eq : S.erase x ∪ T.erase y ∪ {x, y} = S ∪ T := by
    ext z
    by_cases a : z = x
    · subst z
      simp [hx]
    by_cases b : z = y
    · subst z
      simp [hy]
    simp [a, b]
  rw [← eq]
  exact rest.join (Pairs.edge e (sym e)) apart

namespace Remnants

theorem add_pairs (h : Remnants E A B) (pair : Pairs E S) (dis : Disjoint S A) :
    Remnants E (S ∪ A) B := by
  refine ⟨fun T ht ↦ ⟨(h.1 T ht).1.trans subset_union_right, (h.1 T ht).2⟩, h.2.1, ?_⟩
  have sub : B.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨T, ht, m⟩ := mem_biUnion.mp hx
    exact (h.1 T ht).1 m
  have eq : (S ∪ A) \ B.biUnion id = S ∪ (A \ B.biUnion id) := by
    ext x
    by_cases hx : x ∈ S
    · have out : x ∉ B.biUnion id := fun m ↦ disjoint_left.mp dis hx (sub m)
      simp [hx, out]
    simp [hx]
  rw [eq]
  exact pair.join h.2.2 (dis.mono_right sdiff_subset)

theorem peel (h : Remnants E A B) (ht : T ∈ B) : Remnants E (A \ T) (B.erase T) := by
  refine ⟨?_, fun S hs W hw ↦ h.2.1 S (mem_erase.mp hs).2 W (mem_erase.mp hw).2, ?_⟩
  · intro S hs
    obtain ⟨ne, mem⟩ := mem_erase.mp hs
    exact ⟨subset_sdiff.mpr ⟨(h.1 S mem).1, (h.2.1 S mem T ht ne).1⟩, (h.1 S mem).2⟩
  have eq : B.biUnion id = T ∪ (B.erase T).biUnion id := by
    change B.biUnion id = id T ∪ (B.erase T).biUnion id
    rw [← biUnion_insert, insert_erase ht]
  have same : (A \ T) \ (B.erase T).biUnion id = A \ B.biUnion id := by
    rw [eq]
    ext x
    simp [and_assoc]
  rw [same]
  exact h.2.2

end Remnants

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Removing one orbit of a permutation cover -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Remnants

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A : Finset U} {σ : U → U}

private theorem restrict_perm (perm : Set.BijOn σ A A) {S : Finset U} (sub : S ⊆ A)
    (closed : ∀ z ∈ S, σ z ∈ S) : Set.BijOn σ S S := by
  have inj : Set.InjOn σ S := fun _ h _ k ↦ perm.injOn (sub h) (sub k)
  have eq : S.image σ = S := eq_of_subset_of_card_le (image_subset_iff.mpr closed)
    (card_image_iff.mpr inj).ge
  refine ⟨fun _ h ↦ closed _ h, inj, ?_⟩
  intro y hy
  have h : y ∈ S.image σ := eq.symm ▸ (show y ∈ S from hy)
  exact mem_image.mp h

theorem split (sym : ∀ ⦃x y⦄, E x y → E y x) (ne : A.Nonempty) (cov : Covers E A) :
    ∃ S ⊆ A, S.Nonempty ∧ Covers E (A \ S) ∧ (Pairs E S ∨ Flexible E S) := by
  obtain ⟨σ, perm, edges⟩ := cov
  let C := A.powerset.filter fun S ↦ S.Nonempty ∧ ∀ z ∈ S, σ z ∈ S
  have hA : A ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr le_rfl, ne, fun _ hz ↦ perm.mapsTo hz⟩
  obtain ⟨S, hs, best⟩ := C.exists_min_image card ⟨A, hA⟩
  obtain ⟨m, pos, closed⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp m
  have res := restrict_perm perm sub closed
  refine ⟨S, sub, pos, ⟨σ, ?_, fun _ h ↦ edges _ (mem_sdiff.mp h).1⟩,
    cycle_cases sym pos res (fun _ h ↦ edges _ (sub h)) ?_⟩
  · apply restrict_perm perm sdiff_subset
    intro z hz
    obtain ⟨inA, out⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨perm.mapsTo inA, fun h ↦ ?_⟩
    obtain ⟨y, hy, eq⟩ := res.surjOn h
    exact out (perm.injOn (sub hy) inA eq ▸ (show y ∈ S from hy))
  intro T incl ht next
  have h : T ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (incl.trans sub), ht, next⟩
  exact (eq_of_subset_of_card_le incl (best _ h)).ge

end GroupOptimization.DeltaModularIP.Shared.Flow.Remnants

/-! # Odd remnants of a permutation cover

Process one cycle after the others. If it is odd, either use an edge
to a remaining flexible set and match both completely, or retain the
new set as another isolated remnant.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A S : Finset U} {B : Finset (Finset U)}

private theorem extend (sym : ∀ ⦃x y⦄, E x y → E y x) (h : Remnants E A B)
    (hs : Flexible E S) (dis : Disjoint S A) : ∃ C, Remnants E (S ∪ A) C := by
  have sep (T) (ht : T ∈ B) : Disjoint S T := dis.mono_right (h.1 T ht).1
  by_cases link : ∃ T ∈ B, ∃ x ∈ S, ∃ y ∈ T, E x y
  · obtain ⟨T, ht, x, hx, y, hy, e⟩ := link
    have pair := hs.connect sym (h.1 T ht).2 (sep T ht) hx hy e
    have free : Disjoint (S ∪ T) (A \ T) :=
      disjoint_union_left.mpr ⟨dis.mono_right sdiff_subset, disjoint_sdiff⟩
    have all := (h.peel ht).add_pairs pair free
    rw [union_assoc, union_sdiff_of_subset (h.1 T ht).1] at all
    exact ⟨_, all⟩
  refine ⟨insert S B, ?_, ?_, ?_⟩
  · intro T ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨subset_union_left, hs⟩
    exact ⟨(h.1 T m).1.trans subset_union_right, (h.1 T m).2⟩
  · intro T ht W hw ne
    rcases mem_insert.mp ht with rfl | mt <;> rcases mem_insert.mp hw with rfl | mw
    · exact (ne rfl).elim
    · exact ⟨sep W mw, fun x hx y hy e ↦ link ⟨W, mw, x, hx, y, hy, e⟩⟩
    · exact ⟨(sep T mt).symm, fun x hx y hy e ↦ link ⟨T, mt, y, hy, x, hx, sym e⟩⟩
    exact h.2.1 T mt W mw ne
  have eq : (S ∪ A) \ (insert S B).biUnion id = A \ B.biUnion id := by
    rw [biUnion_insert, id_eq]
    ext x
    by_cases m : x ∈ S
    · have out : x ∉ A := fun k ↦ disjoint_left.mp dis m k
      simp [m, out]
    simp [m]
  rw [eq]
  exact h.2.2

theorem oddRemnants :
    open Matrix in
    open DirectedPaths in
    ∀ {U : Type} (E : U → U → Prop), (∀ ⦃x y⦄, E x y → E y x) → ∀ A,
      Covers E A → ∃ B, Remnants E A B := by
  intro U E sym A cov
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, by simp [Remnants, Pairs.empty]⟩
    obtain ⟨S, sub, pos, rest, cases⟩ := Remnants.split sym ne cov
    obtain ⟨B, h⟩ := ih _ (sdiff_ssubset sub pos) rest
    have add : ∃ C, Remnants E (S ∪ (A \ S)) C := by
      rcases cases with pair | flex
      · exact ⟨B, h.add_pairs pair disjoint_sdiff⟩
      exact extend sym h flex disjoint_sdiff
    rwa [union_sdiff_of_subset sub] at add

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Tracing the matching from an exposed port

At each visited site the incoming port is absent from the remaining
matching. A matched exit therefore takes a genuine step to a fresh
site. The unmatched ports on the whole trace are precisely its ends.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PortTrace

open Finset DirectedPaths
open scoped Classical

variable {V I : Type} {D : Digraph (State V)} {f : I → Dart V}
  {R : Finset V} {A : Finset (State V)} {x y : State V}

theorem remove {σ : State V → State V}
    (rule : ∀ u ∈ A, σ u ∈ A ∧ Edge D u (σ u) ∧ σ (σ u) = u)
    (hx : x ∈ A) : Pairs (Edge D) ((A.erase x).erase (σ x)) := by
  refine ⟨σ, fun u hu ↦ ?_⟩
  obtain ⟨ne, rest⟩ := mem_erase.mp hu
  obtain ⟨nx, mem⟩ := mem_erase.mp rest
  obtain ⟨inside, edge, eq⟩ := rule u mem
  refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, inside⟩⟩, edge, eq⟩
  · intro h
    exact nx (eq.symm.trans ((congrArg σ h).trans (rule x hx).2.2))
  intro h
  exact ne (eq.symm.trans (congrArg σ h))

structure Trace (D : Digraph (State V)) (A : Finset (State V)) (R : Finset V)
    (x z : State V) (L : List (State V)) : Prop where
  chain : (x :: L).IsChain D.Adj
  nodup : ((x :: L).map Prod.fst).Nodup
  last : (x :: L).getLast (by simp) = z
  inside : used (x :: L) ⊆ R
  fresh : z ≠ mate x
  exposed : z ∉ A
  ends : ∀ u ∈ both (used (x :: L)), u ∉ A → u = mate x ∨ u = z
  rest : Pairs (Edge D) (A \ both (used (x :: L)))

theorem trace (display : Displays f D) (sub : A ⊆ both R) (pairs : Pairs (Edge D) A)
    (hx : x.1 ∈ R) (free : mate x ∉ A) : ∃ z L, Trace D A R x z L := by
  induction R using Finset.strongInductionOn generalizing A x with
  | _ R ih =>
    by_cases mem : x ∈ A
    · obtain ⟨σ, rule⟩ := pairs
      obtain ⟨covered, edge, inv⟩ := rule x mem
      rcases edge with eq | step
      · exact (free (eq ▸ covered)).elim
      let y := mate (σ x)
      have ne : y.1 ≠ x.1 := by
        obtain ⟨i, goes⟩ := display.1 step
        change (f i).Goes x y at goes
        rcases goes with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
          exact (f i).diff.symm
        rw [a, b]
        exact (f i).diff
      let B := (A.erase x).erase (σ x)
      have bound : B ⊆ both (R.erase x.1) := by
        intro u hu
        obtain ⟨nu, hA⟩ := mem_erase.mp (mem_erase.mp hu).2
        refine in_both.mpr (mem_erase.mpr ⟨?_, in_both.mp (sub hA)⟩)
        exact fun eq ↦ (mate_cases eq).elim nu (fun e ↦ free (e ▸ hA))
      have hB : Pairs (Edge D) B := remove rule mem
      have hy : y.1 ∈ R.erase x.1 :=
        mem_erase.mpr ⟨ne, (in_both (x := σ x)).mp (sub covered)⟩
      obtain ⟨z, L, t⟩ := ih _ (erase_ssubset hx) bound hB hy
        (by simp [B, y, mate_twice])
      have drop : x.1 ∉ used (y :: L) :=
        fun h ↦ (mem_erase.mp (t.inside h)).1 rfl
      have mz : z.1 ∈ used (y :: L) := by
        rw [← t.last]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getLast_mem _, rfl⟩)
      have nz : z.1 ≠ x.1 := (mem_erase.mp (t.inside mz)).1
      have same : used (x :: y :: L) = insert x.1 (used (y :: L)) := by simp [used]
      refine ⟨z, y :: L, ⟨List.isChain_cons_cons.mpr ⟨step, t.chain⟩, ?_,
        by simpa using t.last, ?_, fun e ↦ nz (by rw [e]; rfl), ?_, ?_, ?_⟩⟩
      · exact List.nodup_cons.mpr ⟨by simpa [used] using drop, t.nodup⟩
      · rw [same]
        exact insert_subset hx (t.inside.trans (erase_subset _ _))
      · intro hz
        apply t.exposed
        exact mem_erase.mpr ⟨by simpa [y, mate_twice] using t.fresh,
          mem_erase.mpr ⟨fun e ↦ nz (congrArg Prod.fst e), hz⟩⟩
      · intro u hu out
        rw [in_both, same, mem_insert] at hu
        rcases hu with eq | old
        · exact Or.inl ((mate_cases eq).resolve_left (fun e ↦ out (e.symm ▸ mem)))
        have miss : u ∉ B := fun h ↦ out (mem_erase.mp (mem_erase.mp h).2).2
        rcases t.ends _ (in_both.mpr old) miss with eq | eq
        · rw [show mate y = σ x from mate_twice _] at eq
          exact (out (eq.symm ▸ covered)).elim
        exact Or.inr eq
      have eq : A \ both (used (x :: y :: L)) = B \ both (used (y :: L)) := by
        ext u
        simp only [same, B, mem_sdiff, in_both, mem_insert, mem_erase, not_or]
        constructor
        · rintro ⟨hu, nx, old⟩
          have hn : u ≠ σ x := fun e ↦ old (by rw [e]; simp [used, y, mate])
          exact ⟨⟨hn, fun e ↦ nx (congrArg Prod.fst e), hu⟩, old⟩
        rintro ⟨⟨_, nx, hu⟩, old⟩
        exact ⟨hu, fun e ↦ (mate_cases e).elim nx (fun a ↦ free (a ▸ hu)), old⟩
      rw [eq]
      exact t.rest
    refine ⟨x, [], ⟨by simp, by simp, rfl, by simpa [used] using hx,
      (mate_distinct x).symm, mem, ?_, ?_⟩⟩
    · intro u hu _
      exact (mate_cases (by simpa [used] using hu : u.1 = x.1)).symm
    have eq : A \ both (used [x]) = A := by
      apply sdiff_eq_self_of_disjoint
      refine disjoint_left.mpr fun u hu hx' ↦ ?_
      exact (mate_cases (by simpa [used] using hx' : u.1 = x.1)).elim
        (fun e ↦ mem (e ▸ hu)) (fun e ↦ free (e ▸ hu))
    rwa [eq]

end GroupOptimization.DeltaModularIP.Shared.Flow.PortTrace

/-! # From a port matching to physically disjoint routes

A trace from a source costs either two sources and produces a route,
or one source and one exposed defect. Recursion keeps only the sites
outside the trace.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset DirectedPaths
open scoped Classical

namespace PortTrace

variable {V I : Type} [Fintype V] {f : I → Dart V} {D : Digraph (State V)}
  {S X : Finset (State V)} {R : Finset V}

def Within (D : Digraph (State V)) (S X : Finset (State V)) (R : Finset V) : Prop :=
  ∃ (n : ℕ) (P : Fin n → List (State V)), (S ∩ both R).card ≤ 2*n + (X ∩ both R).card ∧
    (∀ i, RegularPath D S (P i) ∧ used (P i) ⊆ R) ∧
    Pairwise (fun i j ↦ Disjoint (used (P i)) (used (P j)))

theorem missing (x : State V) : x ∉ available S \ X ↔ mate x ∈ S ∨ x ∈ X := by
  have img : x ∈ S.image mate ↔ mate x ∈ S := by
    constructor
    · rintro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rwa [mate_twice]
    exact fun h ↦ mem_image.mpr ⟨_, h, mate_twice x⟩
  simp only [available, mem_sdiff, mem_univ, true_and, img]
  tauto

theorem within (display : Displays f D)
    (pairs : Pairs (Edge D) ((available S \ X) ∩ both R)) : Within D S X R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases (S ∩ both R).eq_empty_or_nonempty with empty | ⟨x, hx⟩
    · exact ⟨0, Fin.elim0, by simp [empty], fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    obtain ⟨source, hx⟩ := mem_inter.mp hx
    have free : mate x ∉ (available S \ X) ∩ both R :=
      fun h ↦ (missing (S := S) (X := X) (mate x)).mpr
        (Or.inl (by rwa [mate_twice])) (mem_inter.mp h).1
    obtain ⟨z, L, t⟩ := trace display inter_subset_right pairs (in_both.mp hx) free
    let U := used (x :: L)
    have xu : x.1 ∈ U := by simp [U, used]
    have zu : z.1 ∈ U := by
      rw [← t.last]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getLast_mem _, rfl⟩)
    have smaller : R \ U ⊂ R :=
      ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h (in_both.mp hx))).2 xu⟩
    have rest : Pairs (Edge D) ((available S \ X) ∩ both (R \ U)) := by
      have eq : (available S \ X) ∩ both (R \ U) = ((available S \ X) ∩ both R) \ both U := by
        ext u
        simp [and_assoc]
      rw [eq]
      exact t.rest
    obtain ⟨n, P, count, paths, apart⟩ := ih _ smaller rest
    have sub (i) : used (P i) ⊆ R := (paths i).2.trans sdiff_subset
    have xs : X ∩ both (R \ U) ⊆ X ∩ both R :=
      inter_subset_inter_left (fun _ h ↦ in_both.mpr (mem_sdiff.mp (in_both.mp h)).1)
    have ends (u) (hu : u ∈ S ∩ both R) :
        u = x ∨ u = mate z ∨ u ∈ S ∩ both (R \ U) := by
      obtain ⟨hS, hR⟩ := mem_inter.mp hu
      by_cases mem : u.1 ∈ U
      · have miss : mate u ∉ (available S \ X) ∩ both R :=
          fun h ↦ (missing (S := S) (X := X) (mate u)).mpr
            (Or.inl (by rwa [mate_twice])) (mem_inter.mp h).1
        rcases t.ends (mate u) (in_both.mpr mem) miss with eq | eq
        · exact Or.inl (by simpa [mate_twice] using congrArg mate eq)
        exact Or.inr (Or.inl (by simpa [mate_twice] using congrArg mate eq))
      exact Or.inr (Or.inr (mem_inter.mpr ⟨hS, in_both.mpr (mem_sdiff.mpr ⟨in_both.mp hR, mem⟩)⟩))
    by_cases goal : mate z ∈ S
    · have le : S ∩ both R ⊆ insert x (insert (mate z) (S ∩ both (R \ U))) := by
        intro u hu
        simpa only [mem_insert] using ends u hu
      have size := (card_le_card le).trans (card_insert_le _ _)
      have inner := card_insert_le (mate z) (S ∩ both (R \ U))
      have cost := card_le_card xs
      refine ⟨n+1, Fin.cons (x :: L) P, by omega, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          exact ⟨⟨t.chain, t.nodup, ⟨by simp, source, by rwa [t.last]⟩⟩, t.inside⟩
        | succ i => simpa using And.intro (paths i).1 (sub i)
      have dis (i) : Disjoint U (used (P i)) :=
        disjoint_left.mpr fun _ hu hi ↦ (mem_sdiff.mp ((paths i).2 hi)).2 hu
      intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · simpa [U] using dis _
      · simpa [U] using (dis _).symm
      · simpa using apart (fun e ↦ ne (congrArg Fin.succ e))
    have lost : z ∈ X ∩ both R := by
      have hr : z ∈ both R := in_both.mpr (t.inside zu)
      have miss : z ∉ available S \ X := fun h ↦ t.exposed (mem_inter.mpr ⟨h, hr⟩)
      exact mem_inter.mpr ⟨((missing _).mp miss).resolve_left goal, hr⟩
    have strict : X ∩ both (R \ U) ⊂ X ∩ both R :=
      ⟨xs, fun h ↦ (mem_sdiff.mp (in_both.mp (mem_inter.mp (h lost)).2)).2 zu⟩
    have cost := card_lt_card strict
    have le : S ∩ both R ⊆ insert x (S ∩ both (R \ U)) := by
      intro u hu
      rcases ends u hu with e | rfl | old
      · exact mem_insert.mpr (Or.inl e)
      · exact (goal (mem_inter.mp hu).1).elim
      exact mem_insert.mpr (Or.inr old)
    have size := (card_le_card le).trans (card_insert_le _ _)
    exact ⟨n, P, by omega, fun i ↦ ⟨(paths i).1, sub i⟩, apart⟩

end PortTrace

theorem tracePairs :
    open Matrix in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
      ∀ (S X : Finset (State V)), Sheet S → X ⊆ available S →
        Pairs (Edge D) (available S \ X) → Routes D S X.card := by
  intro V I _ f D display S X _ _ pairs
  have all : both (univ : Finset V) = univ := by ext; simp
  obtain ⟨n, P, count, paths, apart⟩ :=
    PortTrace.within (R := univ) (S := S) (X := X) display (by simpa [all] using pairs)
  exact ⟨n, P, by simpa [all] using count, fun i ↦ (paths i).1, apart⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Rounding requests with more potential terminals than paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {U : Type}

/-- A supported bijection may miss different allowed terminals on
the two sides. -/
def PartialCover (E : U → U → Prop) (A X Y : Finset U) : Prop :=
  ∃ σ : U → U, Set.BijOn σ (A \ X) (A \ Y) ∧ ∀ x ∈ A \ X, E x (σ x)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Following a linkage by one step

Every vertex except a path end has a successor, with unused vertices
fixed. Each successor has at most one predecessor, because paths are
simple and disjoint. No path start occurs as a successor.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.LinkCover

open Finset DirectedPaths
open scoped Classical

variable {V : Type} {D : Digraph V} {n : ℕ} {x y z : V} {L : Linkage D n}

def Next (L : Linkage D n) (x y : V) : Prop :=
  (x = y ∧ ∀ i, y ∉ (L.paths i).verts) ∨
  ∃ i k, ∃ h : k + 1 < (L.paths i).verts.length,
    x = (L.paths i).verts[k]'(by omega) ∧ y = (L.paths i).verts[k+1]

private theorem same_path {i j} (a : y ∈ (L.paths i).verts) (b : y ∈ (L.paths j).verts) :
    i = j := by_contra fun ne ↦ L.disjoint ne a b

theorem Next.injective (a : Next L x z) (b : Next L y z) : x = y := by
  rcases a with ⟨xa, miss⟩ | ⟨i, k, hk, xa, za⟩ <;>
    rcases b with ⟨yb, absent⟩ | ⟨j, m, hm, yb, zb⟩
  · exact xa.trans yb.symm
  · exact (miss j (zb.symm ▸ List.getElem_mem hm)).elim
  · exact (absent i (za.symm ▸ List.getElem_mem hk)).elim
  have eq : i = j := same_path (L := L) (y := z)
    (za.symm ▸ List.getElem_mem hk) (zb.symm ▸ List.getElem_mem hm)
  subst j
  have km := Nat.succ.inj ((L.paths i).nodup.getElem_inj_iff.mp (za.symm.trans zb))
  subst m
  exact xa.trans yb.symm

theorem Next.adj (a : Next L x y) : x = y ∨ D.Adj x y := by
  rcases a with h | ⟨i, k, hk, rfl, rfl⟩
  · exact Or.inl h.1
  exact Or.inr ((L.paths i).chain.getElem k hk)

variable [DecidableEq V]

theorem starts_card (L : Linkage D n) : L.starts.card = n := by
  unfold Linkage.starts
  rw [card_image_of_injOn, card_univ, Fintype.card_fin]
  intro i _ j _ eq
  have mem (k) : (L.paths k).start ∈ (L.paths k).verts := List.head_mem _
  exact same_path (mem i) ((show (L.paths i).start = (L.paths j).start from eq).symm ▸ mem j)

theorem Next.not_start (a : Next L x y) : y ∉ L.starts := by
  intro hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have start : (L.paths j).start ∈ (L.paths j).verts := List.head_mem _
  rcases a with ⟨_, miss⟩ | ⟨i, k, hk, _, eq⟩
  · exact miss j start
  have same : j = i := same_path start (eq.symm ▸ List.getElem_mem hk)
  subst i
  have pos := List.length_pos_iff.mpr (L.paths j).nonempty
  have bad := (L.paths j).nodup.getElem_inj_iff.mp ((List.getElem_zero pos).trans eq)
  omega

theorem successor (L : Linkage D n) (x : V) (hx : x ∉ L.ends) : ∃ y, Next L x y := by
  by_cases used : ∃ i, x ∈ (L.paths i).verts
  · obtain ⟨i, hi⟩ := used
    have pre : x ∈ (L.paths i).verts.dropLast := by
      rw [← List.dropLast_append_getLast (L.paths i).nonempty, List.mem_append,
        List.mem_singleton] at hi
      exact hi.resolve_right fun eq ↦ hx (mem_image.mpr ⟨i, mem_univ _, eq.symm⟩)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp pre
    rw [List.getElem_dropLast]
    rw [List.length_dropLast] at hk
    exact ⟨_, Or.inr ⟨i, k, by omega, rfl, rfl⟩⟩
  exact ⟨x, Or.inl ⟨rfl, fun i hi ↦ used ⟨i, hi⟩⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.LinkCover

/-! # A linkage gives a permutation of the available ports

All marked sources occur as starts since their number is the size
of the linkage. A successor therefore avoids the source set. Reversing
its sign brings it back to the available set, where injectivity gives
a permutation by finiteness.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset DirectedPaths LinkCover
open scoped Classical

private theorem choose_steps {U : Type} {D : Digraph U} {S T : Finset U}
    (joins : Joins D S T S.card) :
    ∃ (L : Linkage D S.card) (next : U → U), ∀ x, x ∉ T → Next L x (next x) ∧ next x ∉ S := by
  obtain ⟨L, left, right⟩ := joins
  have eq : L.starts = S := eq_of_subset_of_card_le left (starts_card L).ge
  have pick (x) : ∃ y, x ∉ T → Next L x y := by
    by_cases hx : x ∉ T
    · obtain ⟨y, hy⟩ := successor L x (fun e ↦ hx (right e))
      exact ⟨y, fun _ ↦ hy⟩
    exact ⟨x, fun mem ↦ (hx mem).elim⟩
  choose next step using pick
  exact ⟨L, next, fun x hx ↦ ⟨step x hx, eq ▸ (step x hx).not_start⟩⟩

theorem linkCover :
    open Matrix in
    ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S : Finset (State V)), Sheet S →
      Joins D S (S.image mate) S.card → Covers (Edge D) (available S) := by
  intro V _ D S _ joins
  obtain ⟨L, next, chosen⟩ := choose_steps joins
  have step (x) (hx : x ∈ available S) := chosen x (mem_sdiff.mp hx).2
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  have self : Set.MapsTo (mate ∘ next) (available S) (available S) := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro mem
    obtain ⟨y, hy, e⟩ := mem_image.mp mem
    have ny : next x ∈ S := inj e ▸ hy
    exact (step x hx).2 ny
  refine ⟨mate ∘ next, ((available S).finite_toSet.injOn_iff_bijOn_of_mapsTo self).mp ?_, ?_⟩
  · exact fun x hx y hy e ↦ (step x hx).1.injective ((inj e).symm ▸ (step y hy).1)
  intro x hx
  rcases (step x hx).1.adj with same | edge
  · exact Or.inl (congrArg mate same.symm)
  exact Or.inr (by simpa only [Function.comp_apply, mate_twice] using edge)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Disjoint cyclic supports consume either negative packing or word packing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}

theorem SiteWord.mono (word : SiteWord f H) (sub : H ⊆ R) : SiteWord f R := by
  obtain ⟨E,ne,zero,inside⟩ := word
  exact ⟨E,ne,zero,fun i hi ↦ ⟨sub (inside i hi).1,sub (inside i hi).2⟩⟩

theorem siteAlternative :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V), SiteCycle f R →
      Negative f R ∨ SiteWord f R := by
  rintro V I inst f _ ⟨S,live,rfl⟩
  obtain ⟨T,sub,loop,strong⟩ := strong_core live
  by_cases good : Sheet T
  · exact Or.inr ((sheetWord f T good loop).mono (sites_mono sub))
  exact Or.inl (negative_of_conflict strong (sites_mono sub) good)

variable [Fintype V]

theorem negative_limit (pack : (lift (Set.range f)).Pack univ k) : Limit (Negative f) k := by
  intro n g bad dis
  let b := both ∘ g
  have pw : Pairwise fun i j ↦ Disjoint (b i) (b j) := by
    intro i j ne
    exact disjoint_left.mpr fun v hi hj ↦ disjoint_left.mp (dis ne)
      ((in_both (x := v)).mp hi) ((in_both (x := v)).mp hj)
  have ne (i) : (b i).Nonempty := by
    obtain ⟨_,v,_,walk⟩ := bad i
    exact ⟨v,walk.left⟩
  have inj : Function.Injective b := by
    intro i j eq
    by_contra h
    obtain ⟨v,hv⟩ := ne i
    exact disjoint_left.mp (pw h) hv (eq ▸ hv)
  have size := pack (univ.image b) (by
    intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact ⟨subset_univ _,both_stable f _,bad i⟩) (by
      intro S hs T ht h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact pw (fun e ↦ h (congrArg b e)))
  simpa [card_image_of_injective _ inj] using size

omit [Fintype V] in
private theorem limit_part {n : ℕ} {g : Fin n → Finset V}
    {P : Finset V → Prop} (lim : Limit P k) (dis : Pairwise fun i j ↦ Disjoint (g i) (g j))
    (A : Finset (Fin n)) (good : ∀ i ∈ A, P (g i)) : A.card ≤ k := by
  let e := A.orderEmbOfFin rfl
  exact lim _ (g ∘ e) (fun i ↦ good _ (A.orderEmbOfFin_mem rfl i))
    fun _ _ h ↦ dis (e.injective.ne h)

theorem sitePacking :
    ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (p a : ℕ),
      (lift (Set.range f)).Pack univ p → Limited (Values f) a → Limit (SiteCycle f) (p+a) := by
  intro V I _ _ f p a pack lim n g cyc dis
  let A := univ.filter (fun i ↦ Negative f (g i))
  have h₁ := limit_part (negative_limit pack) dis A (fun _ h ↦ (mem_filter.mp h).2)
  have h₂ := limit_part (limit_words lim) dis (univ \ A) (fun i h ↦
    (siteAlternative f _ (cyc i)).resolve_left (fun m ↦ (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨mem_univ i,m⟩)))
  have size := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ,Fintype.card_fin] at size
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Removing one arc and extending a cover by a disjoint pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A B X Y : Finset U} {y : U} {σ : U → U}

theorem Covers.add_pairs (cover : Covers E A) (pairs : Pairs E B) (dis : Disjoint A B) :
    Covers E (A ∪ B) := by
  obtain ⟨f, bij, edges⟩ := cover
  obtain ⟨g, paired⟩ := pairs
  let h := fun x ↦ if x ∈ A then f x else g x
  have left (x) (hx : x ∈ A) : h x = f x := ite_eq_left hx
  have right (x) (hx : x ∈ B) : h x = g x :=
    ite_eq_right fun m ↦ disjoint_left.mp dis m hx
  have good (x) (hx : x ∈ A ∪ B) : h x ∈ A ∪ B ∧ E x (h x) := by
    rcases mem_union.mp hx with m | m
    · rw [left x m]
      exact ⟨mem_union_left _ (bij.mapsTo m), edges _ m⟩
    rw [right x m]
    exact ⟨mem_union_right _ (paired x m).1, (paired x m).2.1⟩
  refine ⟨h, ⟨fun x hx ↦ (good x hx).1, ?_, ?_⟩, fun x hx ↦ (good x hx).2⟩
  · intro x hx y hy eq
    rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with b | b
    · rw [left _ a, left _ b] at eq
      exact bij.injOn a b eq
    · rw [left _ a, right _ b] at eq
      exact (disjoint_left.mp dis (bij.mapsTo a) (eq.symm ▸ (paired y b).1)).elim
    · rw [right _ a, left _ b] at eq
      exact (disjoint_left.mp dis (bij.mapsTo b) (eq ▸ (paired x a).1)).elim
    rw [right _ a, right _ b] at eq
    exact (paired x a).2.2.symm.trans ((congrArg g eq).trans (paired y b).2.2)
  intro y hy
  rcases mem_union.mp hy with a | b
  · obtain ⟨x, m, e⟩ := bij.surjOn a
    exact ⟨x, mem_union_left _ m, (left _ m).trans e⟩
  obtain ⟨m, _, e⟩ := paired y b
  exact ⟨g y, mem_union_right _ m, (right _ m).trans e⟩

theorem PartialCover.remove (bij : Set.BijOn σ ↑(A \ X) ↑(A \ Y))
    (edges : ∀ x ∈ A \ X, E x (σ x)) (hy : y ∈ A \ X) (miss : y ∈ Y) :
    PartialCover E (A.erase y) X (insert (σ y) (Y.erase y)) := by
  have from_eq : A.erase y \ X = (A \ X).erase y := by ext; simp [and_assoc]
  have to_eq : A.erase y \ insert (σ y) (Y.erase y) = (A \ Y).erase (σ y) := by
    ext x
    by_cases h : x = y
    · subst x
      simp [miss]
    simp [h, and_left_comm]
  unfold PartialCover
  rw [← coe_sdiff, ← coe_sdiff, from_eq, to_eq]
  refine ⟨σ, ⟨?_, ?_, ?_⟩, fun x hx ↦ edges x (mem_erase.mp hx).2⟩
  · intro x hx
    obtain ⟨ne, m⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun e ↦ ne (bij.injOn m hy e), bij.mapsTo m⟩
  · exact fun _ a _ b ↦ bij.injOn (mem_erase.mp a).2 (mem_erase.mp b).2
  intro z hz
  obtain ⟨ne, m⟩ := mem_erase.mp hz
  obtain ⟨x, hx, e⟩ := bij.surjOn m
  exact ⟨x, mem_erase.mpr ⟨fun eq ↦ ne (e.symm.trans (congrArg σ eq)), hx⟩, e⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Aligning the holes of a partial permutation

Keep all missing domain vertices exposed. Removing a vertex y with
no predecessor moves its missing image slot to its successor v.
If the smaller problem exposes v as a new hole, match y and v.
Otherwise leave y exposed.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A X Y Z : Finset U} {y v : U}

private theorem restore_pair (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hy : y ∈ A) (hv : v ∈ A) (out : y ∉ Z) (m : v ∈ Z) (edge : E y v)
    (cover : Covers E (A.erase y \ Z)) : Covers E (A \ Z.erase v) := by
  have dis : Disjoint (A.erase y \ Z) {y, v} := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨a, b⟩ := mem_sdiff.mp hz
    rcases (show z = y ∨ z = v by simpa using h) with rfl | rfl
    · exact notMem_erase _ _ a
    exact b m
  have eq : A \ Z.erase v = A.erase y \ Z ∪ {y, v} := by
    ext z
    by_cases a : z = y
    · subst z
      simp [out, hy]
    by_cases b : z = v
    · subst z
      simp [hv]
    simp [a, b]
  rw [eq]
  exact cover.add_pairs (Pairs.edge edge (sym edge)) dis

theorem PartialCover.align (cov : PartialCover E A X Y) (sym : ∀ ⦃x y⦄, E x y → E y x)
    (sx : X ⊆ A) (sy : Y ⊆ A) : ∃ Z, X ⊆ Z ∧ Z ⊆ X ∪ Y ∧ Covers E (A \ Z) := by
  induction A using Finset.strongInductionOn generalizing Y with
  | _ A ih =>
    obtain ⟨σ, bij, edge⟩ := cov
    rw [← coe_sdiff, ← coe_sdiff] at bij
    by_cases sub : Y ⊆ X
    · have size : (A \ X).card = (A \ Y).card :=
        card_bij (fun x _ ↦ σ x) (fun _ m ↦ bij.mapsTo m)
          (fun _ h _ k ↦ bij.injOn h k) (fun _ m ↦ by
            obtain ⟨x, hx, e⟩ := bij.surjOn m
            exact ⟨x, hx, e⟩)
      have incl : A \ X ⊆ A \ Y := by
        intro x hx
        obtain ⟨m, n⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨m, fun h ↦ n (sub h)⟩
      have eq := eq_of_subset_of_card_le incl size.ge
      rw [← eq] at bij
      exact ⟨X, le_rfl, subset_union_left, σ, bij, edge⟩
    obtain ⟨y, hy, out⟩ := not_subset.mp sub
    have m := sy hy
    have dom : y ∈ A \ X := mem_sdiff.mpr ⟨m, out⟩
    obtain ⟨hv, miss⟩ := mem_sdiff.mp (show σ y ∈ A \ Y from bij.mapsTo dom)
    have ne : σ y ≠ y := fun h ↦ miss (h.symm ▸ hy)
    have smaller := PartialCover.remove bij edge dom hy
    have sx' : X ⊆ A.erase y := fun z hz ↦
      mem_erase.mpr ⟨fun h ↦ out (h ▸ hz), sx hz⟩
    have sy' : insert (σ y) (Y.erase y) ⊆ A.erase y :=
      insert_subset (mem_erase.mpr ⟨ne, hv⟩) (erase_subset_erase _ sy)
    obtain ⟨Z, incl, allowed, cover⟩ := ih _ (erase_ssubset m) smaller sx' sy'
    have rest : Z.erase (σ y) ⊆ X ∪ Y := by
      intro z hz
      obtain ⟨diff, mem⟩ := mem_erase.mp hz
      rcases mem_union.mp (allowed mem) with h | h
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_erase.mp ((mem_insert.mp h).resolve_left diff)).2
    by_cases need : σ y ∈ Z ∧ σ y ∉ X
    · have outside : y ∉ Z := fun h ↦ notMem_erase y A
        (union_subset sx' sy' (allowed h))
      exact ⟨Z.erase (σ y), fun z hz ↦ mem_erase.mpr
        ⟨fun e ↦ need.2 (e ▸ hz), incl hz⟩, rest,
        restore_pair sym m hv outside need.1 (edge _ dom) cover⟩
    refine ⟨insert y Z, incl.trans (subset_insert ..), insert_subset (mem_union_right _ hy) ?_, ?_⟩
    · intro z hz
      by_cases h : z = σ y
      · subst z
        exact mem_union_left _ (by_contra fun k ↦ need ⟨hz, k⟩)
      exact rest (mem_erase.mpr ⟨h, hz⟩)
    have eq : A \ insert y Z = A.erase y \ Z := by ext; simp [and_assoc, and_left_comm]
    rwa [eq]

theorem alignHoles :
    open Matrix in
    open DirectedPaths in
    ∀ {U : Type} (E : U → U → Prop), (∀ ⦃x y⦄, E x y → E y x) →
      ∀ A X Y : Finset U, X ⊆ A → Y ⊆ A → PartialCover E A X Y →
        ∃ Z ⊆ X ∪ Y, X.card ≤ Z.card ∧ Covers E (A \ Z) := by
  intro U E sym A X Y sx sy cov
  obtain ⟨Z, incl, sub, cover⟩ := cov.align sym sx sy
  exact ⟨Z, sub, card_le_card incl, cover⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Covering all except one port per odd residual set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A : Finset U} {B : Finset (Finset U)}

theorem Remnants.defects (h : Remnants E A B) :
    ∃ X ⊆ A, X.card ≤ B.card ∧ Pairs E (A \ X) := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    simpa using h.2.2
  | @insert S B hs ih =>
    have inS := mem_insert_self S B
    obtain ⟨sub,flex⟩ := h.1 S inS
    obtain ⟨x,hx⟩ := flex.1
    have inside {T} (m : T ∈ B) : T ∈ insert S B := mem_insert_of_mem m
    have free {T} (m : T ∈ B) : Disjoint S T :=
      (h.2.1 S inS T (inside m) (fun e ↦ hs (e.symm ▸ m))).1
    have smaller : Remnants E (A \ S) B := by
      refine ⟨fun T m ↦ ⟨subset_sdiff.mpr ⟨(h.1 T (inside m)).1,(free m).symm⟩,
        (h.1 T (inside m)).2⟩,fun T m R n ↦ h.2.1 T (inside m) R (inside n),?_⟩
      rw [sdiff_sdiff_left]
      simpa only [biUnion_insert,id_eq] using h.2.2
    obtain ⟨Y,le,size,ready⟩ := ih smaller
    refine ⟨insert x Y,insert_subset (sub hx) (le.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem hs]
      exact (card_insert_le ..).trans (Nat.succ_le_succ size)
    have eq : A \ insert x Y = S.erase x ∪ ((A \ S) \ Y) := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_union,mem_erase]
      by_cases h : y ∈ S
      · have out : y ∉ Y := fun e ↦ (mem_sdiff.mp (le e)).2 h
        simp [h,out,sub h]
      have ne : y ≠ x := fun e ↦ h (e ▸ hx)
      simp [h,ne]
    rw [eq]
    exact (flex.2.2.2 x hx).join ready (disjoint_left.mpr fun _ m n ↦
      (mem_sdiff.mp (mem_sdiff.mp n).1).2 (mem_of_mem_erase m))

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # A partial cover from a linkage with unused terminals

Omit exactly the path ends on the source side and the mates of the
path starts on the target side. The successor construction gives an
injection between these complements. Both omit one vertex per path,
so the injection is onto.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset DirectedPaths LinkCover
open scoped Classical

namespace LooseCover

variable {U : Type} {D : Digraph U} {n : ℕ} {S T : Finset U}

theorem ends_card [DecidableEq U] (L : Linkage D n) : L.ends.card = n := by
  unfold Linkage.ends
  rw [card_image_of_injOn, card_univ, Fintype.card_fin]
  intro i _ j _ eq
  have mem (k) : (L.paths k).finish ∈ (L.paths k).verts := List.getLast_mem _
  have same : (L.paths i).finish = (L.paths j).finish := eq
  exact by_contra fun ne ↦ L.disjoint ne (mem i) (same.symm ▸ mem j)

theorem choose_steps (joins : Joins D S T n) :
    ∃ X Y : Finset U, X ⊆ T ∧ Y ⊆ S ∧ X.card = n ∧ Y.card = n ∧
      ∃ (L : Linkage D n) (next : U → U), ∀ x, x ∉ X → Next L x (next x) ∧ next x ∉ Y := by
  obtain ⟨L, left, right⟩ := joins
  have pick (x) : ∃ y, x ∉ L.ends → Next L x y := by
    by_cases hx : x ∈ L.ends
    · exact ⟨x, fun miss ↦ (miss hx).elim⟩
    obtain ⟨y, hy⟩ := successor L x hx
    exact ⟨y, fun _ ↦ hy⟩
  choose next step using pick
  exact ⟨L.ends, L.starts, right, left, ends_card L, starts_card L, L, next,
    fun x hx ↦ ⟨step x hx, (step x hx).not_start⟩⟩

private theorem bijective {σ : U → U} (size : S.card = T.card) (maps : Set.MapsTo σ S T)
    (inj : Set.InjOn σ S) : Set.BijOn σ S T := by
  have eq : S.image σ = T :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hx ↦ maps hx))
      (by rw [card_image_of_injOn inj, size])
  refine ⟨maps, inj, ?_⟩
  intro y hy
  exact mem_image.mp (eq.symm ▸ (show y ∈ T from hy))

private theorem partial_of_inj [Fintype U] {σ : U → U} {E : U → U → Prop}
    (size : S.card = T.card) (maps : ∀ x, x ∉ S → σ x ∉ T)
    (inj : ∀ x, x ∉ S → ∀ y, y ∉ S → σ x = σ y → x = y)
    (allowed : ∀ x, x ∉ S → E x (σ x)) : PartialCover E univ S T := by
  refine ⟨σ, ?_, fun x hx ↦ allowed x (mem_sdiff.mp hx).2⟩
  rw [← coe_sdiff, ← coe_sdiff]
  apply bijective
  · rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), size]
  · exact fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, maps x (mem_sdiff.mp hx).2⟩
  exact fun x hx y hy ↦ inj x (mem_sdiff.mp hx).2 y (mem_sdiff.mp hy).2

end LooseCover

theorem LooseCover.exact_size {V : Type} [Fintype V] {D : Digraph (State V)}
    {S : Finset (State V)} {n : ℕ} (joins : Joins D S (S.image mate) n) :
    ∃ X Y : Finset (State V), X ⊆ S.image mate ∧ Y ⊆ S.image mate ∧
      X.card = n ∧ Y.card = n ∧ PartialCover (Edge D) univ X Y := by
  obtain ⟨X, Y, right, left, sizeX, sizeY, L, next, step⟩ := LooseCover.choose_steps joins
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  refine ⟨X, Y.image mate, right, image_mono _ left, sizeX,
    by rw [card_image_of_injective _ inj, sizeY], ?_⟩
  apply LooseCover.partial_of_inj (σ := mate ∘ next)
  · rw [card_image_of_injective _ inj, sizeX, sizeY]
  · intro x hx mem
    obtain ⟨y, hy, eq⟩ := mem_image.mp mem
    exact (step x hx).2 (inj eq ▸ hy)
  · intro x hx y hy eq
    exact (step x hx).1.injective ((inj eq).symm ▸ (step y hy).1)
  intro x hx
  rcases (step x hx).1.adj with same | edge
  · exact Or.inl (congrArg mate same.symm)
  exact Or.inr (by simpa only [Function.comp_apply, mate_twice] using edge)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Symmetric integer prices and two times per state -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {U V : Type}

def tin (u : State V → ℤ) (x : State V) := u (mate x)

def tout (u : State V → ℤ) (x : State V) := -u x

/-- Times are monotone on the rerouting. Strict jumps within a
state occur only on the linkage. Reference arcs are free. -/
structure Timed {D : Digraph (State V)} {n : ℕ}
    (H : Digraph (State V)) (u : State V → ℤ) (L : Linkage D n) : Prop where
  node : ∀ x, tin u x ≤ tout u x
  used : ∀ x, tin u x < tout u x → L.UsesVertex x
  free : ∀ ⦃x y⦄, H.Adj x y → tin u y ≤ tout u x
  step : ∀ ⦃x y⦄, L.arcGraph.Adj x y → tout u x ≤ tin u y
  paid : ∀ ⦃x y⦄, L.arcGraph.Adj x y → ¬ H.Adj x y → tout u x < tin u y

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Cutting a linkage on either side of time zero -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {U V : Type}

/-- Record the vertex sets of the nonempty intersections, one per surviving path. -/
def OnSide {D : Digraph U} {n k : ℕ} (P : Linkage D n) (A : Set U) (Q : Linkage D k) : Prop :=
  ∃ e : Fin k ↪ Fin n, (∀ i x, x ∈ (Q.paths i).verts ↔ x ∈ (P.paths (e i)).verts ∧ x ∈ A) ∧
    ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i

def spanIn (G : Digraph U) (A : Set U) : Digraph U :=
  ⟨fun x y ↦ G.Adj x y ∧ x ∈ A ∧ y ∈ A⟩

def side (u : State V → ℤ) (positive : Bool) : Set (State V) :=
  if positive then {x | 0 < tin u x} else {x | tout u x < 0}

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Adding universal vertices for a prescribed matching deficiency -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Augment

open Finset Function SimpleGraph
open scoped Classical

variable {U : Type} {A : Finset U} {d : ℕ}

def real (F : Finset (A ⊕ Fin d)) : Finset U := F.toLeft.image Subtype.val

theorem subset (F : Finset (A ⊕ Fin d)) : real F ⊆ A := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact y.property

theorem mem_real (F : Finset (A ⊕ Fin d)) (x : A) :
    x.val ∈ real F ↔ Sum.inl x ∈ F := by
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := mem_image.mp hx
    obtain rfl : y = x := Subtype.ext e
    exact mem_toLeft.mp hy
  · exact fun h ↦ mem_image.mpr ⟨x,mem_toLeft.mpr h,rfl⟩

def allowed (R : U → U → Prop) : A ⊕ Fin d → A ⊕ Fin d → Prop
  | .inl x, .inl y => R x y
  | _, _ => True

def graph (R : U → U → Prop) (sym : ∀ ⦃x y⦄, R x y → R y x)
    (A : Finset U) (d : ℕ) : SimpleGraph (A ⊕ Fin d) where
  Adj x y := x ≠ y ∧ allowed R x y
  symm := ⟨by
    rintro x y ⟨ne,h⟩
    refine ⟨ne.symm,?_⟩
    cases x <;> cases y
    · exact sym h
    all_goals trivial⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem matched {R : U → U → Prop} {sym : ∀ ⦃x y⦄, R x y → R y x}
    {M : (graph R sym A d).Subgraph} (perfect : M.IsPerfectMatching) :
    ∃ X ⊆ A, X.card ≤ d ∧ Pairs R (A \ X) := by
  have pair (v) : ∃ w, M.Adj v w ∧ ∀ y, M.Adj v y → y = w :=
    Subgraph.isPerfectMatching_iff.mp perfect v
  choose f edge unique using pair
  have inv (x) : f (f x) = x := (unique _ _ (edge x).symm).symm
  let F := univ.image (fun i ↦ f (.inr i))
  refine ⟨real F,subset _,?_,?_⟩
  · exact card_image_le.trans (card_toLeft_le.trans
      (card_image_le.trans (by simp)))
  let g (u : U) := if h : u ∈ A then
    Sum.elim (fun x : A ↦ x.val) (fun _ ↦ u) (f (.inl ⟨u,h⟩)) else u
  have read (x y : A) (h : f (.inl x) = .inl y) : g x = y := by
    simp [g,x.property,h]
  have keep (x y : A) (h : f (.inl x) = .inl y) : x.val ∈ A \ real F := by
    refine mem_sdiff.mpr ⟨x.property,fun hx ↦ ?_⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_real F x).mp hx)
    have he := inv (.inr i)
    change f (Sum.inr i) = _ at hi
    rw [hi,h] at he
    contradiction
  refine ⟨g,?_⟩
  intro u hu
  let x : A := ⟨u,(mem_sdiff.mp hu).1⟩
  change g x ∈ _ ∧ R x (g x) ∧ g (g x) = x
  cases hx : f (Sum.inl x) with
  | inl y =>
    have hy := inv (.inl x)
    rw [hx] at hy
    have rel := M.adj_sub (edge (.inl x))
    rw [hx] at rel
    rw [read _ _ hx,read _ _ hy]
    exact ⟨keep _ _ hy,rel.2,rfl⟩
  | inr i =>
    have hi := inv (.inl x)
    rw [hx] at hi
    exact ((mem_sdiff.mp hu).2 ((mem_real F x).mpr
      (mem_image.mpr ⟨i,mem_univ _,hi⟩))).elim

end GroupOptimization.DeltaModularIP.Shared.Flow.Augment

end

/-! # Odd components surviving a Tutte violation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Augment

open Finset Function SimpleGraph
open scoped Classical

variable {V U : Type} [Fintype V]

/-- An undeleted universal vertex would put all remaining vertices together.
The only possible violation would be at the empty set, ruled out by parity. -/
theorem removes {G : SimpleGraph V} (even : Even (Nat.card V)) {s : Set V}
    (bad : G.IsTutteViolator s) (v : V) (all : ∀ x, v ≠ x → G.Adj v x) :
    v ∈ s := by
  by_contra hv
  let H := (⊤ : G.Subgraph).deleteVerts s
  let z : H.verts := ⟨v,trivial,hv⟩
  have mem (C : H.coe.ConnectedComponent) : z ∈ C.supp := by
    obtain ⟨x,hx⟩ := C.nonempty_supp
    by_cases h : z = x
    · exact h.symm ▸ hx
    exact C.mem_supp_of_adj_mem_supp hx
      ⟨x.property,z.property,(all x (fun e ↦ h (Subtype.ext e))).symm⟩
  have upper : H.coe.oddComponents.ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr fun C _ D _ ↦
      ConnectedComponent.eq_of_common_vertex (mem C) (mem D)
  change s.ncard < H.coe.oddComponents.ncard at bad
  have odd : Odd H.coe.oddComponents.ncard := by
    rw [show H.coe.oddComponents.ncard = 1 by omega]
    exact odd_one
  have wrong := (odd_ncard_oddComponents _).mp odd
  have empty : s = ∅ := (Set.ncard_eq_zero (Set.toFinite s)).mp (by omega)
  exact Nat.not_even_iff_odd.mpr wrong (by simpa [H,empty] using even)

/-- Read odd components on the original labels. -/
theorem recover {A X : Finset U} {R : U → U → Prop} (sub : X ⊆ A)
    (G : SimpleGraph V) (f : V → U) (inj : Injective f)
    (lands : ∀ x, f x ∈ A \ X)
    (covers : ∀ y ∈ A \ X, ∃ x, f x = y)
    (edges : ∀ x y, x ≠ y → R (f x) (f y) → G.Adj x y) :
    ∃ B, Barrier R A X B ∧ B.card = G.oddComponents.ncard := by
  let part (C : G.ConnectedComponent) := C.supp.toFinset.image f
  have mem (C : G.ConnectedComponent) (x : V) : f x ∈ part C ↔ x ∈ C.supp := by
    simp only [part,mem_image,Set.mem_toFinset,inj.eq_iff,exists_eq_right]
  have distinct : Injective part := by
    intro C D same
    obtain ⟨x,hx⟩ := C.nonempty_supp
    exact ConnectedComponent.eq_of_common_vertex hx ((mem D x).mp (same ▸ (mem C x).mpr hx))
  refine ⟨G.oddComponents.toFinset.image part,⟨sub,?_,?_⟩,?_⟩
  · intro S hS
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hS
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact lands v
    · change Odd (C.supp.toFinset.image f).card
      rw [card_image_of_injective _ inj,← Set.ncard_eq_toFinset_card']
      exact Set.mem_toFinset.mp hC
    · intro x hx y hy rel
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,rfl⟩ := covers y hy
      by_cases same : u = v
      · exact same ▸ hx
      exact (mem C v).mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hu)
        (edges u v same rel))
  · intro S hS T hT ne
    obtain ⟨C,_,rfl⟩ := mem_image.mp hS
    obtain ⟨D,_,rfl⟩ := mem_image.mp hT
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ne (congrArg part (ConnectedComponent.eq_of_common_vertex
      ((mem C u).mp hx) ((mem D u).mp hy)))
  · rw [card_image_of_injective _ distinct,Set.ncard_eq_toFinset_card']

end GroupOptimization.DeltaModularIP.Shared.Flow.Augment

end

/-! # Matching or an odd-component barrier -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Function SimpleGraph
open scoped Classical

namespace Augment

variable {U : Type} {A : Finset U} {d : ℕ} {R : U → U → Prop}
    {sym : ∀ ⦃x y⦄, R x y → R y x}

theorem violation (even : Even (Nat.card (A ⊕ Fin d))) {s : Set (A ⊕ Fin d)}
    (bad : (graph R sym A d).IsTutteViolator s) :
    ∃ X B, Barrier R A X B ∧ X.card + d < B.card := by
  have deleted (i : Fin d) : Sum.inr i ∈ s := by
    apply removes even bad
    intro x ne
    refine ⟨ne,?_⟩
    cases x <;> trivial
  let X := real s.toFinset
  have size : X.card + d = s.ncard := by
    have full : s.toFinset.toRight = univ := by
      ext i
      simp only [mem_toRight, Set.mem_toFinset, deleted, mem_univ]
    rw [Set.ncard_eq_toFinset_card',← card_toLeft_add_card_toRight (u := s.toFinset),
      full,card_univ,Fintype.card_fin]
    exact congrArg (· + d) (card_image_of_injective _ Subtype.val_injective)
  let H := (⊤ : (graph R sym A d).Subgraph).deleteVerts s
  have old (x : H.verts) : ∃ u : A, x.val = Sum.inl u := by
    cases h : x.val with
    | inl u => exact ⟨u,rfl⟩
    | inr i => exact (x.property.2 (h.symm ▸ deleted i)).elim
  choose f read using old
  have inj : Injective (fun x ↦ (f x).val) := by
    intro x y h
    exact Subtype.ext (by rw [read x,read y,show f x = f y from Subtype.ext h])
  have lands (x) : (f x).val ∈ A \ X := by
    refine mem_sdiff.mpr ⟨(f x).property,fun h ↦ x.property.2 ?_⟩
    rw [read x]
    exact Set.mem_toFinset.mp ((mem_real _ _).mp h)
  have covers (y) (hy : y ∈ A \ X) : ∃ x, (f x).val = y := by
    let u : A := ⟨y,(mem_sdiff.mp hy).1⟩
    have left : Sum.inl u ∉ s := fun h ↦
      (mem_sdiff.mp hy).2 ((mem_real _ u).mpr (Set.mem_toFinset.mpr h))
    let x : H.verts := ⟨Sum.inl u,trivial,left⟩
    exact ⟨x,congrArg Subtype.val (Sum.inl.inj (read x).symm : f x = u)⟩
  have edges (x y) (ne : x ≠ y) (rel : R (f x) (f y)) : H.coe.Adj x y := by
    refine ⟨x.property,y.property,fun h ↦ ne (Subtype.ext h),?_⟩
    rw [read x,read y]
    exact rel
  obtain ⟨B,bar,card⟩ := recover (subset _) H.coe _ inj lands covers edges
  refine ⟨X,B,bar,?_⟩
  rw [size,card]
  exact bad

end Augment

theorem matchBarrier :
    open DirectedPaths in
    ∀ {U : Type} [Fintype U] (R : U → U → Prop), (∀ ⦃x y⦄, R x y → R y x) →
      ∀ (A : Finset U) (d : ℕ), Even (A.card + d) →
      (∃ X ⊆ A, X.card ≤ d ∧ Pairs R (A \ X)) ∨
        ∃ X B, Barrier R A X B ∧ X.card + d < B.card := by
  intro U _ R sym A d parity
  have even : Even (Nat.card (A ⊕ Fin d)) := by
    simpa [Nat.card_eq_fintype_card] using parity
  by_cases h : ∃ M : (Augment.graph R sym A d).Subgraph, M.IsPerfectMatching
  · obtain ⟨_,perfect⟩ := h
    exact .inl (Augment.matched perfect)
  obtain ⟨s,bad⟩ := exists_isTutteViolator (not_exists.mp h) even
  exact .inr (Augment.violation even bad)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # From dense contacts on a sheet to rerouting with few heavy paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {V I U : Type} {D : Digraph (State V)} {r : ℕ}

/-- All but a linear number of paths lie entirely in the remaining center.
The deletion bound and the coefficient need not depend on the linkage order. -/
def Anchored (f : I → Dart V) (R : Finset V) (b c : ℕ) (Q : Linkage D r) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Center f (R \ X) T →
    (univ.filter (fun i ↦ ∃ x ∈ (Q.paths i).verts, x ∉ T)).card ≤ c * X.card

def OneSheet (D : Digraph (State V)) : Prop :=
  ∃ A : Set (State V), (∀ x ∈ A, mate x ∉ A) ∧ ∀ ⦃x y⦄, D.Adj x y → x ∈ A ∧ y ∈ A

def Board (f : I → Dart V) (R : Finset V) (b c s : ℕ) : Prop :=
  ∃ D ≤ inside f R, OneSheet D ∧
    ∃ F : AlternatingFence D (2*s) s, Anchored f R b c F.cols

def SparseSheet (f : I → Dart V) (R : Finset V) (b c z K : ℕ) : Prop :=
  ∀ D ≤ inside f R, OneSheet D → ∀ {m r : ℕ} (P : Linkage D m) (Q : Linkage D r),
    1 ≤ m → Anchored f R b c Q → RelMinimal P Q.arcGraph → ¬ CommonContacts P Q z (K*m)

def heavy {D : Digraph U} {n r : ℕ} (P : Linkage D n) (Q : Linkage D r) (z : ℕ) :=
  univ.filter (fun j ↦ z ≤ (univ.filter fun i ↦
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts).card)

def Light (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ {r : ℕ} (Q : Linkage D r), Displays f Q.arcGraph →
    Anchored f R b c Q → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ (heavy P Q z).card ≤ B n

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Restrictions with both readings of each physical path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I : Type} {D : Digraph (State V)} {r n : ℕ}

def PhysicalPaths (D : Digraph (State V)) (L : Fin r → List (State V)) : Prop :=
  (∀ i, L i ≠ [] ∧ (L i).IsChain D.Adj ∧ ((L i).map Prod.fst).Nodup) ∧
  Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j))

def SafePaths (f : I → Dart V) (R : Finset V) (b c : ℕ) (L : Fin r → List (State V)) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Center f (R \ X) T →
    (univ.filter (fun i ↦ ∃ x ∈ L i, x ∉ T)).card ≤ c * X.card

def crowded (P : Linkage D n) (L : Fin r → List (State V)) (z : ℕ) :=
  univ.filter (fun j ↦ z ≤ (univ.filter fun i ↦
    ¬ Disjoint (used (P.paths i).verts) (used (L j))).card)

def PhysicalLight (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ {r : ℕ} (L : Fin r → List (State V)),
    PhysicalPaths D L → SafePaths f R b c L → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ (crowded P L z).card ≤ B n

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # One physically disjoint representative for each symmetric request -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I : Type} {D : Digraph (State V)} {r n : ℕ}

/-- Access is one-sided. Reversing a walk and flipping signs gives
the corresponding exit at the opposite state. -/
def Entry (f : I → Dart V) (R : Finset V) (b c : ℕ) (S : Finset (State V)) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Center f (R \ X) T →
    (S.filter (fun v ↦ ¬ ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X))).card ≤ c * X.card

def Samples (D : Digraph (State V)) (S : Fin r → Finset (State V)) : Prop :=
  ∃ L : Fin r → List (State V), (∀ i, RegularPath D (S i) (L i)) ∧
    Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j)))

def Offers (f : I → Dart V) (R : Finset V) (b c r n : ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ S : Fin r → Finset (State V),
    (∀ i, Sheet (S i) ∧ Entry f R b c (S i) ∧ Joins D (S i) ((S i).image mate) n) →
      Samples D S

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Cutting a path at entry into a forward-closed set -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Clip

open DirectedPaths Finset

variable {U : Type} {D : Digraph U} {n : ℕ} {A : Set U} {L : List U}

theorem chain_iff {R : U → U → Prop} :
    L.IsChain R ↔ ∀ x y, (x, y) ∈ L.zip L.tail → R x y := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases L with
    | nil => simp
    | cons y L =>
      rw [List.isChain_cons_cons, ih]
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      grind

theorem self_chain (P : Linkage D n) (i : Fin n) : (P.paths i).verts.IsChain P.arcGraph.Adj :=
  chain_iff.mpr fun _ _ h ↦ ⟨i, h⟩

theorem propagate {R : U → U → Prop} (chain : L.IsChain R)
    (step : ∀ ⦃x y⦄, R x y → x ∈ A → y ∈ A)
    (ne : L ≠ []) (start : L.head ne ∈ A) : ∀ x ∈ L, x ∈ A := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact start
    cases L with
    | nil => contradiction
    | cons y L =>
      obtain ⟨xy, tail⟩ := List.isChain_cons_cons.mp chain
      exact ih tail (by simp) (step xy start) v h

theorem cut_list (closed : L.IsChain (fun x y ↦ x ∈ A → y ∈ A))
    (hit : ∃ x ∈ L, x ∈ A) :
    ∃ F R, L = F ++ R ∧ (∀ x ∈ F, x ∉ A) ∧ (∀ x ∈ R, x ∈ A) ∧ R ≠ [] := by
  induction L with
  | nil => simp at hit
  | cons x L ih =>
    by_cases mem : x ∈ A
    · exact ⟨[], _, rfl, by simp, propagate closed (fun _ _ h ↦ h) (by simp) mem, by simp⟩
    obtain ⟨y, hy, inA⟩ := hit
    have tail : y ∈ L := (List.mem_cons.mp hy).resolve_left (fun e ↦ mem (e ▸ inA))
    obtain ⟨F, R, eq, left, right, ne⟩ := ih closed.tail ⟨y, tail, inA⟩
    refine ⟨x :: F, R, by rw [eq]; rfl, ?_, right, ne⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact mem
    exact left _ hv

structure Suffix (A : Set U) (p c : DirPath D) : Prop where
  split : ∃ F, p.verts = F ++ c.verts ∧ ∀ x ∈ F, x ∉ A
  inside : ∀ x ∈ c.verts, x ∈ A

theorem Suffix.sub {p c : DirPath D} (h : Suffix A p c) : c.verts <:+ p.verts := by
  obtain ⟨F, eq, _⟩ := h.split
  exact ⟨F, eq.symm⟩

theorem Suffix.mem {p c : DirPath D} (h : Suffix A p c) (x : U) :
    x ∈ c.verts ↔ x ∈ p.verts ∧ x ∈ A := by
  refine ⟨fun m ↦ ⟨h.sub.subset m, h.inside _ m⟩, ?_⟩
  obtain ⟨F, eq, out⟩ := h.split
  rw [eq]
  exact fun m ↦ (List.mem_append.mp m.1).resolve_left (fun hm ↦ out _ hm m.2)

theorem Suffix.finish {p c : DirPath D} (h : Suffix A p c) : p.finish = c.finish := by
  obtain ⟨F, eq, _⟩ := h.split
  unfold DirPath.finish DirWalk.finish
  simp only [eq, List.getLast_append_of_ne_nil _ c.nonempty]

theorem extract (P : Linkage D n) (A : Set U)
    (closed : ∀ ⦃x y⦄, P.arcGraph.Adj x y → x ∈ A → y ∈ A) :
    ∃ (k : ℕ) (C : Linkage D k) (e : Fin k ↪ Fin n),
      (∀ i, Suffix A (P.paths (e i)) (C.paths i)) ∧
      ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i := by
  classical
  let T := univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x ∈ A
  let e : Fin T.card ↪ Fin n := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have pieces (i) : ∃ c, Suffix A (P.paths (e i)) c := by
    have hit : e i ∈ T := (T.equivFin.symm i).property
    obtain ⟨F, R, eq, out, inA, ne⟩ := cut_list ((self_chain P (e i)).imp closed)
      (mem_filter.mp hit).2
    have sub : R <:+ (P.paths (e i)).verts := ⟨F, eq.symm⟩
    exact ⟨⟨⟨R, ne, (P.paths _).chain.suffix sub⟩, sub.nodup (P.paths _).nodup⟩,
      ⟨F, eq, out⟩, inA⟩
  choose c hc using pieces
  refine ⟨T.card, ⟨c, fun i j ne _ hi hj ↦ P.disjoint (e.injective.ne ne)
    ((hc i).sub.subset hi) ((hc j).sub.subset hj)⟩, e, hc, ?_⟩
  intro i hit
  let t : T := ⟨i, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
  exact ⟨T.equivFin t, congrArg Subtype.val (T.equivFin.symm_apply_apply t)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Clip

/-! # Replacing suffixes without touching the prefixes

Only the initial vertex of a replacement needs to be matched to a
specific original path. The final vertices may be permuted.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Clip

open DirectedPaths Finset

variable {U : Type} {D G H : Digraph U} {n k : ℕ} {A : Set U}
    {P : Linkage D n} {C : Linkage D k} {e : Fin k ↪ Fin n}

theorem splice (p c : DirPath D) (q : DirPath G) (cut : Suffix A p c)
    (start : q.start = c.start) (inside : ∀ x ∈ q.verts, x ∈ A)
    (chain : p.verts.IsChain H.Adj) (safe : ∀ x y, H.Adj x y → x ∉ A → G.Adj x y) :
    ∃ r : DirPath G, r.start = p.start ∧ r.finish = q.finish ∧
      ∀ x ∈ r.verts, (x ∈ p.verts ∧ x ∉ A) ∨ x ∈ q.verts := by
  obtain ⟨F, eq, out⟩ := cut.split
  rw [eq] at chain
  have nd := p.nodup
  rw [eq] at nd
  have join : (F ++ q.verts).IsChain G.Adj := by
    refine List.IsChain.append ?_ q.chain ?_
    · refine chain_iff.mpr fun x y h ↦ safe x y ?_ (out _ (List.of_mem_zip h).1)
      exact chain_iff.mp chain.left_of_append _ _ h
    intro x hx y hy
    by_cases hf : F = []
    · simp [hf] at hx
    have hl : F.getLast hf = x := by simpa [List.getLast?_eq_some_getLast hf] using hx
    have hr : q.start = y := by
      simpa [DirPath.start, DirWalk.start, List.head?_eq_some_head q.nonempty] using hy
    rw [← hl, ← hr, start]
    exact safe _ _ (chain.rel_getLast_head_of_append hf c.nonempty)
      (out _ (List.getLast_mem _))
  have ne : F ++ q.verts ≠ [] := by simp [q.nonempty]
  have nodup : (F ++ q.verts).Nodup :=
    List.nodup_append'.mpr ⟨(List.nodup_append'.mp nd).1, q.nodup,
      fun _ hF hq ↦ out _ hF (inside _ hq)⟩
  refine ⟨⟨⟨_, ne, join⟩, nodup⟩, ?_, List.getLast_append_of_ne_nil ne q.nonempty, ?_⟩
  · change (F ++ q.verts).head ne = p.verts.head _
    by_cases hf : F = []
    · simpa [eq, hf, DirPath.start, DirWalk.start] using start
    simp only [eq, List.head_append_of_ne_nil hf]
  intro x hx
  rw [eq]
  rcases List.mem_append.mp hx with h | h
  · exact Or.inl ⟨List.mem_append_left _ h, out _ h⟩
  exact Or.inr h

variable [DecidableEq U]

theorem restore (cut : ∀ i, Suffix A (P.paths (e i)) (C.paths i))
    (cover : ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i)
    (L : Linkage G k) (starts : L.starts = C.starts) (ends : L.ends = C.ends)
    (inside : ∀ j x, x ∈ (L.paths j).verts → x ∈ A)
    (safe : ∀ x y, P.arcGraph.Adj x y → x ∉ A → G.Adj x y) :
    ∃ R : Linkage G n, R.starts = P.starts ∧ R.ends = P.ends := by
  have path (i) : ∃ r : DirPath G, r.start = (P.paths i).start ∧ r.finish ∈ P.ends ∧
      ∀ x ∈ r.verts, (x ∈ (P.paths i).verts ∧ x ∉ A) ∨
        ∃ j, x ∈ (L.paths j).verts ∧ (L.paths j).start ∈ (P.paths i).verts := by
    by_cases hit : ∃ x ∈ (P.paths i).verts, x ∈ A
    · obtain ⟨t, rfl⟩ := cover i hit
      have hs : (C.paths t).start ∈ L.starts := by rw [starts]; exact mem_image_of_mem _ (mem_univ t)
      obtain ⟨j, _, eq⟩ := mem_image.mp hs
      obtain ⟨r, st, fin, mem⟩ := splice _ _ (L.paths j) (cut t) eq (inside j)
        (self_chain P _) safe
      refine ⟨r, st, ?_, fun x hx ↦ (mem x hx).imp_right fun h ↦ ⟨j, h, ?_⟩⟩
      · have hf : (L.paths j).finish ∈ C.ends := by rw [← ends]; exact mem_image_of_mem _ (mem_univ j)
        obtain ⟨t', _, eq'⟩ := mem_image.mp hf
        exact mem_image.mpr ⟨e t', mem_univ _, (cut t').finish.trans (eq'.trans fin.symm)⟩
      rw [eq]
      exact (cut t).sub.subset (List.head_mem _)
    have out (x) (hx : x ∈ (P.paths i).verts) : x ∉ A := fun h ↦ hit ⟨x, hx, h⟩
    have chain : (P.paths i).verts.IsChain G.Adj := chain_iff.mpr fun x y h ↦
      safe _ _ ⟨i, h⟩ (out _ (List.of_mem_zip h).1)
    exact ⟨⟨⟨_, (P.paths i).nonempty, chain⟩, (P.paths i).nodup⟩, rfl,
      mem_image_of_mem _ (mem_univ i), fun _ h ↦ Or.inl ⟨h, out _ h⟩⟩
  choose r start finish mem using path
  have apart : Pairwise (fun i j ↦ (r i).verts.Disjoint (r j).verts) := by
    intro i j ne x hi hj
    rcases mem i x hi with ⟨hx, out⟩ | ⟨s, hs, ps⟩ <;>
      rcases mem j x hj with ⟨hy, off⟩ | ⟨t, ht, pt⟩
    · exact P.disjoint ne hx hy
    · exact out (inside _ _ ht)
    · exact off (inside _ _ hs)
    by_cases eq : s = t
    · subst t
      exact P.disjoint ne ps pt
    exact L.disjoint eq hs ht
  let R : Linkage G n := ⟨r, apart⟩
  refine ⟨R, ?_, eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ ↦ finish i) ?_⟩
  · exact image_congr (fun i _ ↦ start i)
  simp

end GroupOptimization.DeltaModularIP.Shared.Flow.Clip

/-! # Reversing linkages and their minimality certificates -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Clip

open DirectedPaths Finset

variable {U : Type} {D H G : Digraph U} {n : ℕ}

def opp (D : Digraph U) : Digraph U := ⟨fun x y ↦ D.Adj y x⟩

def rev (P : Linkage D n) : Linkage (opp D) n where
  paths i := {
    verts := (P.paths i).verts.reverse
    nonempty := by simp [(P.paths i).nonempty]
    chain := List.isChain_reverse.mpr (P.paths i).chain
    nodup := by simpa using (P.paths i).nodup }
  disjoint := fun i j h _ a b ↦ P.disjoint h (List.mem_reverse.mp a) (List.mem_reverse.mp b)

theorem rev_arcs (P : Linkage D n) {x y} : (rev P).arcGraph.Adj x y ↔ P.arcGraph.Adj y x := by
  constructor
  · rintro ⟨i, h⟩
    have c : (P.paths i).verts.reverse.IsChain (fun a b ↦ P.arcGraph.Adj b a) :=
      List.isChain_reverse.mpr (self_chain P i)
    exact chain_iff.mp c _ _ h
  rintro ⟨i, h⟩
  have c : (P.paths i).verts.reverse.IsChain (rev P).arcGraph.Adj := self_chain (rev P) i
  exact chain_iff.mp (List.isChain_reverse.mp c) _ _ h

variable [DecidableEq U]

theorem rev_starts (P : Linkage D n) : (rev P).starts = P.ends :=
  image_congr (fun _ _ ↦ List.head_reverse _)

theorem rev_ends (P : Linkage D n) : (rev P).ends = P.starts :=
  image_congr (fun _ _ ↦ List.getLast_reverse _)

theorem rev_minimal (P : Linkage D n) (minimal : RelMinimal P H) :
    RelMinimal (rev P) (opp H) := by
  rintro x y arc out ⟨L, start, finish⟩
  apply minimal y x ((rev_arcs P).mp arc) out
  have le : opp (deleteArc (opp H ⊔ (rev P).arcGraph) x y) ≤
      deleteArc (H ⊔ P.arcGraph) y x := by
    intro a b h
    refine ⟨h.1.imp id (rev_arcs P).mp, fun eq ↦ h.2 ?_⟩
    exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1
  let Q : Linkage (deleteArc (H ⊔ P.arcGraph) y x) n :=
    ⟨fun i ↦ ⟨⟨_, ((rev L).paths i).nonempty,
      ((rev L).paths i).chain.imp (fun _ _ h ↦ le h)⟩, ((rev L).paths i).nodup⟩,
      (rev L).disjoint⟩
  exact ⟨Q, (rev_starts L).trans (finish.trans (rev_ends P)),
    (rev_ends L).trans (start.trans (rev_starts P))⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Clip

/-! # Relative minimality on terminal segments

Any competing linkage in the restricted graph stays in the clipped
region. Restoring the original prefixes would contradict minimality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

variable {U : Type} [DecidableEq U] {D H : Digraph U} {n : ℕ}

theorem suffixMinimal (P : Linkage D n) (A : Set U) (minimal : RelMinimal P H)
    (closed : ∀ ⦃x y⦄, P.arcGraph.Adj x y → x ∈ A → y ∈ A) :
    ∃ (k : ℕ) (C : Linkage D k), k ≤ n ∧
      (∃ e : Fin k ↪ Fin n, (∀ i x, x ∈ (C.paths i).verts ↔ x ∈ (P.paths (e i)).verts ∧ x ∈ A) ∧
        ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i) ∧
      RelMinimal C (⟨fun x y ↦ H.Adj x y ∧ x ∈ A ∧ y ∈ A⟩ : Digraph U) := by
  obtain ⟨k, C, e, cut, cover⟩ := Clip.extract P A closed
  refine ⟨k, C, by simpa using Fintype.card_le_of_embedding e,
    ⟨e, fun i ↦ (cut i).mem, cover⟩, ?_⟩
  have old {x y} (arc : C.arcGraph.Adj x y) : P.arcGraph.Adj x y := by
    obtain ⟨i, mem⟩ := arc
    exact Clip.chain_iff.mp ((Clip.self_chain P _).suffix (cut i).sub) _ _ mem
  have region {x y} (arc : C.arcGraph.Adj x y) : x ∈ A ∧ y ∈ A := by
    obtain ⟨i, mem⟩ := arc
    obtain ⟨hx, hy⟩ := List.of_mem_zip mem
    exact ⟨(cut i).inside _ hx, (cut i).inside _ (List.mem_of_mem_tail hy)⟩
  rintro u v arc outside ⟨L, starts, ends⟩
  apply minimal u v (old arc) (fun h ↦ outside ⟨h, region arc⟩)
  let H' : Digraph U := ⟨fun x y ↦ H.Adj x y ∧ x ∈ A ∧ y ∈ A⟩
  let G := deleteArc (H' ⊔ C.arcGraph) u v
  let F := deleteArc (H ⊔ P.arcGraph) u v
  have le : G ≤ F := by
    intro x y h
    exact ⟨h.1.imp (fun a ↦ a.1) old, h.2⟩
  let Q : Linkage F k :=
    ⟨fun i ↦ ⟨⟨_, (L.paths i).nonempty, (L.paths i).chain.imp (fun _ _ h ↦ le h)⟩,
      (L.paths i).nodup⟩, L.disjoint⟩
  refine Clip.restore cut cover Q starts ends ?_ ?_
  · intro i
    have mem : (L.paths i).start ∈ C.starts := by
      rw [← starts]
      exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, _, eq⟩ := mem_image.mp mem
    have hs : (L.paths i).start ∈ A := by rw [← eq]; exact (cut j).inside _ (List.head_mem _)
    have step : ∀ ⦃x y⦄, G.Adj x y → x ∈ A → y ∈ A :=
      fun _ _ h _ ↦ h.1.elim (fun a ↦ a.2.2) (fun a ↦ (region a).2)
    exact Clip.propagate (L.paths i).chain step _ hs
  intro x y h out
  exact ⟨Or.inr h, fun eq ↦ out ((Prod.mk.inj eq).1.symm ▸ (region arc).1)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Relative minimality on initial segments by reversing the linkage -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset Clip
open scoped Classical

theorem prefixMinimal {U : Type} [DecidableEq U] {D H : Digraph U} {n : ℕ}
    (P : Linkage D n) (A : Set U) (minimal : RelMinimal P H)
    (closed : ∀ ⦃x y⦄, P.arcGraph.Adj x y → y ∈ A → x ∈ A) :
    ∃ (k : ℕ) (C : Linkage D k), k ≤ n ∧
      (∃ e : Fin k ↪ Fin n, (∀ i x, x ∈ (C.paths i).verts ↔ x ∈ (P.paths (e i)).verts ∧ x ∈ A) ∧
        ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i) ∧
      RelMinimal C (⟨fun x y ↦ H.Adj x y ∧ x ∈ A ∧ y ∈ A⟩ : Digraph U) := by
  obtain ⟨k, C, le, ⟨e, vertices, cover⟩, cut⟩ := suffixMinimal (rev P) A
    (rev_minimal P minimal) (fun _ _ arc ↦ closed ((rev_arcs P).mp arc))
  refine ⟨k, rev C, le, ⟨e, ?_, ?_⟩, ?_⟩
  · intro i x
    change x ∈ (C.paths i).verts.reverse ↔ _
    rw [List.mem_reverse, vertices]
    simp [rev]
  · simpa [rev] using cover
  have eq : opp (⟨fun x y ↦ (opp H).Adj x y ∧ x ∈ A ∧ y ∈ A⟩ : Digraph U) =
      (⟨fun x y ↦ H.Adj x y ∧ x ∈ A ∧ y ∈ A⟩ : Digraph U) := by
    ext x y
    exact and_congr_right fun _ ↦ and_comm
  rw [← eq]
  exact rev_minimal C cut

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Pure wirings depend only on the equation space -/

