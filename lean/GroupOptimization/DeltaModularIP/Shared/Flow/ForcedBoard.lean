import GroupOptimization.DeltaModularIP.Shared.Flow.FenceBridge
import GroupOptimization.DeltaModularIP.Shared.Flow.TimeChoice
import GroupOptimization.DeltaModularIP.Shared.Gain.Subdivide

/-! # Transferring an anchor through the two endpoint linkages

Each deleted physical site costs at most four connections at each
end, and may hit two paths directly. Paths with all three guarantees
lie inside the center by closure under directed walks.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

private theorem start_inj {U : Type} {D : Digraph U} {n : ℕ} (P : Linkage D n) :
    Function.Injective (fun i ↦ (P.paths i).start) := by
  intro i j eq
  by_contra ne
  have mem : (P.paths i).start ∈ (P.paths j).verts := by
    rw [show (P.paths i).start = (P.paths j).start from eq]
    exact List.head_mem _
  exact P.disjoint ne (List.head_mem _) mem

private theorem endpoint_bound {U : Type} [DecidableEq U] {D : Digraph U} {r s : ℕ} (Q : Linkage D r)
    (T : Finset U) (d : Fin s ↪ Fin r) (p : Fin s → U)
    (mem : ∀ i, p i ∈ (Q.paths (d i)).verts) :
    (univ.filter (fun i ↦ p i ∉ T)).card ≤
      (univ.filter (fun j ↦ ∃ x ∈ (Q.paths j).verts, x ∉ T)).card := by
  exact card_le_card_of_injOn d (fun i hi ↦
    mem_filter.mpr ⟨mem_univ _, _, mem i, (mem_filter.mp hi).2⟩) d.injective.injOn

theorem transferCenter {I V : Type} [Fintype V] {f : I → Dart V} {R : Finset V}
    {D : Digraph (State V)} {s r b c : ℕ} (sub : D ≤ inside f R)
    (P : Linkage D s) (Q : Linkage D r) (anchor : Anchored f R b c Q)
    (e d : Fin s ↪ Fin r)
    (top : TransferTwo D (univ.image (fun i ↦ (Q.paths (d i)).start)) P.starts)
    (bot : TransferTwo D P.ends (univ.image (fun i ↦ (Q.paths (e i)).finish))) :
    Anchored f R b (2*c+10) P := by
  intro X small T center
  have budget := anchor X small T center
  let F := univ.filter fun i ↦ ¬ ∃ x ∈ T, WalkAvoiding D x (P.paths i).start (both X)
  let B := univ.filter fun i ↦ ¬ ∃ y ∈ T, WalkAvoiding D (P.paths i).finish y (both X)
  let H := univ.filter fun i ↦ ¬ (P.paths i).toDirWalk.Avoids (both X)
  have front : F.card ≤ c*X.card + 2*(both X).card := by
    refine (Access.forward (D := D) (both X) T
      (a := fun i ↦ (Q.paths (d i)).start) (b := fun i ↦ (P.paths i).start)
      ((start_inj Q).comp d.injective) (top _)).trans ?_
    exact Nat.add_le_add_right ((endpoint_bound Q T d _ (fun i ↦
      List.head_mem (Q.paths (d i)).nonempty)).trans budget) _
  have back : B.card ≤ c*X.card + 2*(both X).card := by
    have inj : Function.Injective (fun i ↦ (P.paths i).finish) := by
      intro i j eq
      by_contra ne
      have mem : (P.paths i).finish ∈ (P.paths j).verts := by
        rw [show (P.paths i).finish = (P.paths j).finish from eq]
        exact List.getLast_mem _
      exact P.disjoint ne (List.getLast_mem _) mem
    refine (Access.backward (D := D) (both X) T (b := fun i ↦ (Q.paths (e i)).finish)
      inj (bot _)).trans ?_
    exact Nat.add_le_add_right ((endpoint_bound Q T e _ (fun i ↦
      List.getLast_mem (Q.paths (e i)).nonempty)).trans budget) _
  have hit : H.card ≤ (both X).card := Access.hits P _
  have cover : (univ.filter (fun i ↦ ∃ x ∈ (P.paths i).verts, x ∉ T)) ⊆ F ∪ B ∪ H := by
    intro i hi
    obtain ⟨_, v, hv, out⟩ := mem_filter.mp hi
    by_contra missing
    simp only [F, B, H, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at missing
    exact out (Access.through sub center (P.paths i) missing.1.1 missing.1.2 missing.2 v hv)
  have size : (both X).card = X.card*2 := by simp [both]
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  have := card_union_le F B
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # A surviving path between marks belongs to the center

Charge every failure to a visit to a deleted site or to a mark
outside the center. Each site costs at most two linkage paths.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

theorem marked_anchors (robust : Robust f R A d) (small : b < d)
    (marks : sites S ⊆ A) {P : Linkage (inside f R) n}
    (left : P.starts ⊆ S) (right : P.ends ⊆ S.image mate) :
    Anchored f R b 4 P := by
  intro X hx T center
  let Y := both (X ∪ (A \ sites T))
  have loss := robust.2 X (hx.trans_lt small) T center
  have size : Y.card ≤ 4 * X.card := by
    have := card_union_le X (A \ sites T)
    simp only [Y,both,card_product,card_univ,Fintype.card_bool]
    omega
  have on {x : State V} (hm : x.1 ∈ A) (out : x ∉ Y) : x ∈ T := by
    apply stable_full center.stable
    exact by_contra fun miss ↦ out (in_both.mpr (mem_union_right _ (mem_sdiff.mpr ⟨hm,miss⟩)))
  refine le_trans (card_le_card ?_) ((Access.hits P Y).trans size)
  intro i hi
  obtain ⟨v,mv,lost⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,fun ok ↦ lost ?_⟩
  have start : (P.paths i).start ∈ S := left (mem_image_of_mem _ (mem_univ i))
  have stop : (P.paths i).finish ∈ S.image mate := right (mem_image_of_mem _ (mem_univ i))
  obtain ⟨w,hw,eq⟩ := mem_image.mp stop
  have initial := on (marks (mem_image_of_mem Prod.fst start)) (ok _ (List.head_mem _))
  have last : (P.paths i).finish ∈ T :=
    on (marks (mem_image.mpr ⟨w,hw,show (mate w).1 = _ from congrArg Prod.fst eq⟩)) (ok _ (List.getLast_mem _))
  have insideR : ∀ x ∈ (P.paths i).verts, x.1 ∈ R := by
    apply (P.paths i).chain.induction (fun x ↦ x.1 ∈ R) _ (fun _ _ e _ ↦ e.2.1)
    exact fun _ ↦ (mem_sdiff.mp (center.sub (mem_image_of_mem _ initial))).1
  apply center.between _ ((P.paths i).chain.imp (fun _ _ a ↦ a.2.2)) (P.paths i).nonempty
    _ initial last v mv
  intro x mx
  exact mem_sdiff.mpr ⟨insideR x mx, fun bad ↦ ok x mx (in_both.mpr (mem_union_left _ bad))⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Choosing mutually compatible indices

Each remaining index rules out at most B others. Double counting
finds one that is also ruled out by at most B others. Selecting it
therefore consumes at most 2B+1 indices, including itself.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset

namespace IndependentSet

variable {t B : ℕ} {F : Fin t → Finset (Fin t)}

private theorem few_incoming (bound : ∀ i, (F i).card ≤ B)
    (A : Finset (Fin t)) (ne : A.Nonempty) :
    ∃ i ∈ A, (A.filter (fun j ↦ i ∈ F j)).card ≤ B := by
  apply exists_le_of_sum_le ne
  calc
    _ = ∑ i ∈ A, ∑ j ∈ A, if i ∈ F j then 1 else 0 := by simp
    _ = ∑ j ∈ A, ∑ i ∈ A, if i ∈ F j then 1 else 0 := sum_comm
    _ ≤ ∑ _j ∈ A, B := by
      apply sum_le_sum
      intro j _
      simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact (card_le_card fun _ h ↦ (mem_filter.mp h).2).trans (bound j)

theorem select (bound : ∀ i, (F i).card ≤ B) (c : ℕ)
    (A : Finset (Fin t)) (size : c * (2*B+1) ≤ A.card) :
    ∃ S ⊆ A, S.card = c ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∉ F i := by
  induction c generalizing A with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ c ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨i, hi, few⟩ := few_incoming bound A (card_pos.mp (by omega))
    let incoming := A.filter (fun j ↦ i ∈ F j)
    let bad := insert i (F i ∪ incoming)
    have loss : bad.card ≤ 2*B+1 := by
      apply (card_insert_le ..).trans
      exact Nat.add_le_add_right ((card_union_le ..).trans
        ((Nat.add_le_add (bound i) few).trans_eq (two_mul B).symm)) _
    have remain : c * (2*B+1) ≤ (A \ bad).card := by
      have := card_sdiff_add_card_inter A bad
      have := card_le_card (inter_subset_right (s₁ := A) (s₂ := bad))
      omega
    obtain ⟨S, sub, card, good⟩ := ih (A \ bad) remain
    have avoid (j) (hj : j ∈ S) : j ≠ i ∧ j ∉ F i ∧ i ∉ F j := by
      obtain ⟨mem, out⟩ := mem_sdiff.mp (sub hj)
      simpa [bad, incoming, mem] using out
    refine ⟨insert i S, insert_subset hi (sub.trans sdiff_subset),
      (card_insert_of_notMem (fun h ↦ (avoid i h).1 rfl)).trans (congrArg Nat.succ card), ?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with eq | hx
    · subst x
      exact (avoid _ ((mem_insert.mp hy).resolve_left ne.symm)).2.1
    rcases mem_insert.mp hy with eq | hy
    · subst y
      exact (avoid _ hx).2.2
    exact good _ hx _ hy ne

end IndependentSet

theorem independentSet (c B : ℕ) :
    ∃ t : ℕ, c ≤ t ∧ ∀ F : Fin t → Finset (Fin t), (∀ i, (F i).card ≤ B) →
      ∃ e : Fin c ↪ Fin t, ∀ i j, i ≠ j → e j ∉ F (e i) := by
  refine ⟨c * (2*B+1), Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  intro F bound
  obtain ⟨S, _, card, good⟩ := IndependentSet.select bound c univ (by simp)
  let e := (S.equivFinOfCardEq card).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i j ne ↦
    good _ (e i).property _ (e j).property (fun h ↦ ne (e.injective (Subtype.ext h)))⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Avoiding the other selected segments

The outdegree bound on heavy contacts is independent of the original
number of segments. Select an independent set and lose fewer than
the contact threshold for each other selected segment.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Homes

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

open Tracks

theorem spare (P : Linkage D n) (L : Fin r → List (State V)) (i : Fin r)
    (light : ∀ j, i ≠ j → j ∉ crowded P L z) (size : k + r*z ≤ n) :
    ∃ e : Fin k ↪ Fin n, ∀ j, i ≠ j → ∀ a, Disjoint (used (P.paths (e a)).verts) (used (L j)) := by
  let hit (j : Fin r) := univ.filter fun a ↦ ¬ Disjoint (used (P.paths a).verts) (used (L j))
  let J := univ.erase i
  let bad := J.biUnion hit
  have bound (j) (hj : j ∈ J) : (hit j).card ≤ z := by
    apply le_of_lt
    exact lt_of_not_ge fun h ↦ light j (mem_erase.mp hj).1.symm (mem_filter.mpr ⟨mem_univ _,h⟩)
  have cost : bad.card ≤ r*z := calc
    _ ≤ ∑ j ∈ J, (hit j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, z := sum_le_sum bound
    _ = J.card * z := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_univ J)
  have count : k ≤ (univ \ bad).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨Y,sub,eq⟩ := exists_subset_card_eq count
  refine ⟨(Y.orderEmbOfFin eq).toEmbedding,?_⟩
  intro j ne a
  exact by_contra fun h ↦ (mem_sdiff.mp (sub (Y.orderEmbOfFin_mem eq a))).2
    (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow.Homes

end

/-! # One exterior digraph for all selected segments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

theorem inside_display (f : I → Dart V) (R : Finset V) : Displays f (inside f R) := by
  refine ⟨fun _ _ h ↦ h.2.2,?_⟩
  rintro x y ⟨a,b,i,h⟩
  refine ⟨b,a,i,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨mate_twice _,mate_twice _⟩

theorem exterior_display (h : Displays f D) (W) : Displays f (exterior D W) := by
  refine ⟨fun _ _ a ↦ h.1 a.1,fun x y a ↦ ⟨h.2 a.1,?_,a.2.1⟩⟩
  rw [mate_twice]
  exact a.2.2

theorem on_segment (L : Fin r → List (State V)) (i : Fin r) :
    (L i).toFinset ⊆ forward L :=
  fun _ hx ↦ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

theorem Sheet.shrink {T : Finset (State V)} (h : Sheet S) (sub : T ⊆ S) : Sheet T :=
  fun x hx m ↦ h x (sub hx) (sub m)

theorem Sheet.opposite (h : Sheet S) : Sheet (S.image mate) := by
  intro x hx m
  obtain ⟨y,my,rfl⟩ := mem_image.mp hx
  obtain ⟨z,mz,e⟩ := mem_image.mp m
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  exact h _ my (inj e ▸ mz)

theorem same_sites (S : Finset (State V)) : sites (S.image mate) = sites S := by
  rw [sites,image_image]
  rfl

theorem forward_select (L : Fin t → List (State V)) (e : Fin r ↪ Fin t) :
    forward (L ∘ e) ⊆ forward L := by
  intro v hv
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
  exact on_segment L (e i) h

theorem home_only {i : Fin r} {M : List (State V)}
    (other : ∀ j, i ≠ j → Disjoint (used M) (used (L j)))
    (hx : x ∈ M) (site : x.1 = y.1) (hy : y ∈ forward L) : y ∈ (L i).toFinset := by
  obtain ⟨j,_,onPath⟩ := mem_biUnion.mp hy
  by_cases eq : i = j
  · exact eq.symm ▸ onPath
  exact (disjoint_left.mp (other _ eq) (show x.1 ∈ used M from
    List.mem_toFinset.mpr (List.mem_map_of_mem hx)) (site.symm ▸ (show y.1 ∈ used (L j) from
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp onPath))))).elim

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Rerouting and trimming symmetric requests to their home segments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

open Tracks

namespace Homes

variable {J : Fin t → List (State V)} {F : Fin t → Finset (State V)}

theorem reroute (light : PhysicalLight f R b 3 z B)
    (parts : Segments f R A b n J F) (linked : Linked f R A) (i : Fin t) :
    ∃ P : Linkage (inside f R) n, P.starts ⊆ F i ∧ P.ends ⊆ (F i).image mate ∧
      (crowded P J z).card ≤ B n := by
  have sh := parts.sheet.shrink ((parts.onPath i).trans (on_segment J i))
  have size : n ≤ ((F i).image mate).card := by
    rw [← sh.opposite.card_sites,same_sites,sh.card_sites]
    exact parts.size i
  have req := linked _ _ sh sh.opposite (parts.marks i)
    (by rw [same_sites]; exact parts.marks i) n (parts.size i) size
  exact light _ le_rfl (inside_display _ _) J parts.paths parts.safe _ _ sh req

theorem selected (parts : Segments f R A b n J F)
    (robust : Robust f R A d) (small : b < d)
    (e : Fin r ↪ Fin t) (i : Fin r) (size : k + r*z ≤ n)
    (P : Linkage (inside f R) n) (hs : P.starts ⊆ F (e i)) (ht : P.ends ⊆ (F (e i)).image mate)
    (few : ∀ j, i ≠ j → e j ∉ crowded P J z) :
    ∃ T ⊆ (J (e i)).toFinset, Entry f R b 8 T ∧
        Joins (exterior (inside f R) (forward (J ∘ e))) T (T.image mate) k := by
  have light (j) (ne : i ≠ j) : j ∉ crowded P (J ∘ e) z := fun h ↦
    few j ne (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  obtain ⟨g,avoid⟩ := spare P (J ∘ e) i light size
  have home := parts.onPath (e i)
  have anc := marked_anchors robust small (parts.marks (e i)) hs ht
  obtain ⟨l,r'⟩ := pick_ends P g
  apply trimRequest f R b k _ _ (parts.sheet.shrink (forward_select _ e))
    (on_segment (J ∘ e) i) (pick P g) (l.trans (hs.trans home))
    (r'.trans (ht.trans (image_mono _ home))) (anc.pick g)
  · exact fun a _ hx ↦ home_only (fun j ne ↦ avoid j ne a) hx rfl
  exact fun a _ hx ↦ home_only (fun j ne ↦ avoid j ne a) hx rfl

end Homes

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Exposing a vertex by alternating between two matchings

Remove the current pair and follow the partner's other pair if
one exists. The recursive bound counts the requested vertex even
if the alternating path ends immediately outside the first set.
This pays for at most one new vertex over the whole exchange.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A B : Finset U} {x : U}

private theorem partner (ir : ∀ x, ¬ E x x) (p : Pairs E A) (hx : x ∈ A) :
    ∃ y ∈ A, x ≠ y ∧ Pairs E {x, y} ∧ Pairs E (A \ {x, y}) := by
  obtain ⟨f, pair⟩ := p
  obtain ⟨hy, e, inv⟩ := pair x hx
  have rev := (pair _ hy).2.1
  rw [inv] at rev
  refine ⟨f x, hy, fun h ↦ ir x ((congrArg (E x) h.symm).mp e), Pairs.edge e rev, f, ?_⟩
  intro z hz
  obtain ⟨m, out⟩ := mem_sdiff.mp hz
  obtain ⟨next, step, back⟩ := pair _ m
  refine ⟨mem_sdiff.mpr ⟨next, ?_⟩, step, back⟩
  intro h
  apply out
  rcases mem_insert.mp h with a | b
  · exact mem_insert_of_mem (mem_singleton.mpr (back.symm.trans (congrArg f a)))
  exact mem_insert.mpr (.inl (back.symm.trans ((congrArg f (mem_singleton.mp b)).trans inv)))

private theorem expose (ir : ∀ x, ¬ E x x) (p : Pairs E A) (q : Pairs E B) (miss : x ∉ B) :
    ∃ Z : Finset U, Pairs E Z ∧ x ∉ Z ∧ A ∩ B ⊆ Z ∧ Z ⊆ A ∪ B ∧
      (insert x Z \ A).card ≤ 1 := by
  induction A using Finset.strongInductionOn generalizing B x with
  | _ A ih =>
    by_cases hx : x ∈ A
    · obtain ⟨y, hy, ne, _, rem⟩ := partner ir p hx
      by_cases m : y ∈ B
      · obtain ⟨z, hz, _, edge, rest⟩ := partner ir q m
        have smaller : A \ {x, y} ⊂ A :=
          sdiff_ssubset (insert_subset hx (singleton_subset_iff.mpr hy)) (insert_nonempty ..)
        obtain ⟨W, pw, free, incl, sub, count⟩ :=
          ih _ smaller rem rest (show z ∉ B \ {y, z} by simp)
        have outside : y ∉ W := fun h ↦ by simpa using sub h
        have dis : Disjoint W {y, z} := by simp [outside, free]
        refine ⟨W ∪ {y, z}, pw.join edge dis, ?_, ?_, ?_, ?_⟩
        · have xw : x ∉ W := fun h ↦ by simpa [miss] using sub h
          have diff : x ≠ z := fun e ↦ miss (e.symm ▸ hz)
          simp [xw, ne, diff]
        · intro v hv
          by_cases h : v ∈ ({y, z} : Finset U)
          · exact mem_union_right _ h
          apply mem_union_left _ (incl ?_)
          simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton] at hv h ⊢
          grind
        · intro v hv
          simp only [subset_iff, mem_union, mem_sdiff, mem_insert, mem_singleton] at sub hv ⊢
          grind
        apply le_trans (card_le_card ?_) count
        intro v hv
        simp only [mem_sdiff, mem_insert, mem_union, mem_singleton] at hv ⊢
        grind
      refine ⟨A \ {x, y}, rem, by simp, ?_, sdiff_subset.trans subset_union_left, ?_⟩
      · intro v hv
        simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton] at hv ⊢
        grind
      rw [sdiff_eq_empty_iff_subset.mpr (insert_subset hx sdiff_subset)]
      simp
    refine ⟨A, p, hx, inter_subset_left, subset_union_left, ?_⟩
    have sub : insert x A \ A ⊆ {x} := by
      intro v hv
      obtain ⟨m, n⟩ := mem_sdiff.mp hv
      exact mem_singleton.mpr ((mem_insert.mp m).resolve_right n)
    exact (card_le_card sub).trans_eq (card_singleton _)

theorem exchangeHole (ir : ∀ x, ¬ E x x) (p : Pairs E A) (q : Pairs E B)
    {x : U} (hx : x ∈ A) (miss : x ∉ B) :
    ∃ Z : Finset U, Pairs E Z ∧ x ∉ Z ∧ A ∩ B ⊆ Z ∧ Z ⊆ A ∪ B ∧ (Z \ A).card ≤ 1 := by
  obtain ⟨Z, pair, out, incl, sub, count⟩ := expose ir p q miss
  have eq : insert x Z \ A = Z \ A := by
    ext v
    by_cases h : v = x <;> simp [h, hx]
  rw [eq] at count
  exact ⟨Z, pair, out, incl, sub, count⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Interpolating between two matched sets

An exchange can expose any still covered vertex belonging only to
the first set. Earlier holes in that difference stay exposed since
an exchange adds vertices only from the second set.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A B : Finset U}

theorem balancePairs (ir : ∀ x, ¬ E x x) (p : Pairs E A) (q : Pairs E B) (k : ℕ) :
    ∃ Z : Finset U, Pairs E Z ∧ A ∩ B ⊆ Z ∧ Z ⊆ A ∪ B ∧ (Z \ A).card ≤ k ∧
      min k (A \ B).card ≤ ((A \ B) \ Z).card := by
  induction k with
  | zero => exact ⟨A, p, inter_subset_left, subset_union_left, by simp⟩
  | succ k ih =>
    obtain ⟨W, pw, incl, sub, cost, holes⟩ := ih
    by_cases done : min (k+1) (A \ B).card ≤ ((A \ B) \ W).card
    · exact ⟨W, pw, incl, sub, cost.trans (Nat.le_succ _), done⟩
    have few : ((A \ B) \ W).card < (A \ B).card := by omega
    obtain ⟨x, hx, out⟩ := exists_mem_notMem_of_card_lt_card few
    have covered : x ∈ W := by_contra fun h ↦ out (mem_sdiff.mpr ⟨hx, h⟩)
    obtain ⟨Z, pz, missing, keep, inside, extra⟩ :=
      exchangeHole ir pw q covered (mem_sdiff.mp hx).2
    refine ⟨Z, pz, fun y hy ↦ keep (mem_inter.mpr ⟨incl hy, (mem_inter.mp hy).2⟩),
      inside.trans (union_subset sub subset_union_right), ?_, ?_⟩
    · have bound : Z \ A ⊆ (W \ A) ∪ (Z \ W) := by
        intro y hy
        obtain ⟨m, n⟩ := mem_sdiff.mp hy
        by_cases h : y ∈ W
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h, n⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨m, h⟩)
      exact (card_le_card bound).trans ((card_union_le _ _).trans (add_le_add cost extra))
    have strict : (A \ B) \ W ⊂ (A \ B) \ Z := by
      refine ⟨?_, fun le ↦ out (le (mem_sdiff.mpr ⟨hx, missing⟩))⟩
      intro y hy
      obtain ⟨m, n⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨m, fun h ↦ (mem_sdiff.mp m).2 ((mem_union.mp (inside h)).resolve_left n)⟩
    have := card_lt_card strict
    omega

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Interpolating matchings with two prescribed sets of holes

Each matching misses one set of terminals and up to p defects.
Exchange n+p vertices so that even if p of the new holes are
defects, at least n terminals of the second set are exposed.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.BalancePorts

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {M N A B X Y : Finset U} {n p : ℕ}

private theorem cover_count [DecidableEq U] {S T R : Finset U} (sub : S ⊆ T ∪ R) :
    S.card ≤ T.card + R.card := (card_le_card sub).trans (card_union_le ..)

theorem interpolate (ir : ∀ x, ¬ E x x) (first : Pairs E M) (second : Pairs E N)
    (left : ∀ x, x ∉ M ↔ x ∈ A ∨ x ∈ X) (right : ∀ x, x ∉ N ↔ x ∈ B ∨ x ∈ Y)
    (dis : Disjoint A B) (a : 2*(n+p) ≤ A.card) (b : 2*(n+p) ≤ B.card)
    (hx : X.card ≤ p) (hy : Y.card ≤ p) :
    ∃ Z : Finset U, Pairs E Z ∧ n ≤ (A \ Z).card ∧ n ≤ (B \ Z).card ∧
      ∀ x, x ∉ Z → x ∉ A → x ∉ B → x ∈ X ∨ x ∈ Y := by
  have many : n+p ≤ (M \ N).card := by
    have sub : B ⊆ (M \ N) ∪ X := by
      intro x xb
      by_cases xm : x ∈ M
      · exact mem_union_left _ (mem_sdiff.mpr ⟨xm, (right x).mpr (.inl xb)⟩)
      exact mem_union_right _ (((left x).mp xm).resolve_left fun xa ↦ disjoint_left.mp dis xa xb)
    have := cover_count sub
    omega
  obtain ⟨Z, pairs, keep, _, gained, lost⟩ := balancePairs ir first second (n+p)
  rw [min_eq_left many] at lost
  refine ⟨Z, pairs, ?_, ?_, ?_⟩
  · have sub : A ⊆ (A \ Z) ∪ (Z \ M) := by
      intro x xa
      by_cases xz : x ∈ Z
      · exact mem_union_right _ (mem_sdiff.mpr ⟨xz, (left x).mpr (.inl xa)⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨xa, xz⟩)
    have := cover_count sub
    omega
  · have sub : (M \ N) \ Z ⊆ (B \ Z) ∪ Y := by
      intro x h
      obtain ⟨m, out⟩ := mem_sdiff.mp h
      rcases (right x).mp (mem_sdiff.mp m).2 with good | bad
      · exact mem_union_left _ (mem_sdiff.mpr ⟨good, out⟩)
      exact mem_union_right _ bad
    have := cover_count sub
    omega
  intro x miss xa xb
  by_cases m : x ∈ M
  · have out : x ∉ N := fun t ↦ miss (keep (mem_inter.mpr ⟨m, t⟩))
    exact Or.inr (((right x).mp out).resolve_left xb)
  exact Or.inl (((left x).mp m).resolve_left xa)

end GroupOptimization.DeltaModularIP.Shared.Flow.BalancePorts

/-! # Combining port matchings for two disjoint requests

Round the two permutation covers separately. Interpolate between
their matchings, then trace the resulting matching with both groups
of exposed terminals. Only the original two defect budgets are needed.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset BalancePorts
open scoped Classical

theorem balancePorts (p n : ℕ) : ∃ k : ℕ, ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) (D : Digraph (State V)), Displays f D →
    (lift (Set.range f)).Pack univ p → ∀ A B : Finset (State V), Disjoint A B →
    Sheet (A ∪ B) → Joins D A (A.image mate) k → Joins D B (B.image mate) k →
    ∃ S ⊆ A ∪ B, n ≤ (S ∩ A).card ∧ n ≤ (S ∩ B).card ∧ Routes D S (2*p) := by
  refine ⟨2*(n+p), ?_⟩
  intro V I _ f D h pack A B dis sheet left right
  obtain ⟨C, ca, nc, _, pc⟩ := loose_permutation h left
  obtain ⟨F, fb, nf, _, pf⟩ := loose_permutation h right
  obtain ⟨X, _, hx, first⟩ := portRounding f D h p pack _ pc
  obtain ⟨Y, _, hy, second⟩ := portRounding f D h p pack _ pf
  have sep := separate (dis.mono ca fb)
  have csize := nc.trans_eq (port_size C).symm
  have fsize := nf.trans_eq (port_size F).symm
  obtain ⟨Z, pairs, manyC, manyF, rest⟩ := interpolate (no_loop h) first second
    (missing C X) (missing F Y) sep csize fsize hx hy
  have sameC : n ≤ (C.image mate \ Z).card := by
    convert manyC using 1
    congr 3
    exact Subsingleton.elim ..
  have sameF : n ≤ (F.image mate \ Z).card := by
    convert manyF using 1
    congr 3
    exact Subsingleton.elim ..
  have sub : C ∪ F ⊆ A ∪ B := union_subset_union ca fb
  have small : Sheet (C ∪ F) := fun _ m k ↦ sheet _ (sub m) (sub k)
  let S := (C ∪ F).filter fun x ↦ mate x ∉ Z
  refine ⟨S, (filter_subset ..).trans sub, ?_, ?_, BalancePorts.trace h small pairs hx hy rest⟩
  · exact (source_size (T := C ∪ F) subset_union_left sameC).trans
      (card_le_card (inter_subset_inter_left ca))
  exact (source_size (T := C ∪ F) subset_union_right sameF).trans
    (card_le_card (inter_subset_inter_left fb))

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Exterior port matching from two symmetric requests

Request enough terminals on both sides to absorb the entire defect
budget on either side. The regular paths then give disjoint physical
sets connecting a matched pair of ports each.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset MatchExterior
open scoped Classical

theorem matchExterior :
    open Matrix in
    open DirectedPaths in
    ∀ p n : ℕ, ∃ q : ℕ, ∀ {V I : Type} [Fintype V] (f : I → Dart V),
      (lift (Set.range f)).Pack univ p → ∀ {w : ℕ} (W : Set V) (τ : Terminals V w),
      Separated τ → ∀ D, Displays f D → External W τ D → Switches D τ q →
        ∃ m, ∃ M : Ports m w, (∀ d, n ≤ (sideEnds M d).card) ∧ ∃ X, OutsidePairs f W τ M X := by
  intro p n
  obtain ⟨q, balanced⟩ := balancePorts p (n + 2*p)
  refine ⟨q, ?_⟩
  intro V I _ f pack w W τ sep D showD ext switches
  obtain ⟨dis, sheet⟩ := pools sep
  obtain ⟨S, sub, left, right, m, P, cost, reg, apart⟩ :=
    balanced f D showD pack _ _ dis sheet (switches false) (switches true)
  obtain ⟨M, mem, ends⟩ := labels reg apart sub
  refine ⟨m, M, ?_, fun i ↦ used (P i), ?_, ?_, ?_⟩
  · intro d
    exact MatchExterior.count sep M mem cost d (by cases d; exact left; exact right)
  · exact fun _ _ ne ↦ Finset.disjoint_coe.mpr (apart ne)
  · intro i
    obtain ⟨ne, start, finish⟩ := ends i
    rw [start, finish]
    exact path_connect showD (reg i).1 ne
  intro i v hv hw
  obtain ⟨ne, start, finish⟩ := ends i
  rcases ends_only sep ext (reg i).1 ne hv hw with h | h
  · exact ⟨false, h.trans (congrArg Prod.fst start.symm)⟩
  refine ⟨true, ?_⟩
  rw [← finish] at h
  exact h

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Strong regions that need many vertices to clear

If two regions are disjoint and the first contains a live set, the
second has a smaller packing limit. Hence all strong regions requiring
more than the preceding clearing bound meet each other.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Feedback

open Finset Packing BrambleWall
open scoped Classical

variable {V : Type} {D : Digraph V} {R A : Finset V} {a b t : ℕ}

def Bound (D : Digraph V) (a b : ℕ) : Prop :=
  ∀ R : Finset V, Limit (fun S ↦ S ⊆ R ∧ Live D S) a → Clears D R b

theorem beside (prev : Bound D a b) (lim : Limit (fun S ↦ S ⊆ R ∧ Live D S) (a+1))
    (ha : A ⊆ R) (live : Live D A) (T : Finset V) (sub : T ⊆ R) (sep : Disjoint A T) :
    Clears D T b := by
  apply prev
  intro n f hf
  exact lim.beside ⟨ha, live⟩ n f fun i ↦
    ⟨⟨(hf i).1.trans sub, (hf i).2⟩, sep.mono_right (hf i).1⟩

variable [Fintype V] [DecidableEq V]

theorem deletion (prev : Bound D a b) (lim : Limit (fun S ↦ S ⊆ R ∧ Live D S) (a+1))
    (avoid : ∀ B, SimpleIsIntersectingBramble D B → ¬ SimpleHittingNumberGe B t) :
    ∃ X : Finset V, X.card ≤ t ∧ ∀ S ⊆ R \ X, SimpleIsStronglyConnectedSet D S → Clears D S b := by
  let B := univ.filter fun S : Finset V ↦
    S ⊆ R ∧ SimpleIsStronglyConnectedSet D S ∧ ¬ Clears D S b
  have bramble : SimpleIsIntersectingBramble D B := by
    refine ⟨fun S hs ↦ (mem_filter.mp hs).2.2.1, ?_⟩
    intro S hs T ht
    obtain ⟨subS, _, failS⟩ := (mem_filter.mp hs).2
    obtain ⟨subT, _, failT⟩ := (mem_filter.mp ht).2
    by_contra empty
    have sep : Disjoint S T := by
      exact disjoint_left.mpr fun x hx hy ↦ empty ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩
    apply failS
    refine ⟨∅, by simp, fun A ha live _ ↦ ?_⟩
    exact failT (beside prev lim (ha.trans subS) live T subT (sep.mono_left ha))
  by_contra none
  apply avoid B bramble
  intro X hit
  by_contra! small
  apply none
  refine ⟨X, small.le, fun S hs strong ↦ ?_⟩
  obtain ⟨sub, free⟩ := subset_sdiff.mp hs
  by_contra fail
  have mem : S ∈ B := mem_filter.mpr ⟨mem_univ _, sub, strong, fail⟩
  exact (hit S mem).ne_empty (disjoint_iff_inter_eq_empty.mp free)

end GroupOptimization.DeltaModularIP.Shared.Flow.Feedback

/-! # Clearing the remaining components

Choose one surviving live core and extend it to a maximal strong set.
The bramble deletion makes this set cheap to clear. The region outside
the core has smaller packing limit. Each surviving live set has a strong
core covered by one of the two transversals.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Feedback

open Finset Packing BrambleWall

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Digraph V} {R A : Finset V} {a b t : ℕ}

private theorem component (ha : A ⊆ R) (strong : SimpleIsStronglyConnectedSet D A) :
    ∃ S ⊆ R, SimpleIsStronglyConnectedSet D S ∧ A ⊆ S ∧
      ∀ T ⊆ R, SimpleIsStronglyConnectedSet D T → T ⊆ S ∨ Disjoint S T := by
  have inside (T : Finset V) : Disjoint T (univ \ R) ↔ T ⊆ R := by
    constructor
    · intro h x hx
      by_contra out
      exact disjoint_left.mp h hx (mem_sdiff.mpr ⟨mem_univ _, out⟩)
    exact fun sub ↦ disjoint_sdiff.mono_left sub
  obtain ⟨S, hs, free, sub, maxS⟩ := maximal_strong strong_union strong ((inside A).mpr ha)
  exact ⟨S, (inside S).mp free, hs, sub, fun T ht st ↦ maxS T st ((inside T).mpr ht)⟩

theorem step (prev : Bound D a b)
    (avoid : ∀ B, SimpleIsIntersectingBramble D B → ¬ SimpleHittingNumberGe B t) :
    Bound D (a+1) (t + (b + b)) := by
  intro R lim
  obtain ⟨X, hx, cheap⟩ := deletion prev lim avoid
  by_cases done : ∀ S ⊆ R, Live D S → ¬ Disjoint S X
  · exact ⟨X, by omega, done⟩
  simp only [not_forall, not_not] at done
  obtain ⟨U, hu, live, free⟩ := done
  obtain ⟨A, sub, alive, strong⟩ := strong_core live
  have ha := sub.trans hu
  obtain ⟨S, hs, st, incl, maximal⟩ :=
    component (subset_sdiff.mpr ⟨ha, free.mono_left sub⟩) strong
  obtain ⟨Y, hy, hitY⟩ := cheap S hs st
  obtain ⟨Z, hz, hitZ⟩ := beside prev lim ha alive (R \ A) sdiff_subset disjoint_sdiff
  refine ⟨X ∪ (Y ∪ Z), ?_, ?_⟩
  · exact (card_union_le _ _).trans (add_le_add hx ((card_union_le _ _).trans (add_le_add hy hz)))
  intro W hw lw miss
  obtain ⟨T, ht, lt, stT⟩ := strong_core lw
  obtain ⟨dx, rest⟩ := disjoint_union_right.mp (miss.mono_left ht)
  obtain ⟨dy, dz⟩ := disjoint_union_right.mp rest
  rcases maximal T (subset_sdiff.mpr ⟨ht.trans hw, dx⟩) stT with h | h
  · exact hitY T h lt dy
  exact hitZ T (subset_sdiff.mpr ⟨ht.trans hw, (h.mono_left incl).symm⟩) lt dz

theorem bounded (t a : ℕ) :
    ∃ b : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
      (∀ B, SimpleIsIntersectingBramble D B → ¬ SimpleHittingNumberGe B t) → Bound D a b := by
  induction a with
  | zero =>
    refine ⟨0, ?_⟩
    intro V _ _ D _ R lim
    refine ⟨∅, by simp, fun S hs live _ ↦ ?_⟩
    have := lim 1 (fun _ ↦ S) (fun _ ↦ ⟨hs, live⟩)
      (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim)
    omega
  | succ a ih =>
    obtain ⟨b, prev⟩ := ih
    exact ⟨t + (b + b), fun D avoid ↦ step (prev D avoid) avoid⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Feedback

/-! # A bounded feedback vertex set from a directed packing limit

Keep only the arcs within the specified region. A large bramble would
force a subdivided wall with too many disjoint live rings. Thus a single
bramble threshold works throughout the clearing induction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Packing BrambleWall

theorem directedFeedback :
    open Matrix in
    open scoped Classical in
    ∀ a : ℕ, ∃ k : ℕ, ∀ {V : Type} [Fintype V] (D : Digraph V) (R : Finset V),
      Limit (fun S ↦ S ⊆ R ∧ Live D S) a → Clears D R k := by
  classical
  intro a
  obtain ⟨h, _, _, wall⟩ := Elementary.unrooted.{0}
  obtain ⟨b, bound⟩ := Feedback.bounded (Elementary.tower h (a+2)) a
  refine ⟨b, ?_⟩
  intro V _ D R lim
  let E : Digraph V := ⟨fun x y ↦ x ∈ R ∧ y ∈ R ∧ D.Adj x y⟩
  have live (S : Finset V) : Live E S ↔ S ⊆ R ∧ Live D S := by
    constructor
    · intro hs
      refine ⟨?_, hs.1, ?_⟩
      · intro x hx
        obtain ⟨_, _, e⟩ := hs.2 x hx
        exact e.1
      intro x hx
      obtain ⟨y, hy, e⟩ := hs.2 x hx
      exact ⟨y, hy, e.2.2⟩
    rintro ⟨sub, hs, step⟩
    refine ⟨hs, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, e⟩ := step x hx
    exact ⟨y, hy, sub hx, sub hy, e⟩
  have avoid : ∀ B, SimpleIsIntersectingBramble E B →
      ¬ SimpleHittingNumberGe B (Elementary.tower h (a+2)) := by
    intro B bramble hit
    obtain ⟨W⟩ := wall (a+2) (by omega) V E B bramble hit
    obtain ⟨g, hg, disj⟩ := wallRings (by omega) W
    have := lim _ g (fun i ↦ (live _).mp (hg i)) disj
    omega
  have small : Limit (fun S ↦ S ⊆ R ∧ Live E S) a :=
    fun n f hf ↦ lim n f fun i ↦ (live _).mp (hf i).2
  obtain ⟨X, hx, hits⟩ := bound E avoid R small
  exact ⟨X, hx, fun S hs ls ↦ hits S hs ((live S).mpr ⟨hs, ls⟩)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # A private circuit on surviving coordinates is an original circuit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain Gain.RaiseSheet

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}

theorem read_pad {R : Type} [AddCommMonoid R] (x : Fin F.card → R) :
    pad F x ∘ F.orderEmbOfFin rfl = x := funext (at_col x)

theorem pad_reading (P : Matrix (Fin r) (Fin N) ℤ) (x : Fin F.card → ℤ) :
    P *ᵥ pad F x = restrictCols F P *ᵥ x := by
  rw [← restrict_int P (off x),read_pad]

theorem pad_circuit {x : Fin F.card → ℤ} (hc : Circuit (null (restrictCols F M)) x) :
    Circuit (null M) (pad F x) := by
  have mem : M *ᵥ pad F x = 0 := by
    rw [pad_reading]
    exact mem_null.mp hc.elementary.mem
  refine ⟨⟨?_,mem_null.mpr mem,?_⟩,?_⟩
  · intro e
    have zero := realVec_eq_zero.mp e
    apply hc.elementary.ne
    exact realVec_eq_zero.mpr (by rw [← read_pad x,zero]; rfl)
  · intro y hy ny sub
    rw [support_realVec] at sub ⊢
    let f := F.orderEmbOfFin rfl
    have hF : On F y := by
      intro i hi
      by_contra ne
      exact sub (show i ∈ Function.support y from ne) (off x i hi)
    have nonzero : y ∘ f ≠ 0 := by
      intro z
      apply ny
      rw [← restore hF]
      exact (congrArg (pad F) z).trans (map_zero _)
    have ker : y ∘ f ∈ null (restrictCols F M) := (restrict_real M hF).trans hy
    have incl : Function.support (y ∘ f) ⊆ Function.support (realVec x) := by
      rw [support_realVec]
      intro j hj
      exact fun eq ↦ sub (show f j ∈ Function.support y from hj) ((at_col x j).trans eq)
    have eq := hc.elementary.minimal _ ker nonzero incl
    rw [support_realVec] at eq
    refine Set.Subset.antisymm sub ?_
    intro i hi
    have inF : i ∈ F := by by_contra miss; exact hi (off x _ miss)
    obtain ⟨j,rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact inF
    exact show j ∈ Function.support (y ∘ f) by
      rw [eq]
      exact fun h ↦ hi ((at_col x j).trans h)
  apply Nat.eq_one_of_dvd_one
  rw [← hc.primitive]
  apply Finset.dvd_gcd
  intro j _
  have d := Finset.gcd_dvd (s := univ) (f := fun i ↦ (pad F x i).natAbs)
    (mem_univ (F.orderEmbOfFin rfl j))
  rwa [at_col x] at d

theorem SmallExports.restrict (h : SmallExports M P) (F : Finset (Fin N)) :
    SmallExports (restrictCols F M) (restrictCols F P) := by
  intro z hz
  rw [← pad_reading]
  exact h _ (pad_circuit hz)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-!
# Pinning the one switched center functional

Small exports persist on zero pins. Once the switched row sum
vanishes on the remaining private kernel all its circuit exports
are directed. The regularity argument can then use any basis on
the remaining columns.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain Gain.RaiseSheet

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}

theorem pin_export (joint : (
    ∀ {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ),
      M.IsTotallyUnimodular → TUExports M P → rho (rowSpace M ⊔ rowSpace P) ≤ 1)) :
    ∀ {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (k : ℕ),
      M.IsTotallyUnimodular → SmallExports M P →
      M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
      ∀ η : Fin r → ℤ, Signs η →
      (∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → M *ᵥ x = 0 → η ⬝ᵥ (P *ᵥ x) ≤ (k : ℤ)) →
        ∃ S : Finset (Fin N), S.card ≤ 2*k ∧
          rho (rowSpace (Gain.restrictCols (univ \ S) M) ⊔
            rowSpace (Gain.restrictCols (univ \ S) P)) ≤ 1 := by
  intro N h r M P k tu size top bot η signs bound
  obtain ⟨S,small,kill⟩ := pinFunctional M (η ᵥ* P) k tu top
    (by rw [← dotProduct_mulVec,bot,dotProduct_zero])
    (by intro x box ker; rw [← dotProduct_mulVec]; exact bound x box ker)
  let F := (univ : Finset (Fin N)) \ S
  refine ⟨S,small,joint _ _ (tu.submatrix _ _) (exportSigning _ _ (size.restrict F)
    ⟨η,signs,?_⟩)⟩
  intro z hz
  have ker := mem_null.mp hz.elementary.mem
  rw [← pad_reading,dotProduct_mulVec]
  exact kill (pad F z) ((pad_reading M z).trans ker)
    (fun i hi ↦ off z i fun mem ↦ (mem_sdiff.mp mem).2 hi)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Circuits with nonzero export survive merging

If two active copies carry the same label, moving one entry onto
the other preserves both readings while strictly reducing support.
A nonzero export precludes that case. The remaining active labels
are distinct, so smaller real kernel directions lift back and the
primitive divisor is unchanged.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.WingCopies

open Finset Matrix Circuits
open scoped Classical

variable {N n h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {π : Fin n → Fin N} {z : Fin n → ℤ}

theorem active_injective (circ : Circuit (null (M.submatrix id π)) z)
    (ne : P.submatrix id π *ᵥ z ≠ 0) : Set.InjOn π (Function.support z) := by
  intro i hi j hj eq
  by_contra diff
  let w := z - Pi.single i (z i) + Pi.single j (z i)
  have same {k} (A : Matrix (Fin k) (Fin N) ℤ) :
      A.submatrix id π *ᵥ w = A.submatrix id π *ᵥ z := by
    have col : (A.submatrix id π).col i = (A.submatrix id π).col j := congrArg A.col eq
    unfold w
    rw [mulVec_add, mulVec_sub, mulVec_single, mulVec_single, col, sub_add_cancel]
  have nz : w ≠ 0 := fun zero ↦ ne (by rw [← same P, zero, mulVec_zero])
  have inKer := (same M).trans (mem_null.mp circ.elementary.mem)
  have sub : Function.support (realVec w) ⊆ Function.support (realVec z) := by
    rw [support_realVec, support_realVec]
    intro k hk
    by_contra absent
    have ki : k ≠ i := fun e ↦ absent (e.symm ▸ hi)
    have kj : k ≠ j := fun e ↦ absent (e.symm ▸ hj)
    have zero : z k = 0 := by_contra absent
    exact hk (by simp [w, Pi.single_eq_of_ne ki, Pi.single_eq_of_ne kj, zero])
  have supp := circ.elementary.minimal _ (mem_null.mpr inKer) (realVec_eq_zero.not.mpr nz) sub
  rw [support_realVec, support_realVec] at supp
  have active : w i ≠ 0 := supp.symm.subset hi
  exact active (by simp [w, Pi.single_eq_of_ne diff])

private theorem restore (inj : Set.InjOn π (Function.support z))
    {y : Fin N → ℝ} (sub : Function.support y ⊆ Function.support (merge π z)) :
    merge π (fun i ↦ if z i = 0 then 0 else y (π i)) = y := by
  funext j
  by_cases hj : y j = 0
  · rw [hj]
    apply sum_eq_zero
    intro i _
    by_cases eq : π i = j <;> simp [eq, hj]
  obtain ⟨i, rfl, hi⟩ := source (sub hj)
  unfold merge
  rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
  · exact ite_eq_right hi
  intro k _ ne
  by_cases hk : z k = 0
  · simp [hk]
  exact ite_eq_right (fun eq ↦ ne (inj hk hi eq))

theorem circuit (circ : Circuit (null (M.submatrix id π)) z)
    (ne : P.submatrix id π *ᵥ z ≠ 0) : Circuit (null M) (merge π z) := by
  have inj := active_injective circ ne
  have ker := mem_null.mp circ.elementary.mem
  rw [reading] at ker ne
  refine ⟨⟨realVec_eq_zero.not.mpr (fun hz ↦ ne (by rw [hz, mulVec_zero])),
    mem_null.mpr ker, ?_⟩, ?_⟩
  · intro y hy ny sub
    rw [support_realVec] at sub ⊢
    let w (i) := if z i = 0 then 0 else y (π i)
    have eq : merge π w = y := restore inj sub
    have nw : w ≠ 0 := by
      intro zero
      apply ny
      rw [← eq, zero]
      ext
      simp [merge]
    have valid : w ∈ null (M.submatrix id π) := by
      change (M.map (Int.castRingHom ℝ)).submatrix id π *ᵥ w = 0
      rw [reading, eq]
      exact hy
    have incl : Function.support w ⊆ Function.support (realVec z) := by
      rw [support_realVec]
      exact fun i hi hz ↦ hi (by simp [w, hz])
    have same := circ.elementary.minimal _ valid nw incl
    rw [support_realVec] at same
    refine Set.Subset.antisymm sub ?_
    intro j hj
    obtain ⟨i, rfl, hi⟩ := source hj
    have hn : w i ≠ 0 := same.symm.subset hi
    simpa [w, hi] using hn
  apply Nat.eq_one_of_dvd_one
  rw [← circ.primitive]
  apply Finset.dvd_gcd
  intro i _
  by_cases hi : z i = 0
  · simp [hi]
  have d := gcd_dvd (s := univ) (f := fun j ↦ (merge π z j).natAbs) (mem_univ (π i))
  rwa [at_copy inj hi] at d

end GroupOptimization.DeltaModularIP.Shared.Flow.WingCopies

/-! # Arbitrary column copies preserve the wing representation

Keep the sites, polarity and links, pulling ownership back along the
column map. A copied circuit with zero export meets every export
condition directly. Otherwise it descends to an original circuit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix WingCopies
open scoped Classical

theorem Wings.copies {N n h r : ℕ} {I : Type} {M : Matrix (Fin h) (Fin N) ℤ}
    {P : Matrix (Fin r) (Fin N) ℤ} (D : Wings I M P) (π : Fin n → Fin N) :
    ∃ E : Wings I (M.submatrix id π) (P.submatrix id π), E.links = D.links := by
  refine ⟨{
    owner := D.owner ∘ π
    sites := D.sites
    polarity := D.polarity
    links := D.links
    tu := D.tu.submatrix _ _
    privateRows := ?_
    arity := D.arity
    signs := D.signs
    exports := ?_ }, rfl⟩
  · intro x ker b
    rw [reading] at ker
    rw [reading, portion_merge]
    exact D.privateRows _ ker b
  intro b z circ owned
  by_cases zero : P.submatrix id π *ᵥ z = 0
  · simp [zero, OnSites, Allowed, mass]
  have source := circuit circ zero
  rw [reading]
  exact D.exports b _ source (part owned)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Fundamental circuits of an integral pivot

Eliminating one nonpivot column against a unimodular pivot gives an
integral kernel vector. A conformal circuit through its unit coordinate
agrees there, so the difference is supported on the independent pivot.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Export

open Matrix Finset Circuits
open TrimodularIP.Toolkit (null_iff)

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {I : Fin h → Fin N}

private def scatter (I : Fin h → Fin N) (v : Fin h → ℤ) : Fin N → ℤ :=
  ∑ i, Pi.single (I i) (v i)

private theorem scatter_zero (v : Fin h → ℤ) {j : Fin N} (hj : j ∉ Set.range I) :
    scatter I v j = 0 := by
  rw [scatter, Finset.sum_apply]
  exact sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (fun he ↦ hj ⟨i, he.symm⟩) _

private theorem mul_scatter (P : Matrix (Fin r) (Fin N) ℤ) (v : Fin h → ℤ) :
    P *ᵥ scatter I v = P.submatrix id I *ᵥ v := by
  rw [scatter, mulVec_sum]
  simp_rw [mulVec_single]
  funext i
  rw [Finset.sum_apply]
  rfl

private theorem supported_zero (hi : Function.Injective I) [Invertible (M.submatrix id I)]
    (x : Fin N → ℤ) (ker : M *ᵥ x = 0) (off : ∀ i, i ∉ Set.range I → x i = 0) :
    x = 0 := by
  have hx : scatter I (x ∘ I) = x := by
    funext j
    by_cases hj : j ∈ Set.range I
    · obtain ⟨i, rfl⟩ := hj
      rw [scatter, Finset.sum_apply, sum_eq_single i]
      · simp
      · exact fun b _ ne ↦ Pi.single_eq_of_ne (fun he ↦ ne (hi he.symm)) _
      · simp
    rw [scatter_zero _ hj, off j hj]
  have hz : x ∘ I = 0 := by
    have he := congrArg (fun y ↦ ⅟(M.submatrix id I) *ᵥ y) ker
    change ⅟(M.submatrix id I) *ᵥ M *ᵥ x = ⅟(M.submatrix id I) *ᵥ 0 at he
    rw [← hx, mul_scatter, mulVec_mulVec, invOf_mul_self, one_mulVec, mulVec_zero] at he
    exact he
  rw [← hx, hz]
  simp [scatter]

theorem fundamental (tu : M.IsTotallyUnimodular) (hi : Function.Injective I)
    [Invertible (M.submatrix id I)] {j : Fin N} (hj : j ∉ Set.range I)
    (P : Matrix (Fin r) (Fin N) ℤ) :
    ∃ z, Circuit (null M) z ∧
      P *ᵥ z = P.col j - (P.submatrix id I * ⅟(M.submatrix id I)) *ᵥ M.col j := by
  let v := ⅟(M.submatrix id I) *ᵥ M.col j
  let z := Pi.single j (1 : ℤ) - scatter I v
  have hz : z j = 1 := by simp [z, scatter_zero _ hj]
  have ker : M *ᵥ z = 0 := by
    unfold z
    rw [mulVec_sub, mulVec_single, mul_scatter]
    simp [v, mulVec_mulVec]
  obtain ⟨q, hq, hc, pos⟩ := Gain.positive_conformal_circuit tu ker
    (w := Pi.single j 1) (by simp [hz])
  have bounds := Gain.conformal_circuit_bounds tu hq hc
  have eq : q - z = 0 := by
    apply supported_zero (M := M) hi
    · rw [mulVec_sub, ker, null_iff.mp hq.elementary.mem, sub_self]
    intro i h
    have hb := bounds i
    by_cases e : i = j
    · subst i
      simp [hz] at pos hb ⊢
      omega
    have he : z i = 0 := by simp [z, e, scatter_zero _ h]
    simp [he] at hb ⊢
    omega
  refine ⟨z, sub_eq_zero.mp eq ▸ hq, ?_⟩
  simp [z, mulVec_sub, mulVec_single, mul_scatter, v, mulVec_mulVec]

end GroupOptimization.DeltaModularIP.Shared.Flow.Export

/-! # Full minors of the stacked matrix

Within each nonsingular minor select an invertible private block.
Its Schur complement consists of exports of fundamental circuits,
so its determinant and the private determinant both have magnitude
at most one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Export

open Matrix GroupConstrainedIP.MinorBounds

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}

private theorem pivot (f : Fin h ⊕ Fin r → Fin N)
    (hf : ((fromRows M P).submatrix id f).det ≠ 0) :
    ∃ (I : Fin h → Fin N) (J : Fin r → Fin N), (M.submatrix id I).det ≠ 0 ∧
      |((fromRows M P).submatrix id f).det| =
        |((fromRows M P).submatrix id (Sum.elim I J)).det| := by
  let A := (fromRows M P).submatrix id f
  let B := A.map (Int.castRingHom ℚ)
  let C := B.submatrix (Sum.inl : Fin h → Fin h ⊕ Fin r) id
  have nz : B.det ≠ 0 := by
    change (A.map fun z ↦ (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hf
  have hb : LinearIndependent ℚ B.row :=
    linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr nz))
  have hc : LinearIndependent ℚ Cᵀ.col := hb.comp Sum.inl Sum.inl_injective
  obtain ⟨k, hk⟩ := (independent_iff_square Cᵀ).mp hc
  rw [← transpose_submatrix, det_transpose] at hk
  have hi : Function.Injective k := by
    intro i j he
    by_contra hn
    exact hk (det_zero_of_column_eq hn (by simp [he]))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl k Sum.inl_injective hi
  let J := fun j ↦ f (σ (.inr j))
  have perm : A.submatrix (Equiv.refl _) σ =
      (fromRows M P).submatrix id (Sum.elim (f ∘ k) J) := by
    ext i (j | j)
    · simp [A, hσ]
    · rfl
  refine ⟨f ∘ k, J, ?_, ?_⟩
  · change ((M.submatrix id (f ∘ k)).map fun z ↦ (z : ℚ)).det ≠ 0 at hk
    rwa [← Int.cast_det, Int.cast_ne_zero] at hk
  rw [← perm, abs_det_submatrix_equiv_equiv]

theorem minors (tu : M.IsTotallyUnimodular) (exports : TUExports M P)
    (f : Fin h ⊕ Fin r → Fin N) :
    ((fromRows M P).submatrix id f).det.natAbs ≤ 1 := by
  by_cases hf : ((fromRows M P).submatrix id f).det = 0
  · simp [hf]
  obtain ⟨I, J, hI, he⟩ := pivot f hf
  have inj : Function.Injective (Sum.elim I J) := by
    intro i j eq
    by_contra hn
    have hz : ((fromRows M P).submatrix id (Sum.elim I J)).det = 0 :=
      det_zero_of_column_eq hn (by simp [eq])
    rw [hz, abs_zero, abs_eq_zero] at he
    exact hf he
  have hi : Function.Injective I := fun _ _ e ↦ Sum.inl.inj (inj e)
  have hj (j) : J j ∉ Set.range I := by
    rintro ⟨i, e⟩
    exact Sum.inl_ne_inr (inj (a₁ := .inl i) (a₂ := .inr j) e)
  have unit : IsUnit (M.submatrix id I).det := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    refine le_antisymm ?_ (Int.natAbs_pos.mpr hI)
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin h) id I
    rw [← hs]
    cases s <;> decide
  let _ : Invertible (M.submatrix id I) := invertibleOfIsUnitDet _ unit
  choose z circ exp using fun j ↦ fundamental tu hi (hj j) P
  let D := Matrix.of fun i j ↦ (P *ᵥ z j) i
  have hd : D.det.natAbs ≤ 1 := by
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype D).mp (exports z circ) (Fin r) id id
    rw [submatrix_id_id] at hs
    rw [← hs]
    cases s <;> decide
  have block : (fromRows M P).submatrix id (Sum.elim I J) =
      fromBlocks (M.submatrix id I) (M.submatrix id J)
        (P.submatrix id I) (P.submatrix id J) := by
    ext (i | i) (j | j) <;> rfl
  have res : P.submatrix id J - P.submatrix id I * ⅟(M.submatrix id I) *
      M.submatrix id J = D := by
    ext i j
    exact (congrFun (exp j) i).symm
  rw [block, det_fromBlocks₁₁, res] at he
  have eq := congrArg Int.natAbs he
  rw [Int.natAbs_abs, Int.natAbs_abs, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp unit,
    one_mul] at eq
  exact eq.trans_le hd

end GroupOptimization.DeltaModularIP.Shared.Flow.Export

/-! # Regularity from circuit exports

Keep independent private rows and complete them by public rows.
The private kernel is unchanged, and projecting the exports onto the
selected rows preserves total unimodularity. The full minor estimate
for this presentation bounds the cap of the joint row space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Matrix Circuits Cap Gain

private theorem select_exports {N h r t s : ℕ} {M : Matrix (Fin h) (Fin N) ℤ}
    {P : Matrix (Fin r) (Fin N) ℤ} {U : Matrix (Fin t) (Fin N) ℤ}
    (exports : TUExports M P) (eq : rowSpace U = rowSpace M) (f : Fin s → Fin r) :
    TUExports U (P.submatrix f id) := by
  have ker : null U = null M := by
    ext x
    exact ⟨fun h ↦ real_kernel_mono eq.ge h, fun h ↦ real_kernel_mono eq.le h⟩
  intro J inst z hz
  rw [ker] at hz
  exact (exports z hz).submatrix f id

theorem exportRegular :
    open Finset in
    open scoped Classical in
    ∀ {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ),
      M.IsTotallyUnimodular → TUExports M P → rho (rowSpace M ⊔ rowSpace P) ≤ 1 := by
  intro N h r M P tu exports
  obtain ⟨t, g, basis⟩ := exists_presentation_submatrix M
  let U := M.submatrix g id
  have add := Complement.correct U P basis.1
  let Q := Complement.extra U P
  have pres : Presents (stack U Q) (rowSpace M ⊔ rowSpace P) :=
    ⟨add.full, add.span.trans (congrArg (· ⊔ rowSpace P) basis.2)⟩
  have sub : TUExports U Q := by
    obtain ⟨f, hf⟩ := add.selected
    unfold Q
    rw [hf]
    exact select_exports exports basis.2 f
  apply rho_le_iff.mpr
  refine ⟨_, _, pres, fun I ↦ (Nat.div_le_self _ _).trans ?_⟩
  rw [magnitude, ← StackedBound.pivot_det]
  exact Export.minors (tu.submatrix g id) sub _

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Regularity after pinning a bounded signed row sum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem exportPin :
    open Circuits in
    ∀ {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (k : ℕ),
      M.IsTotallyUnimodular → SmallExports M P →
      M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
      ∀ η : Fin r → ℤ, Signs η →
      (∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → M *ᵥ x = 0 → η ⬝ᵥ (P *ᵥ x) ≤ (k : ℤ)) →
        ∃ S : Finset (Fin N), S.card ≤ 2*k ∧
          rho (rowSpace (Gain.restrictCols (univ \ S) M) ⊔
            rowSpace (Gain.restrictCols (univ \ S) P)) ≤ 1 := pin_export exportRegular

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # From a physical feedback bound to regularity after zero pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem wingReduction :
    open Circuits in
    SwitchPieces → WingSwitch := by
  intro pieces s c
  obtain ⟨k,hk⟩ := budgetReduction pieces s c
  refine ⟨18*c*(c+k),?_⟩
  intro N h r I _ M P D pack one bot lim
  obtain ⟨x,hx,detect⟩ := witnessWord M P D one
  obtain ⟨η,signs,bound⟩ := hk M P D pack one bot lim x hx
  refine ⟨η,signs,?_⟩
  intro y word
  have read : P *ᵥ y = ∑ i, D.value i y := by
    simp only [Wings.value,← mulVec_sum,portion_sum]
  rw [read,dotProduct_sum]
  push_cast
  calc
    _ ≤ ∑ i, 18 * (c : ℤ) * D.charge x η i :=
      sum_le_sum fun i _ ↦ D.charge_price x η one bot lim signs i (detect i η signs) y word
    _ = 18 * (c : ℤ) * ∑ i, D.charge x η i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (D.sum_charge x η one lim bound) (by positivity)

theorem pinWings :
    open Circuits in
    PhysicalFeedback → WingPin := by
  intro feedback s c
  obtain ⟨K,hK⟩ := wingReduction (switchReduction (feedbackReduction feedback)) s c
  refine ⟨2*K,?_⟩
  intro N h r I _ M P D pack one bot lim
  obtain ⟨η,signs,bound⟩ := hK M P D pack one bot lim
  exact exportPin M P K D.tu D.small one bot η signs (fun x box ker ↦ bound x ⟨box,ker⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # The two directed readings of a physical path

Use a Boolean to distinguish a path from the mates in reverse order.
Physical simplicity keeps the two readings vertex-disjoint, even
when the original path consists of just one state.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Readings

open DirectedPaths Finset
open scoped Classical

variable {I V : Type} {D : Digraph (State V)} {f : I → Dart V}
    {r n : ℕ} {L : Fin r → List (State V)}

def readPath (P : List (State V)) : Bool → List (State V)
  | false => P
  | true => P.reverse.map mate

private theorem on_site {x : State V} {P : List (State V)} {d : Bool}
    (h : x ∈ readPath P d) : x.1 ∈ used P := by
  apply List.mem_toFinset.mpr
  cases d with
  | false => exact List.mem_map.mpr ⟨x, h, rfl⟩
  | true =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨y, List.mem_reverse.mp hy, rfl⟩

private theorem no_both {P : List (State V)} (nd : (P.map Prod.fst).Nodup)
    {x} (hx : x ∈ P) (hm : x ∈ P.reverse.map mate) : False := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  exact mate_distinct y (List.inj_on_of_nodup_map nd hx (List.mem_reverse.mp hy) rfl)

private theorem separate (paths : PhysicalPaths D L) :
    Pairwise fun a b : Fin r × Bool ↦
      (readPath (L a.1) a.2).Disjoint (readPath (L b.1) b.2) := by
  rintro ⟨i, d⟩ ⟨j, c⟩ ne x hx hy
  by_cases eq : i = j
  · subst j
    have nd := (paths.1 i).2.2
    cases d <;> cases c
    · exact ne rfl
    · exact no_both nd hx hy
    · exact no_both nd hy hx
    · exact ne rfl
  exact disjoint_left.mp (paths.2 eq) (on_site hx) (on_site hy)

theorem linkage (display : Displays f D) (paths : PhysicalPaths D L) :
    ∃ n, ∃ (Q : Linkage D n) (e : (Fin r × Bool) ≃ Fin n),
      ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d := by
  have valid (a : Fin r × Bool) :
      ∃ p : DirPath D, p.verts = readPath (L a.1) a.2 := by
    obtain ⟨i, d⟩ := a
    obtain ⟨ne, chain, simple⟩ := paths.1 i
    have nd : (L i).Nodup := List.Nodup.of_map _ simple
    cases d with
    | false => exact ⟨⟨⟨_, ne, chain⟩, nd⟩, rfl⟩
    | true =>
      have inj : Function.Injective (mate (V := V)) :=
        Function.LeftInverse.injective (g := mate) mate_twice
      have flip : ((L i).reverse.map mate).IsChain D.Adj := by
        rw [List.isChain_map, List.isChain_reverse]
        exact chain.imp_of_mem_imp (fun _ _ _ _ h ↦ display.2 h)
      exact ⟨⟨⟨_, by simp [ne], flip⟩, List.Nodup.map inj (by simpa using nd)⟩, rfl⟩
  choose p hp using valid
  let e := Fintype.equivFin (Fin r × Bool)
  have dis : Pairwise fun i j ↦ (p (e.symm i)).verts.Disjoint (p (e.symm j)).verts := by
    intro i j ne
    rw [hp, hp]
    exact separate paths (e.symm.injective.ne ne)
  exact ⟨_, ⟨fun i ↦ p (e.symm i), dis⟩, e, fun i d ↦ by simpa using hp (e.symm (e (i, d)))⟩

theorem symmetric (display : Displays f D) {Q : Linkage D n} {e : (Fin r × Bool) ≃ Fin n}
    (eq : ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d) :
    Displays f Q.arcGraph := by
  constructor
  · rintro x y ⟨i, arc⟩
    exact display.1 (Clip.chain_iff.mp (Q.paths i).chain x y arc)
  rintro x y ⟨i, arc⟩
  obtain ⟨⟨j, d⟩, rfl⟩ := e.surjective i
  have flip : ((Q.paths (e (j, d))).verts.reverse.map mate).IsChain Q.arcGraph.Adj := by
    have chain := Clip.self_chain Q (e (j, !d))
    rw [eq] at chain ⊢
    cases d
    · exact chain
    simpa [readPath, Function.comp_def, mate_twice] using chain
  rw [List.isChain_map, List.isChain_reverse] at flip
  exact Clip.chain_iff.mp flip x y arc

end GroupOptimization.DeltaModularIP.Shared.Flow.Readings

/-! # Transfer the track bound to physical paths

An exceptional physical path accounts for at most two exceptional
readings, since each center is closed under taking mates. A physical
contact occurs in at least one reading, so a path with twice the
contact threshold has a heavy reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

namespace Readings

variable {I V : Type} {D : Digraph (State V)} {f : I → Dart V}
    {r m n b c : ℕ} {L : Fin r → List (State V)} {R : Finset V}
    {Q : Linkage D m} {e : (Fin r × Bool) ≃ Fin m}

theorem anchored (safe : SafePaths f R b c L)
    (eq : ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d) :
    Anchored f R b (2*c) Q := by
  intro X small T center
  let bad := univ.filter fun i ↦ ∃ x ∈ L i, x ∉ T
  have bound : bad.card ≤ c * X.card := safe X small T center
  have size : ((bad ×ˢ (univ : Finset Bool)).image e).card ≤ 2*c * X.card := by
    apply card_image_le.trans
    rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm bad.card, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ bound
  apply le_trans _ size
  apply card_le_card
  intro i hi
  obtain ⟨⟨j, d⟩, rfl⟩ := e.surjective i
  obtain ⟨_, x, hx, outside⟩ := mem_filter.mp hi
  rw [eq] at hx
  refine mem_image.mpr ⟨(j, d), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
    mem_univ _⟩, rfl⟩
  cases d with
  | false => exact ⟨x, hx, outside⟩
  | true =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, List.mem_reverse.mp hy, fun hit ↦ outside (center.stable y hit)⟩

private theorem contact {P A : List (State V)} (hit : ¬ Disjoint (used P) (used A)) :
    ∃ d, ∃ x ∈ P, x ∈ readPath A d := by
  obtain ⟨v, hv, ha⟩ := not_disjoint_iff.mp hit
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨y, hy, same⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  rcases mate_cases same.symm with rfl | rfl
  · exact ⟨false, x, hx, hy⟩
  exact ⟨true, _, hx, List.mem_map.mpr ⟨y, List.mem_reverse.mpr hy, rfl⟩⟩

private noncomputable def contacts {U : Type} {G : Digraph U}
    (P : Linkage G n) (Q : Linkage G m) (j : Fin m) :=
  univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts

private theorem mem_contacts {U : Type} {G : Digraph U}
    {P : Linkage G n} {Q : Linkage G m} {j : Fin m} {i : Fin n}
    (hit : ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts) : i ∈ contacts P Q j :=
  mem_filter.mpr ⟨mem_univ _, hit⟩

theorem count (P : Linkage D n) (z : ℕ)
    (eq : ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d) :
    (crowded P L (2*z)).card ≤ (heavy P Q z).card := by
  let track (i : Fin m) := (e.symm i).1
  apply le_trans _ (card_image_le (s := heavy P Q z) (f := track))
  apply card_le_card
  intro j hj
  let hits (d : Bool) := contacts P Q (e (j, d))
  have bound : 2*z ≤ (hits false).card + (hits true).card := by
    apply (mem_filter.mp hj).2.trans
    apply le_trans _ (card_union_le (hits false) (hits true))
    apply card_le_card
    intro i hi
    obtain ⟨d, x, hx, hy⟩ := contact (mem_filter.mp hi).2
    have mem : i ∈ hits d :=
      mem_contacts ⟨x, hx, by rw [eq]; exact hy⟩
    cases d
    · exact mem_union_left _ mem
    exact mem_union_right _ mem
  obtain ⟨d, large⟩ : ∃ d, z ≤ (hits d).card := by
    by_cases h : z ≤ (hits false).card
    · exact ⟨false, h⟩
    exact ⟨true, by omega⟩
  exact mem_image.mpr ⟨e (j, d), mem_filter.mpr ⟨mem_univ _, large⟩, by simp [track]⟩

end Readings

theorem bothReadings :
    open Matrix in
    ∀ {V I : Type} (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ),
      Light f R b (2*c) z B → PhysicalLight f R b c (2*z) B := by
  intro V I f R b c z B light D sub display r L paths safe S n sheet joins
  obtain ⟨m, Q, e, eq⟩ := Readings.linkage display paths
  obtain ⟨P, left, right, bound⟩ := light D sub display Q (Readings.symmetric display eq)
    (Readings.anchored safe eq) S n sheet joins
  exact ⟨P, left, right, (Readings.count P z eq).trans bound⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Maximal cyclic components of the lift

Maximize among strong live sets. An intersecting strong live set
can be absorbed by a union. An intersection of physical projections
therefore gives containment after at most one mate reversal.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Critical

open Finset Packing BrambleWall
open scoped Classical

variable {V I : Type} {f : I → Dart V} {H : Finset V} {S T : Finset (State V)}

structure Block (f : I → Dart V) (H : Finset V) (S : Finset (State V)) : Prop where
  sub : sites S ⊆ H
  live : Live (directed f) S
  strong : SimpleIsStronglyConnectedSet (directed f) S
  absorb : ∀ T, sites T ⊆ H → SimpleIsStronglyConnectedSet (directed f) T →
    Live (directed f) T → ¬ Disjoint S T → T ⊆ S

theorem maximal [Fintype V] (sub : sites T ⊆ H) (live : Live (directed f) T) :
    ∃ S, Block f H S := by
  let C := univ.filter fun S ↦ sites S ⊆ H ∧ Live (directed f) S ∧
    SimpleIsStronglyConnectedSet (directed f) S
  obtain ⟨A, ha, la, sa⟩ := strong_core live
  have mem : A ∈ C := mem_filter.mpr ⟨mem_univ _, (sites_mono ha).trans sub, la, sa⟩
  obtain ⟨S, hs, best⟩ := C.exists_max_image card ⟨A, mem⟩
  obtain ⟨inside, ls, ss⟩ := (mem_filter.mp hs).2
  refine ⟨S, inside, ls, ss, ?_⟩
  intro U hu su lu meet
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp meet
  have strong := strong_union ss su ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩
  have both : Live (directed f) (S ∪ U) := by
    refine ⟨strong.1, fun v hv ↦ ?_⟩
    rcases mem_union.mp hv with h | h
    · obtain ⟨w, hw, e⟩ := ls.2 v h
      exact ⟨w, mem_union_left _ hw, e⟩
    obtain ⟨w, hw, e⟩ := lu.2 v h
    exact ⟨w, mem_union_right _ hw, e⟩
  have incl := sites_sub.mpr (union_subset (sites_sub.mp inside) (sites_sub.mp hu))
  have inC : S ∪ U ∈ C := mem_filter.mpr ⟨mem_univ _, incl, both, strong⟩
  have eq := eq_of_subset_of_card_le subset_union_left (best _ inC)
  exact subset_union_right.trans eq.ge

theorem sites_reverse (S : Finset (State V)) : sites (S.image mate) = sites S := by
  rw [sites, sites, image_image]
  rfl

private theorem alternatives (x y : State V) (same : x.1 = y.1) : x = y ∨ x = mate y := by
  obtain ⟨u, b⟩ := x
  obtain ⟨v, c⟩ := y
  change u = v at same
  subst v
  cases b <;> cases c <;> simp [mate]

theorem Block.orient (block : Block f H S) (sub : sites T ⊆ H)
    (strong : SimpleIsStronglyConnectedSet (directed f) T) (live : Live (directed f) T)
    (meet : ¬ Disjoint (sites S) (sites T)) : T ⊆ S ∨ T.image mate ⊆ S := by
  obtain ⟨v, hs, ht⟩ := not_disjoint_iff.mp meet
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
  obtain ⟨y, hy, same⟩ := mem_image.mp ht
  rcases alternatives x y same.symm with rfl | eq
  · exact Or.inl (block.absorb T sub strong live (not_disjoint_iff.mpr ⟨_, hx, hy⟩))
  right
  apply block.absorb _ (by rwa [sites_reverse]) (mate_strong strong) (mate_live strong live)
  exact not_disjoint_iff.mpr ⟨x, hx, mem_image.mpr ⟨y, hy, eq.symm⟩⟩

theorem Block.stable (block : Block f H S) (bad : ¬ Sheet S) : ∀ x ∈ S, mate x ∈ S := by
  unfold Sheet at bad
  push Not at bad
  obtain ⟨x, hx, hm⟩ := bad
  have inside : sites (S.image mate) ⊆ H := by rw [sites_reverse]; exact block.sub
  have incl := block.absorb _ inside (mate_strong block.strong) (mate_live block.strong block.live)
    (not_disjoint_iff.mpr ⟨_, hm, mem_image_of_mem mate hx⟩)
  exact fun _ h ↦ incl (mem_image_of_mem mate h)

end GroupOptimization.DeltaModularIP.Shared.Flow.Critical

/-! # Clearing and covering physical cycles

A transversal for projected live sets inside the chosen component
can be combined with one outside its projection. If every cyclic
support meets the projection and the component contains opposite
states, it contains every strong live set in the region.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Critical

open Finset Packing BrambleWall
open scoped Classical

variable {V I : Type} {f : I → Dart V} {H : Finset V} {S : Finset (State V)} {b k : ℕ}

theorem project (clear : Clears (directed f) S k) :
    ∃ Y : Finset V, Y.card ≤ k ∧ ∀ T ⊆ S, Live (directed f) T → ¬ Disjoint (sites T) Y := by
  obtain ⟨X, hx, hit⟩ := clear
  refine ⟨sites X, card_image_le.trans hx, ?_⟩
  intro T ht live
  obtain ⟨x, h, m⟩ := not_disjoint_iff.mp (hit T ht live)
  exact not_disjoint_iff.mpr ⟨x.1, mem_image_of_mem _ h, mem_image_of_mem _ m⟩

theorem Block.clear [Fintype V] (block : Block f H S)
    (outside : SiteClear f (H \ sites S) b)
    (inside : ∃ Y : Finset V, Y.card ≤ k ∧
      ∀ T ⊆ S, Live (directed f) T → ¬ Disjoint (sites T) Y) :
    SiteClear f H (b+k) := by
  obtain ⟨X, hx, hitX⟩ := outside
  obtain ⟨Y, hy, hitY⟩ := inside
  refine ⟨X ∪ Y, (card_union_le _ _).trans (add_le_add hx hy), ?_⟩
  rintro _ sub ⟨A, live, rfl⟩ miss
  obtain ⟨T, ht, lt, st⟩ := strong_core live
  have incl := (sites_mono ht).trans sub
  obtain ⟨dx, dy⟩ := disjoint_union_right.mp (miss.mono_left (sites_mono ht))
  by_cases sep : Disjoint (sites S) (sites T)
  · exact hitX _ (subset_sdiff.mpr ⟨incl, sep.symm⟩) ⟨_, lt, rfl⟩ dx
  rcases block.orient incl st lt sep with h | h
  · exact hitY T h lt dy
  exact hitY _ h (mate_live st lt) (by rwa [sites_reverse])

theorem Block.center (block : Block f H S) (bad : ¬ Sheet S)
    (all : ∀ A ⊆ H, SiteCycle f A → ¬ Disjoint A (sites S)) : Center f H S := by
  have stable := block.stable bad
  refine ⟨block.sub, block.live, block.strong, stable, ?_⟩
  intro T sub strong live
  have meet := all _ sub ⟨T, live, rfl⟩
  rcases block.orient sub strong live (fun h ↦ meet h.symm) with h | h
  · exact h
  intro x hx
  have := stable _ (h (mem_image_of_mem mate hx))
  rwa [mate_twice] at this

end GroupOptimization.DeltaModularIP.Shared.Flow.Critical

/-! # A large site transversal forces a persistent center

After deleting at most t sites, fix a maximal strong live set. Sites
outside its projection admit a transversal of size b. A disjoint cycle
would give the same bound inside, while a sheet would admit a projected
directed feedback set. Excluding both cases gives the required center.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Packing
open scoped Classical

theorem criticalStep :
    open Matrix in
    open BrambleWall in
    ∀ a b t : ℕ, ∃ k : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V)
      (R : Finset V), Limited (Values f) a →
      (∀ H ⊆ R, (∃ A ⊆ R, SiteCycle f A ∧ Disjoint A H) → SiteClear f H b) →
      ¬ SiteClear f R k → Persistent f R t := by
  intro a b t
  obtain ⟨m, clear⟩ := directedFeedback a
  refine ⟨t + (b + max b m), ?_⟩
  intro V I _ _ f R lim cheap large X hx
  let H := R \ X
  have sub : H ⊆ R := sdiff_subset
  have residual (k : ℕ) (hk : k ≤ max b m) : ¬ SiteClear f H (b+k) := by
    rintro ⟨Y, hy, hit⟩
    apply large
    refine ⟨X ∪ Y, (card_union_le _ _).trans (by omega), ?_⟩
    intro A ha cycle miss
    obtain ⟨dx, dy⟩ := disjoint_union_right.mp miss
    exact hit A (subset_sdiff.mpr ⟨ha, dx⟩) cycle dy
  have exists_block : ∃ S, Critical.Block f H S := by
    by_contra none
    apply residual b (le_max_left ..)
    refine ⟨∅, by simp, ?_⟩
    rintro _ ha ⟨A, live, rfl⟩ _
    exact none (Critical.maximal ha live)
  obtain ⟨S, block⟩ := exists_block
  have outside : SiteClear f (H \ sites S) b :=
    cheap _ (sdiff_subset.trans sub)
      ⟨_, block.sub.trans sub, ⟨S, block.live, rfl⟩, disjoint_sdiff⟩
  have bad : ¬ Sheet S := by
    intro sheet
    have hit := clear (directed f) S (sheetLimit f a lim S sheet)
    exact residual m (le_max_right ..) (block.clear outside (Critical.project hit))
  refine ⟨S, block.center bad ?_⟩
  intro A ha cycle sep
  obtain ⟨Y, hy, hit⟩ := cheap _ (block.sub.trans sub) ⟨A, ha.trans sub, cycle, sep⟩
  apply residual b (le_max_left ..)
  exact block.clear outside ⟨Y, hy, fun T ht live ↦ hit _ (sites_mono ht) ⟨T, live, rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Cutting a list at the first prefix of sufficient order

While a prefix can be hit by at most d sites, one more site hits
all the newly touched sets. At the first crossing this leaves the
tail able to avoid any further k sites.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset

variable {V : Type} {B : Finset (Finset (State V))} {L U : List (State V)} {d k : ℕ}

private theorem tail_eludes {x : State V} (small : ¬ Eludes (touched B U) d)
    (h : Eludes (touched B (U ++ x :: L)) (d+1+k)) : Eludes (touched B L) k := by
  classical
  unfold Eludes at small
  push Not at small
  obtain ⟨X, size, hit⟩ := small
  intro Y bound
  have card : (insert x.1 X ∪ Y).card ≤ d+1+k :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_insert_le _ _).trans (Nat.add_le_add_right size 1)) bound)
  obtain ⟨S, mem, dis⟩ := h _ card
  obtain ⟨inB, y, hy, inside⟩ := mem_filter.mp mem
  obtain ⟨left, right⟩ := disjoint_union_right.mp dis
  rcases List.mem_append.mp hy with pre | suf
  · exact (hit S (mem_filter.mpr ⟨inB, y, pre, inside⟩)
      (left.mono_right (subset_insert _ _))).elim
  rcases List.mem_cons.mp suf with rfl | rest
  · exact (disjoint_left.mp left (mem_image_of_mem Prod.fst inside)
      (mem_insert_self _ _)).elim
  exact ⟨S, mem_filter.mpr ⟨inB, y, rest, inside⟩, right⟩

private theorem extend_prefix (small : ¬ Eludes (touched B U) d)
    (h : Eludes (touched B (U ++ L)) (d+1+k)) :
    ∃ A W, U ++ L = A ++ W ∧ Eludes (touched B A) d ∧ Eludes (touched B W) k := by
  induction L generalizing U with
  | nil =>
    rw [List.append_nil] at h
    exact (small fun X size ↦ h X (by omega)).elim
  | cons x L ih =>
    by_cases done : Eludes (touched B (U ++ [x])) d
    · exact ⟨U ++ [x], L, by simp, done, tail_eludes small h⟩
    simpa only [List.append_assoc, List.singleton_append] using
      ih (U := U ++ [x]) done (by simpa using h)

theorem cut_eludes (h : Eludes (touched B L) (d+1+k)) :
    ∃ U W, L = U ++ W ∧ Eludes (touched B U) d ∧ Eludes (touched B W) k := by
  have start : ¬ Eludes (touched B []) d := by
    intro avoid
    obtain ⟨S, mem, _⟩ := avoid ∅ (by simp)
    simp [touched, Meets] at mem
  exact extend_prefix (L := L) start h

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Marking a trail with disjoint pairs of intervals

Each pair contributes one mark. A missing mark costs a deleted site
on its own pair. Counting only deletions on the current subtrail
keeps the recursive estimate valid for the original surviving center.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

namespace MarkIntervals

variable {V I : Type} {f : I → Dart V} {R : Finset V}
  {B : Finset (Finset (State V))} {d : ℕ} {L U W : List (State V)}

private theorem divide (walk : Trail f R (U ++ W)) :
    Trail f R U ∧ Trail f R W ∧ Disjoint (used U) (used W) := by
  have nodup := walk.2.1
  rw [List.map_append, List.nodup_append'] at nodup
  have pre : U <+: U ++ W := ⟨W, rfl⟩
  have suf : W <:+ U ++ W := ⟨U, rfl⟩
  refine ⟨⟨walk.1.prefix pre, nodup.1, fun x hx ↦ walk.2.2 x (pre.subset hx)⟩,
    ⟨walk.1.suffix suf, nodup.2.1, fun x hx ↦ walk.2.2 x (suf.subset hx)⟩, ?_⟩
  exact disjoint_left.mpr fun _ huv hw ↦ nodup.2.2 (List.mem_toFinset.mp huv)
    (List.mem_toFinset.mp hw)

private theorem charge {A X Y P Q : Finset V} {m : V} (dis : Disjoint P Q)
    (tail : (A \ Y).card ≤ (Q ∩ X).card) (keep : Disjoint P X → m ∈ Y) :
    (insert m A \ Y).card ≤ ((P ∪ Q) ∩ X).card := by
  have sub : Q ∩ X ⊆ (P ∪ Q) ∩ X := inter_subset_inter subset_union_right Subset.rfl
  by_cases mem : m ∈ Y
  · rw [insert_sdiff_of_mem _ mem]
    exact tail.trans (card_le_card sub)
  obtain ⟨v, hp, hx⟩ := not_disjoint_iff.mp (mt keep mem)
  have strict : Q ∩ X ⊂ (P ∪ Q) ∩ X := by
    refine ⟨sub, fun rev ↦ ?_⟩
    have h := rev (mem_inter.mpr ⟨mem_union_left _ hp, hx⟩)
    exact disjoint_left.mp dis hp (mem_inter.mp h).1
  rw [insert_sdiff_of_notMem _ mem]
  exact (card_insert_le _ _).trans (Nat.succ_le_of_lt (tail.trans_lt (card_lt_card strict)))

theorem select_marks (family : ∀ T ∈ B, ∃ H ⊆ R, Center f H T)
    (n : ℕ) (walk : Trail f R L) (rich : Eludes (touched B L) (2*n*(d+1))) :
    ∃ A ⊆ used L, A.card = n ∧ ∀ X : Finset V, X.card ≤ d → ∀ S, Center f (R \ X) S →
      (A \ sites S).card ≤ (used L ∩ X).card := by
  induction n generalizing L with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ n ih =>
    rw [show 2*(n+1)*(d+1) = d+1+(d+1+2*n*(d+1)) by ring] at rich
    obtain ⟨U, Z, rfl, left, rest⟩ := cut_eludes rich
    obtain ⟨V', W, rfl, right, tail⟩ := cut_eludes rest
    rw [← List.append_assoc] at walk ⊢
    obtain ⟨pair, suffix, dis⟩ := divide walk
    obtain ⟨m, mem, keep⟩ := choose_mark family pair left right
    obtain ⟨A, sub, card, bound⟩ := ih suffix tail
    have fresh : m ∉ A := fun hm ↦ disjoint_left.mp dis mem (sub hm)
    have union : used ((U ++ V') ++ W) = used (U ++ V') ∪ used W := by simp [used]
    rw [union]
    refine ⟨insert m A, insert_subset (mem_union_left _ mem) (sub.trans subset_union_right),
      by rw [card_insert_of_notMem fresh, card], ?_⟩
    intro X size S C
    exact charge dis (bound X size S C) (keep X size S C)

end MarkIntervals

theorem markIntervals :
    open Matrix in
    open BrambleWall in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
      (B : Finset (Finset (State V))) (L : List (State V)) (d : ℕ),
      (∀ T ∈ B, ∃ H ⊆ R, Center f H T) → Trail f R L →
      Eludes (touched B L) (2*d*(d+1)) → Marks f R d := by
  intro V I _ f R B L d family walk rich
  obtain ⟨A, sub, card, bound⟩ := MarkIntervals.select_marks family d walk rich
  exact ⟨L, A, walk, sub, card, fun X size S C ↦
    (bound X size.le S C).trans (card_le_card inter_subset_right)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Topological orders outside a transversal

Every nonempty region containing no live set has a sink. Removing
it recursively and assigning it a fresh largest index gives an order
which is injective even outside the region. Projecting a transversal
of the two-sheeted lift to sites then gives the required signed order.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Packing BrambleWall
open scoped Classical

theorem topological :
    open Matrix in
    ∀ {V : Type} [Fintype V] (D : Digraph V) (R : Finset V),
      (∀ S ⊆ R, ¬ Live D S) →
      ∃ τ : V → ℕ, Function.Injective τ ∧ ∀ x ∈ R, ∀ y ∈ R, D.Adj x y → τ x < τ y := by
  intro V _ D R clear
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨fun v ↦ (Fintype.equivFin V v).val,
        fun _ _ eq ↦ (Fintype.equivFin V).injective (Fin.ext eq), by simp⟩
    have sink : ∃ s ∈ R, ∀ y ∈ R, ¬ D.Adj s y := by
      by_contra! live
      exact clear R Subset.rfl ⟨nonempty, live⟩
    obtain ⟨s, hs, stop⟩ := sink
    obtain ⟨τ, inj, order⟩ := ih (R.erase s) (erase_ssubset hs)
      (fun S sub ↦ clear S (sub.trans (erase_subset _ _)))
    obtain ⟨m, _, high⟩ := univ.exists_max_image τ ⟨s, mem_univ _⟩
    have lt (v) : τ v < τ m + 1 := Nat.lt_succ_of_le (high v (mem_univ _))
    refine ⟨fun v ↦ if v = s then τ m + 1 else τ v, ?_, ?_⟩
    · intro x y eq
      dsimp only at eq
      split_ifs at eq with hx hy hy
      · exact hx.trans hy.symm
      · exact ((lt y).ne eq.symm).elim
      · exact ((lt x).ne eq).elim
      exact inj eq
    intro x hx y hy edge
    have ne : x ≠ s := fun eq ↦ stop y hy (eq ▸ edge)
    dsimp only
    rw [ite_eq_right ne]
    split
    · exact lt x
    · next ny => exact order x (mem_erase.mpr ⟨ne, hx⟩) y (mem_erase.mpr ⟨ny, hy⟩) edge

theorem siteOrder :
    open Matrix in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (X : Finset V),
      (∀ R, SiteCycle f R → ¬ Disjoint R X) → Ordered f X := by
  intro V I _ f X hit
  let R := univ.filter (fun x : State V ↦ x.1 ∉ X)
  have clear (S) (sub : S ⊆ R) (live : Live (directed f) S) : False := by
    apply hit (sites S) ⟨S, live, rfl⟩
    apply disjoint_left.mpr
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (sub hx)).2
  obtain ⟨τ, inj, order⟩ := topological (directed f) R clear
  refine ⟨τ, inj, fun i x y edge hx hy ↦ ?_⟩
  exact order x (mem_filter.mpr ⟨mem_univ _, hx⟩) y (mem_filter.mpr ⟨mem_univ _, hy⟩) ⟨i, edge⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # An order strictly increasing along all nontrivial connections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}

theorem order_connections [Fintype V]
    (clear : ∀ S : Finset V, (S : Set V) ⊆ A → ¬ SiteCycle f S) :
    ∃ t : State V → ℕ, ∀ ⦃x y⦄, Connect f A x y → x ≠ y → t x < t y := by
  let Y := univ.filter fun v : State V ↦ v.1 ∈ A
  have acyclic (S) (sub : S ⊆ Y) (live : Packing.Live (directed f) S) : False := by
    refine clear (sites S) ?_ ⟨S,live,rfl⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (sub hx)).2
  obtain ⟨t,_,order⟩ := topological (directed f) Y acyclic
  refine ⟨t,?_⟩
  rintro x y ⟨hx,path⟩ ne
  have start : x ∈ Y := mem_filter.mpr ⟨mem_univ _,hx⟩
  have along {z} (p : Transit f A x z) : z ∈ Y ∧ (x = z ∨ t x < t z) := by
    induction p with
    | refl => exact ⟨start,Or.inl rfl⟩
    | tail _ e ih =>
      have endpt : _ ∈ Y := mem_filter.mpr ⟨mem_univ _,e.2⟩
      have lt := order _ ih.1 _ endpt e.1
      exact ⟨endpt,Or.inr (ih.2.elim (fun eq ↦ eq.symm ▸ lt) (fun h ↦ h.trans lt))⟩
  exact (along path).2.resolve_left ne

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Closing a nonempty group of selected tracks

Any order increasing on nontrivial connections would increase both
on an exterior pair and on the interior track back to an outgoing
terminal in the same group. A maximum rules this out.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wiring

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {W A B : Set V} {x y z : State V} {w m n k p q : ℕ}
    {τ : Terminals V w} {M : Ports m w} {a : Bool → Fin (8*k) → Fin w}
    {X : Fin m → Set V} {Y : Fin (8*k) → Set V} {l r : ℕ}

theorem outside_jump (sel : Selection M a) (out : OutsidePairs f W τ M X)
    (sep : Separated τ) (Y : Fin (8*k) → Set V) {j} (hj : inLane a l j) :
    ∃ j', inLane a l j' ∧ τ j ≠ mate (τ j') ∧
      Connect f (group a M X Y l) (τ j) (mate (τ j')) := by
  have cov : ∃ t, M t = j := by
    obtain ⟨i,_,eq⟩ := hj
    obtain ⟨t,p⟩ := sel.covered j.1 i
    exact ⟨t,by rw [p,eq]⟩
  obtain ⟨⟨t,d⟩,rfl⟩ := cov
  have base := (same_label sel t d).mpr hj
  refine ⟨M (t,!d),(same_label sel t _).mp base,?_,?_⟩
  · intro eq
    have key := congrArg Prod.fst eq
    have bad : (t,d) = (t,!d) := M.injective (sep key)
    cases d <;> simp at bad
  have path := (out.step t).mono (B := group a M X Y l) (fun _ h ↦ Or.inl ⟨t,base,h⟩)
  cases d
  · exact path
  simpa only [Bool.not_true,mate_twice] using path.flip

theorem internal_jump (sep : Separated τ)
    (steps : ∀ i, Connect f (Y i) (mate (τ (false,a false i))) (τ (true,a true i)))
    (M : Ports m w) (X : Fin m → Set V) {j} (hj : inLane a l j) :
    ∃ j', inLane a l j' ∧ mate (τ j) ≠ τ j' ∧
      Connect f (group a M X Y l) (mate (τ j)) (τ j') := by
  obtain ⟨d,j⟩ := j
  obtain ⟨i,li,eq⟩ := hj
  change a d i = j at eq
  subst j
  refine ⟨(!d,a (!d) i),⟨i,li,rfl⟩,?_,?_⟩
  · intro eq
    have key := congrArg Prod.fst eq
    have bad : (d,a d i) = (!d,a (!d) i) := sep key
    cases d <;> simp at bad
  have path := (steps i).mono (B := group a M X Y l) (fun _ h ↦ Or.inr ⟨i,li,h⟩)
  cases d
  · exact path
  simpa only [Bool.not_true,mate_twice] using path.flip

theorem closed_group [Fintype V] (sel : Selection M a) (out : OutsidePairs f W τ M X)
    (sep : Separated τ)
    (steps : ∀ i, Connect f (Y i) (mate (τ (false,a false i))) (τ (true,a true i)))
    (j : Fin k) :
    ∃ S : Finset V, (S : Set V) ⊆ group a M X Y j.val ∧ SiteCycle f S := by
  by_contra! empty
  obtain ⟨t,ord⟩ := order_connections empty
  let labels := univ.filter fun q ↦ inLane a j.val q
  obtain ⟨i,hi⟩ := lane_covers j
  have nonempty : labels.Nonempty := ⟨(false,a false i),mem_filter.mpr ⟨mem_univ _,i,hi,rfl⟩⟩
  obtain ⟨v,hv,high⟩ := labels.exists_max_image (t ∘ τ) nonempty
  obtain ⟨w,hw,ne,p⟩ := outside_jump sel out sep Y (mem_filter.mp hv).2
  obtain ⟨u,hu,ne',q⟩ := internal_jump sep steps M X hw
  exact ((ord p ne).trans (ord q ne')).not_ge (high u (mem_filter.mpr ⟨mem_univ _,hu⟩))

end GroupOptimization.DeltaModularIP.Shared.Flow.Wiring

end

/-! # Induction on the number of physically disjoint cyclic supports

Bounding the size of a persistent component is unnecessary. It is
enough to rule out its persistence through every small deletion.
All subproblems use the same edge indices as the original graph.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}

def Regional (f : I → Dart V) (R : Finset V) (n : ℕ) : Prop :=
  Limit (fun A ↦ SiteCycle f A ∧ A ⊆ R) n

private theorem Regional.drop (lim : Regional f R (k+1)) (sub : H ⊆ R)
    (out : ∃ A ⊆ R, SiteCycle f A ∧ Disjoint A H) : Regional f H k := by
  obtain ⟨A,inR,cyc,apart⟩ := out
  intro n g hg dis
  exact Limit.beside lim ⟨cyc,inR⟩ n g (fun i ↦
    ⟨⟨(hg i).1,(hg i).2.trans sub⟩,apart.mono_right (hg i).2⟩) dis

theorem regional_bound (step : (
    ∀ a b t : ℕ, ∃ k : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V)
      (R : Finset V), Limited (Values f) a →
      (∀ H ⊆ R, (∃ A ⊆ R, SiteCycle f A ∧ Disjoint A H) → SiteClear f H b) →
      ¬ SiteClear f R k → Persistent f R t)) (exclude : NoCenter) (p a d : ℕ) (hd : 0 < d)
    (n : ℕ) : ∃ k : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V)
      (R : Finset V), (lift (Set.range f)).Pack univ p → Degree f d →
      Limited (Values f) a → Regional f R n → SiteClear f R k := by
  obtain ⟨t,avoid⟩ := exclude p a d hd
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro V I _ _ f R _ _ _ lim
    refine ⟨∅,by simp,?_⟩
    intro A sub cyc _
    exact Nat.not_succ_le_zero 0 (lim 1 (fun _ ↦ A) (fun _ ↦ ⟨cyc,sub⟩)
      (fun _ _ ne ↦ (ne (Subsingleton.elim _ _)).elim))
  | succ n ih =>
    obtain ⟨b,small⟩ := ih
    obtain ⟨k,large⟩ := step a b t
    refine ⟨k,?_⟩
    intro V I _ _ f R pack degree words lim
    by_contra h
    exact avoid f R pack degree words (large f R words (fun H sub out ↦
      small f H pack degree words (lim.drop sub out)) h)

theorem feedback_of_critical (step : (
    ∀ a b t : ℕ, ∃ k : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V)
      (R : Finset V), Limited (Values f) a →
      (∀ H ⊆ R, (∃ A ⊆ R, SiteCycle f A ∧ Disjoint A H) → SiteClear f H b) →
      ¬ SiteClear f R k → Persistent f R t)) :
    NoCenter → PhysicalFeedback := by
  intro exclude p d a hd
  obtain ⟨k,bound⟩ := regional_bound step exclude p a d hd (p+a)
  refine ⟨k,?_⟩
  intro I V _ _ f pack degree words
  obtain ⟨X,size,hit⟩ := bound f univ pack degree words
    (fun n g h ↦ sitePacking f p a pack words n g (fun i ↦ (h i).1))
  exact ⟨X,size,siteOrder f X (fun R ↦ hit R (subset_univ _))⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # The physical feedback problem reduces to excluding persistent centers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem criticalReduction :
    open Packing BrambleWall in
    NoCenter → PhysicalFeedback := feedback_of_critical criticalStep

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Clearing the states reachable from the given terminals

If no terminal reaches the mate of another, the reachable states
form a sheet. Project a directed feedback set on this sheet to
physical sites. Each remaining advance from the sheet increases
the topological index strictly.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Packing
open scoped Classical

variable {I V : Type} {f : I → Dart V} {A : Set V} {R : Finset (State V)}
    {t : State V → ℕ} {x y : State V}

private theorem advance_order
    (closed : ∀ ⦃v w⦄, v ∈ R → (directed f).Adj v w → w.1 ∈ A → w ∈ R)
    (order : ∀ v ∈ R, ∀ w ∈ R, (directed f).Adj v w → t v < t w)
    (start : x ∈ R) (step : Advance f A x y) : y ∈ R ∧ t x < t y := by
  have along {v w} (hv : v ∈ R) (path : Transit f A v w) :
      w ∈ R ∧ (v = w ∨ t v < t w) := by
    induction path with
    | refl => exact ⟨hv, .inl rfl⟩
    | tail _ e ih =>
      have hw := closed ih.1 e.1 e.2
      have lt := order _ ih.1 _ hw e.1
      exact ⟨hw, .inr (ih.2.elim (fun eq ↦ eq.symm ▸ lt) (fun h ↦ h.trans lt))⟩
  obtain ⟨z, ne, go, back | next⟩ := step
  · obtain ⟨hz, a⟩ := along start go.2
    exact ((a.resolve_left ne).asymm ((along hz back.2).2.resolve_left ne.symm)).elim
  obtain ⟨hz, a⟩ := along start go.2
  obtain ⟨hy, b⟩ := along hz next.2
  have lt := a.resolve_left ne
  exact ⟨hy, b.elim (fun eq ↦ eq ▸ lt) (fun h ↦ lt.trans h)⟩

theorem clearApproach :
    open Matrix in
    open DirectedPaths in
    ∀ a : ℕ, ∃ l : ℕ, ∀ {I V : Type} [Fintype V] [Fintype I]
      (f : I → Dart V), Limited (Values f) a →
        ∀ (A : Set V) (T : Finset (State V)),
        (∀ x ∈ T, ∀ y ∈ T, ¬ Connect f A x (mate y)) →
          ∃ Y : Finset V, Y.card ≤ l ∧ ∀ x ∈ T, ∀ y,
            ¬ (Advance f (A \ (Y : Set V)) x y ∧ Advance f (A \ (Y : Set V)) y x) := by
  intro a
  obtain ⟨l, bound⟩ := directedFeedback a
  refine ⟨l, ?_⟩
  intro I V _ _ f lim A T avoid
  let R := univ.filter fun x ↦ ∃ v ∈ T, Connect f A v x
  have sheet : Sheet R := by
    intro x hx hm
    obtain ⟨v, hv, mem⟩ := (mem_filter.mp hx).2
    obtain ⟨w, hw, rev⟩ := (mem_filter.mp hm).2
    exact avoid w hw v hv (rev.trans mem.flip)
  obtain ⟨X, small, hit⟩ := bound _ _ (sheetLimit f a lim R sheet)
  have acyclic (B) (sub : B ⊆ R \ X) (live : Live (directed f) B) : False :=
    hit B (subset_sdiff.mp sub).1 live (subset_sdiff.mp sub).2
  obtain ⟨t, _, order⟩ := topological (directed f) _ acyclic
  let Y := sites X
  have outside {v : State V} (h : v.1 ∉ Y) : v ∉ X :=
    fun m ↦ h (mem_image_of_mem _ m)
  have closed : ∀ ⦃v w⦄, v ∈ R \ X → (directed f).Adj v w →
      w.1 ∈ A \ (Y : Set V) → w ∈ R \ X := by
    intro v w hv e hw
    obtain ⟨u, hu, c⟩ := (mem_filter.mp (mem_sdiff.mp hv).1).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, u, hu, c.1, c.2.tail ⟨e, hw.1⟩⟩,
      outside hw.2⟩
  refine ⟨Y, card_image_le.trans small, ?_⟩
  rintro x hx y ⟨go, back⟩
  have mem : x.1 ∈ A \ (Y : Set V) := go.choose_spec.2.1.1
  have start : x ∈ R \ X := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, x, hx, Connect.refl f mem.1⟩, outside mem.2⟩
  obtain ⟨hy, lt⟩ := advance_order closed order start go
  exact lt.asymm (advance_order closed order hy back).2

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Adding measurements at ground

Outside a retained set, give each new measurement the base literal
as both endpoints. These measurements have zero readings and create
no arcs between nonfixed literals. Old links still witness grounding.
-/


/-! # Joining a regular core and a pure wiring on complementary columns

Separability puts both coordinate portions of a kernel vector back
in the kernel. The pure representation of the second portion has no
core term, so extending the potential readings by zero recovers it.
-/


/-! # A physically simple path supporting a negative walk

Start with a simple state path to the opposite state. Remove initial
vertices while the projection still repeats a site. The last removed
state has its mate in the remaining trail, so the trail retains all
the physical sites of a negative walk.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset BrambleWall DirectedPaths
open scoped Classical

variable {V I : Type} {f : I → Dart V} {R : Finset V} {x : State V} {L : List (State V)}

private theorem negative_suffix (chain : (x :: L).IsChain (directed f).Adj) (hm : mate x ∈ L) :
    Negative f (used L) := by
  let G := lift (Set.range f)
  let A := both (used L)
  have mem (v : State V) (h : v ∈ L) : v ∈ A :=
    in_both.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩))
  have hx : x ∈ A := in_both.mpr ((in_both (x := mate x)).mp (mem _ hm))
  have ch : (x :: L).IsChain (fun u v ↦ G.adj u v ∧ v ∈ A) := by
    apply chain.imp_of_mem_imp
    intro u v _ hv edge
    refine ⟨lift_edge edge, ?_⟩
    rcases List.mem_cons.mp hv with rfl | h
    · exact hx
    exact mem _ h
  have reach : ∀ v ∈ x :: L, ∃ k, G.Walk A k x v := by
    apply ch.induction (fun v ↦ ∃ k, G.Walk A k x v) (x :: L)
    · rintro u v ⟨e, hv⟩ ⟨k, path⟩
      exact ⟨k+1, path.trans (.step path.right e (.here hv))⟩
    exact fun _ ↦ ⟨0, .here hx⟩
  obtain ⟨k, path⟩ := reach _ (List.mem_cons_of_mem _ hm)
  exact ⟨k, x, mate_distinct _, k, le_rfl, path⟩

private theorem opposite {x y : State V} (same : y.1 = x.1) (ne : y ≠ x) : y = mate x := by
  obtain ⟨u, b⟩ := x
  obtain ⟨v, c⟩ := y
  change v = u at same
  subst v
  cases b <;> cases c <;> simp_all [mate]

private theorem trim (chain : L.IsChain (directed f).Adj) (nd : L.Nodup)
    (inside : ∀ v ∈ L, v.1 ∈ R) (dup : ¬ (L.map Prod.fst).Nodup) :
    ∃ T, Trail f R T ∧ Negative f (used T) := by
  induction L with
  | nil => simp at dup
  | cons x L ih =>
    have rest : ∀ v ∈ L, v.1 ∈ R := fun v h ↦ inside v (List.mem_cons_of_mem _ h)
    by_cases clean : (L.map Prod.fst).Nodup
    · have mem : x.1 ∈ L.map Prod.fst := by
        by_contra fresh
        exact dup (List.nodup_cons.mpr ⟨fresh, clean⟩)
      obtain ⟨y, hy, same⟩ := List.mem_map.mp mem
      have ne : y ≠ x := fun e ↦ (List.nodup_cons.mp nd).1 (e ▸ hy)
      exact ⟨L, ⟨chain.tail, clean, rest⟩, negative_suffix chain (opposite same ne ▸ hy)⟩
    exact ih chain.tail nd.tail rest clean

theorem negativeTrail :
    open Matrix in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (S : Finset (State V)),
      SimpleIsStronglyConnectedSet (directed f) S → (∀ x ∈ S, mate x ∈ S) →
      ∃ L, Trail f (sites S) L ∧ Negative f (used L) := by
  intro V I _ f S strong stable
  obtain ⟨x, hx⟩ := strong.1
  obtain ⟨p, start, finish, inside⟩ := strong.2 x hx (mate x) (stable x hx)
  apply trim p.chain p.nodup (fun v h ↦ mem_image_of_mem _ (inside v h))
  intro nd
  have first : x ∈ p.verts := start ▸ List.head_mem p.nonempty
  have last : mate x ∈ p.verts := finish ▸ List.getLast_mem p.nonempty
  exact mate_distinct x (List.inj_on_of_nodup_map nd last first rfl)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # A marked path from the centers that survive all small deletions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {L : List (State V)} {B : Finset (Finset (State V))}

theorem denseTrail :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
      (B : Finset (Finset (State V))) (p t : ℕ), Cluster f R B →
      (lift (Set.range f)).Pack (both R) p → Eludes B ((p+1)*t) →
        ∃ L, Trail f R L ∧ Eludes (touched B L) t := dense_of_negative negativeTrail

theorem robustMarks :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V) (p d : ℕ), 0 < d →
      (lift (Set.range f)).Pack univ p → Persistent f R ((p+1)*(2*d*(d+1))) →
        Marks f R d := by
  intro V I _ f R p d _ pack family
  let B := univ.filter fun S ↦ ∃ H ⊆ R, Center f H S
  have centers (S) : S ∈ B ↔ ∃ H ⊆ R, Center f H S := by simp [B]
  have cluster : Cluster f R B := by
    constructor
    · intro S mem
      obtain ⟨_,_,c⟩ := (centers S).mp mem
      exact c.strong
    · intro S mem
      obtain ⟨_,le,c⟩ := (centers S).mp mem
      exact c.sub.trans le
    intro S mem
    obtain ⟨_,_,c⟩ := (centers S).mp mem
    exact c.stable
  have eludes : Eludes B ((p+1)*(2*d*(d+1))) := by
    intro X small
    obtain ⟨S,c⟩ := family X small
    exact ⟨S,(centers S).mpr ⟨_,sdiff_subset,c⟩,disjoint_left.mpr fun _ h ↦
      (mem_sdiff.mp (c.sub h)).2⟩
  obtain ⟨L,trail,rich⟩ := denseTrail f R B p _ cluster (pack.mono (subset_univ _)) eludes
  exact markIntervals f R B L d (fun S ↦ (centers S).mp) trail rich

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Reduction to arbitrarily long robustly marked paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing

theorem Persistent.mono {I V : Type} {f : I → Dart V} {R : Finset V} {m n : ℕ}
    (h : Persistent f R n) (le : m ≤ n) : Persistent f R m :=
  fun X size ↦ h X (size.trans le)

theorem pathReduction :
    open DirectedPaths in
    LongPath → NoCenter := by
  intro exclude p a _ _
  obtain ⟨d,pos,avoid⟩ := exclude p a
  refine ⟨(p+1)*(2*d*(d+1)),?_⟩
  intro V I _ _ f R pack _ lim keep
  have size : d ≤ (p+1)*(2*d*(d+1)) := by
    exact (show d ≤ 2*d by omega).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨L,A,trail,sub,robust⟩ := robustMarks f R p d pos pack keep
  have stable := keep.mono size
  exact avoid f R pack lim L A trail sub robust.1 (markedLinks _ _ _ _ stable robust) robust stable

end GroupOptimization.DeltaModularIP.Shared.Flow

end
