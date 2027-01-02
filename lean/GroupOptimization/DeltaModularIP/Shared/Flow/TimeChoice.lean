import GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder
import Mathlib.Combinatorics.Hall.Basic

/-! # Integral prices for the assignment problem

A permutation cover bounds the sum of all row and column prices.
Integrality then gives a maximizing feasible pair.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Assignment

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A : Finset U} {σ : U → U}

def Feasible (E : U → U → Prop) (A : Finset U) (c : U → U → ℤ) (r s : U → ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, E x y → r x + s y ≤ c x y

def price (A : Finset U) (r s : U → ℤ) : ℤ := (∑ x ∈ A, r x) + ∑ y ∈ A, s y

theorem perm_sum (bij : Set.BijOn σ A A) (r : U → ℤ) :
    ∑ x ∈ A, r (σ x) = ∑ x ∈ A, r x :=
  sum_nbij σ (fun _ m ↦ bij.mapsTo m) bij.injOn bij.surjOn (fun _ _ ↦ rfl)

theorem maximum (cover : Covers E A) (c : U → U → ℤ) :
    ∃ r s, Feasible E A c r s ∧
      ∀ r' s', Feasible E A c r' s' → price A r' s' ≤ price A r s := by
  obtain ⟨σ, bij, edge⟩ := cover
  let P := fun z ↦ ∃ r s, Feasible E A c r s ∧ price A r s = z
  have upper : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨∑ x ∈ A, c x (σ x), ?_⟩
    rintro _ ⟨r, s, good, rfl⟩
    rw [price, ← perm_sum bij s, ← sum_add_distrib]
    exact sum_le_sum fun x hx ↦ good x hx _ (bij.mapsTo hx) (edge x hx)
  have some : ∃ z, P z := by
    let costs := (A ×ˢ A).image (fun q ↦ c q.1 q.2)
    obtain ⟨m, _, low⟩ := (insert 0 costs).exists_min_image id (insert_nonempty ..)
    refine ⟨_, (fun _ ↦ m), (fun _ ↦ 0), ?_, rfl⟩
    intro x hx y hy _
    rw [add_zero]
    exact low _ (mem_insert_of_mem (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩))
  obtain ⟨_, ⟨r, s, good, rfl⟩, best⟩ := Int.exists_greatest_of_bdd upper some
  exact ⟨r, s, good, fun r' s' h ↦ best _ ⟨r', s', h, rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Assignment

/-! # A permutation of tight edges

Raise the price at each selected row by one, and lower it at each
tight neighbor by one. Every other allowed edge has integral slack
at least one. At a maximum this gives Hall's inequality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Assignment

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A : Finset U} {c : U → U → ℤ} {r s : U → ℤ}

private theorem indicator {S : Finset U} (sub : S ⊆ A) :
    (∑ x ∈ A, if x ∈ S then (1 : ℤ) else 0) = S.card := by
  rw [sum_ite_mem, inter_eq_right.mpr sub]
  simp

theorem tight (good : Feasible E A c r s)
    (best : ∀ r' s', Feasible E A c r' s' → price A r' s' ≤ price A r s) :
    Covers (fun x y ↦ E x y ∧ r x + s y = c x y) A := by
  let F := fun x : A ↦ A.filter (fun y ↦ E x y ∧ r x + s y = c x y)
  have hall (S : Finset A) : S.card ≤ (S.biUnion F).card := by
    let T := S.image (fun x : A ↦ x.val)
    let N := S.biUnion F
    have rows : T ⊆ A := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact i.property
    have cols : N ⊆ A := by
      intro y hy
      obtain ⟨i, _, h⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp h).1
    let r' := fun x ↦ r x + if x ∈ T then 1 else 0
    let s' := fun y ↦ s y - if y ∈ N then 1 else 0
    have feasible : Feasible E A c r' s' := by
      intro x hx y hy edge
      have le := good x hx y hy edge
      have tight_mem (h : x ∈ T) (eq : r x + s y = c x y) : y ∈ N := by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hy, edge, eq⟩⟩
      dsimp only [r', s']
      split_ifs with h k k
      · omega
      · have ne := mt (tight_mem h) k
        omega
      · omega
      · omega
    have bound := best _ _ feasible
    dsimp only [price, r', s'] at bound
    have size : T.card = S.card := card_image_of_injective _ Subtype.val_injective
    rw [sum_add_distrib, sum_sub_distrib, indicator rows, indicator cols, size] at bound
    change S.card ≤ N.card
    omega
  obtain ⟨f, inj, hit⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp hall
  let σ := fun x ↦ if h : x ∈ A then f ⟨x, h⟩ else x
  have val (x) (h : x ∈ A) : σ x = f ⟨x, h⟩ := dite_eq_left h
  have valid (x) (hx : x ∈ A) : σ x ∈ A ∧ E x (σ x) ∧ r x + s (σ x) = c x (σ x) := by
    rw [val _ hx]
    exact mem_filter.mp (hit ⟨x, hx⟩)
  have unique : Set.InjOn σ A := by
    intro x hx y hy eq
    rw [val _ hx, val _ hy] at eq
    exact congrArg Subtype.val (inj eq)
  have eq : A.image σ = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun x hx ↦ (valid x hx).1) (card_image_iff.mpr unique).ge
  refine ⟨σ, ⟨fun x hx ↦ (valid x hx).1, unique, ?_⟩, fun x hx ↦ (valid x hx).2⟩
  intro y hy
  have m : y ∈ A.image σ := eq.symm ▸ (show y ∈ A from hy)
  exact mem_image.mp m

end GroupOptimization.DeltaModularIP.Shared.Flow.Assignment

/-! # Symmetric assignment duality

The reverse permutation has the same cost. Its inequalities are
also tight since the total slack is zero. Adding both prices at
each vertex therefore yields an integer price for the doubled costs.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Assignment
open scoped Classical

theorem assignment {U : Type} (E : U → U → Prop) (A : Finset U)
    (sym : ∀ ⦃x y⦄, E x y → E y x) (c : U → U → ℤ) (sc : ∀ x y, c x y = c y x)
    (cover : Covers E A) :
    ∃ (σ : U → U) (u : U → ℤ), Set.BijOn σ A A ∧ (∀ x ∈ A, E x (σ x)) ∧
      (∀ x ∈ A, ∀ y ∈ A, E x y → u x + u y ≤ 2 * c x y) ∧
      (∀ x ∈ A, u x + u (σ x) = 2 * c x (σ x)) := by
  obtain ⟨r, s, good, best⟩ := Assignment.maximum cover c
  obtain ⟨σ, bij, hit⟩ := tight good best
  have rev (x) (hx : x ∈ A) : r (σ x) + s x ≤ c x (σ x) := by
    rw [sc]
    exact good _ (bij.mapsTo hx) x hx (sym (hit x hx).1)
  have reverse := (sum_eq_sum_iff_of_le rev).mp (by
    calc
      _ = ∑ x ∈ A, (r x + s (σ x)) := by
        rw [sum_add_distrib, perm_sum bij r, sum_add_distrib, perm_sum bij s]
      _ = _ := sum_congr rfl fun x hx ↦ (hit x hx).2)
  refine ⟨σ, fun x ↦ r x + s x, bij, fun x hx ↦ (hit x hx).1, ?_, ?_⟩
  · intro x hx y hy edge
    have fwd := good x hx y hy edge
    have back := (good y hy x hx (sym edge)).trans_eq (sc y x)
    dsimp only
    omega
  intro x hx
  have fwd := (hit x hx).2
  have back := reverse x hx
  dsimp only
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Price inequalities on the full vertex set

A sufficiently negative price handles vertices omitted from the
assignment problem. Any pointwise cheaper permutation is tight.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths

variable {I V U : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {n : ℕ}

namespace Prices

variable {E : U → U → Prop} {A : Finset U} {c : U → U → ℤ}

theorem extend (sym : ∀ ⦃x y⦄, E x y → E y x) (sc : ∀ x y, c x y = c y x)
    (nn : ∀ x y, 0 ≤ c x y) (cov : Covers E A) :
    ∃ (σ : U → U) (u : U → ℤ), Set.BijOn σ A A ∧ (∀ x ∈ A, E x (σ x)) ∧
      (∀ ⦃x y⦄, E x y → u x + u y ≤ 2 * c x y) ∧
      (∀ x ∈ A, u x + u (σ x) = 2 * c x (σ x)) := by
  obtain ⟨σ,u,bij,step,bound,tight⟩ := assignment E A sym c sc cov
  obtain ⟨b,_,upper⟩ := (insert 0 (A.image u)).exists_max_image id (insert_nonempty ..)
  have pos : 0 ≤ b := upper _ (mem_insert_self ..)
  have ub (x) (hx : x ∈ A) : u x ≤ b := upper _ (mem_insert_of_mem (mem_image_of_mem u hx))
  refine ⟨σ,(fun x ↦ if x ∈ A then u x else -b),bij,step,?_,?_⟩
  · intro x y e
    have h := nn x y
    dsimp only
    split_ifs with hx hy hy
    · exact bound _ hx _ hy e
    · have := ub _ hx
      omega
    · have := ub _ hy
      omega
    omega
  intro x hx
  simp only [ite_eq_left hx, ite_eq_left (show σ x ∈ A from bij.mapsTo hx)]
  exact tight _ hx

theorem transfer {σ τ : U → U} {u : U → ℤ}
    (first : Set.BijOn σ A A) (second : Set.BijOn τ A A)
    (tight : ∀ x ∈ A, u x + u (σ x) = 2 * c x (σ x))
    (bound : ∀ x ∈ A, u x + u (τ x) ≤ 2 * c x (τ x))
    (cheaper : ∀ x ∈ A, c x (τ x) ≤ c x (σ x)) :
    ∀ x ∈ A, u x + u (τ x) = 2 * c x (τ x) := by
  apply (sum_eq_sum_iff_of_le bound).mp
  refine le_antisymm (sum_le_sum bound) ?_
  calc
    _ ≤ ∑ x ∈ A, 2 * c x (σ x) :=
      sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (cheaper x hx) (by decide)
    _ = ∑ x ∈ A, (u x + u (σ x)) := sum_congr rfl fun x hx ↦ (tight x hx).symm
    _ = _ := by rw [sum_add_distrib, Assignment.perm_sum first u, sum_add_distrib,
      Assignment.perm_sum second u]

end Prices

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Blocking regular paths by the unrepresented exposed sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset DirectedPaths Relation
open scoped Classical

variable {V : Type} [Fintype V] {D : Digraph (State V)} {R Y : Finset (State V)}

private theorem retained {a : State V} (safe : a.1 ∉ obstructed R Y)
    (absent : mate a ∉ R) : a ∈ R ∧ a ∈ Y := by
  have site : a.1 ∈ sites R := by
    by_contra h
    exact safe (mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩)))
  obtain ⟨b,hb,eq⟩ := mem_image.mp site
  have ha : a ∈ R := by
    rcases mate_cases eq with rfl|rfl
    · exact hb
    · exact (absent hb).elim
  refine ⟨ha,?_⟩
  by_contra out
  exact safe (mem_union.mpr (.inr (mem_image.mpr
    ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,absent⟩,out⟩,rfl⟩)))

/-- The current exposed starting site is absent from the remaining suffix.
At a new exposed state the invariant restarts there. -/
private theorem last_retained (choice : Chosen D R Y) (L : List (State V))
    (a x : State V) (ha : a ∈ R) (hx : x ∈ Y)
    (reach : ReflTransGen (fun u v ↦ Edge D u v ∧ v ∈ R) x a)
    (old : x.1 ∉ L.map Prod.fst) (chain : (a :: L).IsChain D.Adj)
    (nd : (L.map Prod.fst).Nodup)
    (avoid : ∀ i ∈ L.map Prod.fst, i ∉ obstructed R Y) :
    (a :: L).getLast (by simp) ∈ R := by
  induction L generalizing a x with
  | nil => exact ha
  | cons b L ih =>
    obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have safe := avoid b.1 (List.mem_cons_self ..)
    have rest : ∀ i ∈ L.map Prod.fst, i ∉ obstructed R Y :=
      fun i hi ↦ avoid i (List.mem_cons_of_mem _ hi)
    by_cases hm : mate b ∈ R
    · have step : Edge D a (mate b) := .inr (by rwa [mate_twice])
      have lifted := reach.tail ⟨step,hm⟩
      have hb : b ∈ R := by
        by_contra out
        have hy := (retained (a := mate b) safe (by rwa [mate_twice])).2
        have eq := choice.2 x hx (mate b) hy lifted
        apply old
        rw [eq]
        exact List.mem_cons_self ..
      have back : Edge D (mate b) b := .inl (mate_twice b).symm
      exact ih b x hb hx (lifted.tail ⟨back,hb⟩)
        (fun h ↦ old (List.mem_cons_of_mem _ h)) tail nodup rest
    · obtain ⟨hb,hy⟩ := retained safe hm
      exact ih b b hb hy .refl fresh tail nodup rest

theorem blocksPaths :
    open Function in
    ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S R Y : Finset (State V)),
      Sheet S → R ⊆ available S → Chosen D R Y →
      ∀ L, RegularPath D S L → ¬ Disjoint (used L) (obstructed R Y) := by
  intro V _ D S R Y _ sub choice L path dis
  obtain ⟨chain,nd,ne,start,finish⟩ := path
  cases L with
  | nil => exact ne rfl
  | cons a L =>
    have avoid : ∀ i ∈ (a :: L).map Prod.fst, i ∉ obstructed R Y :=
      fun _ hi ↦ disjoint_left.mp dis (List.mem_toFinset.mpr hi)
    have absent : mate a ∉ R :=
      fun h ↦ (mem_sdiff.mp (sub h)).2 (mem_image_of_mem mate start)
    obtain ⟨ha,hy⟩ := retained (avoid a.1 (List.mem_cons_self ..)) absent
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have last := last_retained choice L a a ha hy .refl fresh chain nodup
      (fun i hi ↦ avoid i (List.mem_cons_of_mem _ hi))
    exact (mem_sdiff.mp (sub last)).2 (mem_image.mpr ⟨_,finish,mate_twice _⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # From Tutte barriers and port traces to odd terminal paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Function DirectedPaths
open scoped Classical

theorem oddPathPacking_of_barrier (matchings : (
    ∀ {U : Type} [Fintype U] (R : U → U → Prop), (∀ ⦃x y⦄, R x y → R y x) →
      ∀ (A : Finset U) (d : ℕ), Even (A.card + d) →
      (∃ X ⊆ A, X.card ≤ d ∧ Pairs R (A \ X)) ∨
        ∃ X B, Barrier R A X B ∧ X.card + d < B.card)) (size : (
    ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S X : Finset (State V))
      (B : Finset (Finset (State V))), Sheet S → Barrier (Edge D) (available S) X B →
      let R := available S \ X
      ∃ Y, Chosen D R Y ∧ (obstructed R Y).card + B.card ≤ S.card + X.card))
    (block : (
    ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S R Y : Finset (State V)),
      Sheet S → R ⊆ available S → Chosen D R Y →
      ∀ L, RegularPath D S L → ¬ Disjoint (used L) (obstructed R Y))) :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)),
      Displays f D → ∀ (S : Finset (State V)) (k : ℕ), Sheet S →
      (∃ P : Fin k → List (State V), (∀ i, RegularPath D S (P i)) ∧
        Pairwise (fun i j ↦ Disjoint (used (P i)) (used (P j)))) ∨
      ∃ H : Finset V, H.card < 2*k ∧ ∀ L, RegularPath D S L → ¬ Disjoint (used L) H := by
  intro V I _ f D display S k sheet
  by_cases few : S.card < 2*k
  · right
    refine ⟨sites S,lt_of_le_of_lt card_image_le few,?_⟩
    rintro L ⟨_,_,h,start,_⟩ dis
    exact disjoint_left.mp dis (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨L.head h,List.head_mem h,rfl⟩)) (mem_image_of_mem _ start)
  let d := S.card - 2*k
  have inv : Involutive (mate (V := V)) := fun x ↦ by simp [mate]
  have symm : ∀ ⦃x y⦄, Edge D x y → Edge D y x := by
    rintro x y (rfl|adj)
    · exact .inl (inv x).symm
    have := display.2 adj
    rw [inv] at this
    exact .inr this
  have even : Even ((available S).card + d) := by
    have count := card_le_univ S
    rw [Fintype.card_prod,Fintype.card_bool] at count
    rw [available,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inv.injective,
      card_univ,Fintype.card_prod,Fintype.card_bool]
    exact ⟨Fintype.card V - k,by unfold d; omega⟩
  rcases matchings _ symm _ d even with ⟨X,sub,bound,matched⟩|⟨X,B,barrier,large⟩
  · left
    obtain ⟨n,P,num,paths,apart⟩ := tracePairs f D display S X sheet sub (by
      convert matched using 1
      ext i
      simp)
    have enough : k ≤ n := by unfold d at bound; omega
    exact ⟨P ∘ Fin.castLE enough,fun i ↦ paths _,fun _ _ ne ↦
      apart (fun eq ↦ ne (Fin.ext (congrArg (@Fin.val n) eq)))⟩
  right
  obtain ⟨Y,chosen,bound⟩ := size D S X B sheet barrier
  exact ⟨_,by unfold d at large; omega,block D S _ Y sheet sdiff_subset chosen⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Odd terminal path packing in the two-sheeted lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Function DirectedPaths
open scoped Classical

theorem oddPathPacking :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)),
      Displays f D → ∀ (S : Finset (State V)) (k : ℕ), Sheet S →
      (∃ P : Fin k → List (State V), (∀ i, RegularPath D S (P i)) ∧
        Pairwise (fun i j ↦ Disjoint (used (P i)) (used (P j)))) ∨
      ∃ H : Finset V, H.card < 2*k ∧ ∀ L, RegularPath D S L → ¬ Disjoint (used L) H :=
  oddPathPacking_of_barrier matchBarrier barrierSize blocksPaths

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Adding a directed chain between two vertices of a strong set

A vertex on the chain reaches its end, and can be reached from the
start. Propagation along the chain uses simple paths, truncating an
existing path if the next vertex occurs earlier.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Center

open Finset Packing BrambleWall DirectedPaths
open scoped Classical

variable {V : Type} {D : Digraph V} {A : Finset V} {x y z : V}

private def Reaches (D : Digraph V) (A : Finset V) (x y : V) : Prop :=
  ∃ p : DirPath D, p.start = x ∧ p.finish = y ∧ ∀ v ∈ p.verts, v ∈ A

private theorem step (reach : Reaches D A x y) (e : D.Adj y z) (hz : z ∈ A) :
    Reaches D A x z := by
  obtain ⟨p, rfl, rfl, inside⟩ := reach
  by_cases seen : z ∈ p.verts
  · obtain ⟨s, t, eq⟩ := List.append_of_mem seen
    have pre : s ++ [z] <+: p.verts := ⟨t, by simp [eq]⟩
    refine ⟨⟨⟨s ++ [z], by simp, p.chain.prefix pre⟩, pre.nodup p.nodup⟩, ?_,
      List.getLast_append_singleton s, fun w hw ↦ inside w (pre.subset hw)⟩
    change (s ++ [z]).head _ = p.verts.head _
    apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, eq]
    cases s <;> simp
  have ch : (p.verts ++ [z]).IsChain D.Adj := by
    apply p.chain.append (by simp)
    simpa [List.getLast?_eq_some_getLast p.nonempty, DirPath.finish, DirWalk.finish] using e
  have nd := List.nodup_append'.mpr
    (show p.verts.Nodup ∧ [z].Nodup ∧ p.verts.Disjoint [z] from
      ⟨p.nodup, by simp, by simpa using seen⟩)
  refine ⟨⟨⟨_, by simp, ch⟩, nd⟩, List.head_append_of_ne_nil p.nonempty,
    List.getLast_append_singleton _, ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact inside _ h
  rwa [List.mem_singleton.mp h]

private theorem along {L : List V} (chain : L.IsChain D.Adj) (ne : L ≠ [])
    (inside : ∀ v ∈ L, v ∈ A) (start : Reaches D A x (L.head ne)) :
    ∀ v ∈ L, Reaches D A x v := by
  have ch : L.IsChain (fun u v ↦ D.Adj u v ∧ v ∈ A) :=
    chain.imp_of_mem_imp fun _ v _ hv e ↦ ⟨e, inside v hv⟩
  exact ch.induction (Reaches D A x) L (fun _ _ e h ↦ step h e.1 e.2) (fun _ ↦ start)

private theorem backwards {L : List V} (chain : L.IsChain D.Adj) (ne : L ≠ [])
    (P : V → Prop) (endpt : P (L.getLast ne))
    (prev : ∀ u ∈ L, ∀ v ∈ L, D.Adj u v → P v → P u) :
    ∀ v ∈ L, P v := by
  have ch : L.reverse.IsChain (fun v u ↦ u ∈ L ∧ v ∈ L ∧ D.Adj u v) :=
    List.isChain_reverse.mpr (chain.imp_of_mem_imp fun _ _ hu hv e ↦ ⟨hu, hv, e⟩)
  intro v hv
  exact ch.induction P L.reverse (fun a b e ↦ prev b e.1 a e.2.1 e.2.2)
    (fun _ ↦ by rwa [List.head_reverse]) v (List.mem_reverse.mpr hv)

theorem add_chain [DecidableEq V] (strong : SimpleIsStronglyConnectedSet D A) (live : Live D A)
    {L : List V} (chain : L.IsChain D.Adj) (ne : L ≠ [])
    (first : L.head ne ∈ A) (last : L.getLast ne ∈ A) :
    SimpleIsStronglyConnectedSet D (A ∪ L.toFinset) ∧ Live D (A ∪ L.toFinset) := by
  let B := A ∪ L.toFinset
  have sub : A ⊆ B := subset_union_left
  have mem (v) (hv : v ∈ L) : v ∈ B := mem_union_right _ (List.mem_toFinset.mpr hv)
  have some : B.Nonempty := ⟨_, sub first⟩
  refine ⟨⟨some, ?_⟩, ⟨some, ?_⟩⟩
  · intro x hx
    have refl : Reaches D B x x :=
      ⟨⟨⟨[x], by simp, by simp⟩, by simp⟩, rfl, rfl, by simpa [B] using hx⟩
    have enter : ∃ a ∈ A, Reaches D B x a := by
      rcases mem_union.mp hx with ha | hl
      · exact ⟨x, ha, refl⟩
      have tail := backwards chain ne (fun v ↦ Reaches D B x v → Reaches D B x (L.getLast ne))
        (fun h ↦ h) (fun _ _ v hv edge next prev ↦ next (step prev edge (mem v hv)))
      exact ⟨_, last, tail x (List.mem_toFinset.mp hl) refl⟩
    obtain ⟨a, ha, path⟩ := enter
    have reach (v) (hv : v ∈ A) : Reaches D B x v := by
      obtain ⟨p, start, finish, inside⟩ := strong.2 a ha v hv
      rw [← start] at path
      rw [← finish]
      exact along p.chain p.nonempty (fun w hw ↦ sub (inside w hw)) path _ (List.getLast_mem _)
    intro y hy
    rcases mem_union.mp hy with ha | hl
    · exact reach _ ha
    exact along chain ne mem (reach _ first) y (List.mem_toFinset.mp hl)
  have next (a) (ha : a ∈ A) : ∃ y ∈ B, D.Adj a y := by
    obtain ⟨y, hy, e⟩ := live.2 a ha
    exact ⟨y, sub hy, e⟩
  intro v hv
  rcases mem_union.mp hv with ha | hl
  · exact next _ ha
  exact backwards chain ne (fun u ↦ ∃ y ∈ B, D.Adj u y) (next _ last)
    (fun _ _ y hy e _ ↦ ⟨y, mem y hy, e⟩) v (List.mem_toFinset.mp hl)

end GroupOptimization.DeltaModularIP.Shared.Flow.Center

/-! # Containment, uniqueness and path closure of a center

A center contains every other center supported in its region.
Adding a chain between its vertices gives another live strong set in
the region, so the covering property forces the chain to stay inside.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Center

open Finset
open scoped Classical

variable {V I : Type} {f : I → Dart V} {S T : Finset (State V)} {R H : Finset V}

theorem contains (C : Center f R S) (B : Center f H T) (avoid : sites T ⊆ R) : T ⊆ S :=
  C.covers T avoid B.strong B.live

theorem between (C : Center f R S) (L : List (State V)) (chain : L.IsChain (directed f).Adj)
    (ne : L ≠ []) (live : ∀ x ∈ L, x.1 ∈ R) (first : L.head ne ∈ S) (last : L.getLast ne ∈ S) :
    ∀ x ∈ L, x ∈ S := by
  obtain ⟨strong, active⟩ := add_chain C.strong C.live chain ne first last
  have sub : sites (S ∪ L.toFinset) ⊆ R := by
    apply sites_sub.mpr
    apply union_subset (sites_sub.mp C.sub)
    exact fun x hx ↦ in_both.mpr (live x (List.mem_toFinset.mp hx))
  exact fun x hx ↦ C.covers _ sub strong active (mem_union_right _ (List.mem_toFinset.mpr hx))

end GroupOptimization.DeltaModularIP.Shared.Flow.Center

/-! # Reaching a center from both ends of a surviving path -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Access

open Finset DirectedPaths
open scoped Classical

variable {U : Type} {D : Digraph U}

private theorem join (p q : DirWalk D) (same : p.finish = q.start) :
    ∃ w : DirWalk D, w.start = p.start ∧ w.finish = q.finish ∧
      ∀ v, v ∈ w.verts ↔ v ∈ p.verts ∨ v ∈ q.verts := by
  let M := p.verts.dropLast
  have left : M ++ [q.start] = p.verts := by
    rw [← same]
    exact List.dropLast_append_getLast _
  have right : [q.start] ++ q.verts.tail = q.verts := List.cons_head_tail q.nonempty
  have ne : M ++ q.verts ≠ [] := by simp [q.nonempty]
  have chain : (M ++ q.verts).IsChain D.Adj := by
    have ch := List.IsChain.append_overlap (l₁ := M) (l₂ := [q.start]) (l₃ := q.verts.tail)
      (R := D.Adj) (by rw [left]; exact p.chain) (by rw [right]; exact q.chain) (by simp)
    simpa only [List.append_assoc, right] using ch
  refine ⟨⟨_, ne, chain⟩, ?_, List.getLast_append_of_ne_nil ne q.nonempty, ?_⟩
  · change (M ++ q.verts).head ne = p.verts.head _
    apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, ← left]
    cases M <;> simp [DirWalk.start, List.head?_eq_some_head q.nonempty]
  intro v
  change v ∈ M ++ q.verts ↔ _
  rw [← left, List.mem_append, List.mem_append, List.mem_singleton]
  have mem : q.start ∈ q.verts := List.head_mem _
  grind

variable {I V : Type} {f : I → Dart V} {R X : Finset V} {G : Digraph (State V)}
    {T : Finset (State V)}

theorem through (sub : G ≤ inside f R) (center : Center f (R \ X) T)
    (p : DirPath G) (inward : ∃ x ∈ T, WalkAvoiding G x p.start (both X))
    (outward : ∃ y ∈ T, WalkAvoiding G p.finish y (both X))
    (safe : p.toDirWalk.Avoids (both X)) : ∀ v ∈ p.verts, v ∈ T := by
  obtain ⟨x, hx, a, first, ha, avoidA⟩ := inward
  obtain ⟨y, hy, b, hb, last, avoidB⟩ := outward
  obtain ⟨w, left, right, mem⟩ := join a p.toDirWalk ha
  obtain ⟨L, source, sink, vertices⟩ := join w b (right.trans hb.symm)
  have initial : L.start ∈ T := by rwa [source, left, first]
  have final : L.finish ∈ T := by rwa [sink, last]
  have insideR : ∀ v ∈ L.verts, v.1 ∈ R := by
    apply L.chain.induction (fun v ↦ v.1 ∈ R) L.verts (fun _ _ e _ ↦ (sub e).2.1)
    exact fun _ ↦ (mem_sdiff.mp (sites_sub.mp center.sub initial |> in_both.mp)).1
  have live (v) (hv : v ∈ L.verts) : v.1 ∈ R \ X := by
    refine mem_sdiff.mpr ⟨insideR _ hv, fun hit ↦ ?_⟩
    have lost : v ∈ both X := in_both.mpr hit
    rw [vertices, mem] at hv
    exact hv.elim (fun h ↦ h.elim (fun h ↦ avoidA v h lost) (fun h ↦ safe v h lost))
      (fun h ↦ avoidB v h lost)
  intro v hv
  exact center.between L.verts (L.chain.imp fun _ _ h ↦ (sub h).2.2)
    L.nonempty live initial final _ ((vertices v).mpr (Or.inl ((mem v).mpr (Or.inr hv))))

end GroupOptimization.DeltaModularIP.Shared.Flow.Access

/-! # Counting failed connections at linkage endpoints

The forward estimate tests all selected starts inside the center.
The backward estimate tests all ends unable to reach the center.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Access

open Finset DirectedPaths
open scoped Classical

variable {U : Type} [DecidableEq U] {D : Digraph U} {s : ℕ} {a b : Fin s → U}

theorem forward (X T : Finset U) (inj : Function.Injective a)
    (transfer : ∀ S ⊆ univ.image a, S.card ≤
      ((univ.image b).filter (fun y ↦ ∃ x ∈ S, WalkAvoiding D x y X)).card + 2*X.card) :
    (univ.filter fun i ↦ ¬ ∃ x ∈ T, WalkAvoiding D x (b i) X).card ≤
      (univ.filter fun i ↦ a i ∉ T).card + 2*X.card := by
  let good := univ.filter (fun i ↦ a i ∈ T)
  let reach := univ.filter (fun i ↦ ∃ x ∈ T, WalkAvoiding D x (b i) X)
  have h := transfer (good.image a) (image_mono a (subset_univ _))
  rw [card_image_of_injective _ inj] at h
  have sub : ((univ.image b).filter (fun y ↦ ∃ x ∈ good.image a, WalkAvoiding D x y X))
      ⊆ reach.image b := by
    intro y hy
    obtain ⟨hit, x, hx, walk⟩ := mem_filter.mp hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hit
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, _, (mem_filter.mp hj).2, walk⟩, rfl⟩
  have le := h.trans (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _)
  have src : good.card + (univ.filter fun i ↦ a i ∉ T).card = s :=
    (card_filter_add_card_filter_not _).trans (card_univ.trans (Fintype.card_fin _))
  have dst : reach.card + (univ.filter fun i ↦ ¬ ∃ x ∈ T, WalkAvoiding D x (b i) X).card = s :=
    (card_filter_add_card_filter_not _).trans (card_univ.trans (Fintype.card_fin _))
  omega

theorem backward (X T : Finset U) (inj : Function.Injective a)
    (transfer : ∀ S ⊆ univ.image a, S.card ≤
      ((univ.image b).filter (fun y ↦ ∃ x ∈ S, WalkAvoiding D x y X)).card + 2*X.card) :
    (univ.filter fun i ↦ ¬ ∃ y ∈ T, WalkAvoiding D (a i) y X).card ≤
      (univ.filter fun i ↦ b i ∉ T).card + 2*X.card := by
  let bad := univ.filter (fun i ↦ ¬ ∃ y ∈ T, WalkAvoiding D (a i) y X)
  have h := transfer (bad.image a) (image_mono a (subset_univ _))
  rw [card_image_of_injective _ inj] at h
  have sub : ((univ.image b).filter (fun y ↦ ∃ x ∈ bad.image a, WalkAvoiding D x y X))
      ⊆ (univ.filter (fun i ↦ b i ∉ T)).image b := by
    intro y hy
    obtain ⟨hit, x, hx, walk⟩ := mem_filter.mp hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hit
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,
      fun mem ↦ (mem_filter.mp hj).2 ⟨_, mem, walk⟩⟩, rfl⟩
  exact h.trans (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _)

omit [DecidableEq U] in
theorem hits (P : Linkage D s) (X : Finset U) :
    (univ.filter (fun i ↦ ¬ (P.paths i).toDirWalk.Avoids X)).card ≤ X.card := by
  let B := univ.filter (fun i ↦ ¬ (P.paths i).toDirWalk.Avoids X)
  have hit (i : B) : ∃ x : X, x.val ∈ (P.paths i.val).verts := by
    have h := (mem_filter.mp i.property).2
    unfold DirWalk.Avoids at h
    push Not at h
    obtain ⟨x, hx, mem⟩ := h
    exact ⟨⟨x, mem⟩, hx⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact P.disjoint (fun same ↦ ne (Subtype.ext same)) (hf i) (by rw [eq]; exact hf j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

end GroupOptimization.DeltaModularIP.Shared.Flow.Access

/-! # Entering a state and leaving its opposite

Reversing a walk and taking mates leaves its physical sites unchanged.
It also preserves the center at the other endpoint.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {R X : Finset V}
    {T : Finset (State V)} {v : State V}

private theorem reverse_inside {x y : State V} (step : (inside f R).Adj x y) :
    (inside f R).Adj (mate y) (mate x) := by
  obtain ⟨hx, hy, i, edge⟩ := step
  refine ⟨hy, hx, i, ?_⟩
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  exact Or.inl ⟨mate_twice _, mate_twice _⟩

theorem exit_of_entry (cen : Center f (R \ X) T)
    (access : ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X)) :
    ∃ y ∈ T, WalkAvoiding (inside f R) (mate v) y (both X) := by
  obtain ⟨x, hx, p, rfl, rfl, safe⟩ := access
  have chain : (p.verts.reverse.map mate).IsChain (inside f R).Adj := by
    rw [List.isChain_map, List.isChain_reverse]
    exact p.chain.imp fun _ _ h ↦ reverse_inside h
  let q : DirWalk (inside f R) := ⟨_, by simp [p.nonempty], chain⟩
  refine ⟨_, cen.stable _ hx, q, ?_, ?_, ?_⟩
  · change (p.verts.reverse.map mate).head _ = _
    rw [List.head_map, List.head_reverse]
    rfl
  · change (p.verts.reverse.map mate).getLast _ = _
    rw [List.getLast_map, List.getLast_reverse]
    rfl
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  exact fun h ↦ safe _ (List.mem_reverse.mp hu) (in_both.mpr ((in_both (x := mate u)).mp h))

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Bounding unsafe requests by physical sites

A path can fail at either endpoint, but a physical site can belong to
only one path. Counting the projections of all inaccessible states
at once gives the coefficient c + 1.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset DirectedPaths
open scoped Classical

variable {V I : Type} {D : Digraph (State V)} {n : ℕ}
    {L : Fin n → List (State V)}

private theorem count_hits (apart : Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j))))
    (Y : Finset V) (B : Finset (Fin n)) (hit : ∀ i ∈ B, ∃ x ∈ Y, x ∈ used (L i)) :
    B.card ≤ Y.card := by
  have pick (i : B) : ∃ x : Y, x.val ∈ used (L i.val) := by
    obtain ⟨x, hx, mem⟩ := hit _ i.property
    exact ⟨⟨x, hx⟩, mem⟩
  choose g hg using pick
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (apart (fun e ↦ ne (Subtype.ext e))) (hg i) (by rw [eq]; exact hg j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

theorem safe_entries {f : I → Dart V} {R : Finset V} {b c : ℕ} {S : Finset (State V)}
    (sub : D ≤ inside f R) (entry : Entry f R b c S) (path : ∀ i, RegularPath D S (L i))
    (apart : Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j)))) :
    SafePaths f R b (c+1) L := by
  intro X small T center
  let bad := S.filter (fun v ↦ ¬ ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X))
  have size : (sites bad ∪ X).card ≤ (c+1)*X.card := by
    rw [Nat.add_mul, one_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (entry X small T center)) _)
  refine (count_hits apart (sites bad ∪ X) _ ?_).trans size
  intro i hi
  obtain ⟨_, v, hv, out⟩ := mem_filter.mp hi
  obtain ⟨chain, nodup, ne, first, last⟩ := path i
  let p : DirPath (inside f R) :=
    ⟨⟨L i, ne, chain.imp fun _ _ h ↦ sub h⟩, nodup.of_map _⟩
  by_contra none
  have avoid (u : State V) (hu : u ∈ L i) : u.1 ∉ sites bad ∪ X :=
    fun h ↦ none ⟨_, h, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hu, rfl⟩)⟩
  have good (u : State V) (hu : u ∈ S) (free : u.1 ∉ sites bad ∪ X) :
      ∃ x ∈ T, WalkAvoiding (inside f R) x u (both X) := by
    by_contra miss
    exact free (mem_union_left _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hu, miss⟩)))
  have enter := good _ first (avoid _ (List.head_mem _))
  have leave := exit_of_entry center (good _ last (avoid ((L i).getLast ne) (List.getLast_mem _)))
  rw [mate_twice] at leave
  have safe : p.toDirWalk.Avoids (both X) :=
    fun u hu mem ↦ avoid u hu (mem_union_right _ (in_both.mp mem))
  exact out (Access.through le_rfl center p enter leave safe v hv)

theorem safeRequest :
    open Matrix in
    ∀ {V I : Type} (f : I → Dart V) (R : Finset V) (b c : ℕ)
      (D : Digraph (State V)), D ≤ inside f R → ∀ S, Entry f R b c S →
      ∀ (n : ℕ) (L : Fin n → List (State V)), (∀ i, RegularPath D S (L i)) →
        Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j))) →
        SafePaths f R b (2*c+1) L := by
  intro V I f R b c D sub S entry n L path apart X small T center
  exact (safe_entries sub entry path apart X small T center).trans
    (Nat.mul_le_mul_right _ (by omega))

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # A mark between two subtrails

The first site of the second interval lies between every meeting in
the first interval and every meeting in the second. When the intervals
avoid deletion, two surviving centers force this mark into the center
of the remaining region.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.MarkIntervals

open Finset
open scoped Classical

variable {V I : Type} {f : I → Dart V} {R X : Finset V}
  {B : Finset (Finset (State V))} {S : Finset (State V)} {d : ℕ}
  {L U W : List (State V)}

theorem used_mem {x : State V} (hx : x ∈ L) : x.1 ∈ used L :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem through {m : State V} (C : Center f R S)
    (walk : Trail f R (U ++ m :: W)) (left : Meets U S) (right : Meets (m :: W) S) :
    m ∈ S := by
  obtain ⟨u, hu, start⟩ := left
  obtain ⟨w, hw, stop⟩ := right
  rcases List.mem_cons.mp hw with rfl | hw
  · exact stop
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  obtain ⟨c, e, rfl⟩ := List.append_of_mem hw
  let K := (u :: b ++ m :: c) ++ [w]
  have sub : K <:+: ((a ++ u :: b) ++ m :: (c ++ w :: e)) :=
    ⟨a, e, by simp [K]⟩
  exact C.between K (walk.1.infix sub) (by simp [K])
    (fun x hx ↦ walk.2.2 x (sub.subset hx)) (by simpa [K] using start)
    (by simpa [K] using stop) m (by simp [K])

private theorem meeting (family : ∀ T ∈ B, ∃ H ⊆ R, Center f H T)
    (rich : Eludes (touched B L) d) (size : X.card ≤ d) (C : Center f (R \ X) S) :
    Meets L S := by
  obtain ⟨T, mem, avoid⟩ := rich X size
  obtain ⟨ht, x, hx, xt⟩ := mem_filter.mp mem
  obtain ⟨H, sub, center⟩ := family T ht
  have inside := subset_sdiff.mpr ⟨center.sub.trans sub, avoid⟩
  exact ⟨x, hx, C.contains center inside xt⟩

theorem choose_mark (family : ∀ T ∈ B, ∃ H ⊆ R, Center f H T)
    (walk : Trail f R (U ++ W)) (left : Eludes (touched B U) d)
    (right : Eludes (touched B W) d) :
    ∃ m ∈ used (U ++ W), ∀ X : Finset V, X.card ≤ d → ∀ S, Center f (R \ X) S →
      Disjoint (used (U ++ W)) X → m ∈ sites S := by
  cases W with
  | nil =>
    obtain ⟨T, mem, _⟩ := right ∅ (by simp)
    obtain ⟨x, hx, _⟩ := (mem_filter.mp mem).2
    simp at hx
  | cons m W =>
    refine ⟨m.1, used_mem (by simp), ?_⟩
    intro X size S C avoid
    have clean : Trail f (R \ X) (U ++ m :: W) := by
      refine ⟨walk.1, walk.2.1, fun x hx ↦ mem_sdiff.mpr ⟨walk.2.2 x hx, ?_⟩⟩
      exact disjoint_left.mp avoid (used_mem hx)
    have inside := through C clean (meeting family left size C) (meeting family right size C)
    exact mem_image_of_mem _ inside

end GroupOptimization.DeltaModularIP.Shared.Flow.MarkIntervals

/-! # Charging a segment that leaves the center

Each such segment hits a deleted site or a mark missing from the
center. Otherwise both endpoints survive and the whole interval is
forced into the center. Disjoint segments charge distinct sites.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.MarkedSegments

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {A R X : Finset V} {T : Finset (State V)}
    {M : List (State V)} {n b d t : ℕ} {L : Fin t → List (State V)}

private theorem survives (C : Center f (R \ X) T) (block : Block A n M)
    (walk : Trail f R M) (avoid : Disjoint (used M) (X ∪ (A \ sites T))) :
    ∀ x ∈ M, x ∈ T := by
  have clean (x) (hx : x ∈ M) : x.1 ∉ X ∪ (A \ sites T) :=
    disjoint_left.mp avoid (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have onMark (x) (hx : x ∈ M) (hm : x.1 ∈ A) : x ∈ T := by
    apply stable_full C.stable
    by_contra miss
    exact clean x hx (mem_union_right _ (mem_sdiff.mpr ⟨hm, miss⟩))
  exact C.between M walk.1 block.ne
    (fun x hx ↦ mem_sdiff.mpr ⟨walk.2.2 x hx, fun hit ↦ clean x hx (mem_union_left _ hit)⟩)
    (onMark _ (List.head_mem _) block.start) (onMark _ (List.getLast_mem _) block.stop)

theorem safe (robust : Robust f R A d) (small : b < d)
    (ok : ∀ i, Block A n (L i) ∧ Trail f R (L i))
    (dis : Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j))) :
    SafePaths f R b 3 L := by
  intro X size T C
  let bad := X ∪ (A \ sites T)
  let lost := univ.filter fun i ↦ ∃ x ∈ L i, x ∉ T
  have hit (i : lost) : ∃ v : bad, v.val ∈ used (L i) := by
    obtain ⟨_, x, hx, miss⟩ := mem_filter.mp i.property
    have meet : ¬ Disjoint (used (L i)) bad :=
      fun avoid ↦ miss (survives C (ok i).1 (ok i).2 avoid x hx)
    obtain ⟨v, hv, hb⟩ := not_disjoint_iff.mp meet
    exact ⟨⟨v, hb⟩, hv⟩
  choose site mem using hit
  have inj : Function.Injective site := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (dis (fun h ↦ ne (Subtype.ext h))) (mem i) (eq.symm ▸ mem j)
  have le : lost.card ≤ bad.card := by simpa using Fintype.card_le_of_injective site inj
  have bound := robust.2 X (size.trans_lt small) T C
  exact le.trans ((card_union_le ..).trans (by omega))

end GroupOptimization.DeltaModularIP.Shared.Flow.MarkedSegments

/-! # Disjoint marked segments in the original direction

Use every marked state on each selected interval. Since the entire
trail has distinct physical sites, the union of the intervals lies
on one sheet and the mark count is preserved on passing to sets.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset MarkedSegments
open scoped Classical

theorem markedSegments :
    open Matrix in
    open DirectedPaths in
    ∀ {I V : Type} (f : I → Dart V) (R A : Finset V) (b n d t : ℕ),
      0 < n → b < d → t*n ≤ d → Robust f R A d →
        ∀ M, Trail f R M → A ⊆ used M →
        ∃ (L : Fin t → List (State V)) (S : Fin t → Finset (State V)), Segments f R A b n L S := by
  intro I V f R A b n d t pos small size robust M walk sub
  obtain ⟨L, ok, dis⟩ := intervals t pos walk
    (size.trans (robust.1.symm.trans_le (length_marks sub)))
  have insideM (x) (hx : x ∈ forward L) : x ∈ M := by
    obtain ⟨i, _, mem⟩ := mem_biUnion.mp hx
    exact (ok i).2.2 x (List.mem_toFinset.mp mem)
  let S (i) := (marks A (L i)).toFinset
  refine ⟨L, S, ⟨⟨?_, dis⟩, safe robust small (fun i ↦ ⟨(ok i).1, (ok i).2.1⟩) dis,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨block, trail, _⟩ := ok i
    exact ⟨block.ne, trail.1.imp_of_mem_imp fun x y hx hy edge ↦
      ⟨trail.2.2 x hx, trail.2.2 y hy, edge⟩, trail.2.1⟩
  · intro x hx hm
    exact mate_distinct x (List.inj_on_of_nodup_map walk.2.1 (insideM _ hm) (insideM _ hx) rfl)
  · exact fun _ _ hx ↦ List.mem_toFinset.mpr (mem_marks.mp (List.mem_toFinset.mp hx)).1
  · intro i v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact (mem_marks.mp (List.mem_toFinset.mp hx)).2
  intro i
  have nd : (L i).Nodup := List.Nodup.of_map _ (ok i).2.1.2.1
  have simple : (marks A (L i)).Nodup := nd.filter _
  exact (ok i).1.many.trans_eq (List.toFinset_card_of_nodup simple).symm

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Extracting a linkage from injective successors

If no target survives a deletion, every reachable vertex still has
a successor. These successors and all sources fit in the union of
the reachable and deleted sets. The two former sets are disjoint,
so at least as many vertices were deleted as there are sources.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.ExtractPorts

open DirectedPaths Finset
open scoped Classical

variable {U : Type} {D : Digraph U} {S T X : Finset U}

private theorem extend {s x y : U} (h : WalkAvoiding D s x X)
    (step : x = y ∨ D.Adj x y) (safe : y ∉ X) : WalkAvoiding D s y X := by
  rcases step with rfl | edge
  · exact h
  obtain ⟨p, rfl, rfl, avoid⟩ := h
  have chain : (p.verts ++ [y]).IsChain D.Adj := by
    apply p.chain.append (by simp)
    simpa [List.getLast?_eq_some_getLast p.nonempty, DirWalk.finish] using edge
  let q : DirWalk D := ⟨_, by simp, chain⟩
  refine ⟨q, List.head_append_of_ne_nil p.nonempty, List.getLast_append_singleton _, ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact avoid z hz
  · rwa [List.mem_singleton.mp hz]

theorem linkage [Fintype U] [DecidableEq U] (f : U → U)
    (inj : ∀ x ∉ T, ∀ y ∉ T, f x = f y → x = y)
    (miss : ∀ x ∉ T, f x ∉ S)
    (step : ∀ x ∉ T, x = f x ∨ D.Adj x (f x)) :
    ∃ L : Linkage D S.card, L.starts ⊆ S ∧ L.ends ⊆ T := by
  apply (setMenger D S T S.card).mpr
  intro X small
  by_contra no
  let R := univ.filter fun x ↦ ∃ s ∈ S, WalkAvoiding D s x X
  have reach (x) : x ∈ R ↔ ∃ s ∈ S, WalkAvoiding D s x X := by simp [R]
  have away (x) (hx : x ∈ R) : x ∉ T := by
    obtain ⟨s, hs, path⟩ := (reach x).mp hx
    exact fun hit ↦ no ⟨s, hs, x, hit, path⟩
  have dis : Disjoint S (R.image f) := by
    apply disjoint_left.mpr
    intro y hy hit
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hit
    exact miss x (away x hx) hy
  have onR : Set.InjOn f R := fun x hx y hy ↦ inj x (away x hx) y (away y hy)
  have sub : S ∪ R.image f ⊆ R ∪ X := by
    intro y hy
    by_cases hit : y ∈ X
    · exact mem_union_right _ hit
    apply mem_union_left
    apply (reach y).mpr
    rcases mem_union.mp hy with hs | hi
    · let p : DirWalk D := ⟨[y], by simp, by simp⟩
      exact ⟨y, hs, p, rfl, rfl, by simpa [DirWalk.Avoids, p]⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨s, hs, path⟩ := (reach x).mp hx
    exact ⟨s, hs, extend path (step x (away x hx)) hit⟩
  have bound := (card_le_card sub).trans (card_union_le R X)
  rw [card_union_of_disjoint dis, card_image_of_injOn onR] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.ExtractPorts

/-! # Reading directed paths from a port permutation

Follow each permutation step by the mate involution. Fixed points
need no arc. All other steps use arcs of the original digraph,
and restricting to these arcs keeps the permutation as a witness
for every step of the extracted paths.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

namespace ExtractPorts

private theorem arc_adj {U : Type} {D : Digraph U} {p : DirWalk D} {x y : U}
    (arc : p.HasArc x y) : D.Adj x y := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp arc
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact p.chain.getElem i (by omega)

theorem lift {U : Type} [DecidableEq U] {D H : Digraph U} {S T : Finset U}
    (joins : ∃ L : Linkage H S.card, L.starts ⊆ S ∧ L.ends ⊆ T)
    (size : T.card ≤ S.card) (sub : H ≤ D) :
    ∃ M : Linkage D S.card, M.starts = S ∧ M.ends = T ∧ M.arcGraph ≤ H := by
  obtain ⟨L, left, right⟩ := joins
  let path (p : DirPath H) : DirPath D :=
    ⟨⟨p.verts, p.nonempty, p.chain.imp_of_mem_imp fun _ _ _ _ e ↦ sub e⟩, p.nodup⟩
  let M : Linkage D S.card := ⟨fun i ↦ path (L.paths i), L.disjoint⟩
  refine ⟨M, eq_of_subset_of_card_le left (LinkCover.starts_card L).ge,
    eq_of_subset_of_card_le right (size.trans_eq (LooseCover.ends_card L).symm), ?_⟩
  rintro x y ⟨i, arc⟩
  exact arc_adj (p := (L.paths i).toDirWalk) arc

end ExtractPorts

theorem extractPorts {V : Type} [Fintype V] {D : Digraph (State V)} {S : Finset (State V)}
    (_sheet : Sheet S) {σ : State V → State V} (bij : Set.BijOn σ (available S) (available S))
    (edge : ∀ x ∈ available S, Edge D x (σ x)) :
    ∃ L : Linkage D S.card, L.starts = S ∧ L.ends = S.image mate ∧
      ∀ ⦃x y⦄, L.arcGraph.Adj x y → x ∈ available S ∧ σ x = mate y := by
  let H : Digraph (State V) := ⟨fun x y ↦ D.Adj x y ∧ x ∈ available S ∧ σ x = mate y⟩
  have avail (x) (hx : x ∉ S.image mate) : x ∈ available S := mem_sdiff.mpr ⟨mem_univ _, hx⟩
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  have joins : ∃ L : Linkage H S.card, L.starts ⊆ S ∧ L.ends ⊆ S.image mate := by
    apply ExtractPorts.linkage (fun x ↦ mate (σ x))
    · exact fun x hx y hy eq ↦ bij.2.1 (avail x hx) (avail y hy) (inj eq)
    · intro x hx hit
      have mem : σ x ∈ available S := bij.1 (avail x hx)
      exact (mem_sdiff.mp mem).2 (mem_image.mpr ⟨_, hit, mate_twice _⟩)
    intro x hx
    rcases edge x (avail x hx) with fixed | arc
    · exact Or.inl (by rw [fixed, mate_twice])
    exact Or.inr ⟨arc, avail x hx, (mate_twice _).symm⟩
  obtain ⟨M, left, right, arcs⟩ :=
    ExtractPorts.lift (D := D) joins card_image_le (fun _ _ e ↦ e.1)
  exact ⟨M, left, right, fun _ _ arc ↦ (arcs arc).2⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Unit cost for transitions outside the reference graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths

variable {I V U : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {n : ℕ}

namespace Prices

def fare (H : Digraph (State V)) (x y : State V) : ℤ := if Edge H x y then 0 else 1

theorem nonneg (H : Digraph (State V)) (x y) : 0 ≤ fare H x y := by
  unfold fare
  split <;> decide

theorem symmetric (d : Displays f H) (x y) : fare H x y = fare H y x := by
  simp only [fare,show Edge H x y ↔ Edge H y x from ⟨d.symmetric,d.symmetric⟩]

theorem free (a : H.Adj x y) : fare H x (mate y) = 0 := by
  exact ite_eq_left (show Edge H x (mate y) from Or.inr (by rw [mate_twice]; exact a))

theorem charged (ne : x ≠ y) (a : ¬ H.Adj x y) : fare H x (mate y) = 1 := by
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  unfold fare
  apply ite_eq_right
  rintro (e | e)
  · exact ne (inj e.symm)
  rw [mate_twice] at e
  exact a e

theorem base (H : Digraph (State V)) (x) : fare H x (mate x) = 0 :=
  ite_eq_left (show Edge H x (mate x) from Or.inl rfl)

theorem timetable (sub : H ≤ D) {L : Linkage D n} {u : State V → ℤ}
    (ok : ∀ ⦃x y⦄, Edge D x y → u x + u y ≤ 2 * fare H x y)
    (touch : ∀ ⦃x y⦄, L.arcGraph.Adj x y → x ≠ y ∧ u x + u (mate y) = 2 * fare H x (mate y))
    (skip : ∀ x, ¬ L.UsesVertex x → u x + u (mate x) = 0) :
    Timed H u L := by
  constructor
  · intro x
    have h := ok (show Edge D x (mate x) from Or.inl rfl)
    rw [base] at h
    unfold tin tout
    omega
  · intro x hx
    by_contra bad
    have := skip x bad
    unfold tin tout at hx
    omega
  · intro x y a
    have h := ok (show Edge D x (mate y) from Or.inr (by rw [mate_twice]; exact sub a))
    rw [free a] at h
    unfold tin tout
    omega
  · intro x y a
    have h := (touch a).2
    have := nonneg H x (mate y)
    unfold tin tout
    omega
  intro x y a b
  obtain ⟨ne,e⟩ := touch a
  rw [charged ne b] at e
  unfold tin tout
  omega

end Prices

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Time intervals along a linkage

The times on consecutive vertices do not overlap in their interiors.
Equality across several steps forces each step to be free, so any
property invariant along free arcs agrees at both ends.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

variable {V : Type} {D H : Digraph (State V)} {u : State V → ℤ} {n : ℕ} {L : Linkage D n}

private theorem Timed.compare (h : Timed H u L) {i : Fin n} {x y : State V}
    (mx : x ∈ (L.paths i).verts) (my : y ∈ (L.paths i).verts) (ne : x ≠ y)
    (P : State V → Prop) (cl : ∀ ⦃v w⦄, H.Adj v w → (P v ↔ P w)) :
    (tout u x ≤ tin u y ∧ (tout u x = tin u y → (P x ↔ P y))) ∨
    (tout u y ≤ tin u x ∧ (tout u y = tin u x → (P y ↔ P x))) := by
  let R := fun v w ↦ tout u v ≤ tin u w ∧ (tout u v = tin u w → (P v ↔ P w))
  have trans : Trans R R R := by
    constructor
    intro v w z a b
    have mid := h.node w
    refine ⟨a.1.trans (mid.trans b.1), fun eq ↦ ?_⟩
    have left := a.1
    have right := b.1
    exact (a.2 (by omega)).trans (b.2 (by omega))
  have chain : (L.paths i).verts.IsChain R := by
    apply (Clip.self_chain L i).imp
    intro v w e
    exact ⟨h.step e, fun eq ↦ cl (by_contra fun bad ↦ (h.paid e bad).ne eq)⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp my
  rcases lt_trichotomy j k with lt | eq | gt
  · exact Or.inl (chain.pairwise.rel_getElem_of_lt hj hk lt)
  · subst k
    exact (ne rfl).elim
  exact Or.inr (chain.pairwise.rel_getElem_of_lt hk hj gt)

theorem Timed.level (h : Timed H u L) {i : Fin n} {x y : State V} {a : ℤ}
    (mx : x ∈ (L.paths i).verts) (my : y ∈ (L.paths i).verts)
    (ix : tin u x = a) (ox : tout u x = a) (iy : tin u y = a) (oy : tout u y = a)
    (P : State V → Prop) (cl : ∀ ⦃v w⦄, H.Adj v w → (P v ↔ P w)) : P x ↔ P y := by
  by_cases eq : x = y
  · rw [eq]
  rcases h.compare mx my eq P cl with left | right
  · exact left.2 (ox.trans iy.symm)
  exact (right.2 (oy.trans ix.symm)).symm

private theorem Timed.cut (h : Timed H u L) (S : Finset (State V))
    (cross : ∀ x ∈ S, ∀ y ∈ S, tin u x < tout u y) : S.card ≤ n := by
  have path (x : S) : ∃ i, x.val ∈ (L.paths i).verts :=
    h.used _ (cross _ x.property _ x.property)
  choose f mem using path
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have mx := mem x
    rw [eq] at mx
    rcases h.compare mx (mem y) ne (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl) with a | b
    · exact (cross _ y.property _ x.property).not_ge a.1
    exact (cross _ x.property _ y.property).not_ge b.1
  simpa using Fintype.card_le_of_injective f inj

theorem timeCuts {V : Type} [Fintype V] {D H : Digraph (State V)} {u : State V → ℤ}
    {n : ℕ} {L : Linkage D n} (h : Timed H u L) (a : ℤ) :
    (univ.filter (fun x ↦ tin u x ≤ a ∧ a < tout u x)).card ≤ n ∧
    (univ.filter (fun x ↦ tin u x < a ∧ a ≤ tout u x)).card ≤ n := by
  constructor
  · exact h.cut _ fun _ hx _ hy ↦ (mem_filter.mp hx).2.1.trans_lt (mem_filter.mp hy).2.2
  exact h.cut _ fun _ hx _ hy ↦ (mem_filter.mp hx).2.1.trans_le (mem_filter.mp hy).2.2

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Relative minimality survives passage to each strict time side -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths

variable {I V U : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {n : ℕ}

theorem twoCuts :
    ∀ {V : Type} [Fintype V] {D H : Digraph (State V)} {u : State V → ℤ}
      {n : ℕ} {L : Linkage D n}, Timed H u L → ∀ a : ℤ,
      (univ.filter (fun x ↦ tin u x ≤ a ∧ a < tout u x)).card ≤ n ∧
      (univ.filter (fun x ↦ tin u x < a ∧ a ≤ tout u x)).card ≤ n := @timeCuts

theorem sideMinimal :
    ∀ {V : Type} {D H G : Digraph (State V)} {u : State V → ℤ} {n : ℕ} (P : Linkage D n),
      Timed H u P → RelMinimal P G → ∀ b, let A := side u b
      (∀ x ∈ A, mate x ∉ A) ∧ ∃ k, ∃ Q : Linkage D k,
        k ≤ n ∧ OnSide P A Q ∧ RelMinimal Q (spanIn G A) := by
  intro V D H G u n P t min b
  constructor
  · intro x hx hm
    have h := t.node x
    cases b <;> simp only [side, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, tin, tout,
      mate_twice] at hx hm <;> unfold tin tout at h <;> omega
  cases b
  · apply prefixMinimal P (side u false) min
    intro x y a h
    exact (t.step a).trans_lt ((t.node y).trans_lt (show tout u y < 0 from h))
  apply suffixMinimal P (side u true) min
  intro x y a h
  exact (show 0 < tin u x from h).trans_le ((t.node x).trans (t.step a))

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Passing to a subfamily and an induced digraph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tracks

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall

variable {U : Type} {D H : Digraph U} {m n r : ℕ}

def pick (P : Linkage D m) (e : Fin n ↪ Fin m) : Linkage D n :=
  ⟨fun i ↦ P.paths (e i), fun _ _ ne ↦ P.disjoint (e.injective.ne ne)⟩

theorem pick_arcs (P : Linkage D m) (e : Fin n ↪ Fin m) :
    (pick P e).arcGraph ≤ P.arcGraph := by
  rintro _ _ ⟨i,a⟩
  exact ⟨e i,a⟩

theorem pick_ends [DecidableEq U] (P : Linkage D m) (e : Fin n ↪ Fin m) :
    (pick P e).starts ⊆ P.starts ∧ (pick P e).ends ⊆ P.ends := by
  constructor <;> intro x hx <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hx <;>
    exact mem_image.mpr ⟨e i,mem_univ _,rfl⟩

theorem pick_heavy (P : Linkage D m) (Q : Linkage D r) (z : ℕ) (e : Fin n ↪ Fin m) :
    heavy (pick P e) Q z ⊆ heavy P Q z := by
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans ?_⟩
  exact card_le_card_of_injOn e (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    e.injective.injOn

theorem underlying (P : Linkage D m) : P.arcGraph ≤ D := by
  rintro x y ⟨i,h⟩
  exact Clip.chain_iff.mp (P.paths i).chain x y h

def regard (P : Linkage D m) (h : P.arcGraph ≤ H) : Linkage H m :=
  ⟨fun i ↦ ⟨⟨_,(P.paths i).nonempty,(Clip.self_chain P i).imp fun _ _ a ↦ h a⟩,
    (P.paths i).nodup⟩, P.disjoint⟩

theorem supported {P : Linkage D m} {A : Set U}
    (h : ∀ i, ∀ x ∈ (P.paths i).verts, x ∈ A) : P.arcGraph ≤ spanIn D A := by
  rintro _ _ ⟨i,a⟩
  obtain ⟨l,r⟩ := List.of_mem_zip a
  exact ⟨underlying P ⟨i,a⟩,h i _ l,h i _ (List.mem_of_mem_tail r)⟩

theorem clipped {P : Linkage D m} {C : Linkage D r} {A : Set U} (h : OnSide P A C) :
    C.arcGraph ≤ spanIn D A := by
  obtain ⟨_,mem,_⟩ := h
  exact supported fun i x hx ↦ ((mem i x).mp hx).2

end GroupOptimization.DeltaModularIP.Shared.Flow.Tracks

end

/-! # Robustness on smaller paths and sparse contacts inside a sheet -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

open Tracks

theorem Anchored.shrink (h : Anchored f R b c Q) (P : Linkage G m) (e : Fin m ↪ Fin r)
    (sub : ∀ i, (P.paths i).verts ⊆ (Q.paths (e i)).verts) : Anchored f R b c P := by
  intro X size T center
  refine le_trans ?_ (h X size T center)
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro i hi
  obtain ⟨x,mx,bad⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,x,sub i mx,bad⟩

theorem Anchored.pick (h : Anchored f R b c Q) (e : Fin m ↪ Fin r) :
    Anchored f R b c (Tracks.pick Q e) := h.shrink _ e (fun _ _ hx ↦ hx)

theorem Anchored.cut {A : Set (State V)} (h : Anchored f R b c Q)
    (cut : OnSide Q A P) : Anchored f R b c P := by
  obtain ⟨e,mem,_⟩ := cut
  exact h.shrink _ e fun i x hx ↦ ((mem i x).mp hx).1

theorem SparseSheet.inside_arms (h : SparseSheet f R b c z K) (region : D ≤ inside f R)
    {A : Set (State V)} (sheet : ∀ x ∈ A, mate x ∉ A) (hp : P.arcGraph ≤ spanIn D A)
    (hq : Q.arcGraph ≤ spanIn D A) (pos : 1 ≤ m) (anc : Anchored f R b c Q)
    (min : RelMinimal P Q.arcGraph) : ¬ CommonContacts P Q z (K*m) := by
  have sub : spanIn D A ≤ inside f R := fun _ _ h ↦ region h.1
  have one : OneSheet (spanIn D A) := ⟨A,sheet,fun _ _ e ↦ e.2⟩
  exact h _ sub one (regard P hp) (regard Q hq) pos anc min

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Routing around a set of physical sites

Keep paths whose projections avoid the blocked sites. Conversely a
regular route from a sheet to its mate has at least one step, so the
arc restrictions cover all its vertices, including the endpoints.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset Tracks
open scoped Classical

variable {V : Type} {D : Digraph (State V)}

theorem avoidSites {n k : ℕ} {S T : Finset (State V)} (P : Linkage D n)
    (left : P.starts ⊆ S) (right : P.ends ⊆ T) (X : Finset V)
    (size : k + (univ.filter (fun i ↦ ¬ Disjoint (used (P.paths i).verts) X)).card ≤ n) :
    Joins (spanIn D {v | v.1 ∉ X}) S T k := by
  let free := fun i ↦ Disjoint (used (P.paths i).verts) X
  have count := card_filter_add_card_filter_not (s := univ) free
  rw [card_univ, Fintype.card_fin] at count
  have enough : k ≤ (univ.filter free).card := Nat.le_of_add_le_add_right (size.trans_eq count.symm)
  obtain ⟨I, sub, eq⟩ := exists_subset_card_eq enough
  let e := (I.orderEmbOfFin eq).toEmbedding
  have allowed : (pick P e).arcGraph ≤ spanIn D {v | v.1 ∉ X} := by
    apply supported
    intro i x hx
    have dis := (mem_filter.mp (sub (I.orderEmbOfFin_mem eq i))).2
    have m : x.1 ∈ used (P.paths (e i)).verts :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    exact disjoint_left.mp dis m
  have start (i) : (P.paths i).start ∈ S := left (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have finish (i) : (P.paths i).finish ∈ T := right (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  let : DecidableEq (State V) := Classical.typeDecidableEq _
  refine ⟨regard _ allowed, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact start (e i)
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact finish (e i)

theorem regularOutside {S : Finset (State V)} {X : Finset V} {L : List (State V)}
    (sheet : Sheet S) (h : RegularPath (spanIn D {v | v.1 ∉ X}) S L) :
    RegularPath D S L ∧ Disjoint (used L) X := by
  refine ⟨⟨h.1.imp (fun _ _ e ↦ e.1), h.2⟩, ?_⟩
  obtain ⟨chain, _, ne, first, last⟩ := h
  have start : (L.head ne).1 ∉ X := by
    match L with
    | [] => contradiction
    | [x] => exact (sheet x first last).elim
    | _ :: _ :: _ => exact (List.isChain_cons_cons.mp chain).1.2.1
  have outside : ∀ x ∈ L, x.1 ∉ X :=
    chain.induction (fun x ↦ x.1 ∉ X) L (fun _ _ e _ ↦ e.2.2) (fun _ ↦ start)
  apply disjoint_left.mpr
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact outside x hx

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Selecting one reference that is light for all remaining requests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}

theorem Joins.thin {U : Type} {D : Digraph U} {S T : Finset U}
    (h : Joins D S T n) (le : k ≤ n) : Joins D S T k := by
  obtain ⟨P,hs,ht⟩ := h
  obtain ⟨l,r⟩ := Tracks.pick_ends P (Fin.castLEEmb le)
  exact ⟨_,l.trans hs,r.trans ht⟩

theorem select_light (light : PhysicalLight f R b c z B) (region : D ≤ inside f R)
    (disp : Displays f D) (paths : PhysicalPaths D L) (safe : SafePaths f R b c L)
    {A : Fin m → Finset (State V)}
    (req : ∀ i, Sheet (A i) ∧ Joins D (A i) ((A i).image mate) k)
    (size : m * B k < r) :
    ∃ j, ∀ i, ∃ P : Linkage D k, P.starts ⊆ A i ∧ P.ends ⊆ (A i).image mate ∧
      (univ.filter (fun a ↦ ¬ Disjoint (used (P.paths a).verts) (used (L j)))).card < z := by
  choose P hs ht cost using fun i ↦
    light D region disp L paths safe (A i) k (req i).1 (req i).2
  let bad i := crowded (P i) L z
  have count : (univ.biUnion bad).card < (univ : Finset (Fin r)).card := calc
    _ ≤ ∑ i, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, B k := sum_le_sum fun i _ ↦ cost i
    _ < _ := by simpa using size
  obtain ⟨j,_,good⟩ := exists_mem_notMem_of_card_lt_card count
  refine ⟨j,fun i ↦ ⟨P i,hs i,ht i,?_⟩⟩
  exact lt_of_not_ge fun h ↦ good (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,h⟩⟩)

theorem Entry.mono {T : Finset (State V)} (h : Entry f R b c S) (sub : T ⊆ S) :
    Entry f R b c T := by
  intro X size A center
  exact le_trans (card_le_card (filter_subset_filter _ sub)) (h X size A center)

theorem RegularPath.mono {T : Finset (State V)} {l : List (State V)}
    (h : RegularPath D T l) (sub : T ⊆ S) : RegularPath D S l := by
  obtain ⟨chain,nodup,ne,left,right⟩ := h
  exact ⟨chain,nodup,ne,sub left,sub right⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Deleting both states along a selected path and restoring it -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}

theorem Displays.delete (h : Displays f D) (X : Finset V) :
    Displays f (spanIn D {v | v.1 ∉ X}) :=
  ⟨fun _ _ a ↦ h.1 a.1,fun _ _ a ↦ ⟨h.2 a.1,a.2.2,a.2.1⟩⟩

theorem Samples.cons {A : Fin (m+1) → Finset (State V)} {l : List (State V)}
    (sheet : ∀ i, Sheet (A i)) (first : RegularPath D (A 0) l)
    (rest : Samples (spanIn D {v | v.1 ∉ used l}) (fun i : Fin m ↦ A i.succ)) :
    Samples D A := by
  obtain ⟨L,path,dis⟩ := rest
  have ok (i : Fin m) := regularOutside (sheet _) (path i)
  refine ⟨Fin.cons l L,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact first
    | succ j => simpa only [Fin.cons_succ] using (ok j).1
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ] at *
  · exact (ne rfl).elim
  · exact (ok _).2.symm
  · exact (ok _).2
  exact dis (fun e ↦ ne (congrArg Fin.succ e))

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # A physical representative for each of a fixed number of requests

At each step obtain more disjoint references than the sum of the
heavy-reference budgets of the remaining requests. Only the contacts
on a single light reference are lost.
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

theorem simultaneous :
    ∀ (p z : ℕ) (B : ℕ → ℕ) (r : ℕ), ∃ n : ℕ, 0 < n ∧
      ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V) (b c : ℕ),
        (lift (Set.range f)).Pack univ p → PhysicalLight f R b (2*c+1) z B →
          Offers f R b c r n := by
  intro p z B r
  induction r with
  | zero =>
    exact ⟨1,by decide,fun _ _ _ _ _ _ _ _ _ _ _ ↦
      ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩⟩
  | succ r ih =>
    obtain ⟨k,_,prev⟩ := ih
    let q := k+z
    let n := q + p + 2*(r*B q + 1)
    refine ⟨n, by dsimp [n]; omega, ?_⟩
    intro V I inst f R b c pack light D reg disp A req
    obtain ⟨sh,entry,joins⟩ := req 0
    obtain ⟨T,sub,size,m,L,cnt,paths,dis⟩ := looseLinkage f D disp p pack _ n sh joins
    have physical : PhysicalPaths D L :=
      ⟨fun i ↦ ⟨(paths i).2.2.choose,(paths i).1,(paths i).2.1⟩,dis⟩
    have safe := safeRequest f R b c D reg T (entry.mono sub) m L paths dis
    have next (i : Fin r) : Sheet (A i.succ) ∧ Joins D (A i.succ) ((A i.succ).image mate) q :=
      ⟨(req _).1,(req _).2.2.thin (by dsimp [n]; omega)⟩
    obtain ⟨j,good⟩ := select_light light reg disp physical safe next
      (by dsimp [n] at size; omega)
    apply Samples.cons (fun i ↦ (req i).1) ((paths j).mono sub)
    apply prev f R b c pack light (spanIn D {v | v.1 ∉ used (L j)})
      (fun _ _ a ↦ reg a.1) (disp.delete _) (fun i ↦ A i.succ)
    intro i
    obtain ⟨P,left,right,small⟩ := good i
    exact ⟨(req _).1,(req _).2.1,avoidSites P left right (used (L j)) (Nat.add_le_add_left small.le k)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Cutting tracks while retaining all internal arcs

On a forward-closed side only the initial vertices outside the side
are dropped. Arcs starting on the side therefore survive intact.
Reversing the linkage gives the corresponding backward-closed case.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Clip

variable {U : Type} {D : Digraph U} {r : ℕ}

theorem trackLabel (Q : Linkage D r) (j : Fin r) {v w : U} (h : Q.arcGraph.Adj v w) :
    v ∈ (Q.paths j).verts ↔ w ∈ (Q.paths j).verts := by
  obtain ⟨i, arc⟩ := h
  obtain ⟨left, right⟩ := List.of_mem_zip arc
  have tail := List.mem_of_mem_tail right
  by_cases eq : i = j
  · subst j
    exact iff_of_true left tail
  exact iff_of_false (Q.disjoint eq left) (Q.disjoint eq tail)

private theorem retain {F L : List U} {x y : U} (outside : x ∉ F)
    (arc : (x, y) ∈ (F ++ L).zip (F ++ L).tail) :
    (x, y) ∈ L.zip L.tail := by
  induction F with
  | nil => exact arc
  | cons v F ih =>
    rw [List.mem_cons, not_or] at outside
    apply ih outside.2
    rw [List.cons_append, List.tail_cons] at arc
    cases eq : F ++ L with
    | nil => simp [eq] at arc
    | cons w R =>
      rw [eq, List.zip_cons_cons, List.mem_cons] at arc
      exact arc.resolve_left (fun h ↦ outside.1 (Prod.mk.inj h).1)

private theorem clipForward (Q : Linkage D r) (A : Set U)
    (closed : ∀ ⦃x y⦄, Q.arcGraph.Adj x y → x ∈ A → y ∈ A) :
    ∃ k, ∃ C : Linkage D k, OnSide Q A C ∧ C.arcGraph = spanIn Q.arcGraph A := by
  obtain ⟨k, C, e, cut, cover⟩ := extract Q A closed
  refine ⟨k, C, ⟨e, fun i ↦ (cut i).mem, cover⟩, ?_⟩
  ext x y
  constructor
  · rintro ⟨i, arc⟩
    obtain ⟨left, right⟩ := List.of_mem_zip arc
    exact ⟨chain_iff.mp ((self_chain Q _).suffix (cut i).sub) x y arc,
      (cut i).inside _ left, (cut i).inside _ (List.mem_of_mem_tail right)⟩
  rintro ⟨⟨i, arc⟩, hx, _⟩
  obtain ⟨j, rfl⟩ := cover i ⟨x, (List.of_mem_zip arc).1, hx⟩
  obtain ⟨F, split, out⟩ := (cut j).split
  unfold DirWalk.HasArc at arc
  rw [split] at arc
  exact ⟨j, retain (fun m ↦ out _ m hx) arc⟩

theorem clipTracks (Q : Linkage D r) (A : Set U)
    (closed : (∀ ⦃x y⦄, Q.arcGraph.Adj x y → x ∈ A → y ∈ A) ∨
      (∀ ⦃x y⦄, Q.arcGraph.Adj x y → y ∈ A → x ∈ A)) :
    ∃ k, ∃ C : Linkage D k, OnSide Q A C ∧ C.arcGraph = spanIn Q.arcGraph A := by
  rcases closed with forward | backward
  · exact clipForward Q A forward
  obtain ⟨k, C, ⟨e, mem, cover⟩, eq⟩ := clipForward (rev Q) A
    (fun _ _ h ↦ backward ((rev_arcs Q).mp h))
  refine ⟨k, rev C, ⟨e, ?_, ?_⟩, ?_⟩
  · simpa [rev] using mem
  · simpa [rev] using cover
  ext x y
  change (rev C).arcGraph.Adj x y ↔ Q.arcGraph.Adj x y ∧ x ∈ A ∧ y ∈ A
  rw [rev_arcs, eq]
  exact and_congr (rev_arcs Q) and_comm

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Reference tracks at time zero

A track with a strict jump contributes a distinct state to one of
the two half-open cuts. At a zero-duration contact, the label of the
reference track is constant along the level part of each linkage path.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset
open scoped Classical

variable {V : Type} {D : Digraph (State V)} {m r : ℕ}
  {P : Linkage D m} {Q : Linkage D r} {u : State V → ℤ}

private theorem levelTracks (h : Timed Q.arcGraph u P) :
    (univ.filter (fun j ↦ ∃ x ∈ (Q.paths j).verts,
      tin u x = 0 ∧ tout u x = 0 ∧ P.UsesVertex x)).card ≤ m := by
  let J := univ.filter fun j ↦ ∃ x ∈ (Q.paths j).verts,
    tin u x = 0 ∧ tout u x = 0 ∧ P.UsesVertex x
  have contact (j : J) : ∃ i, ∃ x ∈ (Q.paths j).verts,
      x ∈ (P.paths i).verts ∧ tin u x = 0 ∧ tout u x = 0 := by
    obtain ⟨x, hx, a, b, i, hi⟩ := (mem_filter.mp j.property).2
    exact ⟨i, x, hx, hi, a, b⟩
  choose f hit using contact
  have inj : Function.Injective f := by
    intro j k eq
    obtain ⟨x, xq, xp, ix, ox⟩ := hit j
    obtain ⟨y, yq, yp, iy, oy⟩ := hit k
    rw [eq] at xp
    have same := h.level xp yp ix ox iy oy (fun v ↦ v ∈ (Q.paths j).verts)
      (fun _ _ e ↦ trackLabel Q j e)
    exact Subtype.ext (by_contra fun ne ↦ Q.disjoint ne (same.mp xq) yq)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem jumpTracks {V : Type} [Fintype V] {D : Digraph (State V)} {m r : ℕ}
    {P : Linkage D m} {Q : Linkage D r} {u : State V → ℤ} (h : Timed Q.arcGraph u P) :
    (univ.filter (fun j ↦ ∃ x ∈ (Q.paths j).verts,
      tin u x ≤ 0 ∧ 0 ≤ tout u x ∧ tin u x < tout u x)).card ≤ 2*m := by
  let J := univ.filter fun j ↦ ∃ x ∈ (Q.paths j).verts,
    tin u x ≤ 0 ∧ 0 ≤ tout u x ∧ tin u x < tout u x
  let X := univ.filter fun x ↦ tin u x ≤ 0 ∧ 0 < tout u x
  let Y := univ.filter fun x ↦ tin u x < 0 ∧ 0 ≤ tout u x
  have contact (j : J) : ∃ x : ↥(X ∪ Y), x.val ∈ (Q.paths j).verts := by
    obtain ⟨x, hx, a, b, lt⟩ := (mem_filter.mp j.property).2
    have mem : x ∈ X ∪ Y := by
      simp only [X, Y, mem_union, mem_filter, mem_univ, true_and]
      omega
    exact ⟨⟨x, mem⟩, hx⟩
  choose f hit using contact
  have inj : Function.Injective f := by
    intro j k eq
    have hx := hit j
    rw [eq] at hx
    exact Subtype.ext (by_contra fun ne ↦ Q.disjoint ne hx (hit k))
  have le : J.card ≤ (X ∪ Y).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  obtain ⟨hx, hy⟩ := timeCuts h 0
  rw [two_mul]
  exact le.trans ((card_union_le _ _).trans (add_le_add hx hy))

theorem timeExceptions {V : Type} [Fintype V] {D : Digraph (State V)} {m r : ℕ}
    {P : Linkage D m} {Q : Linkage D r} {u : State V → ℤ} (h : Timed Q.arcGraph u P) :
    (univ.filter (fun j ↦ ∃ x ∈ (Q.paths j).verts, tin u x ≤ 0 ∧ 0 ≤ tout u x ∧
      (tin u x < tout u x ∨ P.UsesVertex x))).card ≤ 3*m := by
  rw [show 3*m = 2*m + m by omega]
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (add_le_add (jumpTracks h) (levelTracks h)))
  intro j hj
  obtain ⟨x, hx, a, b, used⟩ := (mem_filter.mp hj).2
  by_cases lt : tin u x < tout u x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, x, hx, a, b, lt⟩)
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, x, hx, by omega, by omega, used.resolve_left lt⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Transferring a rectangle of contacts to the restricted linkages -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths LinkageWall Finset
open scoped Classical

private theorem pull_indices {m k : ℕ} (e : Fin k ↪ Fin m) (I : Finset (Fin m))
    (survives : ∀ i ∈ I, ∃ j, e j = i) :
    ∃ T : Finset (Fin k), T.card = I.card ∧ ∀ j ∈ T, e j ∈ I := by
  refine ⟨I.preimage e e.injective.injOn, ?_, fun j hj ↦ mem_preimage.mp hj⟩
  have all : ∀ i ∈ I, i ∈ Set.range e := survives
  rw [card_preimage, filter_true_of_mem all]

theorem commonSide {U : Type} {D : Digraph U} {m r k l z K : ℕ}
    {P : Linkage D m} {Q : Linkage D r} {C : Linkage D k} {E : Linkage D l} {A : Set U}
    (p : OnSide P A C) (q : OnSide Q A E) (pos : 0 < z)
    (large : 2^m * (K*m) < (univ.filter (fun j ↦ z ≤ (univ.filter fun i ↦
      ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ A).card)).card) :
    1 ≤ k ∧ CommonContacts C E z (K*k) := by
  let F := fun j ↦ univ.filter fun i ↦
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ A
  let R := univ.filter fun j ↦ z ≤ (F j).card
  have size : (univ : Finset (Finset (Fin m))).card * (K*m) < R.card := by
    rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    exact large
  obtain ⟨B, _, many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := F) (fun _ _ ↦ mem_univ _) size
  let J := R.filter fun j ↦ F j = B
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt many)
  have enough : z ≤ B.card := by
    obtain ⟨mR, eq⟩ := mem_filter.mp hj₀
    rw [← eq]
    exact (mem_filter.mp mR).2
  obtain ⟨I, sub, card⟩ := exists_subset_card_eq enough
  obtain ⟨i₀, hi₀⟩ : I.Nonempty := card_pos.mp (card.symm ▸ pos)
  have meet (i) (hi : i ∈ I) (j) (hj : j ∈ J) :
      ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ A := by
    have m : i ∈ F j := by rw [(mem_filter.mp hj).2]; exact sub hi
    exact (mem_filter.mp m).2
  obtain ⟨e, left, pe⟩ := p
  obtain ⟨f, right, qf⟩ := q
  obtain ⟨T, ht, ti⟩ := pull_indices e I (by
    intro i hi
    obtain ⟨x, hx, _, ax⟩ := meet i hi j₀ hj₀
    exact pe i ⟨x, hx, ax⟩)
  obtain ⟨W, hw, wj⟩ := pull_indices f J (by
    intro j hj
    obtain ⟨x, _, hx, ax⟩ := meet i₀ hi₀ j hj
    exact qf j ⟨x, hx, ax⟩)
  have km : k ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  have tk : T.card ≤ k := by simpa using card_le_univ T
  refine ⟨by omega, T, W, ht.trans card, ?_, ?_⟩
  · rw [hw]
    exact (Nat.mul_le_mul_left K km).trans many.le
  intro i hi j hj
  obtain ⟨x, hx, hy, ax⟩ := meet _ (ti i hi) _ (wj j hj)
  exact ⟨x, (left i x).mpr ⟨hx, ax⟩, (right j x).mpr ⟨hy, ax⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # One strict time side at a time

A track that does not jump across zero is forward closed on the
negative side and backward closed on the positive side. This is
the reverse of the closure properties on the routing.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

def Tracks.Clean (Q : Linkage D r) (u : State V → ℤ) : Prop :=
  ∀ x, Q.UsesVertex x → tin u x ≤ 0 → 0 ≤ tout u x → ¬ tin u x < tout u x

theorem Tracks.cut_clean (clean : Tracks.Clean Q u) (timed : Timed H u P)
    (sub : Q.arcGraph ≤ H) (d : Bool) :
    ∃ l, ∃ E : Linkage D l, OnSide Q (side u d) E ∧ E.arcGraph = spanIn Q.arcGraph (side u d) := by
  apply clipTracks
  cases d
  · left
    intro x y a hx
    have sy : tin u y < 0 := (timed.free (sub a)).trans_lt hx
    show tout u y < 0
    by_contra! bad
    obtain ⟨i,h⟩ := a
    exact clean y ⟨i,List.mem_of_mem_tail (List.of_mem_zip h).2⟩ sy.le bad (sy.trans_le bad)
  right
  intro x y a hy
  have sx : 0 < tout u x := lt_of_lt_of_le hy (timed.free (sub a))
  show 0 < tin u x
  by_contra! bad
  obtain ⟨i,h⟩ := a
  exact clean x ⟨i,(List.of_mem_zip h).1⟩ bad sx.le (bad.trans_lt sx)

def sideHits {U : Type} {D : Digraph U} (P : Linkage D m) (Q : Linkage D r) (z : ℕ) (A : Set U) :=
  univ.filter fun j ↦ z ≤ (univ.filter fun i ↦
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ A).card

theorem sideCount (sparse : SparseSheet f R b c z K) (hz : 0 < z)
    (region : D ≤ inside f R) (anc : Anchored f R b c Q) (sub : Q.arcGraph ≤ H)
    (clean : Tracks.Clean Q u) (timed : Timed H u P) (min : RelMinimal P Q.arcGraph) (d : Bool) :
    (sideHits P Q z (side u d)).card ≤ 2^m * (K*m) := by
  obtain ⟨sheet,k,C,_,cut,small⟩ := sideMinimal P timed min d
  obtain ⟨l,E,cut',same⟩ := Tracks.cut_clean clean timed sub d
  rw [← same] at small
  by_contra! large
  obtain ⟨pos,contacts⟩ := commonSide (K := K) cut cut' hz large
  exact sparse.inside_arms region sheet (Tracks.clipped cut) (Tracks.clipped cut') pos
    (anc.cut cut') small contacts

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # One sign retains half the contacts away from zero -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tracks

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

def jumps (Q : Linkage D r) (u : State V → ℤ) :=
  univ.filter fun j ↦ ∃ x ∈ (Q.paths j).verts,
    tin u x ≤ 0 ∧ 0 ≤ tout u x ∧ tin u x < tout u x

def exceptional (P : Linkage D m) (Q : Linkage D r) (u : State V → ℤ) :=
  univ.filter fun j ↦ ∃ x ∈ (Q.paths j).verts,
    tin u x ≤ 0 ∧ 0 ≤ tout u x ∧ (tin u x < tout u x ∨ P.UsesVertex x)

def quiet (Q : Linkage D r) (u : State V → ℤ) := univ \ jumps Q u

def selectQuiet (Q : Linkage D r) (u : State V → ℤ) :=
  pick Q ((quiet Q u).orderEmbOfFin rfl).toEmbedding

theorem clean_quiet (Q : Linkage D r) (u : State V → ℤ) :
    Clean (selectQuiet Q u) u := by
  rintro x ⟨i,mx⟩ lo hi jump
  have ok := (quiet Q u).orderEmbOfFin_mem rfl i
  exact (mem_sdiff.mp ok).2 (mem_filter.mpr ⟨mem_univ _,x,mx,lo,hi,jump⟩)

private theorem half {U : Type} {D : Digraph U} {P : Linkage D m} {Q : Linkage D r}
    {j : Fin r} (hit : j ∈ heavy P Q (2*z)) (B : Bool → Set U)
    (either : ∀ i, ∀ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts → x ∈ B true ∨ x ∈ B false) :
    j ∈ sideHits P Q z (B true) ∪ sideHits P Q z (B false) := by
  let A (d : Bool) := univ.filter fun i ↦
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ B d
  have size : 2*z ≤ (A true ∪ A false).card := by
    refine (mem_filter.mp hit).2.trans (card_le_card ?_)
    intro i hi
    obtain ⟨x,hx,hq⟩ := (mem_filter.mp hi).2
    rcases either i x hx hq with h | e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,x,hx,hq,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x,hx,hq,e⟩)
  have := card_union_le (A true) (A false)
  by_cases h : z ≤ (A true).card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,show z ≤ (A false).card by omega⟩)

theorem either_side {j : Fin r} (hit : j ∈ heavy P Q (2*z))
    (clear : j ∉ exceptional P Q u) :
    j ∈ sideHits P Q z (side u true) ∪ sideHits P Q z (side u false) := by
  apply half hit (side u)
  intro i x hx hq
  change 0 < tin u x ∨ tout u x < 0
  by_contra! bad
  exact clear (mem_filter.mpr ⟨mem_univ _,x,hq,bad.1,bad.2,Or.inr ⟨i,hx⟩⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tracks

end

/-!
# Partitioning a private word into support-minimal pieces

A positive total coordinate sum gives a conformal primitive circuit.
Total unimodularity makes it binary. Subtract and repeat.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}
variable {I : Type} {x : Fin N → ℤ} {π : Fin N → I} {b : I} {c : ℕ}

theorem Piece.word (h : Piece M x) : Word M x := ⟨h.1,mem_null.mp h.2.elementary.mem⟩

theorem Piece.ne (h : Piece M x) : x ≠ 0 := realVec_eq_zero.not.mp h.2.elementary.ne

theorem Word.nn (h : Word M x) (i : Fin N) : 0 ≤ x i := by
  have := h.1 i
  omega

theorem Word.portion (h : Word M x) (D : Wings I M P) (b : I) :
    Word M (Flow.portion D.owner b x) := by
  refine ⟨fun i ↦ ?_,D.privateRows _ h.2 b⟩
  unfold Flow.portion
  split
  · exact h.1 _
  exact Or.inl rfl

theorem Word.complement (h : Word M x) (one : M *ᵥ (1 : Fin N → ℤ) = 0) :
    Word M (1 - x) := by
  refine ⟨fun i ↦ ?_,by rw [mulVec_sub,one,h.2,sub_zero]⟩
  have := h.1 i
  simp only [Pi.sub_apply,Pi.one_apply]
  omega

theorem piecePartition :
    ∀ {N h : ℕ} (M : Matrix (Fin h) (Fin N) ℤ), M.IsTotallyUnimodular →
      ∀ x, Word M x → ∃ m : ℕ, ∃ f : Fin m → Fin N → ℤ, (∀ j, Piece M (f j)) ∧ ∑ j, f j = x := by
  intro N h M tu x word
  induction hn : (∑ i, x i).toNat using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases zero : x = 0
    · exact ⟨0,Fin.elim0,fun j ↦ j.elim0,by simp [zero]⟩
    obtain ⟨j,nz⟩ := Function.ne_iff.mp zero
    have pos : 0 < ∑ i, x i := sum_pos' (fun i _ ↦ word.nn i)
      ⟨j,mem_univ _,lt_of_le_of_ne (word.nn j) (Ne.symm nz)⟩
    obtain ⟨z,hz,co,hpos⟩ := positive_conformal_circuit (w := 1) tu word.2
      (by simpa [dotProduct] using pos)
    simp only [dotProduct,Pi.one_apply,one_mul] at hpos
    have le (i) : 0 ≤ z i ∧ z i ≤ x i := by
      have := conformal_circuit_bounds tu hz co i
      have := word.nn i
      omega
    have piece : Piece M z := ⟨fun i ↦ by have := word.1 i; have := le i; omega,hz⟩
    have rest : Word M (x-z) := by
      refine ⟨fun i ↦ ?_,by rw [mulVec_sub,word.2,piece.word.2,sub_self]⟩
      have := word.1 i
      have := le i
      rw [Pi.sub_apply]
      omega
    have smaller : (∑ i, (x-z) i).toNat < n := by
      simp only [Pi.sub_apply,sum_sub_distrib]
      omega
    obtain ⟨m,f,hf,eq⟩ := ih _ smaller _ rest rfl
    refine ⟨m+1,Fin.cons z f,?_,by simp [Fin.sum_univ_succ,eq]⟩
    intro i
    cases i using Fin.cases with
    | zero => exact piece
    | succ i => simpa using hf i

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Ownership and support of private circuit exports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}
variable {I : Type} {x : Fin N → ℤ} {π : Fin N → I} {b : I} {c : ℕ}

theorem portion_part (π : Fin N → I) (b : I) (x : Fin N → ℤ) : Part π b (portion π b x) :=
  fun i hi ↦ by simp [portion,hi]

theorem portion_sum [Fintype I] (π : Fin N → I) (x : Fin N → ℤ) :
    ∑ b, portion π b x = x := by
  funext i
  simp [Finset.sum_apply,portion]

theorem Wings.owner_of_circuit (D : Wings I M P) {z : Fin N → ℤ} (circ : Circuit (null M) z) :
    ∃ b, Part D.owner b z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (realVec_eq_zero.not.mp circ.elementary.ne)
  let y := portion D.owner (D.owner i) z
  have nz : y ≠ 0 := fun e ↦ hi (by simpa [y,portion] using congrFun e i)
  have eq : Function.support y = Function.support z := by
    rw [← support_realVec y,← support_realVec z]
    apply circ.elementary.minimal _ (mem_null.mpr
      (D.privateRows z (mem_null.mp circ.elementary.mem) (D.owner i))) (realVec_eq_zero.not.mpr nz)
    rw [support_realVec,support_realVec]
    exact fun j hj ↦ fun eq ↦ hj (by simp [portion,eq])
  refine ⟨D.owner i,?_⟩
  intro j hj
  by_contra ne
  exact (eq.symm.subset (show j ∈ Function.support z from ne))
    (portion_part _ _ _ j hj)

theorem Wings.allowed (D : Wings I M P) {z : Fin N → ℤ} (circ : Circuit (null M) z) :
    Allowed D.links (P *ᵥ z) := by
  obtain ⟨b,hb⟩ := D.owner_of_circuit circ
  exact (D.exports b z circ hb).2.1

theorem Wings.small (D : Wings I M P) : SmallExports M P :=
  fun _ h ↦ (D.allowed h).1

theorem Part.piece {J : Type} [Fintype J] {f : J → Fin N → ℤ}
    (owned : Part π b x) (all : ∀ j, Piece M (f j)) (sum : ∑ j, f j = x) (j : J) :
    Part π b (f j) := by
  intro i hi
  have eq := congrFun sum i
  rw [Finset.sum_apply,owned i hi] at eq
  have nn (k) : 0 ≤ f k i := (all k).word.nn i
  exact le_antisymm ((single_le_sum (fun k _ ↦ nn k) (mem_univ j)).trans_eq eq) (nn j)

theorem Wings.support (D : Wings I M P) (word : Word M x) (owned : Part D.owner b x) :
    OnSites (D.sites b) (P *ᵥ x) := by
  obtain ⟨m,f,all,sum⟩ := piecePartition M D.tu x word
  intro i hi
  rw [← sum,mulVec_sum,Finset.sum_apply]
  exact sum_eq_zero fun j _ ↦ (D.exports b _ (all j).2 (owned.piece all sum j)).1 _ hi

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Joint packing bounds for groups of pieces and blocks

Summing any group of pieces preserves the private equations. The
partition of the all-ones word ensures the sum is binary and disjoint
groups have combined load at most one. Thus every packing of nonempty
groups with zero export gives a packing of joint words.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

theorem pieceLimit :
    open Circuits in
    ∀ {N h r c : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ),
      JointLimit M P c → ∀ {J : Type} [Fintype J] (x : J → Fin N → ℤ),
        (∀ j, Piece M (x j)) → ∑ j, x j = 1 → Limited (fun j ↦ P *ᵥ x j) c := by
  intro N h r c M P lim J _ x piece total A valid apart
  have nn (i) (j : J) : 0 ≤ x j i := (piece j).word.nn i
  have load (S : Finset J) (i) : ∑ j ∈ S, x j i ≤ 1 := by
    have eq : ∑ j, x j i = 1 := by rw [← Finset.sum_apply, total]; rfl
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ ↦ nn i j)).trans_eq eq
  let y (S : A) := ∑ j ∈ S.val, x j
  have joint (S : A) : Word M (y S) ∧ P *ᵥ y S = 0 ∧ y S ≠ 0 := by
    obtain ⟨⟨j, hj⟩, zero⟩ := valid S.val S.property
    unfold y
    refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
    · rw [Finset.sum_apply]
      have lo : 0 ≤ ∑ k ∈ S.val, x k i := sum_nonneg (fun k _ ↦ nn i k)
      have hi := load S.val i
      omega
    · rw [mulVec_sum]
      exact sum_eq_zero (fun k _ ↦ (piece k).word.2)
    · rw [mulVec_sum]
      exact zero
    intro eq
    apply (piece j).ne
    funext i
    have le : x j i ≤ ∑ k ∈ S.val, x k i :=
      single_le_sum (f := fun k ↦ x k i) (fun k _ ↦ nn i k) hj
    rw [← Finset.sum_apply, eq] at le
    exact le_antisymm le (nn i j)
  have dis : (A : Set (Finset J)).PairwiseDisjoint id :=
    fun S hs T ht ne ↦ apart S hs T ht ne
  have combined (i) : ∑ S, y S i ≤ 1 := by
    calc
      _ = ∑ S ∈ A, ∑ j ∈ S, x j i := by
        simp only [y, Finset.sum_apply]
        exact sum_attach A (fun S ↦ ∑ j ∈ S, x j i)
      _ = ∑ j ∈ A.biUnion id, x j i := (sum_biUnion dis).symm
      _ ≤ 1 := load _ i
  simpa using lim y joint combined

/-- Nonempty blocks whose all-ones word already has zero export. -/
theorem zero_blocks {I : Type} [Fintype I] {N h r c : ℕ}
    {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
    (D : Wings I M P) (one : M *ᵥ (1 : Fin N → ℤ) = 0) (lim : JointLimit M P c) :
    (univ.filter fun b ↦ portion D.owner b 1 ≠ 0 ∧ P *ᵥ portion D.owner b 1 = 0).card ≤ c := by
  let Z := univ.filter fun b ↦ portion D.owner b 1 ≠ 0 ∧ P *ᵥ portion D.owner b 1 = 0
  have word : Word M 1 := ⟨fun _ ↦ Or.inr rfl, one⟩
  let y (b : Z) := portion D.owner b.val 1
  have joint (b : Z) : Word M (y b) ∧ P *ᵥ y b = 0 ∧ y b ≠ 0 :=
    ⟨word.portion D b.val, (mem_filter.mp b.property).2.symm⟩
  have load (i) : ∑ b, y b i ≤ 1 := by
    calc
      _ = ∑ b ∈ Z, portion D.owner b 1 i := sum_attach Z (fun b ↦ portion D.owner b 1 i)
      _ ≤ 1 := by simp [portion]; split <;> decide
  simpa only [Fintype.card_coe] using lim y joint load

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Assembling the diagnostic words

Every private block chooses its own witness among the exports of
private words. Keeping the selected coordinates in their own blocks
gives one word realizing all these exports simultaneously.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {I : Type} {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ}
  {P : Matrix (Fin r) (Fin N) ℤ}

private theorem select (D : Wings I M P) (one : M *ᵥ (1 : Fin N → ℤ) = 0) (b : I) :
    ∃ x, Word M x ∧ ∀ η, Signs η → D.value b 1 ≠ 0 →
      D.polarity b ⬝ᵥ D.value b x = 0 → η ⬝ᵥ D.value b 1 = 0 →
      η ⬝ᵥ D.value b x = 0 → ∀ y, Word M y → η ⬝ᵥ D.value b y = 0 := by
  let W := {w | ∃ y, Word M y ∧ D.value b y = w}
  have supp : ∀ w ∈ W, OnSites (D.sites b) w := by
    rintro _ ⟨y, hy, rfl⟩
    exact D.support (hy.portion D b) (portion_part _ _ _)
  have base : D.value b 1 ∈ W := ⟨1, ⟨fun _ ↦ Or.inr rfl, one⟩, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, test⟩ := blockWitness _ (D.arity b) _ (D.signs b) W supp _ base
  exact ⟨x, hx, fun η s ne a t w y hy ↦ test η s ne a t w _ ⟨y, hy, rfl⟩⟩

theorem witnessWord :
    ∀ {N h r : ℕ} {I : Type} [Fintype I] (M : Matrix (Fin h) (Fin N) ℤ)
      (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P), M *ᵥ (1 : Fin N → ℤ) = 0 →
      ∃ x, Word M x ∧ ∀ b η, Signs η → D.value b 1 ≠ 0 →
        D.polarity b ⬝ᵥ D.value b x = 0 → η ⬝ᵥ D.value b 1 = 0 →
        η ⬝ᵥ D.value b x = 0 → ∀ y, Word M y → η ⬝ᵥ D.value b y = 0 := by
  intro N h r I _ M P D one
  choose y word test using select D one
  let x := ∑ b, portion D.owner b (y b)
  have entry (i) : x i = y (D.owner i) i := by
    simp [x, Finset.sum_apply, portion]
  have eq (b) : D.value b x = D.value b (y b) := by
    unfold Wings.value
    apply congrArg (P *ᵥ ·)
    funext i
    by_cases own : D.owner i = b
    · simp [portion, entry, own]
    simp [portion, own]
  refine ⟨x, ⟨fun i ↦ by rw [entry]; exact (word _).1 i, ?_⟩, ?_⟩
  · unfold x
    rw [mulVec_sum]
    exact sum_eq_zero fun b _ ↦ (Word.portion (word b) D b).2
  intro b
  rw [eq]
  exact test b

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Bounding the price of one block

Partition both the word and its complement into circuits. Together
they form a partition of the all-ones word, so the piece degree bound
applies at every site. A private block uses at most three sites.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix

variable {I : Type} {N h r c : ℕ} {M : Matrix (Fin h) (Fin N) ℤ}
  {P : Matrix (Fin r) (Fin N) ℤ}

theorem Wings.export_bound (D : Wings I M P) (one : M *ᵥ (1 : Fin N → ℤ) = 0)
    (total : P *ᵥ (1 : Fin N → ℤ) = 0) (lim : JointLimit M P c)
    {y : Fin N → ℤ} (word : Word M y) (v : Fin r) : |(P *ᵥ y) v| ≤ 6 * (c : ℤ) := by
  obtain ⟨m, f, pf, sf⟩ := piecePartition M D.tu y word
  obtain ⟨n, g, pg, sg⟩ := piecePartition M D.tu _ (word.complement one)
  let z := Sum.elim f g
  have pieces (j) : Piece M (z j) := by
    cases j with
    | inl i => exact pf i
    | inr i => exact pg i
  have all : ∑ j, z j = 1 := by
    simp [Fintype.sum_sum_type, z, sf, sg]
  have exports : ∑ j, P *ᵥ z j = 0 := by rw [← mulVec_sum, all, total]
  have bound := (pieceBound _ c (fun j ↦ D.small _ (pieces j).2) exports
    (pieceLimit M P lim z pieces all)).2 v
  rw [Fintype.sum_sum_type] at bound
  rw [← sf, mulVec_sum, Finset.sum_apply]
  exact (abs_sum_le_sum_abs _ _).trans
    ((le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)).trans bound)

theorem partPrice :
    open scoped Classical in
    ∀ {N h r c : ℕ} {I : Type} [Fintype I] (M : Matrix (Fin h) (Fin N) ℤ)
      (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P), M *ᵥ (1 : Fin N → ℤ) = 0 →
      P *ᵥ (1 : Fin N → ℤ) = 0 → JointLimit M P c →
      ∀ η, Signs η → ∀ b x, Word M x → |η ⬝ᵥ D.value b x| ≤ 18 * (c : ℤ) := by
  intro N h r c I _ M P D one total lim η signs b x word
  have supp : OnSites (D.sites b) (D.value b x) :=
    D.support (word.portion D b) (portion_part _ _ _)
  refine (abs_dot_le signs _).trans ?_
  unfold mass
  rw [← sum_subset (subset_univ (D.sites b)) (fun i _ hi ↦ by rw [supp i hi, abs_zero])]
  calc
    _ ≤ ∑ _i ∈ D.sites b, 6 * (c : ℤ) :=
      sum_le_sum (fun i _ ↦ D.export_bound one total lim (word.portion D b) i)
    _ = ((D.sites b).card : ℤ) * (6 * c) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * (6 * c) := mul_le_mul_of_nonneg_right (by exact_mod_cast D.arity b) (by positivity)
    _ = _ := by ring

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Charging block costs to individual pieces

Each private circuit belongs to one block. For the prescribed polarity
of that block the charge vanishes on mass-two exports, so the mass
deficit pays for the whole cost.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {N h r : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {x : Fin N → ℤ} {f : J → Fin N → ℤ}

theorem Wings.cost_of_part (D : Wings I M P) (η : I → Fin r → ℤ)
    {b : I} (part : Part D.owner b x) :
    D.cost x η = |η b ⬝ᵥ (P *ᵥ x)| := by
  unfold cost value
  rw [sum_eq_single_of_mem b (mem_univ b)]
  · have eq : portion D.owner b x = x := by
      funext i
      by_cases hi : D.owner i = b
      · simp [portion, hi]
      simp [portion, hi, part i hi]
    rw [eq]
  intro a _ ne
  have eq : portion D.owner a x = 0 := by
    funext i
    by_cases hi : D.owner i = a
    · simp [portion, part i (hi ▸ ne : D.owner i ≠ b)]
    simp [portion, hi]
  simp [eq]

theorem Wings.cost_le_sum (D : Wings I M P) (η : I → Fin r → ℤ) (sum : ∑ j, f j = x) :
    D.cost x η ≤ ∑ j, D.cost (f j) η := by
  unfold cost value
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun b _ ↦ ?_
  have eq : portion D.owner b x = ∑ j, portion D.owner b (f j) := by
    rw [← sum]
    funext i
    by_cases hi : D.owner i = b <;> simp [Finset.sum_apply, portion, hi]
  rw [eq, mulVec_sum, dotProduct_sum]
  exact abs_sum_le_sum_abs _ _

theorem Wings.cost_le_deficit (D : Wings I M P)
    (pieces : ∀ j, Piece M (f j)) (sum : ∑ j, f j = x) :
    D.cost x D.polarity ≤ ∑ j, (2 - mass (P *ᵥ f j)) := by
  refine (D.cost_le_sum _ sum).trans (sum_le_sum fun j _ ↦ ?_)
  obtain ⟨b, part⟩ := D.owner_of_circuit (pieces j).2
  rw [D.cost_of_part _ part]
  obtain ⟨_, ⟨small, _⟩, zero⟩ := D.exports b _ (pieces j).2 part
  by_cases full : mass (P *ᵥ f j) = 2
  · simp [zero full, full]
  exact (abs_dot_le (D.signs b) _).trans (by omega)

theorem Wings.cost_le_exports (D : Wings I M P) (η : Fin r → ℤ)
    (pieces : ∀ j, Piece M (f j)) (sum : ∑ j, f j = x) :
    D.cost x (fun _ ↦ η) ≤ ∑ j, |η ⬝ᵥ (P *ᵥ f j)| := by
  refine (D.cost_le_sum _ sum).trans (sum_le_sum fun j _ ↦ ?_)
  obtain ⟨_, part⟩ := D.owner_of_circuit (pieces j).2
  exact le_of_eq (D.cost_of_part _ part)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # One switching budget for a private word and the all-ones word

Partition a word and its complement separately. The combined family
partitions the all-ones word, so joint packing controls its mass deficit
and a single choice of signs bounds both export costs.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix

/-- The left summand partitions the requested word, while the full
family partitions the all-ones word. -/
theorem partition_of_pair {N h : ℕ} {M : Matrix (Fin h) (Fin N) ℤ}
    (tu : M.IsTotallyUnimodular) (one : M *ᵥ (1 : Fin N → ℤ) = 0)
    {x : Fin N → ℤ} (word : Word M x) :
    ∃ m n : ℕ, ∃ f : Fin m ⊕ Fin n → Fin N → ℤ,
      (∀ j, Piece M (f j)) ∧ ∑ j, f j = 1 ∧ ∑ j, f (.inl j) = x := by
  obtain ⟨m, a, ha, sa⟩ := piecePartition M tu x word
  obtain ⟨n, b, hb, sb⟩ := piecePartition M tu _ (word.complement one)
  refine ⟨m, n, Sum.elim a b, ?_, ?_, sa⟩
  · rintro (j | j)
    · exact ha j
    exact hb j
  simp [Fintype.sum_sum_type, sa, sb]

theorem budgetReduction :
    open scoped Classical in
    SwitchPieces → Budget := by
  intro switch s c
  obtain ⟨K, bound⟩ := switch s c
  refine ⟨2*c + 2*K, ?_⟩
  intro N h r I _ M P D pack one zero lim x word
  obtain ⟨m, n, f, pieces, all, left⟩ := partition_of_pair D.tu one word
  let w (j) := P *ᵥ f j
  have valid (j) : Allowed D.links (w j) := D.allowed (pieces j).2
  have total : ∑ j, w j = 0 := by
    unfold w
    rw [← mulVec_sum, all, zero]
  have limited : Limited w c := pieceLimit M P lim f pieces all
  have deficit := (pieceBound w c (fun j ↦ (valid j).1) total limited).1
  obtain ⟨η, signs, price⟩ := bound D.links pack w valid total limited
  refine ⟨η, signs, ?_⟩
  have full : D.cost 1 (fun _ ↦ η) ≤ (K : ℤ) :=
    (D.cost_le_exports η pieces all).trans price
  have partials (j : Fin m) := pieces (.inl j)
  rw [Fintype.sum_sum_type] at deficit price
  have localCost : D.cost x D.polarity ≤ 2 * (c : ℤ) :=
    (D.cost_le_deficit partials left).trans
      ((le_add_of_nonneg_right (sum_nonneg fun j _ ↦
        sub_nonneg.mpr (valid (.inr j)).1)).trans deficit)
  have exportCost : D.cost x (fun _ ↦ η) ≤ (K : ℤ) :=
    (D.cost_le_exports η partials left).trans
      ((le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)).trans price)
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Charging the exceptional private blocks

An empty block never contributes. For a nonempty block, a zero total
export costs a unit of packing, and otherwise the diagnostic word
detects any nonzero signed price. -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}
variable {I : Type} {x : Fin N → ℤ} {π : Fin N → I} {b : I} {c : ℕ}

variable [Fintype I] (D : Wings I M P) (x : Fin N → ℤ) (η : Fin r → ℤ)

def Wings.quiet : Finset I :=
  univ.filter fun i ↦ portion D.owner i 1 ≠ 0 ∧ P *ᵥ portion D.owner i 1 = 0

def Wings.charge (i : I) : ℤ :=
  (if i ∈ D.quiet then 1 else 0) + |D.polarity i ⬝ᵥ D.value i x| +
    |η ⬝ᵥ D.value i x| + |η ⬝ᵥ D.value i 1|

theorem Wings.sum_charge (one : M *ᵥ (1 : Fin N → ℤ) = 0) (lim : JointLimit M P c)
    {k : ℕ} (h : D.cost x D.polarity + D.cost x (fun _ ↦ η) + D.cost 1 (fun _ ↦ η) ≤ k) :
    ∑ i, D.charge x η i ≤ (c : ℤ) + k := by
  simp only [charge,Finset.sum_add_distrib,← Finset.sum_filter,filter_mem_eq_inter,
    univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have size : (D.quiet.card : ℤ) ≤ c := by exact_mod_cast zero_blocks D one lim
  unfold cost at h
  linarith

theorem Wings.charge_price (one : M *ᵥ (1 : Fin N → ℤ) = 0)
    (total : P *ᵥ (1 : Fin N → ℤ) = 0) (lim : JointLimit M P c)
    (signs : Signs η) (i : I)
    (detect : D.value i 1 ≠ 0 → D.polarity i ⬝ᵥ D.value i x = 0 →
      η ⬝ᵥ D.value i 1 = 0 → η ⬝ᵥ D.value i x = 0 → ∀ y, Word M y → η ⬝ᵥ D.value i y = 0)
    (y) (word : Word M y) :
    η ⬝ᵥ D.value i y ≤ 18 * (c : ℤ) * D.charge x η i := by
  by_cases pos : 1 ≤ D.charge x η i
  · exact (le_abs_self _).trans ((partPrice M P D one total lim η signs i y word).trans
      (le_mul_of_one_le_right (by positivity) pos))
  have null : i ∉ D.quiet ∧ D.polarity i ⬝ᵥ D.value i x = 0 ∧
      η ⬝ᵥ D.value i 1 = 0 ∧ η ⬝ᵥ D.value i x = 0 := by
    unfold charge at pos
    have h₁ := abs_nonneg (D.polarity i ⬝ᵥ D.value i x)
    have h₂ := abs_nonneg (η ⬝ᵥ D.value i x)
    have h₃ := abs_nonneg (η ⬝ᵥ D.value i 1)
    rw [← abs_eq_zero (a := D.polarity i ⬝ᵥ D.value i x),← abs_eq_zero (a := η ⬝ᵥ D.value i 1),
      ← abs_eq_zero (a := η ⬝ᵥ D.value i x)]
    split at pos
    · omega
    exact ⟨by assumption,by omega,by omega,by omega⟩
  obtain ⟨out,a,b,d⟩ := null
  have h : η ⬝ᵥ D.value i y = 0 := by
    by_cases nz : D.value i 1 ≠ 0
    · exact detect nz a b d y word
    have emp : portion D.owner i 1 = 0 := by
      by_contra ne
      exact out (mem_filter.mpr ⟨mem_univ _,ne,not_not.mp nz⟩)
    have miss (j) : D.owner j ≠ i := by
      intro eq
      simpa [portion,eq] using congrFun emp j
    simp [value,show portion D.owner i y = 0 by ext j; simp [portion,miss]]
  simp [h,charge,out,a,b,d]

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # The successor relation and traversed arcs

A path contributes one step for each consecutive pair of vertices.
Simplicity makes these steps nontrivial. The only other steps are
the fixed points at vertices outside all paths.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.LinkCover

open DirectedPaths

variable {V : Type} {D : Digraph V} {n : ℕ} {L : Linkage D n} {x y : V}

theorem Next.arc (h : Next L x y) : x = y ∨ L.arcGraph.Adj x y := by
  rcases h with h | ⟨i, k, hk, rfl, rfl⟩
  · exact Or.inl h.1
  right
  refine ⟨i, ?_⟩
  have inside : k < ((L.paths i).verts.zip (L.paths i).verts.tail).length := by
    simp only [List.length_zip, List.length_tail, lt_min_iff]
    omega
  simpa only [DirWalk.HasArc, List.getElem_zip, List.getElem_tail] using List.getElem_mem inside

theorem next_of_arc (h : L.arcGraph.Adj x y) : Next L x y ∧ x ≠ y := by
  obtain ⟨i, arc⟩ := h
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp arc
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hk
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  refine ⟨Or.inr ⟨i, k, by omega, rfl, rfl⟩, fun same ↦ ?_⟩
  have bad := (L.paths i).nodup.getElem_inj_iff.mp same
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.LinkCover

/-! # Completing a given linkage to a permutation

Follow the path successor and then take its mate. This gives an
injection of the available ports into themselves, hence a bijection.
Every prescribed step occurs, since its target has a preimage and
the successor relation determines that preimage uniquely.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset LinkCover
open scoped Classical

theorem completePorts {V : Type} [Fintype V] {D : Digraph (State V)} {S : Finset (State V)}
    {n : ℕ} (L : Linkage D n) (left : L.starts = S) (right : L.ends = S.image mate) :
    ∃ τ : State V → State V, Set.BijOn τ (available S) (available S) ∧
      (∀ x ∈ available S, Edge D x (τ x)) ∧
      (∀ x ∈ available S, τ x = mate x ∨ L.arcGraph.Adj x (mate (τ x))) ∧
      (∀ ⦃x y⦄, L.arcGraph.Adj x y → x ∈ available S ∧ τ x = mate y ∧ x ≠ y) ∧
      (∀ x, ¬ L.UsesVertex x → x ∈ available S ∧ τ x = mate x) := by
  have pick (x) : ∃ y, x ∈ available S → Next L x y := by
    by_cases hx : x ∈ available S
    · obtain ⟨y, hy⟩ := successor L x (by rw [right]; exact (mem_sdiff.mp hx).2)
      exact ⟨y, fun _ ↦ hy⟩
    exact ⟨x, fun h ↦ (hx h).elim⟩
  choose next step using pick
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  have target {x y} (h : Next L x y) : mate y ∈ available S := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro mem
    obtain ⟨z, hz, eq⟩ := mem_image.mp mem
    have miss := h.not_start
    rw [left] at miss
    exact miss (inj eq ▸ hz)
  let τ := mate ∘ next
  have maps : Set.MapsTo τ (available S) (available S) := fun x hx ↦ target (step x hx)
  have bij : Set.BijOn τ (available S) (available S) := by
    apply ((available S).finite_toSet.injOn_iff_bijOn_of_mapsTo maps).mp
    exact fun x hx y hy eq ↦ (step x hx).injective ((inj eq).symm ▸ step y hy)
  have follows {x y} (h : Next L x y) : x ∈ available S ∧ τ x = mate y := by
    obtain ⟨z, hz, eq⟩ := bij.2.2 (target h)
    have same : z = x := (step z hz).injective ((inj eq).symm ▸ h)
    exact same ▸ (show z ∈ available S ∧ τ z = mate y from ⟨hz, eq⟩)
  refine ⟨τ, bij, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (step x hx).adj with same | edge
    · exact Or.inl (congrArg mate same.symm)
    exact Or.inr (by simpa only [τ, Function.comp_apply, mate_twice] using edge)
  · intro x hx
    rcases (step x hx).arc with same | arc
    · exact Or.inl (congrArg mate same.symm)
    exact Or.inr (by simpa only [τ, Function.comp_apply, mate_twice] using arc)
  · intro x y arc
    obtain ⟨h, ne⟩ := next_of_arc arc
    exact ⟨(follows h).1, (follows h).2, ne⟩
  · exact fun x miss ↦ follows (Or.inl ⟨rfl, fun i hi ↦ miss ⟨i, hi⟩⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Transport of a parallel decomposition to another presentation

Equality of rational equation spaces identifies both real kernels and
the restricted equation spaces on either side of the partition.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Gain Cap

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {P Q : Family}

theorem parallel_of_fit (fit : Fits (Parallel P Q) T) :
    ∃ B : Finset (Fin N), Separable T B ∧ Fits P (restrictCols B T) ∧
      Fits Q (restrictCols (univ \ B) T) := by
  obtain ⟨_, U, eq, B, sep, left, right⟩ := fit
  have same (F : Finset (Fin N)) : rowSpace (restrictCols F U) = rowSpace (restrictCols F T) := by
    have read {k : ℕ} (R : Matrix (Fin k) (Fin N) ℤ) :
        rowSpace (restrictCols F R) = Replication.copies (rowSpace R) (F.orderEmbOfFin rfl) :=
      Replication.span_read _ _
    rw [read, read, eq]
  refine ⟨B, fun x hx ↦ real_kernel_mono eq.ge (sep x (real_kernel_mono eq.le hx)), ?_, ?_⟩
  · rw [Fits, ← same]
    exact left
  rw [Fits, ← same]
  exact right

end GroupOptimization.DeltaModularIP.Shared.Flow
