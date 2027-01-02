import GroupOptimization.DeltaModularIP.Shared.Strip.Observe

/-! # Disjoint connections and vertex separators -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

def crosses (a b : E → V) (A B S : Set V) :=
  whole a b S ∧ meets A S ∧ meets B S

def paths (a b : E → V) (A B : Set V) (P : Set (Set V)) :=
  P.Pairwise Disjoint ∧ ∀ S ∈ P, crosses a b A B S

structure Barrier (a b : E → V) (A B D K : Set V) : Prop where
  side : A ⊆ D ∪ K
  far : Disjoint D B
  apart : Disjoint D K
  stop : ∀ u ∈ D, ∀ v, Adj a b Set.univ u v → v ∈ D ∪ K

end GroupOptimization.DeltaModularIP.Shared.Linkage

end

/-! # Both halves of disjoint connections at a tight separator -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

def Connects (a b : E → V) (A K B : Set V) (f : K → Set V) :=
  Pairwise (fun i j ↦ Disjoint (f i) (f j)) ∧
  ∀ i, whole a b (f i) ∧ i.val ∈ f i ∧ meets B (f i) ∧ f i ⊆ insert i.val A

def layers (a b : E → V) (A B : Set V) (L : Set (Set V)) :=
  L.Pairwise Disjoint ∧ (∀ U ∈ L, whole a b U) ∧
  ∀ S, crosses a b A B S → ∀ U ∈ L, meets U S

end GroupOptimization.DeltaModularIP.Shared.Linkage

end

/-! # The separator produced by optimizing a bounded experiment -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

open Exterior Strip Relations Block

def separated (a b : E → V) (A B : Set V) (w : ℕ) :=
  ∃ D K, Barrier a b A B D K ∧ K.ncard ≤ w+1 ∧
    (∃ f, Connects a b D K A f) ∧ (∃ g, Connects a b (D ∪ K)ᶜ K B g)

def shown {M F : Type} (T : Relations.Rel F M) (D H R C : Set F) (a b : E → V) :=
  visible (center (stripSystem T D H R) ((Sum.inl '' H) ∩ (Sum.inl '' C)))
    (leftOver (Sum.inl '' H) (Sum.inl '' R) (Sum.inl '' C)) a b

end GroupOptimization.DeltaModularIP.Shared.Linkage

end

/-! # Connected crossing sets or a small barrier -/

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open DirectedPaths WallGraph Traversal Finset
open scoped Classical

private theorem whole_chain {E V : Type} {a b : E → V} {l : List V}
    (chain : l.IsChain (Adj a b Set.univ)) : whole a b {v | v ∈ l} := by
  induction l with
  | nil =>
    intro w _ x hx
    exact False.elim (List.not_mem_nil hx)
  | cons u l ih =>
    cases l with
    | nil =>
      intro w _ x hx y hy
      simp at hx hy
      rw [hx, hy]
    | cons v l =>
      obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp chain
      have eq : {x | x ∈ u :: v :: l} = insert u {x | x ∈ v :: l} := by
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
      rw [eq]
      exact Tied.adjoin (ih rest) (show v ∈ {x | x ∈ v :: l} from List.mem_cons_self) edge.flip

theorem alternatives :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (A B : Set V) (m : ℕ),
      (∃ P, paths a b A B P ∧ P.ncard = m) ∨ (∃ D K, Barrier a b A B D K ∧ K.ncard < m) := by
  intro E V _ a b A B m
  let G : Digraph V := ⟨Adj a b Set.univ⟩
  rcases linkage_or_barrier G A.toFinset B.toFinset m with
    ⟨L, start, stop⟩ | ⟨P, C, start, stop, _, step, small⟩
  · left
    let S (i : Fin m) := {v | v ∈ (L.paths i).verts}
    have inj : Function.Injective S := by
      intro i j eq
      have hi : (L.paths i).start ∈ S i := List.head_mem _
      have hj : (L.paths i).start ∈ S j := eq ▸ hi
      exact by_contra fun ne ↦ L.disjoint ne hi hj
    refine ⟨Set.range S, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
      exact Set.disjoint_left.mpr fun _ hi hj ↦ L.disjoint (fun h ↦ ne (congrArg S h)) hi hj
    · rintro _ ⟨i, rfl⟩
      have first : (L.paths i).start ∈ A :=
        Set.mem_toFinset.mp (start (mem_image_of_mem _ (mem_univ i)))
      have last : (L.paths i).finish ∈ B :=
        Set.mem_toFinset.mp (stop (mem_image_of_mem _ (mem_univ i)))
      exact ⟨whole_chain (L.paths i).chain, ⟨_, first, List.head_mem _⟩,
        ⟨_, last, List.getLast_mem _⟩⟩
    rw [Set.ncard_range_of_injective inj, Nat.card_fin]
  right
  have lift (x : V) (hx : x ∈ C) : x ∈ (P : Set V) ∪ (↑(C \ P) : Set V) := by
    by_cases hit : x ∈ P
    · exact .inl hit
    exact .inr (mem_sdiff.mpr ⟨hx, hit⟩)
  refine ⟨P, ↑(C \ P), ⟨fun x hx ↦ lift x (start (Set.mem_toFinset.mpr hx)), ?_, ?_,
    fun u hu v edge ↦ lift v (step u hu v edge)⟩, ?_⟩
  · exact Set.disjoint_left.mpr fun _ hp hb ↦ disjoint_left.mp stop hp (Set.mem_toFinset.mpr hb)
  · exact Set.disjoint_left.mpr fun _ hp hk ↦ (mem_sdiff.mp hk).2 hp
  rwa [Set.ncard_coe_finset]

end GroupOptimization.DeltaModularIP.Shared.Linkage

/-! # Counting disjoint sets through their separator contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open Traversal Function
open scoped Classical

variable {V : Type} {K : Set V} {P : Set (Set V)}

private theorem contacts (dis : P.Pairwise Disjoint) (hit : ∀ S ∈ P, meets K S) :
    ∃ f : P → K, Injective f ∧ ∀ S, (f S).val ∈ S.val := by
  choose x mem using fun S : P ↦ hit S.val S.property
  let f (S : P) : K := ⟨x S,(mem S).1⟩
  refine ⟨f,?_,fun S ↦ (mem S).2⟩
  intro S T eq
  apply Subtype.ext
  by_contra ne
  have same : x S = x T := congrArg Subtype.val eq
  exact Set.disjoint_left.mp (dis S.property T.property ne) (mem S).2 (same.symm ▸ (mem T).2)

theorem capacity :
    open Finset Matrix Module Binary Cap Saturation in
    open WallGraph in
    ∀ {V : Type} [Fintype V] (K : Set V) (P : Set (Set V)), P.Pairwise Disjoint →
      (∀ S ∈ P, meets K S) → P.ncard ≤ K.ncard := by
  intro V _ K P dis hit
  obtain ⟨f,inj,_⟩ := contacts dis hit
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f inj

/-- Equality makes any choice of contacts exhaustive. Disjointness then
forces each separator vertex to be the unique contact of its set. -/
theorem saturate :
    open Finset Matrix Module Binary Cap Saturation in
    open WallGraph in
    ∀ {V : Type} [Fintype V] (K : Set V) (P : Set (Set V)), P.Pairwise Disjoint →
      (∀ S ∈ P, meets K S) → K.ncard ≤ P.ncard →
      ∃ f : K ≃ P, ∀ i, K ∩ (f i).val = {i.val} := by
  intro V _ K P dis hit le
  obtain ⟨f,inj,mem⟩ := contacts dis hit
  have count : Fintype.card P = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact le_antisymm (capacity K P dis hit) le
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,count⟩)
  have inside (i : K) : i.val ∈ (e.symm i).val := by
    have h : (e (e.symm i)).val ∈ (e.symm i).val := mem _
    rwa [e.apply_symm_apply] at h
  refine ⟨e.symm,fun i ↦ Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨i.property,inside i⟩)⟩
  rintro x ⟨hx,memX⟩
  let j : K := ⟨x,hx⟩
  have same : e.symm j = e.symm i := by
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (dis (e.symm j).property (e.symm i).property ne) (inside j) memX
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (e.symm.injective same))

end GroupOptimization.DeltaModularIP.Shared.Linkage

/-! # A smallest barrier and a matching family of connected sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

theorem hit :
    ∀ {E V : Type} (a b : E → V) (A B D K : Set V), Barrier a b A B D K →
      ∀ S, crosses a b A B S → meets K S := by
  rintro E V a b A B D K cut S ⟨wholeS,⟨i,ai,si⟩,j,bj,sj⟩
  by_contra miss
  have safe (u) (hu : u ∈ S) (mem : u ∈ D ∪ K) : u ∈ D :=
    mem.resolve_right (fun hk ↦ miss ⟨u,hk,hu⟩)
  have all : S ⊆ D :=
    Tied.closed wholeS D si (safe _ si (cut.side ai))
      (fun u _ du v sv edge ↦ safe v sv (cut.stop u du v edge))
  exact Set.disjoint_left.mp cut.far (all sj) bj

theorem exactBarrier :
    ∀ {E V : Type} [Fintype V] (a b : E → V) (A B : Set V),
      ∃ D K P, Barrier a b A B D K ∧ paths a b A B P ∧ K.ncard = P.ncard := by
  intro E V _ a b A B
  let F := {K | ∃ D, Barrier a b A B D K}
  have start : A ∈ F := ⟨∅,Set.subset_union_right,Set.empty_disjoint _,
    Set.empty_disjoint _,by simp⟩
  obtain ⟨K,⟨D,cut⟩,min⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨A,start⟩
  rcases alternatives a b A B K.ncard with ⟨P,routes,eq⟩|⟨D',K',cut',lt⟩
  · exact ⟨D,K,P,cut,routes,eq.symm⟩
  exact (lt.not_ge (min K' ⟨D',cut'⟩)).elim

end GroupOptimization.DeltaModularIP.Shared.Linkage

end

/-! # Cutting a saturated family at its unique contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open Traversal

theorem halves_of_split (split : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph in
    ∀ {E V : Type} (a b : E → V) (A B D K S : Set V) (u : V),
      Barrier a b A B D K → whole a b S → K ∩ S = {u} →
      whole a b (S ∩ (D ∪ K)) ∧ whole a b (S \ D))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (A B D K : Set V) (P : Set (Set V)),
      Barrier a b A B D K → paths a b A B P → K.ncard = P.ncard →
      ∃ f g : K → Set V, Connects a b D K A f ∧ Connects a b (D ∪ K)ᶜ K B g ∧
        ∀ i, f i ∪ g i ∈ P ∧ f i ∩ g i = {i.val} := by
  intro E V _ a b A B D K P cut routes count
  have hits (S) (hs : S ∈ P) : meets K S := hit a b A B D K cut S (routes.2 S hs)
  obtain ⟨p,contact⟩ := saturate K P routes.1 hits count.le
  let f (i : K) := (p i).val ∩ (D ∪ K)
  let g (i : K) := (p i).val \ D
  have live (i : K) : i.val ∈ (p i).val := by
    have mem : i.val ∈ K ∩ (p i).val := by rw [contact]; exact rfl
    exact mem.2
  have unique (i : K) (x) (hx : x ∈ (p i).val) (hk : x ∈ K) : x = i.val :=
    Set.mem_singleton_iff.mp (contact i ▸ (show x ∈ K ∩ (p i).val from ⟨hk,hx⟩))
  have apart (i j : K) (ne : i ≠ j) : Disjoint (p i).val (p j).val :=
    routes.1 (p i).property (p j).property (fun eq ↦ ne (p.injective (Subtype.ext eq)))
  have both (i : K) : whole a b (f i) ∧ whole a b (g i) :=
    split a b A B D K _ _ cut (routes.2 _ (p i).property).1 (contact i)
  have first (i : K) : i.val ∈ f i := ⟨live i,.inr i.property⟩
  have last (i : K) : i.val ∈ g i := ⟨live i,Set.disjoint_right.mp cut.apart i.property⟩
  refine ⟨f,g,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun i j ne ↦ (apart i j ne).mono Set.inter_subset_left Set.inter_subset_left
  · intro i
    obtain ⟨x,ha,hx⟩ := (routes.2 _ (p i).property).2.1
    refine ⟨(both i).1,first i,⟨x,ha,hx,cut.side ha⟩,?_⟩
    rintro y ⟨hy,hd|hk⟩
    · exact .inr hd
    exact .inl (unique i y hy hk)
  · exact fun i j ne ↦ (apart i j ne).mono Set.sdiff_subset Set.sdiff_subset
  · intro i
    obtain ⟨x,hb,hx⟩ := (routes.2 _ (p i).property).2.2
    refine ⟨(both i).2,last i,⟨x,hb,hx,Set.disjoint_right.mp cut.far hb⟩,?_⟩
    rintro y ⟨hy,out⟩
    by_cases hk : y ∈ K
    · exact .inl (unique i y hy hk)
    exact .inr (fun h ↦ h.elim out hk)
  intro i
  have union : f i ∪ g i = (p i).val := by
    refine Set.Subset.antisymm (Set.union_subset Set.inter_subset_left Set.sdiff_subset) ?_
    intro x hx
    by_cases hd : x ∈ D
    · exact .inl ⟨hx,.inl hd⟩
    exact .inr ⟨hx,hd⟩
  refine ⟨union.symm ▸ (p i).property,Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨first i,last i⟩)⟩
  rintro x ⟨⟨hx,side⟩,_,out⟩
  exact Set.mem_singleton_iff.mpr (unique i x hx (side.resolve_left out))

end GroupOptimization.DeltaModularIP.Shared.Linkage

/-! # Cutting a connected set at its only separator vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open WallGraph Traversal Relations
open scoped Classical

/-- Extend a potential across the other side by the value at the contact. -/
private theorem at_contact {E V : Type} {a b : E → V} {S T : Set V}
    (conn : whole a b S) (sub : T ⊆ S) (u : V)
    (exit : ∀ i ∈ T, ∀ j ∈ S, j ∉ T → Adj a b Set.univ i j → i = u) :
    whole a b T := by
  intro w same
  let z : Bits V := fun i ↦ if i ∈ T then w i else w u
  have inside (i) (hi : i ∈ T) : z i = w i := ite_eq_left hi
  have flat : ∀ i ∈ S, ∀ j ∈ S, Adj a b Set.univ i j → z i = z j := by
    intro i si j sj edge
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · exact (inside i hi).trans ((same i hi j hj edge).trans (inside j hj).symm)
      rw [inside i hi, exit i hi j sj hj edge]
      exact (ite_eq_right hj).symm
    by_cases hj : j ∈ T
    · rw [inside j hj, exit j hj i si hi edge.flip]
      exact ite_eq_right hi
    simp [z,hi,hj]
  intro i hi j hj
  rw [← inside i hi, ← inside j hj]
  exact conn z flat i (sub hi) j (sub hj)

theorem split :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {E V : Type} (a b : E → V) (A B D K S : Set V) (u : V),
      Barrier a b A B D K → whole a b S → K ∩ S = {u} →
      whole a b (S ∩ (D ∪ K)) ∧ whole a b (S \ D) := by
  intro E V a b A B D K S u barrier conn unique
  have only (i) (hi : i ∈ K) (si : i ∈ S) : i = u :=
    Set.mem_singleton_iff.mp (unique ▸ (show i ∈ K ∩ S from ⟨hi,si⟩))
  constructor
  · apply at_contact conn Set.inter_subset_left u
    intro i hi j sj out edge
    rcases hi.2 with di | ki
    · exact (out ⟨sj,barrier.stop i di j edge⟩).elim
    exact only i ki hi.1
  apply at_contact conn Set.sdiff_subset u
  intro i hi j sj out edge
  have dj : j ∈ D := by_contra fun h ↦ out ⟨sj,h⟩
  exact only i ((barrier.stop j dj i edge.flip).resolve_left hi.2) hi.1

end GroupOptimization.DeltaModularIP.Shared.Linkage

/-! # Linked separators from the traversal bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

theorem halves :
    ∀ {E V : Type} [Fintype V] (a b : E → V) (A B D K : Set V) (P : Set (Set V)),
      Barrier a b A B D K → paths a b A B P → K.ncard = P.ncard →
      ∃ f g : K → Set V, Connects a b D K A f ∧ Connects a b (D ∪ K)ᶜ K B g ∧
        ∀ i, f i ∪ g i ∈ P ∧ f i ∩ g i = {i.val} := halves_of_split split

theorem smallCut :
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (A B : Set V) (L : Set (Set V))
      (w : ℕ), layers a b A B L → 2*w+2 ≤ L.ncard → linearWidth (WallGraph.graph a b) ≤ w →
      ∃ D K, Barrier a b A B D K ∧ K.ncard ≤ w+1 ∧
        (∃ f, Connects a b D K A f) ∧ (∃ g, Connects a b (D ∪ K)ᶜ K B g) := by
  intro E V _ _ a b A B L w lay size le
  obtain ⟨D,K,P,cut,pack,eq⟩ := exactBarrier a b A B
  obtain ⟨f,g,left,right,_⟩ := halves a b A B D K P cut pack eq
  refine ⟨D,K,cut,?_,⟨f,left⟩,⟨g,right⟩⟩
  by_contra! many
  have mesh : Mesh a b L P := ⟨lay.1,pack.1,lay.2.1,
    fun S h ↦ (pack.2 S h).1,fun U hu S hs ↦ lay.2.2 S (pack.2 S hs) U hu⟩
  exact (wide a b L P w mesh size (by omega)).not_ge le

end GroupOptimization.DeltaModularIP.Shared.Linkage

end

/-! # Applying the width bound and Menger to the same experiment -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

open Exterior Strip Relations Block

theorem clearedCut :
    ∀ {F M J E V : Type} [Fintype F] [Fintype M] [Fintype E] [Fintype V]
      (T : Relations.Rel F M) (D H R C : Set F) (q : J → F) (w : ℕ)
      (a b : E → V) (A B : Set V) (L : Set (Set V)),
      clears T D H R C q w → shown T D H R C a b → layers a b A B L →
      2*w+2 ≤ L.ncard → separated a b A B w := by
  rintro F M J E V _ _ _ _ T D H R C q w a b A B L le ⟨p,one,sub,eq⟩ lay size
  apply smallCut a b A B L w lay size
  rw [← eq]
  let U := center (stripSystem T D H R) ((Sum.inl '' H) ∩ (Sum.inl '' C))
  let K : Set (F ⊕ M) := leftOver (Sum.inl '' H) (Sum.inl '' R) (Sum.inl '' C)
  apply (widthRead U (ends M q ∪ K) p one (sub.trans Set.subset_union_right)).trans
  unfold clears clear at le
  convert le using 2

end GroupOptimization.DeltaModularIP.Shared.Linkage

end
