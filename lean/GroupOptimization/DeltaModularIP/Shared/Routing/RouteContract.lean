import GroupOptimization.DeltaModularIP.Shared.Signed.Normalize
import GroupOptimization.DeltaModularIP.Shared.Terminal.Pairs

/-! # Vertex separations and terminal branches -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

structure Cut (G : Net V) (A B : Set V) : Prop where
  cover : ∀ x, x ∈ A ∨ x ∈ B
  edge : ∀ ⦃x y b⦄, G.adj x y b → x ∈ A → x ∉ B → y ∈ A

def Misses (C : I → Set V) (A : Set V) := ∃ i, Disjoint (C i) A

def Encloses (G : Net V) (C : I → Set V) (Z A B : Set V) :=
  Cut G A B ∧ Z ⊆ A ∧ Misses C A

def Free (G : Net V) (C : I → Set V) (Z : Set V) :=
  ∀ A B, Encloses G C Z A B → Z.ncard ≤ (A ∩ B).ncard

def Tight (G : Net V) (C : I → Set V) (Z A B : Set V) :=
  Encloses G C Z A B ∧ (A ∩ B).ncard = Z.ncard

def Covers (D : Set V) (G : Net V) (C : I → Set V) (Z : Set V) :=
  Z ⊆ D ∧ (∀ i, C i ⊆ D) ∧ ∀ ⦃x y b⦄, G.adj x y b → x ∈ D

/-- An intermediate branch may split into pieces provided each piece
has a terminal. Untouched branches still have all their adjacencies. -/
structure Ready (G : Net V) (C : I → Set V) (Z : Set V) : Prop where
  active : ∀ i, (C i).Nonempty
  apart : Pairwise (fun i j ↦ Disjoint (C i) (C j))
  branch : ∀ i, Connected G (C i) ∨ ∀ x ∈ C i, ∃ z ∈ Z, Joined G (C i) x z
  link : ∀ i, Disjoint (C i) Z → ∀ j, i ≠ j → ∃ b, Joins G (C i) (C j) b
  free : Free G C Z

def Routed (G : Net V) (Z : Set V) (t : ℕ) :=
  ∃ L : (Z ⊕ Fin t) → Set V, Full G L ∧ ∀ z : Z, z.val ∈ L (.inl z)

def Eligible (C : I → Set V) (Z : Set V) (u v : V) :=
  v ∉ Z ∧ ∀ i j, u ∈ C i → v ∈ C j → i = j

def mask (G : Net V) (B : Set V) : Net V where
  adj u v b := G.adj u v b ∧ u ∈ B ∧ v ∈ B
  symm := fun _ _ _ h ↦ ⟨G.symm h.1,h.2.2,h.2.1⟩
  ne := fun _ _ _ h ↦ G.ne h.1

def sink (u v x : V) := if x = v then u else x

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Unions of small enclosures in a graph with a model -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

def Low (G : Net V) (C : I → Set V) (Z : Set V) (r : ℕ) :=
  ∃ A B, Encloses G C Z A B ∧ (A ∩ B).ncard ≤ r

def Least (G : Net V) (C : I → Set V) (Z A B : Set V) :=
  Encloses G C Z A B ∧ ∀ X Y, Encloses G C Z X Y → (A ∩ B).ncard ≤ (X ∩ Y).ncard

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Moving a minimum separator off low-degree centers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

def near (G : Net V) (x : V) := {y | ∃ b, G.adj x y b}

def Ordinary (G : Net V) (R : Set V) :=
  ∀ v ∉ R, (near G v).ncard ≤ 3 ∧ near G v ⊆ R

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # First hits of separators and branches that avoid the separator -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

theorem Cut.right (cut : Cut G A B) {a : ZMod 2} (e : G.adj x y a)
    (hx : x ∉ A) : y ∈ B := by
  by_contra out
  exact hx (cut.edge (G.symm e) ((cut.cover _).resolve_right out) out)

theorem Cut.flip (cut : Cut G A B) : Cut G B A :=
  ⟨fun x ↦ (cut.cover x).symm,fun _ _ _ edge _ na ↦ cut.right edge na⟩

theorem Cut.first (cut : Cut G A B) (link : Joined G S x y) (start : x ∈ B) (stop : y ∈ A) :
    ∃ v ∈ A ∩ B, Joined (mask G B) (S ∩ B) x v := by
  have step : y ∈ B ∧ Joined (mask G B) (S ∩ B) x y ∨
      ∃ v ∈ A ∩ B, Joined (mask G B) (S ∩ B) x v := by
    have hx := link.left
    have trace := link.reaches
    clear link stop
    induction trace with
    | refl => exact .inl ⟨start,Signed.Joined.refl ⟨hx,start⟩⟩
    | @tail u v _ edge ih =>
      rcases ih with ⟨hu,h⟩|done
      · by_cases ha : u ∈ A
        · exact .inr ⟨u,⟨ha,hu⟩,h⟩
        obtain ⟨⟨a,e⟩,mem⟩ := edge
        have hv := cut.right e ha
        exact .inl ⟨hv,h.extend (b := a) ⟨e,hu,hv⟩ ⟨mem,hv⟩⟩
      exact .inr done
  exact step.elim (fun h ↦ ⟨y,⟨stop,h.1⟩,h.2⟩) id

theorem Encloses.cross (enc : Encloses G C Z A B) (ready : Ready G C Z) (i : I) :
    (C i ∩ B).Nonempty := by
  obtain ⟨cut,sub,j,miss⟩ := enc
  have out {x} (hx : x ∈ C j) : x ∉ A := fun ha ↦ Set.disjoint_left.mp miss hx ha
  by_cases eq : j = i
  · subst i
    obtain ⟨x,hx⟩ := ready.active j
    exact ⟨x,hx,(cut.cover x).resolve_left (out hx)⟩
  obtain ⟨_,x,hx,y,hy,e⟩ := ready.link j (miss.mono_right sub) i eq
  exact ⟨y,hy,cut.right e (out hx)⟩

theorem Ready.reach (ready : Ready G C Z) (enc : Encloses G C Z A B)
    (i : I) (hit : (C i ∩ A).Nonempty) (x : V) (hx : x ∈ C i ∩ B) :
    ∃ z ∈ A ∩ B, Joined (mask G B) (C i ∩ B) x z := by
  rcases ready.branch i with connected|meets
  · obtain ⟨y,hy,mem⟩ := hit
    exact enc.1.first (connected x hx.1 y hy) hx.2 mem
  obtain ⟨z,hz,path⟩ := meets x hx.1
  exact enc.1.first path hx.2 (enc.2.1 hz)

theorem Encloses.avoids (enc : Encloses G C Z A B) (ready : Ready G C Z) {i : I}
    (no : Disjoint (C i ∩ B) (A ∩ B)) : Disjoint (C i) A := by
  by_contra bad
  obtain ⟨x,hx⟩ := enc.cross ready i
  obtain ⟨z,hz,path⟩ := ready.reach enc i (Set.not_disjoint_iff.mp bad) x hx
  exact Set.disjoint_left.mp no path.right hz

theorem Cut.extend (cut : Cut G A B) (next : Cut (mask G B) X Y) :
    Cut G (A ∪ X) (B ∩ Y) := by
  refine ⟨?_,?_⟩
  · intro x
    rcases cut.cover x with h|h
    · exact .inl (.inl h)
    exact (next.cover x).imp Or.inr (fun hy ↦ ⟨h,hy⟩)
  intro x y b edge _ notin
  by_cases ha : y ∈ A
  · exact .inl ha
  have by' := (cut.cover _).resolve_left ha
  have ny : x ∉ Y := fun h ↦ notin ⟨cut.right (G.symm edge) ha,h⟩
  exact .inr (next.edge (b := b) ⟨edge,cut.right (G.symm edge) ha,by'⟩
    ((next.cover x).resolve_right ny) ny)

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Restriction to the second shore of a tight enclosure -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

theorem Encloses.free (enc : Encloses G C Z A B) (ready : Ready G C Z)
    (eq : (A ∩ B).ncard = Z.ncard) [Fintype V] :
    Free (mask G B) (fun i ↦ C i ∩ B) (A ∩ B) := by
  rintro X Y ⟨cut,sub,i,miss⟩
  have avoid := enc.avoids ready (miss.mono_right sub)
  have all : Disjoint (C i) (A ∪ X) := by
    refine Disjoint.sup_right avoid (Set.disjoint_left.mpr ?_)
    intro x hx hit
    have bx := (enc.1.cover x).resolve_left (Set.disjoint_left.mp avoid hx)
    exact Set.disjoint_left.mp miss ⟨hx,bx⟩ hit
  rw [eq]
  refine (ready.free _ _ ⟨enc.1.extend cut,enc.2.1.trans Set.subset_union_left,i,all⟩).trans
    (Set.ncard_le_ncard ?_)
  rintro x ⟨ha|hx,hb,hy⟩
  · exact ⟨sub ⟨ha,hb⟩,hy⟩
  exact ⟨hx,hy⟩

theorem Encloses.retained (enc : Encloses G C Z A B) (ready : Ready G C Z)
    (i : I) (miss : Disjoint (C i) A) : Connected (mask G B) (C i ∩ B) := by
  have inside : C i ⊆ B := fun _ hx ↦ (enc.1.cover _).resolve_left
    (Set.disjoint_left.mp miss hx)
  intro x hx y hy
  rcases ready.branch i with conn|all
  · obtain ⟨b,S,sub,path⟩ := conn x hx.1 y hy.1
    exact ⟨b,S,Set.subset_inter sub (sub.trans inside),path.transfer
      (fun _ a _ d _ edge ↦ ⟨edge,inside (sub a),inside (sub d)⟩)⟩
  obtain ⟨z,hz,path⟩ := all x hx.1
  exact (Set.disjoint_left.mp miss path.right (enc.2.1 hz)).elim

theorem Tight.in_domain [Fintype V] (sep : Tight G C Z A B) (free : Free G C Z)
    (supported : Covers D G C Z) : A ∩ B ⊆ D := by
  intro x hx
  by_contra outside
  let L := ({x} : Set V)ᶜ
  have sub : D ⊆ L := by
    intro y hy eq
    exact outside ((show y = x from eq) ▸ hy)
  have cut : Cut G (A ∩ L) B := by
    refine ⟨?_,fun _ _ _ e ha nb ↦ ⟨sep.1.1.edge e ha.1 nb,sub (supported.2.2 (G.symm e))⟩⟩
    intro v
    by_cases hb : v ∈ B
    · exact .inr hb
    left
    exact ⟨(sep.1.1.cover v).resolve_right hb,fun eq ↦ hb ((show v = x from eq).symm ▸ hx.2)⟩
  obtain ⟨i,miss⟩ := sep.1.2.2
  have low := free _ _ ⟨cut,Set.subset_inter sep.1.2.1 (supported.1.trans sub),i,
    miss.mono_right Set.inter_subset_left⟩
  have lt : (A ∩ L ∩ B).ncard < (A ∩ B).ncard := by
    refine Set.ncard_lt_ncard ?_
    exact ⟨fun _ e ↦ ⟨e.1.1,e.2⟩,fun eq ↦ (eq hx).1.2 rfl⟩
  exact (not_lt.mpr low) (lt.trans_eq sep.2)

theorem restrict :
    ∀ {V I : Type} [Fintype V] (G : Net V) (C : I → Set V) (Z D A B : Set V),
      Ready G C Z → Covers D G C Z → Tight G C Z A B →
      Ready (mask G B) (fun i ↦ C i ∩ B) (A ∩ B) ∧
        Covers (D ∩ B) (mask G B) (fun i ↦ C i ∩ B) (A ∩ B) := by
  intro V I _ G C Z D A B ready supported tight
  have enc := tight.1
  refine ⟨⟨enc.cross ready,?_,?_,?_,enc.free ready tight.2⟩,?_,?_,?_⟩
  · exact fun _ _ h ↦ (ready.apart h).mono Set.inter_subset_left Set.inter_subset_left
  · intro i
    by_cases miss : Disjoint (C i) A
    · exact .inl (enc.retained ready i miss)
    exact .inr (ready.reach enc i (Set.not_disjoint_iff.mp miss))
  · intro i no j ne
    have clear := enc.avoids ready no
    obtain ⟨a,x,hx,y,hy,e⟩ := ready.link i (clear.mono_right enc.2.1) j ne
    have na := Set.disjoint_left.mp clear hx
    have bx := (enc.1.cover x).resolve_left na
    have by' := enc.1.right e na
    exact ⟨a,x,⟨hx,bx⟩,y,⟨hy,by'⟩,e,bx,by'⟩
  · exact Set.subset_inter (tight.in_domain ready.free supported) Set.inter_subset_right
  · exact fun i ↦ fun _ x ↦ ⟨supported.2.1 i x.1,x.2⟩
  exact fun _ _ _ e ↦ ⟨supported.2.2 e.1,e.2.1⟩

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Separating rare terminal types and keeping frequent ones outside -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}
    {K J : Type} {M : K → Set V} {F : Set K} {a r d : ℕ}

def outside (G : Net V) (A : Set V) : Net V where
  adj x y b := G.adj x y b ∧ ¬ (x ∈ A ∧ y ∈ A)
  symm := fun _ _ _ e ↦ ⟨G.symm e.1,fun h ↦ e.2 ⟨h.2,h.1⟩⟩
  ne := fun _ _ _ e ↦ G.ne e.1

abbrev Safe (C : I → Set V) (A : Set V) := {i // Disjoint (C i) A}

def safe (C : I → Set V) (A : Set V) (i : Safe C A) := C i.val

def marks (M : K → Set V) (F : Set K) := ⋃ k ∈ F, M k

def budget (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 5*budget d n + 5*d + 5

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Enclosing the neighbors of marked centers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}
    {K J : Type} {M : K → Set V} {F : Set K} {a r d : ℕ}
    {tag : K → V → Prop}

def Offered (G : Net V) (tag : K → V → Prop) (k : K) :=
  ⋃ v, ⋃ _ : tag k v, near G v

def Markers (G : Net V) (R : Set V) (tag : K → V → Prop) :=
  ∀ k v, tag k v → v ∉ R ∧ (near G v).ncard ≤ 2

def markerBound (d : ℕ) := budget (3*d) (3*d)

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Reserving marked centers for the physical contraction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}
    {K J : Type} {M : K → Set V} {F : Set K} {a r d : ℕ}
    {tag : K → V → Prop}

def Reserved (G : Net V) (S : Set V) (q : K → V) (t : ℕ) :=
  ∃ L : (S ⊕ K ⊕ Fin t) → Set V, Full G L ∧
    (∀ i, Disjoint (L i) (Set.range q)) ∧
    (∀ x : S, x.val ∈ L (.inl x)) ∧
    ∀ k, ∃ v ∈ L (.inr (.inl k)), v ∈ near G (q k)

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Reserving an adjacent branch for each marked root -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed Function
open scoped Classical

namespace Shifting

variable {V I K : Type} {G : Net V} {L : I → Set V} {i j : I} {u : V}

theorem join (model : Full G L) (ne : i ≠ j) : Connected G (L i ∪ L j) := by
  obtain ⟨_,edge⟩ := model.2.2.2 i j ne
  exact (model.2.2.1 i).join (model.2.2.1 j) edge

/-- Keep the entire spare branch, together with the tail of a simple
path to it. Leaving out the first vertex frees the marked root. -/
theorem tail (model : Full G L) (ne : i ≠ j) (hu : u ∈ L i) :
    ∃ D, L j ⊆ D ∧ D ⊆ L i ∪ L j ∧ Connected G D ∧
      u ∉ D ∧ ∃ v ∈ D, v ∈ near G u := by
  obtain ⟨y,hy⟩ := model.1 j
  have off : u ∉ L j := Set.disjoint_left.mp (model.2.1 ne) hu
  obtain ⟨_,_,sub,path⟩ := join model ne u (.inl hu) y (.inr hy)
  unfold Signed.Path at path
  generalize (0 : ℕ) = d at path
  cases path with
  | nil => exact (off hy).elim
  | @step _ v _ a _ S _ adj away rest =>
    exact ⟨S ∪ L j,Set.subset_union_right,
      Set.union_subset (Set.insert_subset_iff.mp sub).2 Set.subset_union_right,
      rest.path.connected.union (model.2.2.1 j) ⟨_,rest.right,hy⟩,
      fun hit ↦ hit.elim away off,v,.inl rest.left,a,adj⟩

def goal (G : Net V) (S : Set V) (q : K → V) {t : ℕ} : S ⊕ K ⊕ Fin t → Set V → Prop
  | .inl s, D => s.val ∈ D
  | .inr (.inl k), D => q k ∉ D ∧ ∃ v ∈ D, v ∈ near G (q k)
  | .inr (.inr _), _ => True

end Shifting

theorem shiftRoots :
    open Finset in
    ∀ {V K : Type} [Fintype V] [Fintype K] (G : Net V) (S : Set V) (q : K → V) (t : ℕ),
      Injective q → Disjoint S (Set.range q) →
      Routed G (S ∪ Set.range q) (S.ncard+Fintype.card K+t) → Reserved G S q t := by
  intro V K _ _ G S q t inj apart routed
  let n := S.ncard + Fintype.card K + t
  let J := S ⊕ K ⊕ Fin t
  let I := ↥(S ∪ Set.range q) ⊕ Fin n
  obtain ⟨L,model,root⟩ := routed
  obtain ⟨b⟩ : Nonempty (J ↪ Fin n) := by
    apply Embedding.nonempty_of_card_le
    have count : Fintype.card S = S.ncard := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    simp [J,n,Fintype.card_sum,count,add_assoc]
  let extra : J → I := fun i ↦ .inr (b i)
  let old : J → I := fun i ↦ match i with
    | .inl s => .inl ⟨s.val,.inl s.property⟩
    | .inr (.inl k) => .inl ⟨q k,.inr (Set.mem_range_self k)⟩
    | .inr (.inr _) => extra i
  have einj : Injective extra := fun _ _ h ↦ b.injective (Sum.inr.inj h)
  have cross (i j) (ne : i ≠ j) : old i ≠ extra j := by
    rcases i with s|k|l
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
    exact einj.ne ne
  have oinj : Injective old := by
    rintro (s|k|l) (u|m|r) eq
    · have e : s.val = u.val :=
        congrArg (fun z : ↥(S ∪ Set.range q) ↦ z.val) (Sum.inl.inj eq)
      exact congrArg Sum.inl (Subtype.ext e)
    · have e : s.val = q m := congrArg Subtype.val (Sum.inl.inj eq)
      exact (Set.disjoint_left.mp apart s.property ⟨m,e.symm⟩).elim
    · exact (Sum.inl_ne_inr eq).elim
    · have e : q k = u.val := congrArg Subtype.val (Sum.inl.inj eq)
      exact (Set.disjoint_left.mp apart u.property ⟨k,e⟩).elim
    · exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (inj (congrArg Subtype.val (Sum.inl.inj eq)))
    · exact (Sum.inl_ne_inr eq).elim
    · exact (Sum.inl_ne_inr eq.symm).elim
    · exact (Sum.inl_ne_inr eq.symm).elim
    exact einj eq
  let group := fun i ↦ L (old i) ∪ L (extra i)
  have separate : Pairwise (fun i j ↦ Disjoint (group i) (group j)) := by
    intro i j ne
    exact Disjoint.sup_left
      (Disjoint.sup_right (model.2.1 (oinj.ne ne)) (model.2.1 (cross i j ne)))
      (Disjoint.sup_right (model.2.1 (cross j i ne.symm).symm) (model.2.1 (einj.ne ne)))
  have pick (i : J) : ∃ D, L (extra i) ⊆ D ∧ D ⊆ group i ∧ Connected G D ∧
      Shifting.goal G S q i D := by
    rcases i with s|k|l
    · exact ⟨_,Set.subset_union_right,Set.Subset.rfl,
        Shifting.join model Sum.inl_ne_inr,.inl (root ⟨s.val,.inl s.property⟩)⟩
    · exact Shifting.tail model Sum.inl_ne_inr (root ⟨q k,.inr (Set.mem_range_self k)⟩)
    exact ⟨_,Set.Subset.rfl,Set.subset_union_right,model.2.2.1 _,trivial⟩
  choose D contains sub conn goal using pick
  refine ⟨D,⟨fun i ↦ (model.1 _).mono (contains i),
    fun i j ne ↦ (separate ne).mono (sub i) (sub j),conn,?_⟩,?_,
    fun s ↦ goal (.inl s),fun k ↦ (goal (.inr (.inl k))).2⟩
  · intro i j ne
    obtain ⟨a,x,hx,y,hy,edge⟩ := model.2.2.2 _ _ (einj.ne ne)
    exact ⟨a,x,contains i hx,y,contains j hy,edge⟩
  intro i
  apply Set.disjoint_left.mpr
  rintro _ h ⟨k,rfl⟩
  by_cases eq : i = .inr (.inl k)
  · subst i
    exact (goal (.inr (.inl k))).1 h
  exact Set.disjoint_left.mp (separate eq) (sub i h)
    (.inl (root ⟨q k,.inr (Set.mem_range_self k)⟩))

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Counting the branches met by a cut and combining two enclosures -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {Z A B X Y : Set V}

theorem hitBound :
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z A B : Set V), Full G C → Encloses G C Z A B →
      {i | ¬ Disjoint (C i) A}.ncard ≤ (A ∩ B).ncard := by
  intro V I _ _ G C Z A B full enc
  apply le_trans _ (Signed.touched C full.2.1 (A ∩ B))
  refine Set.ncard_le_ncard ?_
  intro i hit
  obtain ⟨x,hx,xa⟩ := Set.not_disjoint_iff.mp hit
  obtain ⟨j,miss⟩ := enc.2.2
  have ne : j ≠ i := fun eq ↦ hit (eq ▸ miss)
  obtain ⟨_,y,hy,z,hz,edge⟩ := full.2.2.2 j i ne
  have zb := enc.1.right edge (fun ya ↦ Set.disjoint_left.mp miss hy ya)
  obtain ⟨w,hw,path⟩ := enc.1.first (full.2.2.1 i z hz x hx) zb xa
  exact Set.not_disjoint_iff.mpr ⟨w,path.right.1,hw⟩

private theorem misses_of_few [Fintype I]
    (few : {i | ¬ Disjoint (C i) A}.ncard < Fintype.card I) : Misses C A := by
  by_contra no
  have all : (Set.univ : Set I) ⊆ {i | ¬ Disjoint (C i) A} :=
    fun i _ h ↦ no ⟨i,h⟩
  have count := Set.ncard_le_ncard all
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at count
  exact few.not_ge count

theorem selfLow [Fintype V] [Fintype I] (full : Full G C)
    (small : Z.ncard < Fintype.card I) : Low G C Z Z.ncard := by
  refine ⟨Z,Set.univ,⟨⟨fun _ ↦ .inr trivial,?_⟩,Set.Subset.rfl,
    misses_of_few ((Signed.touched C full.2.1 Z).trans_lt small)⟩,by simp⟩
  exact fun _ _ _ _ _ no ↦ (no trivial).elim

theorem Cut.join (a : Cut G A B) (x : Cut G X Y) : Cut G (A ∪ X) (B ∩ Y) := by
  constructor
  · intro v
    have av := a.cover v
    have xv := x.cover v
    simp only [Set.mem_union,Set.mem_inter_iff]
    tauto
  intro v w b edge _ out
  by_cases vb : v ∈ B
  · have vy : v ∉ Y := fun mem ↦ out ⟨vb,mem⟩
    exact .inr (x.edge edge ((x.cover v).resolve_right vy) vy)
  exact .inl (a.edge edge ((a.cover v).resolve_right vb) vb)

theorem Cut.meet (a : Cut G A B) (x : Cut G X Y) : Cut G (A ∩ X) (B ∪ Y) :=
  (a.flip.join x.flip).flip

/-- A vertex lies on the same number of boundaries before and after taking
the two corners. This is recorded by the union and the intersection. -/
theorem Cut.corner_count [Fintype V] (a : Cut G A B) (x : Cut G X Y) :
    ((A ∪ X) ∩ (B ∩ Y)).ncard + ((A ∩ X) ∩ (B ∪ Y)).ncard =
      (A ∩ B).ncard + (X ∩ Y).ncard := by
  rw [← Set.ncard_union_add_ncard_inter,← Set.ncard_union_add_ncard_inter (A ∩ B)]
  have un : ((A ∪ X) ∩ (B ∩ Y)) ∪ ((A ∩ X) ∩ (B ∪ Y)) = (A ∩ B) ∪ (X ∩ Y) := by
    ext v
    have av := a.cover v
    have xv := x.cover v
    simp only [Set.mem_union,Set.mem_inter_iff]
    tauto
  have both : ((A ∪ X) ∩ (B ∩ Y)) ∩ ((A ∩ X) ∩ (B ∪ Y)) = (A ∩ B) ∩ (X ∩ Y) := by
    ext v
    simp only [Set.mem_union,Set.mem_inter_iff]
    tauto
  rw [un,both]

theorem corner :
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z T A B X Y : Set V), Full G C → Encloses G C Z A B → Encloses G C T X Y →
      (A ∩ B).ncard + (X ∩ Y).ncard < Fintype.card I →
        Encloses G C (Z ∪ T) (A ∪ X) (B ∩ Y) ∧
        Encloses G C (Z ∩ T) (A ∩ X) (B ∪ Y) ∧
        ((A ∪ X) ∩ (B ∩ Y)).ncard + ((A ∩ X) ∩ (B ∪ Y)).ncard =
          (A ∩ B).ncard + (X ∩ Y).ncard := by
  intro V I _ _ G C Z T A B X Y full a x small
  have miss : Misses C (A ∪ X) := by
    apply misses_of_few
    have sub : {i | ¬ Disjoint (C i) (A ∪ X)} ⊆
        {i | ¬ Disjoint (C i) A} ∪ {i | ¬ Disjoint (C i) X} := by
      intro i hi
      by_cases d : Disjoint (C i) A
      · exact .inr fun e ↦ hi (d.sup_right e)
      exact .inl d
    exact ((Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (hitBound G C Z A B full a) (hitBound G C T X Y full x)))).trans_lt small
  obtain ⟨i,dis⟩ := a.2.2
  exact ⟨⟨a.1.join x.1,Set.union_subset_union a.2.1 x.2.1,miss⟩,
    ⟨a.1.meet x.1,Set.inter_subset_inter a.2.1 x.2.1,i,dis.mono_right Set.inter_subset_left⟩,
    a.1.corner_count x.1⟩

theorem lowUnion :
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z T : Set V) (r s : ℕ), Full G C → Low G C Z r → Low G C T s →
      r+s < Fintype.card I → Low G C (Z ∪ T) (r+s) := by
  rintro V I _ _ G C Z T r s full ⟨A,B,a,ha⟩ ⟨X,Y,x,hx⟩ small
  have bound := Nat.add_le_add ha hx
  obtain ⟨joined,_,eq⟩ := corner G C Z T A B X Y full a x (bound.trans_lt small)
  exact ⟨_,_,joined,(Nat.le_add_right _ _).trans (eq.le.trans bound)⟩

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Following paths through an eligible edge contraction -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing.Contraction

open Signed
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {Z D A : Set V}
    {x y u v : V} {b : ZMod 2}

theorem fixed (u : V) (ne : x ≠ v) : sink u v x = x := ite_eq_right ne

theorem moved (u v : V) : sink u v v = u := ite_eq_left rfl

theorem terminal (ok : Eligible C Z u v) (hx : x ∈ Z) : sink u v x = x :=
  fixed u (fun e ↦ ok.1 (e ▸ hx))

theorem collision (eq : sink u v x = sink u v y) :
    x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases hx : x = v
  · subst x
    by_cases hy : y = v
    · exact .inl hy.symm
    rw [moved,fixed u hy] at eq
    exact .inr (.inr ⟨rfl,eq.symm⟩)
  by_cases hy : y = v
  · subst y
    rw [fixed u hx,moved] at eq
    exact .inr (.inl ⟨eq,rfl⟩)
  rw [fixed u hx,fixed u hy] at eq
  exact .inl eq

theorem distinct (ready : Ready G C Z) (ok : Eligible C Z u v) {i j : I}
    (ne : i ≠ j) (hx : x ∈ C i) (hy : y ∈ C j) : sink u v x ≠ sink u v y := by
  intro eq
  rcases collision eq with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Set.disjoint_left.mp (ready.apart ne) hx hy
  · exact ne (ok.2 i j hx hy)
  exact ne (ok.2 j i hy hx).symm

theorem push (π : V → V) (h : Joined G A x y) :
    Joined (G.image π) (π '' A) (π x) (π y) := by
  have hx := h.left
  have reach := h.reaches
  clear h
  induction reach with
  | refl => exact Signed.Joined.refl (Set.mem_image_of_mem π hx)
  | @tail a z _ step ih =>
    obtain ⟨⟨c,edge⟩,hz⟩ := step
    by_cases eq : π a = π z
    · exact eq ▸ ih
    exact ih.extend (b := c) ⟨eq,a,z,rfl,rfl,edge⟩ (Set.mem_image_of_mem π hz)

theorem ready_image (ready : Ready G C Z) (ok : Eligible C Z u v)
    (free : Free (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z) :
    Ready (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z := by
  refine ⟨fun i ↦ (ready.active i).image _,?_,?_,?_,free⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact distinct ready ok ne hx hy eq.symm
  · intro i
    rcases ready.branch i with conn|meet
    · left
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact push _ (conn x hx y hy)
    right
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,path⟩ := meet x hx
    exact ⟨sink u v z,(terminal ok hz).symm ▸ hz,push _ path⟩
  intro i away j ne
  have dis : Disjoint (C i) Z := by
    apply Set.disjoint_left.mpr
    intro z hz h
    exact Set.disjoint_left.mp away ⟨z,hz,terminal ok h⟩ h
  obtain ⟨c,x,hx,y,hy,edge⟩ := ready.link i dis j ne
  exact ⟨c,_,Set.mem_image_of_mem _ hx,_,Set.mem_image_of_mem _ hy,
    distinct ready ok ne hx hy,x,y,rfl,rfl,edge⟩

theorem covers_image (cover : Covers D G C Z) (edge : G.adj u v b) (ok : Eligible C Z u v) :
    Covers (D ∩ {v}ᶜ) (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z := by
  have inside (x : V) (hx : x ∈ D) : sink u v x ∈ D ∩ {v}ᶜ := by
    by_cases e : x = v
    · rw [e,moved]
      exact ⟨cover.2.2 edge,G.ne edge⟩
    rw [fixed u e]
    exact ⟨hx,e⟩
  refine ⟨fun _ h ↦ (terminal ok h) ▸ inside _ (cover.1 h),?_,?_⟩
  · rintro i _ ⟨x,hx,rfl⟩
    exact inside x (cover.2.1 i hx)
  rintro _ _ _ ⟨_,x,y,rfl,rfl,e⟩
  exact inside x (cover.2.2 e)

end GroupOptimization.DeltaModularIP.Shared.Routing.Contraction

/-! # A failed contraction gives a tight separation -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing.Contraction

open Signed
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {Z A B : Set V}
    {u v : V} {b : ZMod 2}

theorem pull_cut (π : V → V) (cut : Cut (G.image π) A B) :
    Cut G (π ⁻¹' A) (π ⁻¹' B) := by
  refine ⟨fun x ↦ cut.cover (π x),?_⟩
  intro x y c e hx away
  change π y ∈ A
  by_cases eq : π x = π y
  · rw [← eq]
    exact hx
  exact cut.edge (b := c) ⟨eq,x,y,rfl,rfl,e⟩ hx away

theorem pull (ok : Eligible C Z u v)
    (h : Encloses (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z A B) :
    Encloses G C Z (sink u v ⁻¹' A) (sink u v ⁻¹' B) := by
  obtain ⟨cut,sub,i,dis⟩ := h
  refine ⟨pull_cut _ cut,?_,i,Set.disjoint_left.mpr ?_⟩
  · intro x hx
    change sink u v x ∈ A
    rw [terminal ok hx]
    exact sub hx
  exact fun x hx h ↦ Set.disjoint_left.mp dis (Set.mem_image_of_mem _ hx) h

theorem failed [Fintype V] (free : Free G C Z) (edge : G.adj u v b)
    (ok : Eligible C Z u v)
    (bad : ¬ Free (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z) :
    ∃ A B, Tight G C Z A B ∧ u ∈ A ∩ B ∧ v ∈ A ∩ B := by
  unfold Free at bad
  push Not at bad
  obtain ⟨A,B,enc,small⟩ := bad
  have old := pull ok enc
  have lower : Z.ncard ≤ (sink u v ⁻¹' (A ∩ B)).ncard := free _ _ old
  have on : u ∈ A ∩ B := by
    by_contra off
    have sub : sink u v ⁻¹' (A ∩ B) ⊆ A ∩ B := by
      intro x hx
      change sink u v x ∈ A ∩ B at hx
      by_cases eq : x = v
      · rw [eq,moved] at hx
        exact (off hx).elim
      rwa [fixed u eq] at hx
    exact small.not_ge (lower.trans (Set.ncard_le_ncard sub))
  have sub : sink u v ⁻¹' (A ∩ B) ⊆ insert v (A ∩ B) := by
    intro x hx
    rcases eq_or_ne x v with eq|ne
    · exact .inl eq
    exact .inr (show x ∈ A ∩ B from (fixed u ne) ▸ (show sink u v x ∈ A ∩ B from hx))
  have upper := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
  refine ⟨_,_,⟨old,?_⟩,?_,?_⟩
  · change (sink u v ⁻¹' (A ∩ B)).ncard = Z.ncard
    omega
  · change sink u v u ∈ A ∩ B
    rwa [fixed u (G.ne edge)]
  change sink u v v ∈ A ∩ B
  rwa [moved]

end GroupOptimization.DeltaModularIP.Shared.Routing.Contraction

/-! # Expanding a routed clique through an eligible contraction -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed
open scoped Classical

namespace Contraction

variable {V I : Type} {G : Net V} {C : I → Set V} {Z A B : Set V}
    {u v x y : V} {b : ZMod 2} {t : ℕ}

theorem fiber (edge : G.adj u v b) (hx : sink u v x ∈ A) (eq : sink u v y = sink u v x) :
    Joined G (sink u v ⁻¹' A) x y := by
  have hy : sink u v y ∈ A := eq.symm ▸ hx
  rcases collision eq.symm with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Signed.Joined.refl hx
  · exact Signed.Joined.single edge hx hy
  exact Signed.Joined.single (G.symm edge) hx hy

theorem lift_reach (edge : G.adj u v b) (hx : sink u v x ∈ A)
    (reach : Reaches (G.image (sink u v)) A (sink u v x) y) :
    ∀ z, sink u v z = y → Joined G (sink u v ⁻¹' A) x z := by
  induction reach with
  | refl => exact fun _ h ↦ fiber edge hx h
  | @tail i j _ step ih =>
    intro z hz
    obtain ⟨⟨_,_,a,d,ha,hd,adj⟩,hj⟩ := step
    have here : sink u v d ∈ A := hd.symm ▸ hj
    exact ((ih a ha).extend adj here).trans (fiber edge here (hz.trans hd.symm))

theorem lift_link (π : V → V) (h : ∃ c, Joins (G.image π) A B c) :
    ∃ c, Joins G (π ⁻¹' A) (π ⁻¹' B) c := by
  obtain ⟨c,_,ha,_,hb,_,x,y,rfl,rfl,e⟩ := h
  exact ⟨c,x,ha,y,hb,e⟩

theorem lift_routed (edge : G.adj u v b) (ok : Eligible C Z u v)
    (h : Routed (G.image (sink u v)) Z t) : Routed G Z t := by
  obtain ⟨L,⟨_,apart,conn,link⟩,root⟩ := h
  -- A single spare branch can occupy the isolated vertex left by contraction.
  -- Use a singleton in the original graph in this degenerate case.
  rcases subsingleton_or_nontrivial (↥Z ⊕ Fin t) with small|many
  · let r : ↥Z ⊕ Fin t → V := Sum.elim Subtype.val (fun _ ↦ u)
    refine ⟨fun i ↦ {r i},⟨fun i ↦ ⟨_,rfl⟩,?_,?_,?_⟩,fun z ↦ rfl⟩
    · exact fun i j ne ↦ (ne (small.allEq i j)).elim
    · rintro i _ rfl _ rfl
      exact Signed.Joined.refl rfl
    exact fun i j ne ↦ (ne (small.allEq i j)).elim
  let π := sink u v
  refine ⟨fun i ↦ π ⁻¹' L i,⟨?_,?_,?_,fun i j ne ↦ lift_link π (link i j ne)⟩,?_⟩
  · intro i
    obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨_,x,hx,_⟩ := lift_link π (link i j ne.symm)
    exact ⟨x,hx⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (apart ne) hx hy
  · intro i x hx y hy
    exact lift_reach edge hx (conn i (π x) hx (π y) hy).reaches y rfl
  intro z
  change sink u v z.val ∈ L (.inl z)
  rw [terminal ok z.property]
  exact root z

end Contraction

theorem contract :
    open Finset Function in
    ∀ {V I : Type} [Fintype V] (G : Net V) (C : I → Set V) (Z D : Set V)
      (u v : V) (b : ZMod 2), Ready G C Z → Covers D G C Z → G.adj u v b →
      Eligible C Z u v →
      (∃ A B, Tight G C Z A B ∧ u ∈ A ∩ B ∧ v ∈ A ∩ B) ∨
        let H := G.image (sink u v)
        let L := fun i ↦ sink u v '' C i
        Ready H L Z ∧ Covers (D ∩ {v}ᶜ) H L Z ∧ (∀ t, Routed H Z t → Routed G Z t) := by
  intro V I _ G C Z D u v b ready cover edge ok
  by_cases free : Free (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z
  · exact .inr ⟨Contraction.ready_image ready ok free,Contraction.covers_image cover edge ok,
      fun _ ↦ Contraction.lift_routed edge ok⟩
  exact .inl (Contraction.failed ready.free edge ok free)

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Largest first sides of minimum-order terminal enclosures -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed

/-- Among least enclosures maximize the first side. Taking the union corner
with any other least enclosure preserves the order by the opposite corner. -/
theorem largest_of_corner (corners : (
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z T A B X Y : Set V), Full G C → Encloses G C Z A B → Encloses G C T X Y →
      (A ∩ B).ncard + (X ∩ Y).ncard < Fintype.card I →
        Encloses G C (Z ∪ T) (A ∪ X) (B ∩ Y) ∧
        Encloses G C (Z ∩ T) (A ∩ X) (B ∪ Y) ∧
        ((A ∪ X) ∩ (B ∩ Y)).ncard + ((A ∩ X) ∩ (B ∪ Y)).ncard =
          (A ∩ B).ncard + (X ∩ Y).ncard)) :
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z : Set V) (r : ℕ), Full G C → Low G C Z r → 2*r < Fintype.card I →
      ∃ A B, Least G C Z A B ∧ (A ∩ B).ncard ≤ r ∧
        ∀ X Y, Least G C Z X Y → X ⊆ A := by
  classical
  intro V I _ _ G C Z r full low size
  have existsLow : ∃ n, Low G C Z n := ⟨r,low⟩
  obtain ⟨S,T,encl,le⟩ := Nat.find_spec existsLow
  have least : Least G C Z S T := by
    refine ⟨encl,fun X Y h ↦ le.trans ?_⟩
    exact Nat.find_min' existsLow ⟨X,Y,h,le_rfl⟩
  let sides : Set (Set V) := {A | ∃ B, Least G C Z A B}
  obtain ⟨A,⟨B,best⟩,maximal⟩ := Set.exists_max_image sides Set.ncard sides.toFinite
    ⟨S,T,least⟩
  have bound := (best.2 S T encl).trans (le.trans (Nat.find_min' existsLow low))
  refine ⟨A,B,best,bound,?_⟩
  intro X Y other
  have small := other.2 A B best.1
  obtain ⟨join,meet,order⟩ := corners G C Z Z A B X Y full best.1 other.1 (by omega)
  rw [Set.union_self] at join
  rw [Set.inter_self] at meet
  have lower := best.2 _ _ meet
  have good : A ∪ X ∈ sides := by
    refine ⟨B ∩ Y,join,?_⟩
    intro P Q h
    exact le_trans (by omega : ((A ∪ X) ∩ (B ∩ Y)).ncard ≤ (A ∩ B).ncard)
      (best.2 P Q h)
  have same := Set.eq_of_subset_of_ncard_le Set.subset_union_left (maximal _ good)
  exact Set.subset_union_right.trans same.symm.subset

/-- A terminal outside the largest minimum enclosure can be added freely,
since any obstruction to adding it would be another minimum enclosure. -/
theorem extendFree_of_largest (greatest : (
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z : Set V) (r : ℕ), Full G C → Low G C Z r → 2*r < Fintype.card I →
      ∃ A B, Least G C Z A B ∧ (A ∩ B).ncard ≤ r ∧
        ∀ X Y, Least G C Z X Y → X ⊆ A))
    (self : ∀ {V I : Type} [Fintype V] [Fintype I] {G : Net V} {C : I → Set V}
      {Z : Set V}, Full G C → Z.ncard < Fintype.card I → Low G C Z Z.ncard) :
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z T : Set V), Full G C → Free G C Z → 2*Z.ncard < Fintype.card I →
      ¬ Low G C T Z.ncard → ∃ x ∈ T, x ∉ Z ∧ Free G C (insert x Z) := by
  intro V I _ _ G C Z T full free size notLow
  obtain ⟨A,B,best,bound,maximal⟩ := greatest G C Z _ full (self full (by omega)) size
  have miss : ¬ T ⊆ A :=
    fun sub ↦ notLow ⟨A,B,⟨best.1.1,sub,best.1.2.2⟩,bound⟩
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp miss
  have fresh : x ∉ Z := fun h ↦ out (best.1.2.1 h)
  refine ⟨x,hx,fresh,?_⟩
  intro X Y enc
  by_contra! smaller
  rw [Set.ncard_insert_of_notMem fresh] at smaller
  obtain ⟨inX,sub⟩ := Set.insert_subset_iff.mp enc.2.1
  have other : Least G C Z X Y :=
    ⟨⟨enc.1,sub,enc.2.2⟩,fun P Q h ↦ (Nat.le_of_lt_succ smaller).trans (free P Q h)⟩
  exact out (maximal X Y other inX)

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Extending free terminal sets -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

theorem largest :
    open Finset Function Signed in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z : Set V) (r : ℕ), Full G C → Low G C Z r → 2*r < Fintype.card I →
      ∃ A B, Least G C Z A B ∧ (A ∩ B).ncard ≤ r ∧
        ∀ X Y, Least G C Z X Y → X ⊆ A := largest_of_corner corner

theorem extendFree :
    open Finset Function Signed in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z T : Set V), Full G C → Free G C Z → 2*Z.ncard < Fintype.card I →
      ¬ Low G C T Z.ncard → ∃ x ∈ T, x ∉ Z ∧ Free G C (insert x Z) := extendFree_of_largest largest (fun full small ↦ selfLow full small)

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # A matching across a tight separation -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing.Crossing

open Terminal Terminal.Following Function
open scoped Classical

variable {V I : Type} {G : Signed.Net V} {A B Z U T : Set V} {p : V → V}
    {N : V → Set V} {C : I → Set V} {x t : V}

def neighbors (G : Signed.Net V) (A Z : Set V) (x : V) :=
  {y ∈ A \ Z | x = y ∨ ∃ b, G.adj x y b}

/-- A Hall deficit would enclose all starts with too few boundary vertices.
The closed neighborhood together with the starts is still contained in A. -/
theorem matching [Fintype V] (free : Free G C Z) (enc : Encloses G C Z A B) :
    ∃ p, Choices (A \ B) (neighbors G A Z) p := by
  apply matchAll
  intro X sub
  let Y := hood (neighbors G A Z) X ∪ Z
  have incl : X ⊆ Y := by
    intro x hx
    by_cases mem : x ∈ Z
    · exact .inr mem
    exact .inl ⟨x,hx,⟨(sub hx).1,mem⟩,.inl rfl⟩
  have inside : Y ⊆ A := by
    rintro y (⟨_,_,hy,_⟩|hy)
    · exact hy.1
    exact enc.2.1 hy
  have cut : Cut G Y Xᶜ := by
    constructor
    · intro x
      by_cases hx : x ∈ X
      · exact .inl (incl hx)
      exact .inr hx
    intro x y b edge _ hx
    have hit := not_not.mp (show ¬ x ∉ X from hx)
    by_cases mem : y ∈ Z
    · exact .inr mem
    exact .inl ⟨x,hit,⟨enc.1.edge edge (sub hit).1 (sub hit).2,mem⟩,.inr ⟨b,edge⟩⟩
  obtain ⟨i,miss⟩ := enc.2.2
  have bound := free Y Xᶜ ⟨cut,Set.subset_union_right,i,miss.mono_right inside⟩
  have sum := Set.ncard_inter_add_ncard_sdiff_eq_ncard Y X
  rw [Set.inter_eq_right.mpr incl] at sum
  change Z.ncard ≤ (Y \ X).ncard at bound
  have cost : Y.ncard ≤ (hood (neighbors G A Z) X).ncard + Z.ncard := Set.ncard_union_le _ _
  omega

theorem start (path : Reaches U T p x t) : x ∈ U ∪ T := by
  cases path with
  | stop ht => exact .inr ht
  | step hx => exact .inl hx

def part (U T : Set V) (p : V → V) (t : V) := {x | Reaches U T p x t}

theorem one_start [Fintype V] (apart : Disjoint U T) (choice : Choices U N p)
    (next : ∀ x ∈ U, p x ∈ (U ∪ T) \ Z) (t : V) :
    (part U T p t ∩ Z).Subsingleton := by
  have closed : ∀ u ∈ part U T p t, u ∈ U → p u ∈ part U T p t := by
    intro u hu mem
    cases (show Reaches U T p u t from hu) with
    | stop ht => exact (Set.disjoint_left.mp apart mem ht).elim
    | step _ path => exact path
  have only : part U T p t ∩ T ⊆ {t} := by
    intro u hu
    exact Reaches.unique apart (.stop hu.2) hu.1
  have le := (Following.count choice next _ (fun _ h ↦ start h) closed).trans
    (Set.ncard_le_ncard only)
  rw [Set.ncard_singleton] at le
  exact Set.ncard_le_one_iff_subsingleton.mp le

theorem bijection [Fintype V] (apart : Disjoint U T) (choice : Choices U N p)
    (next : ∀ x ∈ U, p x ∈ (U ∪ T) \ Z) (sub : Z ⊆ U ∪ T)
    (size : T.ncard = Z.ncard) :
    ∃ e : Z ≃ T, ∀ z : Z, Reaches U T p z.val (e z).val := by
  choose f path using fun z : Z ↦ arrive choice next sub z.val z.property
  let g : Z → T := fun z ↦ ⟨f z,(path z).target⟩
  have inject : Injective g := by
    intro z w same
    have eq : f z = f w := congrArg Subtype.val same
    exact Subtype.ext (one_start apart choice next (f z) ⟨path z,z.property⟩
      ⟨eq.symm ▸ path w,w.property⟩)
  have card : Fintype.card Z = Fintype.card T := by
    simpa only [Fintype.card_eq_nat_card,Nat.card_coe_set_eq] using size.symm
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inject,card⟩),path⟩

theorem joined (choice : Choices U (neighbors G A Z) p)
    (path : Reaches U T p x t) : Signed.Joined G (part U T p t) x t := by
  induction path with
  | stop ht => exact Signed.Joined.refl (show Reaches _ _ _ _ _ from .stop ht)
  | @step u v hu route ih =>
    rcases (choice.2 u hu).2 with eq | ⟨b,adj⟩
    · exact eq.symm ▸ ih
    exact (Signed.Joined.single adj (show u ∈ part U T p v from Reaches.step hu route)
      ih.left).trans ih

end GroupOptimization.DeltaModularIP.Shared.Routing.Crossing

/-! # Carrying terminal branches back across a tight separation -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed Function
open scoped Classical

open Crossing Terminal.Following in
theorem crossCut :
    open Finset in
    ∀ {V I : Type} [Fintype V] (G : Net V) (C : I → Set V) (Z A B : Set V),
      Free G C Z → Tight G C Z A B →
      ∃ (e : Z ≃ ↥(A ∩ B)) (L : Z → Set V),
        Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
        ∀ z : Z, Connected G (L z) ∧ z.val ∈ L z ∧ L z ⊆ A ∧ L z ∩ B = {(e z).val} := by
  intro V I _ G C Z A B free tight
  obtain ⟨p,choice⟩ := matching free tight.1
  have union : (A \ B) ∪ (A ∩ B) = A := by grind
  have apart : Disjoint (A \ B) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ h k ↦ h.2 k.2
  have next (x) (hx : x ∈ A \ B) : p x ∈ ((A \ B) ∪ (A ∩ B)) \ Z := by
    rw [union]
    exact (choice.2 x hx).1
  have sub : Z ⊆ (A \ B) ∪ (A ∩ B) := by rw [union]; exact tight.1.2.1
  obtain ⟨e,path⟩ := bijection apart choice next sub tight.2
  let L (z : Z) := part (A \ B) (A ∩ B) p (e z).val
  have inside (z : Z) : L z ⊆ A := by
    intro x hx
    exact union ▸ start (show Terminal.Following.Reaches (A \ B) (A ∩ B) p x (e z).val from hx)
  refine ⟨e,L,?_,fun z ↦ ⟨?_,path z,inside z,?_⟩⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ h k ↦ ne (e.injective (Subtype.ext
      (Terminal.Following.Reaches.unique apart h k)))
  · intro x hx y hy
    exact (joined choice hx).trans (joined choice hy).symm
  · apply Set.Subset.antisymm
    · intro x hx
      exact Terminal.Following.Reaches.unique apart (.stop ⟨inside z hx.1,hx.2⟩) hx.1
    · exact Set.singleton_subset_iff.mpr
        ⟨Terminal.Following.Reaches.stop (e z).property,(e z).property.2⟩

namespace Crossing

variable {V : Type} {G : Net V} {B S : Set V} {x y : V} {a : ZMod 2}
    {w : Cost V} {d : ℕ}

theorem in_mask (path : Trip (mask G B) w x y a S d) (hy : y ∈ B) : x ∈ B := by
  cases path with
  | nil => exact hy
  | step edge => exact edge.2.1

theorem unmask (conn : Connected (mask G B) S) : Connected G S := by
  intro u hu v hv
  obtain ⟨b,T,sub,path⟩ := conn u hu v hv
  exact ⟨b,T,sub,path.sub (fun _ _ _ edge ↦ edge.1)⟩

/-- Two distinct indices guarantee that the first branch has an incident
edge. Its connectivity then puts the entire branch in the mask. -/
theorem incident {J : Type} {D : J → Set V} (full : Full (mask G B) D)
    {i j : J} (ne : i ≠ j) : D i ⊆ B := by
  obtain ⟨_,u,hu,_,_,edge⟩ := full.2.2.2 i j ne
  intro x hx
  obtain ⟨_,_,_,path⟩ := full.2.2.1 i x hx u hu
  exact in_mask path edge.2.1

end Crossing

theorem reroot :
    open Finset in
    ∀ {V I : Type} [Fintype V] (G : Net V) (C : I → Set V) (Z A B : Set V),
      Free G C Z → Tight G C Z A B → ∀ t, Routed (mask G B) (A ∩ B) t → Routed G Z t := by
  intro V I _ G C Z A B free tight t routed
  obtain ⟨e,L,apart,info⟩ := crossCut G C Z A B free tight
  obtain ⟨D,model,root⟩ := routed
  let f : (Z ⊕ Fin t) ≃ (↥(A ∩ B) ⊕ Fin t) := Equiv.sumCongr e (Equiv.refl _)
  let add : (Z ⊕ Fin t) → Set V := Sum.elim L (fun _ ↦ ∅)
  have extra : Pairwise (fun i j ↦ Disjoint (add i) (add j)) := by
    rintro (i|i) (j|j) ne
    · exact apart (fun eq ↦ ne (congrArg Sum.inl eq))
    all_goals simp [add]
  have avoid (i j : Z ⊕ Fin t) (ne : i ≠ j) : Disjoint (add i) (D (f j)) := by
    cases i with
    | inr => simp [add]
    | inl z =>
      have diff := f.injective.ne ne
      have sub := Crossing.incident model diff.symm
      apply Set.disjoint_left.mpr
      intro x hx hy
      have mem : x ∈ L z ∩ B := ⟨hx,sub hy⟩
      rw [(info z).2.2.2] at mem
      have eq : x = (e z).val := mem
      exact Set.disjoint_left.mp (model.2.1 diff) (eq.symm ▸ root (e z)) hy
  let R (i) := D (f i) ∪ add i
  refine ⟨R,⟨fun i ↦ (model.1 _).mono Set.subset_union_left,?_,?_,?_⟩,
    fun z ↦ .inr (info z).2.1⟩
  · intro i j ne
    exact Disjoint.sup_left
      (Disjoint.sup_right (model.2.1 (f.injective.ne ne)) (avoid j i ne.symm).symm)
      (Disjoint.sup_right (avoid i j ne) (extra ne))
  · intro i
    have conn := Crossing.unmask (model.2.2.1 (f i))
    cases i with
    | inr => simpa only [R,add,Sum.elim_inr,Set.union_empty] using conn
    | inl z =>
      have hit : (e z).val ∈ L z ∩ B :=
        (info z).2.2.2.symm ▸ Set.mem_singleton _
      exact conn.union (info z).1 ⟨_,root (e z),hit.1⟩
  intro i j ne
  obtain ⟨b,x,hx,y,hy,edge⟩ := model.2.2.2 _ _ (f.injective.ne ne)
  exact ⟨b,x,.inl hx,y,.inl hy,edge.1⟩

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Terminal neighbors and branches avoiding a prescribed set -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing.Finish

open Signed Terminal
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] {C : I → Set V} {G : Net V} {Z : Set V}

/-- At most one branch is lost per excluded vertex. -/
theorem spare (apart : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (H : Set V) (t : ℕ) (size : H.ncard + t ≤ Fintype.card I) :
    ∃ f : Fin t ↪ I, ∀ j, Disjoint (C (f j)) H := by
  let A := {i | ¬ Disjoint (C i) H}
  have cost : A.ncard ≤ H.ncard := touched C apart H
  have sum := Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card] at sum
  have le : Fintype.card (Fin t) ≤ Fintype.card ↥(Aᶜ) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact ⟨f.trans (Function.Embedding.subtype _),fun j ↦ not_not.mp (f j).property⟩

/-- A deficiency of external neighbors produces a separation of order
strictly smaller than the terminal set, avoiding a whole branch. -/
theorem neighbors (ready : Ready G C Z) (size : 2*Z.ncard ≤ Fintype.card I) :
    ∃ p : V → V, Set.InjOn p Z ∧ ∀ z ∈ Z, p z ∉ Z ∧ ∃ b, G.adj z (p z) b := by
  let N (x : V) := {y | y ∉ Z ∧ ∃ b, G.adj x y b}
  apply matchAll Z N
  intro X sub
  by_contra! short
  let A := Z ∪ hood N X
  have bound : A.ncard < Fintype.card I := by
    have high := Set.ncard_union_le Z (hood N X)
    have low := Set.ncard_le_ncard sub
    unfold A
    omega
  obtain ⟨_,avoid⟩ := spare ready.apart A 1 bound
  have cut : Cut G A Xᶜ := by
    constructor
    · intro x
      by_cases hx : x ∈ X
      · exact .inl (.inl (sub hx))
      exact .inr hx
    intro x y b edge _ hx
    by_cases hy : y ∈ Z
    · exact .inl hy
    exact .inr ⟨x,not_not.mp hx,hy,b,edge⟩
  have low := ready.free A Xᶜ ⟨cut,Set.subset_union_left,_,avoid 0⟩
  have incl : A ∩ Xᶜ ⊆ (Z \ X) ∪ hood N X := by
    rintro x ⟨hx,out⟩
    exact hx.imp_left fun hz ↦ ⟨hz,out⟩
  have high := (Set.ncard_le_ncard incl).trans (Set.ncard_union_le _ _)
  have sum : (Z \ X).ncard + X.ncard = Z.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_left,Set.sdiff_union_of_subset sub]
  omega

end GroupOptimization.DeltaModularIP.Shared.Routing.Finish

/-! # Selecting a branch for each terminal and each extra index -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing.Finish

open Signed Function
open scoped Classical

variable {I V : Type} {C : I → Set V} {G : Net V} {Z : Set V}
  {u v : V} {b : ZMod 2} {i : I}

/-- A nonterminal in a branch has no internal step. -/
theorem stationary (ready : Ready G C Z)
    (stop : ∀ x y a, G.adj x y a → ¬ Eligible C Z x y)
    (out : v ∉ Z) (p : Joined G (C i) v u) : v = u := by
  obtain ⟨_,_,sub,path⟩ := p
  obtain ⟨_,p⟩ := path.cost 0
  cases p with
  | nil => rfl
  | step adj _ tail =>
    apply False.elim
    apply stop _ _ _ (G.symm adj)
    refine ⟨out,?_⟩
    intro j k hj hk
    obtain ⟨hv,rest⟩ := Set.insert_subset_iff.mp sub
    have ji : j = i := by
      by_contra ne
      exact Set.disjoint_left.mp (ready.apart ne) hj (rest tail.left)
    have ki : k = i := by
      by_contra ne
      exact Set.disjoint_left.mp (ready.apart ne) hk hv
    exact ji.trans ki.symm

/-- Every matched neighbor belongs to a branch consisting of just that vertex. -/
theorem singleton (ready : Ready G C Z)
    (stop : ∀ x y a, G.adj x y a → ¬ Eligible C Z x y)
    (out : v ∉ Z) (edge : G.adj u v b) : ∃ i, C i = {v} := by
  have member : ∃ i, v ∈ C i := by
    by_contra miss
    exact stop _ _ _ edge ⟨out,fun _ j _ hv ↦ (miss ⟨j,hv⟩).elim⟩
  obtain ⟨j,hv⟩ := member
  rcases ready.branch j with conn|reach
  · refine ⟨j,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hv)⟩
    intro x hx
    exact (stationary ready stop out (conn v hv x hx)).symm
  obtain ⟨z,hz,p⟩ := reach v hv
  exact False.elim (out ((stationary ready stop out p).symm ▸ hz))

/-- Assign distinct clean branches to terminals using Hall's condition,
then take extra branches missing the terminals and all matched neighbors. -/
theorem assign [Fintype I] [Fintype V] {t : ℕ} (ready : Ready G C Z)
    (size : 2*Z.ncard + t ≤ Fintype.card I)
    (stop : ∀ x y a, G.adj x y a → ¬ Eligible C Z x y) :
    ∃ f : (Z ⊕ Fin t) → I, Injective f ∧ (∀ j, Disjoint (C (f j)) Z) ∧
      ∀ z : Z, ∃ v ∈ C (f (.inl z)), ∃ b, G.adj z.val v b := by
  obtain ⟨p,inj,hit⟩ := neighbors ready (by omega)
  have each (z : Z) : ∃ i, C i = {p z.val} := by
    obtain ⟨out,_,edge⟩ := hit z z.property
    exact singleton ready stop out edge
  choose idx eq using each
  have le := (Set.ncard_union_le Z (p '' Z)).trans
    (Nat.add_le_add_left (Set.ncard_image_le (s := Z) (f := p)) _)
  obtain ⟨sp,away⟩ := spare ready.apart (Z ∪ p '' Z) t (by omega)
  have diff (z : Z) (j) : idx z ≠ sp j := by
    intro same
    have mem : p z.val ∈ C (sp j) := by rw [← same,eq]; exact Set.mem_singleton _
    exact Set.disjoint_left.mp (away j) mem (.inr (Set.mem_image_of_mem _ z.property))
  refine ⟨Sum.elim idx sp,?_,?_,?_⟩
  · rintro (x|x) (y|y) same
    · have e : idx x = idx y := same
      have h := congrArg C e
      rw [eq,eq,Set.singleton_eq_singleton_iff] at h
      exact congrArg Sum.inl (Subtype.ext (inj x.property y.property h))
    · exact (diff x y same).elim
    · exact (diff y x (Eq.symm same)).elim
    exact congrArg Sum.inr (sp.injective same)
  · rintro (z|j)
    · change Disjoint (C (idx z)) Z
      rw [eq]
      exact Set.disjoint_singleton_left.mpr (hit z z.property).1
    exact (away j).mono_right Set.subset_union_left
  intro z
  exact ⟨p z,show p z.val ∈ C (idx z) by rw [eq]; exact Set.mem_singleton _,
    (hit z z.property).2⟩

end GroupOptimization.DeltaModularIP.Shared.Routing.Finish

/-! # Routing when no further contraction is eligible -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed

theorem finish :
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z : Set V) (t : ℕ), Ready G C Z → 2*Z.ncard + t ≤ Fintype.card I →
      (∀ u v b, G.adj u v b → ¬ Eligible C Z u v) → Routed G Z t := by
  intro V I _ _ G C Z t ready size stop
  obtain ⟨f,inj,clean,edge⟩ := Finish.assign ready size stop
  let T : (Z ⊕ Fin t) → Set V := Sum.elim (fun z ↦ {z.val}) (fun _ ↦ ∅)
  let L (j) := C (f j) ∪ T j
  have term (j) : T j ⊆ Z := by
    cases j with
    | inl z => exact Set.singleton_subset_iff.mpr z.property
    | inr => exact Set.empty_subset _
  have apart : Pairwise fun i j ↦ Disjoint (T i) (T j) := by
    rintro (x|x) (y|y) ne
    · exact Set.disjoint_singleton.mpr (fun eq ↦ ne (congrArg Sum.inl (Subtype.ext eq)))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    exact disjoint_bot_left
  have conn (j) : Connected G (C (f j)) := by
    rcases ready.branch (f j) with h|h
    · exact h
    obtain ⟨x,hx⟩ := ready.active (f j)
    obtain ⟨z,hz,p⟩ := h x hx
    exact (Set.disjoint_left.mp (clean j) p.right hz).elim
  refine ⟨L,⟨fun j ↦ (ready.active _).mono Set.subset_union_left,?_,?_,?_⟩,
    fun _ ↦ .inr rfl⟩
  · intro i j ne
    exact Disjoint.sup_left
      (Disjoint.sup_right (ready.apart (inj.ne ne)) ((clean i).mono_right (term j)))
      (Disjoint.sup_right ((clean j).mono_right (term i)).symm (apart ne))
  · rintro (z|j)
    · obtain ⟨v,hv,_,e⟩ := edge z
      have reach (x) (hx : x ∈ L (.inl z)) : Joined G (L (.inl z)) x v := by
        rcases hx with old|new
        · exact (conn _ x old v hv).mono Set.subset_union_left
        have eq : x = z.val := new
        subst x
        exact Joined.single e (.inr rfl) (.inl hv)
      exact fun x hx y hy ↦ (reach x hx).trans (reach y hy).symm
    · change Connected G (C (f (.inr j)) ∪ ∅)
      rw [Set.union_empty]
      exact conn _
  · intro i j ne
    obtain ⟨b,x,hx,y,hy,e⟩ := ready.link _ (clean i) _ (inj.ne ne)
    exact ⟨b,x,.inl hx,y,.inl hy,e⟩

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Extending a free set while avoiding the earlier footprints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing.ChooseTags

open Function Signed
open scoped Classical

variable {K I V J : Type} {S : Set K} {k : K}

/-- Add a new choice at one index of the partial assignment. -/
def add (k : K) (f : S → J) (j : J) (u : ↥(insert k S)) : J :=
  if h : u.val ∈ S then f ⟨u.val,h⟩ else j

theorem range_add (fresh : k ∉ S) (f : S → J) (j : J) :
    Set.range (add k f j) = insert j (Set.range f) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    unfold add
    split
    · exact .inr ⟨_,rfl⟩
    exact .inl rfl
  · rintro (rfl | ⟨u,rfl⟩)
    · exact ⟨⟨k,Set.mem_insert _ _⟩,dite_eq_right fresh⟩
    exact ⟨⟨u,Set.mem_insert_of_mem _ u.property⟩,dite_eq_left u.property⟩

theorem inj_add {f : S → J} {j : J} (inj : Injective f) (out : j ∉ Set.range f) :
    Injective (add k f j) := by
  intro x y eq
  apply Subtype.ext
  unfold add at eq
  split at eq <;> split at eq
  · exact congrArg (fun u : S ↦ u.val) (inj eq)
  · exact (out ⟨_,eq⟩).elim
  · exact (out ⟨_,eq.symm⟩).elim
  · next hx hy => exact (x.property.resolve_right hx).trans (y.property.resolve_right hy).symm

variable [Fintype I] [Fintype V] {G : Net V} {C : I → Set V}
    {Z H T : Set V} {a d : ℕ}

/-- A low enclosure after discarding the earlier footprints would combine
with a self-enclosure of those footprints, enclosing the whole offer. -/
theorem next_vertex (full : Full G C) (free : Free G C Z) (small : Z.ncard ≤ a + d)
    (few : H.ncard ≤ 3*d) (size : 2*a+5*d+1 < Fintype.card I)
    (high : ¬ Low G C T (a+4*d)) :
    ∃ x ∈ T \ H, x ∉ Z ∧ Free G C (insert x Z) := by
  apply extendFree G C Z (T \ H) full free (by omega)
  intro low
  obtain ⟨A,B,enc,bound⟩ := lowUnion G C (T \ H) H _ _ full low
    (selfLow full (by omega)) (by omega)
  apply high
  refine ⟨A,B,⟨enc.1,?_,enc.2.2⟩,by omega⟩
  intro x hx
  apply enc.2.1
  by_cases h : x ∈ H
  · exact .inr h
  exact .inl ⟨hx,h⟩

end GroupOptimization.DeltaModularIP.Shared.Routing.ChooseTags

end

/-! # Distinct offers with freely routable representatives -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Function Signed
open scoped Classical

open ChooseTags in
theorem chooseTags :
    open Finset in
    ∀ {V I K J : Type} [Fintype V] [Fintype I] [Fintype K]
      (G : Net V) (C : I → Set V) (Z : Set V) (P : J → Set V) (offers : K → J → Prop)
      (F : Set K) (a d : ℕ),
      Full G C → Free G C Z → Z.ncard ≤ a → Fintype.card K ≤ d →
      2*a+5*d+1 < Fintype.card I → (∀ j, (P j).ncard ≤ 3) →
      (∀ k ∈ F, ¬ Low G C (⋃ j, ⋃ _ : offers k j, P j) (a+4*d)) →
      ∃ (q : F → J) (r : F → V), Injective q ∧ Injective r ∧ Disjoint (Set.range r) Z ∧
        (∀ k, offers k.val (q k) ∧ r k ∈ P (q k)) ∧ Free G C (Z ∪ Set.range r) := by
  intro V I K J _ _ _ G C Z P offers F a d full free small few size cost high
  have build (S : Set K) (incl : S ⊆ F) :
      ∃ (q : S → J) (r : S → V) (H : Set V),
        Injective q ∧ Injective r ∧ Disjoint (Set.range r) Z ∧
        (∀ u, offers u.val (q u) ∧ r u ∈ P (q u)) ∧ Free G C (Z ∪ Set.range r) ∧
        (∀ u, P (q u) ⊆ H) ∧ H.ncard ≤ 3*S.ncard := by
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty =>
      have empty : Set.range (isEmptyElim : ↥(∅ : Set K) → V) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨u,_⟩
        exact isEmptyElim u
      refine ⟨isEmptyElim,isEmptyElim,∅,injective_of_subsingleton _,injective_of_subsingleton _,
        ?_,fun u ↦ isEmptyElim u,?_,fun u ↦ isEmptyElim u,by simp⟩
      · rw [empty]
        exact disjoint_bot_left
      rw [empty,Set.union_empty]
      exact free
    | @insert k S fresh _ ih =>
      obtain ⟨q,r,H,iq,ir,off,valid,hfree,cover,budget⟩ :=
        ih ((Set.subset_insert _ _).trans incl)
      have count : S.ncard ≤ d := by
        have le := Set.ncard_le_ncard (Set.subset_univ S)
        rw [Set.ncard_univ,Nat.card_eq_fintype_card] at le
        exact le.trans few
      have roots : (Set.range r).ncard = S.ncard := by
        rw [Set.ncard_range_of_injective ir,Nat.card_coe_set_eq]
      have lim := Set.ncard_union_le Z (Set.range r)
      obtain ⟨x,⟨hx,avoid⟩,new,hxFree⟩ :=
        next_vertex full hfree (a := a) (d := d) (H := H) (by omega) (by omega)
          size (high k (incl (Set.mem_insert _ _)))
      obtain ⟨j,offered,hit⟩ := Set.mem_iUnion₂.mp hx
      have unused : j ∉ Set.range q := by
        rintro ⟨u,rfl⟩
        exact avoid (cover u hit)
      refine ⟨add k q j,add k r x,P j ∪ H,inj_add iq unused,
        inj_add ir (fun h ↦ new (.inr h)),?_,?_,?_,?_,?_⟩
      · rw [range_add fresh]
        exact Set.disjoint_insert_left.mpr ⟨fun h ↦ new (.inl h),off⟩
      · intro u
        unfold add
        split
        · next hu => exact valid ⟨u,hu⟩
        · next hu =>
            rw [u.property.resolve_right hu]
            exact ⟨offered,hit⟩
      · rw [range_add fresh,Set.union_insert]
        exact hxFree
      · intro u
        unfold add
        split
        · exact (cover _).trans Set.subset_union_right
        exact Set.subset_union_left
      rw [Set.ncard_insert_of_notMem fresh]
      have value := cost j
      exact (Set.ncard_union_le _ _).trans (by omega)
  obtain ⟨q,r,_,iq,ir,off,valid,good,_⟩ := build F Set.Subset.rfl
  exact ⟨q,r,iq,ir,off,valid,good⟩

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Moving a low-degree vertex off a minimum separator -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed
open scoped Classical

namespace Moving

variable {V I : Type} {G : Net V} {C : I → Set V} {Z R A B X : Set V} {v : V}

/-- Dropping a separator vertex from the first side requires adding
only its neighbors that are not already on the second side. -/
theorem shift (cut : Cut G A B) (vb : v ∈ B) :
    Cut G (A \ {v}) (B ∪ (near G v \ B)) := by
  constructor
  · intro x
    by_cases xb : x ∈ B
    · exact .inr (.inl xb)
    exact .inl ⟨(cut.cover x).resolve_right xb,fun eq ↦ xb ((show x = v from eq).symm ▸ vb)⟩
  intro x y b edge hx out
  have xb : x ∉ B := fun h ↦ out (.inl h)
  refine ⟨cut.edge edge hx.1 xb,?_⟩
  intro eq
  obtain rfl : y = v := eq
  exact out (.inr ⟨⟨b,G.symm edge⟩,xb⟩)

variable [Fintype V]

theorem step (cut : Cut G A B) (ord : Ordinary G R) (sub : Z ⊆ A) (zr : Z ⊆ R)
    (hit : v ∈ A ∩ B) (bad : v ∉ R) :
    ∃ X Y N, Cut G X Y ∧ Z ⊆ X ∧ X ⊆ A ∪ N ∧ N ⊆ R ∧ N.ncard ≤ 1 ∧
      X ∩ Y ⊆ ((A ∩ B) \ {v}) ∪ N := by
  obtain ⟨size,good⟩ := ord v bad
  have apart : Disjoint (near G v \ A) (near G v \ B) :=
    Set.disjoint_left.mpr fun x h k ↦ (cut.cover x).elim h.2 k.2
  have sum := Set.ncard_le_ncard (Set.union_subset
    (show near G v \ A ⊆ near G v from Set.sdiff_subset)
    (show near G v \ B ⊆ near G v from Set.sdiff_subset))
  rw [Set.ncard_union_eq apart] at sum
  by_cases low : (near G v \ A).ncard ≤ 1
  · refine ⟨A ∪ (near G v \ A),B \ {v},near G v \ A,(shift cut.flip hit.1).flip,
      sub.trans Set.subset_union_left,Set.Subset.rfl,Set.sdiff_subset.trans good,low,?_⟩
    rintro _ ⟨ha|hn,hb,nv⟩
    · exact .inl ⟨⟨ha,hb⟩,nv⟩
    exact .inr hn
  refine ⟨A \ {v},B ∪ (near G v \ B),near G v \ B,shift cut hit.2,?_,
    Set.sdiff_subset.trans Set.subset_union_left,Set.sdiff_subset.trans good,by omega,?_⟩
  · intro x hx
    exact ⟨sub hx,fun eq ↦ bad ((show x = v from eq) ▸ zr hx)⟩
  rintro _ ⟨⟨ha,nv⟩,hb|hn⟩
  · exact .inl ⟨⟨ha,hb⟩,nv⟩
  exact .inr hn

theorem misses [Fintype I] (bound : (
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z A B : Set V), Full G C → Encloses G C Z A B →
      {i | ¬ Disjoint (C i) A}.ncard ≤ (A ∩ B).ncard)) (full : Full G C) (enc : Encloses G C Z A B)
    (space : (A ∩ B).ncard + 1 < Fintype.card I) {N : Set V} (sub : X ⊆ A ∪ N)
    (small : N.ncard ≤ 1) : Misses C X := by
  by_contra none
  have all : Set.univ ⊆ {i | ¬ Disjoint (C i) A} ∪ {i | ¬ Disjoint (C i) N} := by
    intro i _
    obtain ⟨x,hx,hit⟩ := Set.not_disjoint_iff.mp (show ¬ Disjoint (C i) X from fun dis ↦
      none ⟨i,dis⟩)
    exact (sub hit).imp (fun h ↦ Set.not_disjoint_iff.mpr ⟨x,hx,h⟩)
      (fun h ↦ Set.not_disjoint_iff.mpr ⟨x,hx,h⟩)
  have le := (Set.ncard_le_ncard all).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (bound _ _ _ _ _ full enc) ((touched C full.2.1 N).trans small)))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at le
  exact space.not_ge le

end Moving

theorem moveBoundary_of_hit (bound : (
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z A B : Set V), Full G C → Encloses G C Z A B →
      {i | ¬ Disjoint (C i) A}.ncard ≤ (A ∩ B).ncard)) :
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z R A B : Set V), Full G C → Ordinary G R → Z ⊆ R → Least G C Z A B →
      (A ∩ B).ncard + 1 < Fintype.card I →
      ∃ X Y, Least G C Z X Y ∧ X ∩ Y ⊆ R := by
  intro V I _ _ G C Z R A B full ord zr least room
  let F := {p : Set V × Set V | Least G C Z p.1 p.2}
  let cost := fun p : Set V × Set V ↦ ((p.1 ∩ p.2) \ R).ncard
  obtain ⟨⟨X,Y⟩,mem,minimal⟩ := Set.exists_min_image F cost F.toFinite ⟨(A,B),least⟩
  change Least G C Z X Y at mem
  refine ⟨X,Y,mem,?_⟩
  intro v hit
  by_contra bad
  obtain ⟨L,D,N,cut,sub,add,good,small,sep⟩ :=
    Moving.step mem.1.1 ord mem.1.2.1 zr hit bad
  have space := lt_of_le_of_lt (Nat.add_le_add_right (mem.2 A B least.1) 1) room
  have enc : Encloses G C Z L D := ⟨cut,sub,Moving.misses bound full mem.1 space add small⟩
  have le := (Set.ncard_le_ncard sep).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_sdiff_singleton_of_mem hit] at le
  have pos := (Set.ncard_pos (X ∩ Y).toFinite).mpr ⟨v,hit⟩
  have new : Least G C Z L D := ⟨enc,fun U W h ↦
    le_trans (show (L ∩ D).ncard ≤ (X ∩ Y).ncard by omega) (mem.2 U W h)⟩
  have less : (L ∩ D) \ R ⊂ (X ∩ Y) \ R := by
    refine ⟨?_,fun back ↦ ?_⟩
    · intro x hx
      exact ⟨((sep hx.1).resolve_right (fun h ↦ hx.2 (good h))).1,hx.2⟩
    exact (sep (back ⟨hit,bad⟩).1).elim (fun h ↦ h.2 rfl) (fun h ↦ bad (good h))
  exact (Set.ncard_lt_ncard less).not_ge (minimal (L,D) new)

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # A minimum separator consisting entirely of ordinary vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

theorem moveBoundary :
    open Finset Function Signed in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z R A B : Set V), Full G C → Ordinary G R → Z ⊆ R → Least G C Z A B →
      (A ∩ B).ncard + 1 < Fintype.card I →
      ∃ X Y, Least G C Z X Y ∧ X ∩ Y ⊆ R := moveBoundary_of_hit hitBound

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Safe branches on the outside of a least enclosure -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {A B X Y T : Set V}

theorem safe_full (full : Full G C) (A : Set V) :
    Full (outside G A) (safe C A) := by
  refine ⟨fun i ↦ full.1 i.val,fun i j ne ↦ full.2.1 (fun eq ↦ ne (Subtype.ext eq)),?_,?_⟩
  · intro i x hx y hy
    obtain ⟨b,S,sub,path⟩ := full.2.2.1 i.val x hx y hy
    exact ⟨b,S,sub,path.transfer fun _ hu _ _ _ h ↦
      ⟨h,fun both ↦ Set.disjoint_left.mp i.property (sub hu) both.1⟩⟩
  intro i j ne
  obtain ⟨b,x,hx,y,hy,h⟩ := full.2.2.2 i.val j.val (fun eq ↦ ne (Subtype.ext eq))
  exact ⟨b,x,hx,y,hy,h,fun both ↦ Set.disjoint_left.mp i.property hx both.1⟩

theorem Cut.outside_extend (cut : Cut G A B)
    (enc : Encloses (outside G A) (safe C A) T X Y) :
    Encloses G C (T ∪ A) (A ∪ X) (B ∩ Y) := by
  obtain ⟨next,sub,i,miss⟩ := enc
  refine ⟨⟨?_,?_⟩,Set.union_subset (sub.trans Set.subset_union_right) Set.subset_union_left,
    i.val,i.property.sup_right miss⟩
  · intro v
    rcases cut.cover v with h|h
    · exact .inl (.inl h)
    exact (next.cover v).imp Or.inr (fun hy ↦ ⟨h,hy⟩)
  intro v w b edge _ out
  by_cases inA : w ∈ A
  · exact .inl inA
  have notY : v ∉ Y := fun h ↦ out ⟨cut.right (G.symm edge) inA,h⟩
  exact .inr (next.edge (b := b) ⟨edge,fun both ↦ inA both.2⟩
    ((next.cover v).resolve_right notY) notY)

theorem outsideModel :
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z A B : Set V), Full G C → Least G C Z A B →
      Full (outside G A) (safe C A) ∧ Fintype.card I ≤ (A ∩ B).ncard + Fintype.card (Safe C A) ∧
      Free (outside G A) (safe C A) (A ∩ B) ∧
      ∀ T r, Low (outside G A) (safe C A) T r → Low G C (T ∪ A) (r+(A ∩ B).ncard) := by
  intro V I _ _ G C Z A B full least
  refine ⟨safe_full full A,?_,?_,?_⟩
  · have bound := hitBound G C Z A B full least.1
    let S : Set I := {i | Disjoint (C i) A}
    have size := Set.ncard_add_ncard_compl S
    have safeCard : S.ncard = Fintype.card (Safe C A) := by
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
      rfl
    change Sᶜ.ncard ≤ _ at bound
    rw [Nat.card_eq_fintype_card] at size
    omega
  · intro X Y enc
    have larger := least.1.1.outside_extend enc
    have enclosed : Encloses G C Z (A ∪ X) (B ∩ Y) :=
      ⟨larger.1,least.1.2.1.trans Set.subset_union_left,larger.2.2⟩
    apply (least.2 _ _ enclosed).trans
    refine Set.ncard_le_ncard ?_
    rintro v ⟨a|x,b,y⟩
    · exact ⟨enc.2.1 ⟨a,b⟩,y⟩
    exact ⟨x,y⟩
  rintro T r ⟨X,Y,enc,small⟩
  have sub : (A ∪ X) ∩ (B ∩ Y) ⊆ (X ∩ Y) ∪ (A ∩ B) := by
    rintro v ⟨a|x,b,y⟩
    · exact .inr ⟨a,b⟩
    exact .inl ⟨x,y⟩
  exact ⟨_,_,least.1.1.outside_extend enc,(Set.ncard_le_ncard sub).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right small _))⟩

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # A maximal collection of rare terminal types -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed
open scoped Classical

theorem budget_mono (d : ℕ) : Monotone (budget d) := by
  apply monotone_nat_of_le_succ
  intro n
  change budget d n ≤ 5*budget d n + 5*d + 5
  omega

theorem rare :
    open Finset Function in
    ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
      (G : Net V) (C : I → Set V) (M : K → Set V) (d : ℕ),
      Full G C → Fintype.card K ≤ d → budget d d < Fintype.card I →
      ∃ (F : Set K) (a : ℕ), a ≤ budget d d ∧ Low G C (marks M Fᶜ) a ∧
        ∀ k ∈ F, ¬ Low G C (M k) (4*a+5*d+5) := by
  intro V I K _ _ _ G C M d full few large
  let family := {S : Set K | Low G C (marks M S) (budget d S.ncard)}
  have empty : ∅ ∈ family := by
    have small : (∅ : Set V).ncard < Fintype.card I := by
      rw [Set.ncard_empty]
      omega
    change Low G C (marks M ∅) (budget d (∅ : Set K).ncard)
    simpa [marks,budget] using selfLow full small
  obtain ⟨S,low,best⟩ := Set.exists_max_image family Set.ncard family.toFinite ⟨∅,empty⟩
  have bound (U : Set K) : budget d U.ncard ≤ budget d d := by
    apply budget_mono
    have card := Set.ncard_le_ncard (Set.subset_univ U)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at card
    exact card.trans few
  refine ⟨Sᶜ,budget d S.ncard,bound S,by rw [compl_compl]; exact low,?_⟩
  intro k hk next
  have step : budget d (insert k S).ncard =
      budget d S.ncard + (4*budget d S.ncard + 5*d + 5) := by
    rw [Set.ncard_insert_of_notMem hk,budget]
    omega
  have room := (bound (insert k S)).trans_lt large
  rw [step] at room
  have add : insert k S ∈ family := by
    have un : marks M (insert k S) = marks M S ∪ M k := by
      rw [marks,Set.biUnion_insert,Set.union_comm]
      rfl
    change Low G C (marks M (insert k S)) (budget d (insert k S).ncard)
    rw [un,step]
    exact lowUnion G C _ _ _ _ full low next room
  have contra := best _ add
  rw [Set.ncard_insert_of_notMem hk] at contra
  omega

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Saturating the first side and enclosing the neighbors of marked vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed
open scoped Classical

theorem saturate :
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z R A B : Set V), Full G C → Ordinary G R → Z ⊆ R → Least G C Z A B →
      (A ∩ B).ncard + 1 < Fintype.card I →
      ∃ X Y, Least G C Z X Y ∧ X ∩ Y ⊆ R ∧
        ∀ v ∉ R, near G v ⊆ X → v ∈ X := by
  intro V I _ _ G C Z R A B full ord zr least room
  obtain ⟨L,D,best,sep⟩ := moveBoundary G C Z R A B full ord zr least room
  let family := {U : Set V | ∃ W, Least G C Z U W ∧ U ∩ W ⊆ R}
  obtain ⟨X,⟨Y,opt,good⟩,maximal⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨L,D,best,sep⟩
  refine ⟨X,Y,opt,good,?_⟩
  intro v _ neighbors
  by_contra out
  have space := lt_of_le_of_lt (Nat.add_le_add_right (opt.2 A B least.1) 1) room
  have miss : Misses C (insert v X) := by
    apply Moving.misses hitBound full opt.1 space (N := {v})
    · rintro x (e|h)
      · exact .inr e
      exact .inl h
    simp
  have cut : Cut G (insert v X) (Y \ {v}) := by
    constructor
    · intro x
      by_cases eq : x = v
      · exact .inl (.inl eq)
      exact (opt.1.1.cover x).imp Or.inr (fun h ↦ ⟨h,eq⟩)
    rintro x y b edge (rfl|hx) away
    · exact .inr (neighbors ⟨b,edge⟩)
    have ne : x ≠ v := fun e ↦ out (e ▸ hx)
    exact .inr (opt.1.1.edge edge hx (fun h ↦ away ⟨h,ne⟩))
  have smaller : insert v X ∩ (Y \ {v}) ⊆ X ∩ Y := by
    rintro x ⟨h,hy,ne⟩
    exact ⟨h.resolve_left ne,hy⟩
  have enc : Encloses G C Z (insert v X) (Y \ {v}) :=
    ⟨cut,opt.1.2.1.trans (Set.subset_insert _ _),miss⟩
  have larger : insert v X ∈ family :=
    ⟨_,⟨enc,fun U W h ↦ (Set.ncard_le_ncard smaller).trans (opt.2 U W h)⟩,smaller.trans good⟩
  have bad := maximal _ larger
  rw [Set.ncard_insert_of_notMem out] at bad
  omega

private theorem neighbors_size {V : Type} [Fintype V] (G : Net V) (S : Set V)
    (small : ∀ v ∈ S, (near G v).ncard ≤ 2) :
    (⋃ v ∈ S, near G v).ncard ≤ 2*S.ncard := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert v S out _ ih =>
    have tail := ih (fun x hx ↦ small x (Set.mem_insert_of_mem v hx))
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem out]
    apply (Set.ncard_union_le _ _).trans
    have := small v (Set.mem_insert _ _)
    omega

theorem raise :
    open Finset Function in
    ∀ {V I K : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z R A B : Set V) (tag : K → V → Prop) (k : K) (r : ℕ),
      Full G C → Least G C Z A B → A ∩ B ⊆ R → Markers G R tag →
      3*r+(A ∩ B).ncard < Fintype.card I →
      Low (outside G A) (safe C A) {v | v ∉ A ∧ tag k v} r →
      Low G C (Offered G tag k) (3*r+(A ∩ B).ncard) := by
  rintro V I K _ _ G C Z R A B tag k r full least ordinary mark room ⟨X,Y,enc,size⟩
  let S := {v | v ∈ X ∩ Y ∧ tag k v}
  let N := ⋃ v ∈ S, near G v
  have small : N.ncard ≤ 2*r :=
    (neighbors_size G S (fun v hv ↦ (mark k v hv.2).2)).trans
      (Nat.mul_le_mul_left _ ((Set.ncard_le_ncard (show S ⊆ X ∩ Y from fun _ h ↦ h.1)).trans size))
  have large : Low G C (X ∪ A) (r+(A ∩ B).ncard) :=
    (outsideModel G C Z A B full least).2.2.2 X r ⟨X,Y,⟨enc.1,Set.Subset.rfl,enc.2.2⟩,size⟩
  have more : Low G C N N.ncard := selfLow full (by omega)
  obtain ⟨U,W,wide,order⟩ := lowUnion G C _ _ _ _ full large more (by omega)
  refine ⟨U,W,⟨wide.1,?_,wide.2.2⟩,by omega⟩
  intro x hx
  obtain ⟨v,h⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hv,adj⟩ := Set.mem_iUnion.mp h
  obtain ⟨b,edge⟩ := adj
  apply wide.2.1
  by_cases va : v ∈ A
  · have off : v ∉ B := fun vb ↦ (mark k v hv).1 (ordinary ⟨va,vb⟩)
    exact .inl (.inr (least.1.1.edge edge va off))
  have vx := enc.2.1 (show v ∈ {v | v ∉ A ∧ tag k v} from ⟨va,hv⟩)
  by_cases vy : v ∈ Y
  · exact .inr (Set.mem_biUnion ⟨⟨vx,vy⟩,hv⟩ ⟨b,edge⟩)
  exact .inl (.inl (enc.1.edge (b := b) ⟨edge,fun both ↦ va both.1⟩ vx vy))

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # A complete rooted model with additional branches -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

theorem routeReady [Fintype V] [Fintype I] (D : Set V)
    (ready : Ready G C Z) (domain : Covers D G C Z)
    (large : 2*Z.ncard + t ≤ Fintype.card I) : Routed G Z t := by
  induction D using WellFounded.induction (show WellFounded
      (fun S T : Set V ↦ S.ncard < T.ncard) from (measure fun S : Set V ↦ S.ncard).wf) generalizing G C Z with
  | h D ih =>
    by_cases edge : ∃ u v b, G.adj u v b ∧ Eligible C Z u v
    · obtain ⟨u,v,b,adj,good⟩ := edge
      rcases contract G C Z D u v b ready domain adj good with
        ⟨A,B,tight,_,hit⟩|⟨child,sub,lift⟩
      · have lt : (D ∩ B).ncard < D.ncard := by
          refine Set.ncard_lt_ncard ⟨Set.inter_subset_left,?_⟩
          intro incl
          have subset : Z ⊆ A ∩ B :=
            Set.subset_inter tight.1.2.1 ((domain.1.trans incl).trans Set.inter_subset_right)
          have eq : Z = A ∩ B := Set.eq_of_subset_of_ncard_le subset tight.2.le
          exact good.1 (eq.symm ▸ hit)
        obtain ⟨child,sub⟩ := restrict G C Z D A B ready domain tight
        exact reroot G C Z A B ready.free tight t (ih _ lt child sub (by rw [tight.2]; exact large))
      have lt : (D ∩ {v}ᶜ).ncard < D.ncard := by
        refine Set.ncard_lt_ncard ⟨Set.inter_subset_left,?_⟩
        exact fun incl ↦ (incl (domain.2.2 (G.symm adj))).2 rfl
      exact lift t (ih _ lt child sub large)
    exact finish G C Z t ready large fun u v b adj ok ↦ edge ⟨u,v,b,adj,ok⟩

theorem routeAll :
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z : Set V) (t : ℕ), Full G C → Free G C Z →
      2*Z.ncard + t ≤ Fintype.card I → Routed G Z t := by
  intro V I _ _ G C Z t full free large
  have ready : Ready G C Z :=
    ⟨full.1,full.2.1,fun i ↦ .inl (full.2.2.1 i),fun i _ ↦ full.2.2.2 i,free⟩
  exact routeReady Set.univ ready ⟨Set.subset_univ _,fun _ ↦ Set.subset_univ _,
    fun _ _ _ _ ↦ Set.mem_univ _⟩ large

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Separating infrequent marks and choosing distinct remaining centers -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Signed
open scoped Classical

theorem markSeparation_of_raise (sat : (
    open Finset Function in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z R A B : Set V), Full G C → Ordinary G R → Z ⊆ R → Least G C Z A B →
      (A ∩ B).ncard + 1 < Fintype.card I →
      ∃ X Y, Least G C Z X Y ∧ X ∩ Y ⊆ R ∧
        ∀ v ∉ R, near G v ⊆ X → v ∈ X)) (up : (
    open Finset Function in
    ∀ {V I K : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
      (Z R A B : Set V) (tag : K → V → Prop) (k : K) (r : ℕ),
      Full G C → Least G C Z A B → A ∩ B ⊆ R → Markers G R tag →
      3*r+(A ∩ B).ncard < Fintype.card I →
      Low (outside G A) (safe C A) {v | v ∉ A ∧ tag k v} r →
      Low G C (Offered G tag k) (3*r+(A ∩ B).ncard))) :
    open Finset Function in
    ∀ d : ℕ, ∃ N : ℕ, ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
      (G : Net V) (C : I → Set V) (R : Set V) (tag : K → V → Prop),
      Fintype.card K ≤ d → N ≤ Fintype.card I →
      Full G C → Ordinary G R → Markers G R tag →
      ∃ (A B : Set V) (F : Set K) (q : F → V),
        Cut G A B ∧ A ∩ B ⊆ R ∧ (A ∩ B).ncard ≤ markerBound d ∧
        {i | ¬ Disjoint (C i) A}.ncard ≤ markerBound d ∧
        (∀ k v, tag k v → v ∉ A → k ∈ F) ∧
        (∀ k, tag k.val (q k) ∧ q k ∉ A) ∧ Injective q ∧
        Full (outside G A) (safe C A) ∧
        Free (outside G A) (safe C A) ((A ∩ B) ∪ Set.range q) := by
  intro d
  refine ⟨4*markerBound d + 12*d + 2,?_⟩
  intro V I K _ _ _ G C R tag count size full ordinary markers
  have large : budget (3*d) (3*d) < Fintype.card I := by
    change markerBound d < _
    omega
  obtain ⟨F,a,budgetA,low,high⟩ :=
    rare G C (Offered G tag) (3*d) full (by omega) large
  change a ≤ markerBound d at budgetA
  let Z := marks (Offered G tag) Fᶜ
  have sub : Z ⊆ R := by
    intro x hx
    obtain ⟨k,_,mem⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v,hv,nearby⟩ := Set.mem_iUnion₂.mp mem
    exact (ordinary v (markers k v hv).1).2 nearby
  obtain ⟨S,T,least,small,_⟩ := largest G C Z a full low (by omega)
  obtain ⟨A,B,best,sep,closed⟩ := sat G C Z R S T full ordinary sub least (by omega)
  have bound := (best.2 S T least.1).trans small
  have frequent (k) (v) (hv : tag k v) (out : v ∉ A) : k ∈ F := by
    by_contra no
    apply out
    apply closed v (markers k v hv).1
    intro x hx
    exact best.1.2.1 (Set.mem_iUnion₂.mpr ⟨k,no,Set.mem_iUnion₂.mpr ⟨v,hv,hx⟩⟩)
  obtain ⟨model,safeCount,free,_⟩ := outsideModel G C Z A B full best
  let offers (k : K) (v : V) := v ∉ A ∧ tag k v
  have outsideHigh (k) (hk : k ∈ F) :
      ¬ Low (outside G A) (safe C A) (⋃ v, ⋃ _ : offers k v, {v}) (a+4*d) := by
    intro localLow
    have eq : (⋃ v, ⋃ _ : offers k v, ({v} : Set V)) = {v | v ∉ A ∧ tag k v} := by
      ext v
      simp [offers]
    rw [eq] at localLow
    obtain ⟨X,Y,enc,num⟩ :=
      up G C Z R A B tag k (a+4*d) full best sep markers (by omega) localLow
    exact high k hk ⟨X,Y,enc,by omega⟩
  have enough : 2*a+5*d+1 < Fintype.card (Safe C A) := by omega
  obtain ⟨q,r,_,inj,_,valid,extend⟩ := chooseTags (outside G A) (safe C A) (A ∩ B)
    (fun v ↦ {v}) offers F a d model free bound count enough (by simp) outsideHigh
  have touched := (hitBound G C Z A B full best.1).trans (bound.trans budgetA)
  refine ⟨A,B,F,r,best.1.1,sep,bound.trans budgetA,touched,frequent,?_,inj,model,extend⟩
  intro k
  have eq : r k = q k := (valid k).2
  rw [eq]
  exact ⟨(valid k).1.2,(valid k).1.1⟩

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Mark separation using saturation and lifting of enclosures -/

namespace GroupOptimization.DeltaModularIP.Shared.Routing

theorem markSeparation :
    open Finset Function Signed in
    open scoped Classical in
    ∀ d : ℕ, ∃ N : ℕ, ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
      (G : Net V) (C : I → Set V) (R : Set V) (tag : K → V → Prop),
      Fintype.card K ≤ d → N ≤ Fintype.card I →
      Full G C → Ordinary G R → Markers G R tag →
      ∃ (A B : Set V) (F : Set K) (q : F → V),
        Cut G A B ∧ A ∩ B ⊆ R ∧ (A ∩ B).ncard ≤ markerBound d ∧
        {i | ¬ Disjoint (C i) A}.ncard ≤ markerBound d ∧
        (∀ k v, tag k v → v ∉ A → k ∈ F) ∧
        (∀ k, tag k.val (q k) ∧ q k ∉ A) ∧ Injective q ∧
        Full (outside G A) (safe C A) ∧
        Free (outside G A) (safe C A) ((A ∩ B) ∪ Set.range q) := markSeparation_of_raise saturate raise

end GroupOptimization.DeltaModularIP.Shared.Routing

/-! # Routing one occurrence of every remaining type -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

theorem markRouting_of_separation (sep : (
    ∀ d : ℕ, ∃ N : ℕ, ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
      (G : Net V) (C : I → Set V) (R : Set V) (tag : K → V → Prop),
      Fintype.card K ≤ d → N ≤ Fintype.card I →
      Full G C → Ordinary G R → Markers G R tag →
      ∃ (A B : Set V) (F : Set K) (q : F → V),
        Cut G A B ∧ A ∩ B ⊆ R ∧ (A ∩ B).ncard ≤ markerBound d ∧
        {i | ¬ Disjoint (C i) A}.ncard ≤ markerBound d ∧
        (∀ k v, tag k v → v ∉ A → k ∈ F) ∧
        (∀ k, tag k.val (q k) ∧ q k ∉ A) ∧ Injective q ∧
        Full (outside G A) (safe C A) ∧
        Free (outside G A) (safe C A) ((A ∩ B) ∪ Set.range q))) (shift : (
    ∀ {V K : Type} [Fintype V] [Fintype K] (G : Net V) (S : Set V) (q : K → V) (t : ℕ),
      Injective q → Disjoint S (Set.range q) →
      Routed G (S ∪ Set.range q) (S.ncard+Fintype.card K+t) → Reserved G S q t)) :
    ∀ d t : ℕ, ∃ N : ℕ, ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
      (G : Net V) (C : I → Set V) (R : Set V) (tag : K → V → Prop),
      Fintype.card K ≤ d → N ≤ Fintype.card I →
      Full G C → Ordinary G R → Markers G R tag →
      ∃ (A B : Set V) (F : Set K) (q : F → V),
        Cut G A B ∧ A ∩ B ⊆ R ∧ (A ∩ B).ncard ≤ markerBound d ∧
        {i | ¬ Disjoint (C i) A}.ncard ≤ markerBound d ∧
        (∀ k v, tag k v → v ∉ A → k ∈ F) ∧
        (∀ k, tag k.val (q k) ∧ q k ∉ A) ∧ Injective q ∧
        Reserved (outside G A) (A ∩ B) q t := by
  intro d t
  obtain ⟨N,select⟩ := sep d
  refine ⟨N + 4*markerBound d + 3*d + t,?_⟩
  intro V I K _ _ _ G C R tag kinds many full ord marked
  obtain ⟨A,B,F,q,cut,sub,size,few,complete,chosen,inj,model,free⟩ :=
    select G C R tag kinds (by omega) full ord marked
  have count : Fintype.card I ≤ markerBound d + Fintype.card (Safe C A) := by
    have eq : {i | ¬ Disjoint (C i) A} = {i | Disjoint (C i) A}ᶜ := rfl
    rw [eq,Set.ncard_compl,Nat.card_eq_fintype_card] at few
    have n : Fintype.card (Safe C A) = {i | Disjoint (C i) A}.ncard := by
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
      rfl
    omega
  have fsize : Fintype.card F ≤ d := (Fintype.card_subtype_le (fun i ↦ i ∈ F)).trans kinds
  have roots : ((A ∩ B) ∪ Set.range q).ncard ≤ markerBound d + d := by
    apply (Set.ncard_union_le _ _).trans
    apply Nat.add_le_add size
    rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]; exact fsize
  refine ⟨A,B,F,q,cut,sub,size,few,complete,chosen,inj,
    shift _ _ _ _ inj (Set.disjoint_left.mpr ?_) (routeAll _ _ _ _ model free ?_)⟩
  · rintro _ hx ⟨k,rfl⟩
    exact (chosen k).2 hx.1
  omega

end GroupOptimization.DeltaModularIP.Shared.Routing

end

/-! # Reserving one exterior center for each exterior mark type -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Routing

open Finset Function Signed
open scoped Classical

theorem markRouting :
    ∀ d t : ℕ, ∃ N : ℕ, ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
      (G : Net V) (C : I → Set V) (R : Set V) (tag : K → V → Prop),
      Fintype.card K ≤ d → N ≤ Fintype.card I →
      Full G C → Ordinary G R → Markers G R tag →
      ∃ (A B : Set V) (F : Set K) (q : F → V),
        Cut G A B ∧ A ∩ B ⊆ R ∧ (A ∩ B).ncard ≤ markerBound d ∧
        {i | ¬ Disjoint (C i) A}.ncard ≤ markerBound d ∧
        (∀ k v, tag k v → v ∉ A → k ∈ F) ∧
        (∀ k, tag k.val (q k) ∧ q k ∉ A) ∧ Injective q ∧
        Reserved (outside G A) (A ∩ B) q t := markRouting_of_separation markSeparation shiftRoots

end GroupOptimization.DeltaModularIP.Shared.Routing

end
