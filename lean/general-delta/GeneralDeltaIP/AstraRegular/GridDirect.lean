import GeneralDeltaIP.AstraRegular.GridSample

/-! # Contraction of full strands and common links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type}

/-- Independent circuit spans. -/
structure Direct (U : Space 𝕜 E) (P : Set (Set E)) : Prop extends Pieces P where
  circuit : ∀ C ∈ P, Circuit U C
  skew : Skew U P

def PairLinks (U : Space 𝕜 E) (P : Set (Set E)) (h : ℕ) : Prop :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D →
    Connects (center U (⋃₀ (P \ {C,D}))) C D h

def CommonLinks (U : Space 𝕜 E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∀ C ∈ P, Connects U C A A.ncard

def SerialLinks (U : Space 𝕜 E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∃ f : Set E → ℕ, Set.InjOn f P ∧
    ∀ C ∈ P, Connects (center U (⋃₀ {D ∈ P | f D < f C})) C A A.ncard

def AllLinks (U : Space 𝕜 E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∀ C ∈ P, Connects (center U (⋃₀ (P \ {C}))) C A A.ncard

def OneReserve (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (R : Set E),
    Bundle U P → R ∈ P → Direct (center U R) (P \ {R})

def PinDirect (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)), Direct U P →
    Bundle U P ∧ ∀ Q ⊆ P, Direct (center U (⋃₀ Q)) (P \ Q)

def BeginSelection (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ (g : ℕ → ℕ) (a d : ℕ), Monotone g → 1 ≤ a → 1 ≤ d →
    ∃ l h : ℕ, 1 ≤ l ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      Controlled U g → Bundle U P → P.ncard = l → (∀ C ∈ P, h ≤ C.ncard) →
      ∃ Q ⊆ P, ∃ A : Set E, Q.ncard = d ∧ A.ncard = a ∧ CommonLinks U Q A

def WholeStrands (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ d : ℕ, 3 ≤ d → ∃ r : ℕ, d ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)),
      OmitBoth n U → Disjoint X Y → Connects U X Y t →
      Bundle U P → Disjoint (X ∪ Y) (⋃₀ P) → r ≤ P.ncard →
      ∃ Q ⊆ P, Q.ncard = d ∧ Connects (center U (⋃₀ Q)) X Y b

def NoCircuitFamily (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h → False

end

section

def SelectionStep (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n b d : ℕ, 4 ≤ n → 1 ≤ b → 3 ≤ d →
    ∃ t r : ℕ, b ≤ t ∧ d ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C A : Set E) (P : Set (Set E)),
      OmitBoth n U → Disjoint C A → A.ncard = t → Connects U C A t →
      Bundle U P → Disjoint (C ∪ A) (⋃₀ P) → r ≤ P.ncard →
      ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = d ∧ B.ncard = b ∧
        Connects (center U (⋃₀ Q)) C B B.ncard

def FirstPass (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n b l : ℕ, 4 ≤ n → 1 ≤ b →
    ∃ t r : ℕ, b ≤ t ∧ 3 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)),
      OmitBoth n U → A.ncard = t → Bundle U P → r ≤ P.ncard → CommonLinks U P A →
      ∃ R ∈ P, ∃ Q ⊆ P \ {R}, ∃ B ⊆ A, Q.ncard = l ∧ B.ncard = b ∧
        Direct (center U R) Q ∧ SerialLinks (center U R) Q B

def SecondPass (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n b l : ℕ, 4 ≤ n → 1 ≤ b →
    ∃ t r : ℕ, b ≤ t ∧ 3 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)),
      OmitBoth n U → A.ncard = t → Direct U P → r ≤ P.ncard → SerialLinks U P A →
      ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = l ∧ B.ncard = b ∧ Direct U Q ∧ AllLinks U Q B

def PairSelection (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)) (h : ℕ),
    Direct U P → AllLinks U P A → 2*h ≤ A.ncard → PairLinks U P h

def PassReduction (𝕜 : Type) [Field 𝕜] : Prop := WholeStrands 𝕜 → FirstPass 𝕜 ∧ SecondPass 𝕜

def CircuitReduction (𝕜 : Type) [Field 𝕜] : Prop := WholeStrands 𝕜 → NoCircuitFamily 𝕜 → LinkedBound 𝕜

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set (Set E)} {C : Set E}

theorem Direct.subset (dir : Direct U P) (sub : Q ⊆ P) : Direct U Q := by
  refine ⟨dir.toPieces.subset sub,fun C c ↦ dir.circuit C (sub c),?_⟩
  intro C c
  have incl : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl incl).trans_eq
    (dir.skew C (sub c)))

theorem Direct.bundle (dir : Direct U P) : Bundle U P := by
  refine ⟨dir.toPieces,?_,?_⟩
  · intro S sub dep C c
    exact circuit_part circuitSupport (dir.circuit C c) (isolate circuitSupport sub dep dir.skew c)
  intro C c D d ne
  exact (dir.circuit C c).dependency.add (dir.circuit D d).dependency (dir.apart C c D d ne)

namespace Reserve

omit [Fintype E] in
theorem avoid (p : Pieces P) (sub : Q ⊆ P) (c : C ∈ P \ Q) :
    C \ (⋃₀ Q) = C := by
  have inc : Q ⊆ P \ {C} := by
    intro D d
    exact ⟨sub d,fun eq ↦ c.2 ((show D = C from eq) ▸ d)⟩
  have dis := (p.rest c.1).mono_right (Set.sUnion_mono inc)
  exact Set.Subset.antisymm Set.sdiff_subset fun _ h ↦ ⟨h,Set.disjoint_left.mp dis h⟩

theorem pin (h : Bundle U P) (sub : Q ⊆ P) : Bundle (center U (⋃₀ Q)) (P \ Q) := by
  apply (pinBundle U P (⋃₀ Q) h (Set.sUnion_mono sub)).1.subset
  intro C c
  have eq := avoid h.toPieces sub c
  obtain ⟨i,hi⟩ := h.nonempty C c.1
  exact ⟨C,⟨c.1,fun le ↦ (eq.symm.subset hi).2 (le hi)⟩,eq⟩

theorem strand (h : Bundle U P) (c : C ∈ P) (dep : Dep U C) : Circuit U C := by
  obtain ⟨S,sub,circ⟩ := dep.exists_circuit (h.nonempty C c)
  have whole := h.whole S (sub.trans (Set.subset_sUnion_of_mem c)) circ.dependency C c
  have eq : S = C := Set.Subset.antisymm sub (whole.resolve_left fun empty ↦ by
    obtain ⟨i,hi⟩ := circ.nonempty
    exact empty.subset ⟨hi,sub hi⟩)
  exact eq ▸ circ

theorem direct (h : Bundle U P) (all : ∀ C ∈ P, Dep U C) : Direct U P := by
  refine ⟨h.toPieces,fun C c ↦ strand h c (all C c),?_⟩
  intro C c
  let Q := P \ {C}
  have out : C ∈ P \ Q := ⟨c,fun bad ↦ bad.2 rfl⟩
  have sub : Q ⊆ P := Set.sdiff_subset
  have dep := (all C c).pin (⋃₀ Q)
  rw [avoid h.toPieces sub out] at dep
  have old := (strand h c (all C c)).card_eq
  have new := (strand (pin h sub) out dep).card_eq
  apply (overlap_zero_iff U C (⋃₀ Q)).mpr
  rw [← Outside.pin_rank]
  omega

end Reserve

end

section

theorem oneReserve : OneReserve 𝕜 := by
  intro E _ U P R h r
  have rest := Reserve.pin h (Set.singleton_subset_iff.mpr r)
  rw [Set.sUnion_singleton] at rest
  refine Reserve.direct rest ?_
  rintro C ⟨c,ne⟩
  have dep := (h.pair C c R r ne).pin R
  have eq : (C ∪ R) \ R = C := by
    refine Set.Subset.antisymm (fun _ m ↦ m.1.resolve_right m.2) ?_
    exact fun _ m ↦ ⟨.inl m,Set.disjoint_left.mp (h.apart C c R r ne) m⟩
  rwa [eq] at dep

theorem pinDirect : PinDirect 𝕜 := by
  intro E _ U P dir
  refine ⟨dir.bundle,fun Q sub ↦ Reserve.direct (Reserve.pin dir.bundle sub) ?_⟩
  intro C c
  have dep := (dir.circuit C c.1).dependency.pin (⋃₀ Q)
  rwa [Reserve.avoid dir.toPieces sub c] at dep

end

section

variable {E : Type} {U : Space 𝕜 E} {S T X Y : Set E} {g : ℕ}

theorem Connects.symm (h : Connects U S T g) : Connects U T S g := by
  intro A sub dis
  rw [← cutOrder_compl]
  exact h Aᶜ (fun _ hx hit ↦ Set.disjoint_left.mp dis hit hx)
    (Set.disjoint_left.mpr fun _ off ht ↦ off (sub ht))

theorem Connects.mono (h : Connects U S T g) (left : S ⊆ X) (right : T ⊆ Y) :
    Connects U X Y g :=
  fun A sub dis ↦ h A (left.trans sub) (dis.mono_right right)

variable [Fintype E]

/-- Moving the terminals on the near side to the far side bounds how
many were already on the far side. -/
private theorem far (h : Connects U S X X.ncard) (sep : Disjoint S X)
    {A : Set E} (sub : S ⊆ A) : (X \ A).ncard ≤ cutOrder U A := by
  have low := h (A \ (X ∩ A))
    (fun _ hs ↦ ⟨sub hs,fun hit ↦ Set.disjoint_left.mp sep hs hit.1⟩)
    (Set.disjoint_left.mpr fun _ hx hit ↦ hx.2 ⟨hit,hx.1⟩)
  have upper := (cutOrder_diff_le U A (X ∩ A)).trans
    (Nat.add_le_add_left (Grid.Many.order_le U _) _)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
  omega

theorem sharedTerminal : SharedTerminal 𝕜 := by
  intro E _ U S T X g _ sep size left right A sub dis
  obtain ⟨sx,tx⟩ := Set.disjoint_union_left.mp sep
  have l := far left sx sub
  have r := far right tx (show T ⊆ Aᶜ from fun _ ht ha ↦ Set.disjoint_left.mp dis ha ht)
  rw [cutOrder_compl,Set.sdiff_compl] at r
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
  omega

end

section

private theorem enlarge {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X : Set E} {g : ℕ}
    (sep : Disjoint S T) (linked : Connects U S T g) (sub : X ⊆ S)
    (ok : Connects U X T X.ncard) (small : X.ncard < g) :
    ∃ x ∈ S, x ∉ X ∧ Connects U (insert x X) T (X.ncard + 1) := by
  let cuts := {A : Set E | X ⊆ A ∧ Disjoint A T ∧ cutOrder U A ≤ X.ncard}
  have start : X ∈ cuts := ⟨Set.Subset.rfl,sep.mono_left sub,Grid.Many.order_le _ _⟩
  obtain ⟨A,⟨xa,at',low⟩,big⟩ := Set.exists_max_image cuts Set.ncard cuts.toFinite ⟨_,start⟩
  have missing : ¬ S ⊆ A := fun sa ↦ small.not_ge ((linked _ sa at').trans low)
  obtain ⟨x,hx,off⟩ := Set.not_subset.mp missing
  refine ⟨x,hx,fun h ↦ off (xa h),?_⟩
  intro B incl bt
  by_contra! fail
  have xb := (Set.subset_insert x X).trans incl
  have inter := ok (A ∩ B) (Set.subset_inter xa xb) (at'.mono_left Set.inter_subset_left)
  have sm := cutOrder_submodular U A B
  have good : A ∪ B ∈ cuts := ⟨xa.trans Set.subset_union_left,
    Set.disjoint_union_left.mpr ⟨at',bt⟩,by omega⟩
  have eq := Set.eq_of_subset_of_ncard_le Set.subset_union_left (big _ good)
  exact off (eq.ge (.inr (incl (Set.mem_insert x X))))

theorem shrink : Shrink 𝕜 := by
  intro E _ U S T g sep linked
  let choices := {X : Set E | X ⊆ S ∧ X.ncard ≤ g ∧ Connects U X T X.ncard}
  have empty : ∅ ∈ choices := ⟨Set.empty_subset _,by simp,fun _ _ _ ↦ by simp⟩
  obtain ⟨X,⟨sub,le,ok⟩,best⟩ :=
    Set.exists_max_image choices Set.ncard choices.toFinite ⟨_,empty⟩
  rcases le.eq_or_lt with eq|lt
  · exact ⟨X,sub,eq,eq ▸ ok⟩
  obtain ⟨x,hx,off,more⟩ := enlarge sep linked sub ok lt
  have count := Set.ncard_insert_of_notMem off
  have good : insert x X ∈ choices :=
    ⟨Set.insert_subset hx sub,count.trans_le lt,by rwa [count]⟩
  have := best _ good
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X A B : Set E}

theorem Connects.restrict_full (link : Connects U X A A.ncard) (dis : Disjoint X A)
    (sub : B ⊆ A) : Connects U X B B.ncard := by
  intro S xs off
  have low := link (S \ (A \ B))
    (fun _ hx ↦ ⟨xs hx,fun hit ↦ Set.disjoint_left.mp dis hx hit.1⟩)
    (Set.disjoint_left.mpr fun _ hs ha ↦ hs.2 ⟨ha,Set.disjoint_left.mp off hs.1⟩)
  have high := (cutOrder_diff_le U S (A \ B)).trans
    (Nat.add_le_add_left (Grid.Many.order_le U _) _)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  rw [Set.inter_eq_right.mpr sub] at count
  omega

namespace Beginning

theorem large {g : ℕ → ℕ} {a : ℕ} (mono : Monotone g) (control : Controlled U g)
    (x : g a < X.ncard) (y : g a < A.ncard) : Connects U X A a := by
  intro S sub dis
  by_contra! small
  have limit := (control S).trans (mono small.le)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at limit
  have l := x.trans_le (Set.ncard_le_ncard sub)
  have r := y.trans_le (Set.ncard_le_ncard (show A ⊆ Sᶜ from
    fun _ ha hs ↦ Set.disjoint_left.mp dis hs ha))
  exact limit.not_gt (lt_min l r)

/-- There are at most two to the power of the reserve size possible targets. -/
theorem common {P : Set (Set E)} {d a : ℕ} (off : Disjoint (⋃₀ P) A)
    (enough : 2^A.ncard * d ≤ P.ncard) (pos : 1 ≤ d)
    (links : ∀ C ∈ P, Connects U A C a) :
    ∃ Q ⊆ P, ∃ B : Set E, Q.ncard = d ∧ B.ncard = a ∧ CommonLinks U Q B := by
  have choices (C : Set E) : ∃ B ⊆ A, C ∈ P → B.ncard = a ∧ Connects U C B a := by
    by_cases c : C ∈ P
    · obtain ⟨B,ba,size,ok⟩ := shrink U A C a
        (off.symm.mono_right (Set.subset_sUnion_of_mem c)) (links C c)
      exact ⟨B,ba,fun _ ↦ ⟨size,ok.symm⟩⟩
    exact ⟨∅,Set.empty_subset _,fun h ↦ (c h).elim⟩
  choose B inside good using choices
  let color := fun C ↦ (B C).toFinset
  have many : A.toFinset.powerset.card * d ≤ P.toFinset.card := by
    rw [card_powerset]
    simpa only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using enough
  obtain ⟨T,ht,high⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun C _ ↦ mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr (inside C)))
    (powerset_nonempty _) many
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq high
  have qp : (Q : Set (Set E)) ⊆ P := fun _ hc ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hc)).1
  have ta : (T : Set E) ⊆ A := fun _ hi ↦ Set.mem_toFinset.mp (mem_powerset.mp ht hi)
  have ok (C : Set E) (hc : C ∈ Q) : (T : Set E).ncard = a ∧ Connects U C T a := by
    have eq : (B C).toFinset = T := (mem_filter.mp (sub hc)).2
    rw [← eq,Set.coe_toFinset]
    exact good C (qp hc)
  obtain ⟨C,hc⟩ := card_pos.mp (show 0 < Q.card by omega)
  have size := (ok C hc).1
  refine ⟨Q,qp,T,by rw [Set.ncard_coe_finset,num],size,off.mono (Set.sUnion_mono qp) ta,?_⟩
  intro D hd
  rw [size]
  exact (ok D hd).2

end Beginning

theorem beginSelection : BeginSelection 𝕜 := by
  intro g a d mono apos dpos
  let h := max a (g a + 1)
  have gt : g a < h := le_max_right a (g a + 1)
  refine ⟨2^h * d + 1,h,by omega,by omega,?_⟩
  intro E _ U P control bundle count long
  obtain ⟨R,r⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
  obtain ⟨A,ar,size⟩ := Set.exists_subset_card_eq (long R r)
  have off := (bundle.toPieces.rest r).symm.mono_right ar
  have many : 2^A.ncard * d ≤ (P \ {R}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem r,size,count]
    omega
  have links (C : Set E) (c : C ∈ P \ {R}) : Connects U A C a :=
    Beginning.large mono control (by omega) (gt.trans_le (long _ c.1))
  obtain ⟨Q,sub,rest⟩ := Beginning.common off many dpos links
  exact ⟨Q,sub.trans Set.sdiff_subset,rest⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y A B C D R : Set E}
    {P Q : Set (Set E)} {k : ℕ}

theorem Connects.fewer (h : Connects (center U B) X Y k) (sub : A ⊆ B) :
    Connects (center U A) X Y k := by
  have eq : center (center U A) B = center U B := by
    rw [← center_union,Set.union_eq_self_of_subset_left sub]
  rw [← eq] at h
  exact h.unpin

theorem selectionStep_of_whole (whole : WholeStrands 𝕜) : SelectionStep 𝕜 := by
  intro n b d hn hb hd
  obtain ⟨t,bt,next⟩ := whole n b hn hb
  obtain ⟨r,dr,use⟩ := next d hd
  refine ⟨t,r,bt,dr,?_⟩
  intro E _ U C A P exc dis _ link bundle off many
  obtain ⟨Q,sub,count,after⟩ := use U C A P exc dis link bundle off many
  obtain ⟨B,inside,size,good⟩ := shrink _ _ _ b dis.symm after.symm
  exact ⟨Q,sub,B,inside,count,size,by rw [size]; exact good.symm⟩

theorem pairSelection : PairSelection 𝕜 := by
  intro E _ U A P h dir link size C c D d ne
  let Q := P \ {C,D}
  have off : Disjoint (C ∪ D) A := link.1.mono_left
    (Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d))
  refine sharedTerminal _ C D A h (dir.apart C c D d ne) off (by omega) ?_ ?_
  · exact (link.2 C c).fewer (Set.sUnion_mono (show Q ⊆ P \ {C} from
      fun _ hx ↦ ⟨hx.1,fun eq ↦ hx.2 (.inl eq)⟩))
  · exact (link.2 D d).fewer (Set.sUnion_mono (show Q ⊆ P \ {D} from
      fun _ hx ↦ ⟨hx.1,fun eq ↦ hx.2 (.inr eq)⟩))

theorem SerialLinks.append (h : SerialLinks U P A) (new : C ∉ P) (dis : Disjoint C A)
    (ready : Connects (center U (⋃₀ P)) C A A.ncard) :
    SerialLinks U (insert C P) A := by
  obtain ⟨off,f,inj,links⟩ := h
  let k := Finset.univ.sup f + 1
  let g (D : Set E) := if D = C then k else f D
  have lt (D : Set E) : f D < k :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ D))
  have old (D : Set E) (d : D ∈ P) : g D = f D :=
    by simp [g,show D ≠ C from fun eq ↦ new (eq ▸ d)]
  have top : g C = k := by simp [g]
  refine ⟨by rw [Set.sUnion_insert]; exact Set.disjoint_union_left.mpr ⟨dis,off⟩,g,?_,?_⟩
  · rintro D (rfl|d) F (rfl|a) eq
    · rfl
    · rw [top,old F a] at eq
      exact ((lt F).ne eq.symm).elim
    · rw [top,old D d] at eq
      exact ((lt D).ne eq).elim
    · rw [old D d,old F a] at eq
      exact inj d a eq
  rintro D (rfl|d)
  · refine ready.fewer (Set.sUnion_mono ?_)
    rintro F ⟨(rfl|a),small⟩
    · exact (lt_irrefl _ small).elim
    exact a
  refine (links D d).fewer (Set.sUnion_mono ?_)
  rintro F ⟨(rfl|a),small⟩
  · rw [top,old D d] at small
    exact (lt_asymm small (lt D)).elim
  rw [old D d,old F a] at small
  exact ⟨a,small⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
