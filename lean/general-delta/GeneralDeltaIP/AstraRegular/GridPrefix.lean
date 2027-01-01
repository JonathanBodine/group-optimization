import GeneralDeltaIP.AstraRegular.GridPad
import GeneralDeltaIP.GridMany.Outside

/-! # Ordering the exterior by tight cuts -/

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

def Tight (U : Space 𝕜 E) (S T : Set E) (k : ℕ) (A : Set E) :=
  S ⊆ A ∧ Disjoint A T ∧ cutOrder U A = k

def PairedCuts (U : Space 𝕜 E) (S T : Set E) (k : ℕ) (e : E) :=
  ∃ A : Set E, e ∉ A ∧ Tight U S T k A ∧ Tight U S T k (insert e A)

def prefixSet (S T : Set E) (f : E → ℕ) (i : ℕ) :=
  S ∪ {e | e ∉ S ∪ T ∧ f e < i}

def OrderedCuts (U : Space 𝕜 E) (S T : Set E) (k : ℕ) :=
  ∃ f : E → ℕ, Set.InjOn f (S ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet S T f i)

def TightStep (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ) (e : E),
    Disjoint S T → Connects U S T k → e ∉ S ∪ T →
    (¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
    PairedCuts U S T k e

def ChainCuts (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k →
    (S ∪ T)ᶜ.Nonempty → (∀ e ∉ S ∪ T, PairedCuts U S T k e) → OrderedCuts U S T k

def TightOrder (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k → (S ∪ T)ᶜ.Nonempty →
    (∀ e ∉ S ∪ T, ¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
      OrderedCuts U S T k

def PaddedOrder (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k → S.ncard = k → T.ncard = k →
    (∀ e ∉ S ∪ T, cutOrder U {e} = 0 ∨
      ¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
      OrderedCuts U S T k

end

section

namespace Chain


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T A B : Set E} {k : ℕ}

theorem uncross (con : Connects U S T k) (ha : Tight U S T k A) (hb : Tight U S T k B) :
    Tight U S T k (A ∪ B) ∧ Tight U S T k (A ∩ B) := by
  have su := ha.1.trans (Set.subset_union_left (t := B))
  have si := Set.subset_inter ha.1 hb.1
  have du : Disjoint (A ∪ B) T := Set.disjoint_union_left.mpr ⟨ha.2.1,hb.2.1⟩
  have di : Disjoint (A ∩ B) T := ha.2.1.mono_left Set.inter_subset_left
  have low := con _ su du
  have low' := con _ si di
  have sum := cutOrder_submodular U A B
  rw [ha.2.2,hb.2.2] at sum
  exact ⟨⟨su,du,by omega⟩,⟨si,di,by omega⟩⟩

theorem start (con : Connects U S T k) (ne : (S ∪ T)ᶜ.Nonempty)
    (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e) : Tight U S T k S := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨X,_,tight,_⟩ := pairs x hx
  let F := {B | Tight U S T k B}
  obtain ⟨A,ha,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,tight⟩
  change Tight U S T k A at ha
  have sub : A ⊆ S := by
    intro e he
    by_contra no
    have out : e ∉ S ∪ T := fun h ↦ h.elim no (Set.disjoint_left.mp ha.2.1 he)
    obtain ⟨B,miss,hb,_⟩ := pairs e out
    have eq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (least (A ∩ B) (uncross con ha hb).2)
    exact miss (eq.symm.subset he).2
  exact Set.Subset.antisymm sub ha.1 ▸ ha

theorem advance (con : Connects U S T k) (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e)
    (ha : Tight U S T k A) (ne : (A ∪ T)ᶜ.Nonempty) :
    ∃ e ∉ A ∪ T, Tight U S T k (insert e A) := by
  have out (e) (he : e ∉ A ∪ T) : e ∉ S ∪ T :=
    fun h ↦ he (h.imp_left (fun hx ↦ ha.1 hx))
  let F := {B : Set E | Tight U S T k B ∧ A ⊆ B ∧ ¬ B ⊆ A}
  have some : F.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨X,_,_,endX⟩ := pairs x (out x hx)
    exact ⟨_,(uncross con ha endX).1,Set.subset_union_left,
      fun sub ↦ hx (.inl (sub (.inr (Set.mem_insert _ _))))⟩
  obtain ⟨B,⟨hb,ab,strict⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite some
  obtain ⟨e,eb,ea⟩ := Set.not_subset.mp strict
  have ext : e ∉ A ∪ T := fun h ↦ h.elim ea (Set.disjoint_left.mp hb.2.1 eb)
  obtain ⟨C,off,hc,plus⟩ := pairs e (out e ext)
  have before : B ∩ C ⊆ A := by
    by_contra no
    have mem : A ∪ (B ∩ C) ∈ F :=
      ⟨(uncross con ha (uncross con hb hc).2).1,Set.subset_union_left,
        fun sub ↦ no (Set.subset_union_right.trans sub)⟩
    have eq := Set.eq_of_subset_of_ncard_le
      (Set.union_subset ab Set.inter_subset_left) (least _ mem)
    exact off (((eq.symm.subset eb).resolve_left ea).2)
  have after : A ∪ (B ∩ insert e C) = insert e A := by
    apply Set.Subset.antisymm
    · rintro x (xa|⟨xb,hx|xc⟩)
      · exact .inr xa
      · exact .inl hx
      exact .inr (before ⟨xb,xc⟩)
    exact Set.insert_subset (.inr ⟨eb,.inl rfl⟩) Set.subset_union_left
  exact ⟨e,ext,after ▸ (uncross con ha (uncross con hb plus).2).1⟩

end Chain

end

section

namespace Chain

variable {E : Type} {U : Space 𝕜 E} {S T A : Set E} {k : ℕ}

private theorem prepend {e : E} (f : E → ℕ) (inj : Set.InjOn f (insert e A ∪ T)ᶜ)
    (cuts : ∀ i, Tight U S T k (prefixSet (insert e A) T f i)) (ha : Tight U S T k A)
    (out : e ∉ A ∪ T) :
    ∃ g : E → ℕ, Set.InjOn g (A ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet A T g i) := by
  let g (x) := if x = e then 0 else f x + 1
  have later {x} (hx : x ∉ A ∪ T) (ne : x ≠ e) : x ∉ insert e A ∪ T := by
    rintro ((eq|xa)|xt)
    · exact ne eq
    · exact hx (.inl xa)
    exact hx (.inr xt)
  refine ⟨g,?_,?_⟩
  · intro x hx y hy eq
    by_cases xe : x = e <;> by_cases ye : y = e
    · exact xe.trans ye.symm
    · simp [g,xe,ye] at eq
    · simp [g,xe,ye] at eq
    exact inj (later hx xe) (later hy ye) (by simpa [g,xe,ye] using eq)
  rintro (_|i)
  · simpa [prefixSet] using ha
  have eq : prefixSet A T g (i+1) = prefixSet (insert e A) T f i := by
    ext x
    by_cases xe : x = e
    · subst x
      simp [prefixSet,g]
      exact .inr ⟨fun h ↦ out (.inl h),fun h ↦ out (.inr h)⟩
    simp [prefixSet,g,xe]
  rw [eq]
  exact cuts i

private theorem number [Fintype E] (con : Connects U S T k)
    (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e) (A : Set E) (ha : Tight U S T k A) :
    ∃ g : E → ℕ, Set.InjOn g (A ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet A T g i) := by
  rcases (A ∪ T)ᶜ.eq_empty_or_nonempty with empty|ne
  · refine ⟨fun _ ↦ 0,by simp [empty],fun i ↦ ?_⟩
    have eq : prefixSet A T (fun _ ↦ 0) i = A := by
      apply Set.union_eq_self_of_subset_right
      exact fun x hx ↦ (Set.notMem_empty x (empty.subset hx.1)).elim
    rwa [eq]
  obtain ⟨e,off,step⟩ := advance con pairs ha ne
  have less : (insert e A ∪ T)ᶜ.ncard < (A ∪ T)ᶜ.ncard := by
    refine Set.ncard_lt_ncard ?_
    refine ⟨Set.compl_subset_compl.mpr (Set.union_subset_union_left T (Set.subset_insert e A)),?_⟩
    exact fun sub ↦ sub off (.inl (Set.mem_insert _ _))
  obtain ⟨f,inj,cuts⟩ := number con pairs (insert e A) step
  exact prepend f inj cuts ha off
termination_by (A ∪ T)ᶜ.ncard
decreasing_by assumption

end Chain

theorem chainCuts : ChainCuts 𝕜 := by
  intro E _ U S T k _ con ne pairs
  exact Chain.number con pairs S (Chain.start con ne pairs)

end

section

namespace TightStep

variable {E : Type} [Fintype E] {U V : Space 𝕜 E} {S T : Set E} {k : ℕ} {e : E}

theorem zero (U : Space 𝕜 E) (e : E) : cutOrder (center U {e}) {e} = 0 := by
  have pin := Outside.pin_rank U {e} {e}
  rw [Set.union_self] at pin
  have le : cutOrder (center U {e}) {e} ≤ rk (center U {e}) {e} :=
    cutOrder_le_finrank_project _ _
  omega

theorem paired (con : Connects U S T k) (out : e ∉ S ∪ T)
    (fail : ¬ Connects V S T k) (trivial : cutOrder V {e} = 0)
    (loss : ∀ A, cutOrder U A ≤ cutOrder V A + 1) : PairedCuts U S T k e := by
  unfold Connects at fail
  push Not at fail
  obtain ⟨A,sub,sep,low⟩ := fail
  have tight (B) (sb : S ⊆ B) (bt : Disjoint B T) (le : cutOrder V B ≤ cutOrder V A) :
      Tight U S T k B := by
    have upper := loss B
    exact ⟨sb,bt,le_antisymm (by omega) (con B sb bt)⟩
  let D := A \ {e}
  have sd : S ⊆ D := fun x hx ↦ ⟨sub hx,fun eq ↦ out (.inl ((show x = e from eq) ▸ hx))⟩
  have dt : Disjoint D T := sep.mono_left Set.sdiff_subset
  have le : cutOrder V D ≤ cutOrder V A := by
    simpa [D,trivial] using cutOrder_diff_le V A {e}
  refine ⟨D,fun h ↦ h.2 rfl,tight D sd dt le,
    tight (insert e D) (sd.trans (Set.subset_insert e D)) ?_ ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ (rfl|hit) ht
    · exact out (.inr ht)
    exact Set.disjoint_left.mp dt hit ht
  have union : insert e D = {e} ∪ D := by ext; simp
  rw [union]
  exact (cutOrder_union_le V {e} D).trans (by rwa [trivial,zero_add])

end TightStep

theorem tightStep : TightStep 𝕜 := by
  intro E _ U S T k e _ con out fail
  rcases fail with pin | del
  · exact TightStep.paired con out pin (TightStep.zero U e)
      (fun A ↦ by simpa using Padded.loss U {e} A)
  apply TightStep.paired con out del
  · rw [free,cutOrder_dual,TightStep.zero]
  intro A
  simpa [free] using Padded.loss (dual U) {e} A

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem tightOrder : TightOrder 𝕜 := by
  intro E _ U S T k off con ext critical
  exact chainCuts U S T k off con ext (fun e he ↦ tightStep U S T k e off con he (critical e he))

theorem paddedOrder : PaddedOrder 𝕜 := by
  intro E _ U S T k off con size _ critical
  have eq : cutOrder U S = k :=
    le_antisymm ((Grid.Many.order_le U S).trans_eq size) (con S Set.Subset.rfl off)
  have tight : Tight U S T k S := ⟨Set.Subset.rfl,off,eq⟩
  rcases (S ∪ T)ᶜ.eq_empty_or_nonempty with empty|ext
  · refine ⟨fun _ ↦ 0,by simp [empty],fun i ↦ ?_⟩
    have eq' : prefixSet S T (fun _ ↦ 0) i = S :=
      Set.union_eq_self_of_subset_right fun x hx ↦ (Set.notMem_empty x (empty.subset hx.1)).elim
    rwa [eq']
  apply chainCuts U S T k off con ext
  intro e he
  rcases critical e he with zero|bad
  · have dis : Disjoint (insert e S) T :=
      Set.disjoint_insert_left.mpr ⟨fun h ↦ he (.inr h),off⟩
    refine ⟨S,fun h ↦ he (.inl h),tight,Set.subset_insert _ _,dis,?_⟩
    have lo := con _ (Set.subset_insert e S) dis
    have hi := cutOrder_union_le U {e} S
    rw [Set.singleton_union] at hi
    omega
  exact tightStep U S T k e off con he bad

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
