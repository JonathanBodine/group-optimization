import GroupOptimization.DeltaModularIP.Shared.Roles.Cancel

/-! # Finite proposals and their meaning on moving positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

abbrev Rule (h k : ℕ) := (F : Frame h k) → Label F.n → Label F.n

abbrev Family (h k : ℕ) := (F : Frame h k) → Matching F.n

def applyMate (M : Family h k) : Rule h k := fun F ↦ (M F).mate

def faithful (f : Rule h k) :=
  ∀ {X : Type} {A : Study X h k} {P : Model A}, observes A P → Local (outer P) →
    ∀ (i : Role A) (b : Bool), ∃ j : Role A, consecutive P b i j ∧
      ∀ᶠ x in A.G.one, f (A.world x) (site (A.world x) (i.idx x),face P i (!b)) =
        (site (A.world x) (j.idx x),face P j b)

def Proposals : Prop := ∀ h k : ℕ, ∃ f : Rule h k, faithful f

end GroupOptimization.DeltaModularIP.Shared.Partners

end

/-! # Failures of adjacency and of paired reading cancellation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def keeps (M : Family h k) (F : Frame h k) (i : ℤ) (b : Bool) :=
  Mates.adjacent ((M F).mate (site F i,b)) ((M F).mate (site F (i+1),b))

def diff (M : Family h k) (F : Frame h k) (i : ℤ) (b : Bool) (c : ℤ) :=
  row F.data (site F i,b) (link F c) + row F.data ((M F).mate (site F i,b)) (link F c)

def regular (h k : ℕ) :=
  ∀ {X : Type} {A : Study X h k} {P : Model A}, observes A P → Local (outer P)

end GroupOptimization.DeltaModularIP.Shared.Partners

end

/-! # Retaining reciprocal proposals on moving sites -/

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Filter Roles Signal

theorem exactPartner :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample PairDual Mates GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (f : Rule h k), faithful f →
      ∀ {X : Type} {A : Study X h k} {P : Model A}, observes A P → Local (outer P) →
      ∀ (i j : Role A) (b : Bool), consecutive P b i j →
        ∀ᶠ x in A.G.one, f (A.world x) (site (A.world x) (i.idx x),face P i (!b)) =
          (site (A.world x) (j.idx x),face P j b) := by
  intro h k f given X A P obs loc i j b next
  obtain ⟨u,step,hit⟩ := given obs loc i b
  have eq := (nearest obs b i j next).2 u step
  have close := equivalences.2.2.1 j u eq
  have bit : face P j b = face P u b := by
    simp only [face, (nearFacts obs j u close).2.2.1]
  filter_upwards [hit,eq] with x proposal sameSite
  rw [proposal, sameSite, bit]

theorem repairOf (finish : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample PairDual Mates GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {I : Type} [Fintype I] (f : I → I), Even (Fintype.card I) →
      ∃ g : I → I, Involutive g ∧ (∀ i, g i ≠ i) ∧
        ∀ i, f i ≠ i → f (f i) = i → g i = f i)) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample PairDual Mates GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (f : Rule h k), faithful f → ∃ M : Family h k, faithful (applyMate M) := by
  intro h k f given
  have even (F : Frame h k) : Even (Fintype.card (Label F.n)) := by
    simp only [Label, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact ⟨F.n+1, Nat.mul_two _⟩
  choose g inv diff keep using fun F ↦ finish (f F) (even F)
  let M : Family h k := fun F ↦ ⟨g F, inv F, diff F⟩
  refine ⟨M, ?_⟩
  intro X A P obs loc i b
  obtain ⟨j,next,hit⟩ := given obs loc i b
  refine ⟨j,next,?_⟩
  have back := exactPartner f given obs loc j i (!b) (nearest obs b i j next).1
  simp only [Bool.not_not] at back
  have apart : ∀ᶠ x in A.G.one, i.idx x ≠ j.idx x := by
    apply Ultrafilter.eventually_not.mpr
    intro eq
    have close := equivalences.2.2.1 i j eq
    have stay := equivalences.2.1.refl j
    exact (sideOrder obs b).2.1 j (((sideOrder obs b).2.2.2 i j j j close stay).mp next.2.1)
  filter_upwards [hit, back, apart, i.room 0, j.room 0] with x forward reverse ne hi hj
  apply Eq.trans (keep (A.world x) _ ?_ ?_) forward
  · rw [forward]
    intro eq
    have sites := congrArg Prod.fst eq
    change site (A.world x) (j.idx x) = site (A.world x) (i.idx x) at sites
    apply ne
    have left := site_val (A.world x) (i.idx x) hi.1.le (by omega)
    have right := site_val (A.world x) (j.idx x) hj.1.le (by omega)
    exact left.symm.trans (by rw [← sites]; exact right)
  · rw [forward]
    exact reverse

end GroupOptimization.DeltaModularIP.Shared.Partners

/-! # Samples marked with a site, a bit and a link -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

structure Mark (h k : ℕ) where
  world : Frame h k
  i : ℤ
  bit : Bool
  j : ℤ
  rowOk : 0 ≤ i ∧ i ≤ world.n
  colOk : 0 ≤ j ∧ j < world.n

def apart (x y : Mark h k) :=
  x.world = y.world ∧ (x.bit = y.bit → x.i ≠ y.i ∧ x.j ≠ y.j)

end GroupOptimization.DeltaModularIP.Shared.Partners

end

/-! # Making both marked positions into roles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem marked :
    ∀ {h k : ℕ} (p : Mark h k × Mark h k → Prop),
      many (fun z ↦ apart z.1 z.2 ∧ p z) →
      ∃ (A : Study (Mark h k) h k) (i c : Role A) (b : Bool),
        A.world = Mark.world ∧ i.idx = Mark.i ∧ c.idx = Mark.j ∧
        (∀ᶠ x : Mark h k in A.G.one, Mark.bit x = b) ∧ ∀ᶠ z in A.G.pair, p z := by
  intro h k p large
  obtain ⟨G,pair⟩ := Sample.realize large
  let A : Study (Mark h k) h k := ⟨G,Mark.world,pair.mono fun _ h ↦ h.1.1⟩
  obtain ⟨b,hb⟩ := stable G.one (Mark.bit (h := h) (k := k))
  have off := (pair.and (both G hb)).mono fun _ h ↦ h.1.1.2 (h.2.1.trans h.2.2.symm)
  obtain ⟨i,ei⟩ := moving A Mark.i (off.mono fun _ h ↦ h.1)
    (Eventually.of_forall fun x ↦ x.rowOk)
  obtain ⟨c,ec⟩ := moving A Mark.j (off.mono fun _ h ↦ h.2)
    (Eventually.of_forall fun x ↦ ⟨x.colOk.1,x.colOk.2.le⟩)
  exact ⟨A,i,c,b,rfl,ei,ec,hb,pair.mono fun _ h ↦ h.2⟩

end GroupOptimization.DeltaModularIP.Shared.Partners

end

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Finset
open scoped Classical

private theorem extendPairs {I : Type} (f : I → I) (D : Finset I) (even : Even D.card) :
    ∃ g : I → I, ∀ i ∈ D, g i ∈ D ∧ g (g i) = i ∧ g i ≠ i ∧
      (f i ∈ D → f i ≠ i → f (f i) = i → g i = f i) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | live
    · exact ⟨id, by simp⟩
    have pos := card_pos.mpr live
    obtain ⟨m, size⟩ := even
    have pair : ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧
        ((f a = b ∧ f b = a) ∨ ¬∃ i ∈ D, f i ∈ D ∧ f i ≠ i ∧ f (f i) = i) := by
      by_cases found : ∃ i ∈ D, f i ∈ D ∧ f i ≠ i ∧ f (f i) = i
      · obtain ⟨a, ha, hb, ne, fix⟩ := found
        exact ⟨a, ha, f a, hb, ne.symm, .inl ⟨rfl, fix⟩⟩
      obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
      exact ⟨a, ha, b, hb, ne, .inr found⟩
    obtain ⟨a, ha, b, hb, ne, chosen⟩ := pair
    let E := (D.erase a).erase b
    have num : E.card = D.card - 2 := by
      unfold E
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, hb⟩),
        card_erase_of_mem ha]
      omega
    have sub : E ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    have strict : E ⊂ D := ⟨sub, fun sup ↦ by have := card_le_card sup; omega⟩
    obtain ⟨g, good⟩ := ih E strict ⟨m-1, by omega⟩
    let h (i : I) := if i = a then b else if i = b then a else g i
    have left : h a = b := ite_eq_left rfl
    have right : h b = a := by simp [h, ne.symm]
    have rest (i) (hi : i ∈ E) : h i = g i := by
      obtain ⟨ib, tmp⟩ := mem_erase.mp hi
      simp [h, ib, (mem_erase.mp tmp).1]
    refine ⟨h, ?_⟩
    intro i hi
    by_cases ia : i = a
    · subst i
      rw [left, right]
      refine ⟨hb, rfl, ne.symm, fun mem diff twice ↦ ?_⟩
      exact (chosen.resolve_right (fun no ↦ no ⟨a, ha, mem, diff, twice⟩)).1.symm
    by_cases ib : i = b
    · subst i
      rw [right, left]
      refine ⟨ha, rfl, ne, fun mem diff twice ↦ ?_⟩
      exact (chosen.resolve_right (fun no ↦ no ⟨b, hb, mem, diff, twice⟩)).2.symm
    have inside : i ∈ E := mem_erase.mpr ⟨ib, mem_erase.mpr ⟨ia, hi⟩⟩
    obtain ⟨keep, twice, diff, agree⟩ := good i inside
    rw [rest i inside, rest _ keep]
    refine ⟨sub keep, twice, diff, ?_⟩
    intro mem distinct back
    obtain ⟨fa, fb⟩ := chosen.resolve_right (fun no ↦ no ⟨i, hi, mem, distinct, back⟩)
    have xa : f i ≠ a := fun eq ↦ ib (back.symm.trans ((congrArg f eq).trans fa))
    have xb : f i ≠ b := fun eq ↦ ia (back.symm.trans ((congrArg f eq).trans fb))
    exact agree (mem_erase.mpr ⟨xb, mem_erase.mpr ⟨xa, mem⟩⟩) distinct back

theorem completion :
    open Function Filter in
    open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {I : Type} [Fintype I] (f : I → I), Even (Fintype.card I) →
      ∃ g : I → I, Involutive g ∧ (∀ i, g i ≠ i) ∧
        ∀ i, f i ≠ i → f (f i) = i → g i = f i := by
  intro I _ f even
  obtain ⟨g, good⟩ := extendPairs f univ (by rwa [card_univ])
  exact ⟨g, fun i ↦ (good i (mem_univ _)).2.1, fun i ↦ (good i (mem_univ _)).2.2.1,
    fun i ↦ (good i (mem_univ _)).2.2.2 (mem_univ _)⟩

end GroupOptimization.DeltaModularIP.Shared.Partners

/-! # Sampling an unbounded family of broken adjacencies -/

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Sample Roles Mates Filter
open scoped Classical

theorem manyBreaksOf (mk : (
    open Finset Function in
    open Relations Border Timed PairDual Signal GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (p : Mark h k × Mark h k → Prop),
      many (fun z ↦ apart z.1 z.2 ∧ p z) →
      ∃ (A : Study (Mark h k) h k) (i c : Role A) (b : Bool),
        A.world = Mark.world ∧ i.idx = Mark.i ∧ c.idx = Mark.j ∧
        (∀ᶠ x : Mark h k in A.G.one, Mark.bit x = b) ∧ ∀ᶠ z in A.G.pair, p z)) :
    open Finset Function in
    open Relations Border Timed PairDual Signal GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (M : Family h k), (∀ d, ∃ F, d < (breaks (M F)).ncard) →
      ∃ (X : Type) (A : Study X h k) (i : Role A) (b : Bool),
        ∀ᶠ x in A.G.one, ¬keeps M (A.world x) (i.idx x) b := by
  intro h k M large
  let bad (x : Mark h k) := ¬ keeps M x.world x.i x.bit
  have supply : many (fun z : Mark h k × Mark h k ↦ apart z.1 z.2 ∧ bad z.1) := by
    intro d
    obtain ⟨F, big⟩ := large d
    let B := breaks (M F)
    have card : d ≤ Fintype.card B := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact big.le
    let e : Fin d → B := fun i ↦ (Fintype.equivFin B).symm (Fin.castLE card i)
    have inj : Function.Injective e := fun _ _ eq ↦
      Fin.ext (congrArg (@Fin.val (Fintype.card B)) ((Fintype.equivFin B).symm.injective eq))
    let f (a : Fin d) : Mark h k :=
      ⟨F, (e a).val.1.val, (e a).val.2, (e a).val.1.val,
        by have := (e a).val.1.isLt; omega, by have := (e a).val.1.isLt; omega⟩
    refine ⟨f, ?_⟩
    intro a b ab
    constructor
    · refine ⟨rfl, fun same ↦ ?_⟩
      have ne : ((e a).val.1.val : ℤ) ≠ (e b).val.1.val := fun eq ↦
        ab.ne (inj (Subtype.ext (Prod.ext (Fin.ext (Int.ofNat_inj.mp eq)) same)))
      exact ⟨ne,ne⟩
    · let j := (e a).val.1
      have bound : j.val < F.n := j.isLt
      have left : site F (j.val : ℤ) = j.castSucc := by
        exact Fin.ext (Int.ofNat_inj.mp (site_val F j.val (by omega) (by omega)))
      have right : site F ((j.val : ℤ) + 1) = j.succ := by
        have := site_val F ((j.val : ℤ) + 1) (by omega) (by omega)
        apply Fin.ext
        rw [Fin.val_succ]
        omega
      change ¬keeps M F j.val (e a).val.2
      rw [keeps, left, right]
      exact (e a).property
  obtain ⟨A,i,_,b,world,idx,_,bit,fail⟩ := mk (fun z ↦ bad z.1) supply
  have miss : ∀ᶠ x in A.G.one, bad x := (Sample.project A.G bad).1.mpr fail
  refine ⟨Mark h k, A, i, b, ?_⟩
  filter_upwards [bit,miss] with x hx hbad
  rw [world,idx,← hx]
  exact hbad

end GroupOptimization.DeltaModularIP.Shared.Partners

/-! # Witnesses for unboundedly many paired differences -/

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Sample Roles PairDual

theorem manyDifferencesOf (mk : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (p : Mark h k × Mark h k → Prop),
      many (fun z ↦ apart z.1 z.2 ∧ p z) →
      ∃ (A : Study (Mark h k) h k) (i c : Role A) (b : Bool),
        A.world = Mark.world ∧ i.idx = Mark.i ∧ c.idx = Mark.j ∧
        (∀ᶠ x : Mark h k in A.G.one, Mark.bit x = b) ∧ ∀ᶠ z in A.G.pair, p z)) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (M : Family h k), (∀ d, ∃ F, d < (differences F.data (M F)).ncard) →
      ∃ (X : Type) (A : Study X h k) (i : Role A) (b : Bool) (c : Role A),
        ∀ᶠ z : X × X in A.G.pair, diff M (A.world z.1) (i.idx z.1) b (c.idx z.1) ≠
          diff M (A.world z.2) (i.idx z.2) b (c.idx z.1) := by
  intro h k M large
  let p := fun z : Mark h k × Mark h k ↦
    diff M z.1.world z.1.i z.1.bit z.1.j ≠ diff M z.2.world z.2.i z.2.bit z.1.j
  have rich : many (fun z ↦ apart z.1 z.2 ∧ p z) := by
    intro n
    obtain ⟨F, big⟩ := large (2^n)
    let D := fun r ↦ row F.data r + row F.data ((M F).mate r)
    obtain ⟨f, g, rows, cols, sep⟩ := distinguish D n big.le
    let mark : Fin n → Mark h k := fun i ↦
      ⟨F, (f i).1.val, (f i).2, (g i).val, by omega, by omega⟩
    refine ⟨mark, ?_⟩
    intro i j lt
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro bit
      constructor
      · intro eq
        apply lt.ne
        apply rows
        apply congrArg D
        exact Prod.ext (Fin.ext (Int.ofNat_inj.mp eq)) bit
      · intro eq
        exact lt.ne (cols (Fin.ext (Int.ofNat_inj.mp eq)))
    · have pos (l : Fin n) : site F ((f l).1.val : ℤ) = (f l).1 := by
        apply Fin.ext
        exact Int.ofNat_inj.mp (site_val F _ (by omega) (by omega))
      have col : link F ((g i).val : ℤ) = g i := by
        apply Fin.ext
        exact Int.ofNat_inj.mp (link_val F _ (by omega) (by omega))
      simp only [p, mark, diff, pos, col, Prod.mk.eta]
      exact sep i j lt
  obtain ⟨A, i, c, b, world, idx, col, bit, pairs⟩ := mk p rich
  refine ⟨Mark h k, A, i, b, c, ?_⟩
  filter_upwards [both A.G bit, pairs] with z bits different
  rw [world, idx, col]
  unfold p at different
  rw [bits.1, bits.2] at different
  exact different

end GroupOptimization.DeltaModularIP.Shared.Partners

/-! # A pair of neighboring sites retains neighboring partners -/

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Filter Roles

theorem stays :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample PairDual Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (M : Family h k), faithful (applyMate M) → regular h k →
      ∀ {X : Type} (A : Study X h k) (i : Role A) (b : Bool),
        ∀ᶠ x in A.G.one, keeps M (A.world x) (i.idx x) b := by
  intro h k M faithfulM regularM X A i b
  obtain ⟨P,obs⟩ := obtainModel A
  have loc := regularM obs
  obtain ⟨d,side⟩ : ∃ d : Bool, face P i (!d) = b := by
    by_cases eq : first P i = b
    · exact ⟨true,eq⟩
    exact ⟨false,by cases h : first P i <;> cases b <;> simp [face,h] at eq ⊢⟩
  obtain ⟨j,adj,hit⟩ := faithfulM obs loc i d
  obtain ⟨r,step,next⟩ : ∃ r : ℤ, (r = -1 ∨ r = 1) ∧
      consecutive P d (shift i 1) (shift j r) := by
    rcases Roles.adjacent obs loc d i j adj with left | right
    · exact ⟨-1,.inl rfl,left⟩
    exact ⟨1,.inr rfl,right⟩
  have other := exactPartner _ faithfulM obs loc _ _ d next
  have stable (u : Role A) (s : ℤ) (e : Bool) : face P (shift u s) e = face P u e := by
    have bit := (nearFacts obs u _ (equivalences.2.2.2 u s)).2.2.1
    simp only [face,bit]
  rw [stable,stable,side] at other
  rw [side] at hit
  filter_upwards [hit, other, j.room 0, (shift j r).room 0] with x left right room room'
  have here := site_val (A.world x) (j.idx x) room.1.le (by omega)
  have there := site_val (A.world x) ((shift j r).idx x) room'.1.le (by omega)
  simp only [shift, applyMate] at left right there
  rw [keeps, left, right]
  refine ⟨rfl, ?_⟩
  simp only
  omega

end GroupOptimization.DeltaModularIP.Shared.Partners

/-! # Repetition of paired readings across samples -/

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Sample Roles

theorem repeats :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed PairDual Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (M : Family h k), faithful (applyMate M) → regular h k →
      ∀ {X : Type} (A : Study X h k) (i : Role A) (b : Bool) (c : Role A),
        ∀ᶠ z : X × X in A.G.pair, diff M (A.world z.1) (i.idx z.1) b (c.idx z.1) =
          diff M (A.world z.2) (i.idx z.2) b (c.idx z.1) := by
  intro h k M good reg X A i b c
  obtain ⟨P, obs⟩ := obtainModel A
  have loc := reg obs
  have dir : ∃ d : Bool, face P i (!d) = b := by
    by_cases e : first P i = b
    · exact ⟨true, e⟩
    · exact ⟨false, by cases f : first P i <;> cases b <;> simp_all [face]⟩
  obtain ⟨d, rfl⟩ := dir
  obtain ⟨j, adj, mate⟩ := good obs loc i d
  have eq := cancel obs loc d i j adj c
  unfold observes at obs
  filter_upwards [both A.G mate, both A.G (obs.diag i c (face P i (!d))),
    both A.G (obs.diag j c (face P j d)), obs.below i c (face P i (!d)),
    obs.below j c (face P j d)] with z matchings a b u v
  unfold diff
  unfold applyMate at matchings
  rw [matchings.1, matchings.2]
  exact ((congrArg₂ (· + ·) a.1 b.1).trans eq).trans (congrArg₂ (· + ·) u v).symm

end GroupOptimization.DeltaModularIP.Shared.Partners

/-! # No persistent error can occur in arbitrarily large numbers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem manyBreaks :
    ∀ {h k : ℕ} (M : Family h k), (∀ d, ∃ F, d < (breaks (M F)).ncard) →
      ∃ (X : Type) (A : Study X h k) (i : Role A) (b : Bool),
        ∀ᶠ x in A.G.one, ¬keeps M (A.world x) (i.idx x) b := manyBreaksOf marked

theorem manyDifferences :
    ∀ {h k : ℕ} (M : Family h k), (∀ d, ∃ F, d < (differences F.data (M F)).ncard) →
      ∃ (X : Type) (A : Study X h k) (i : Role A) (b : Bool) (c : Role A),
        ∀ᶠ z : X × X in A.G.pair, diff M (A.world z.1) (i.idx z.1) b (c.idx z.1) ≠
          diff M (A.world z.2) (i.idx z.2) b (c.idx z.1) := manyDifferencesOf marked

theorem repair :
    ∀ {h k : ℕ} (f : Rule h k), faithful f → ∃ M : Family h k, faithful (applyMate M) := repairOf completion

theorem commonBounds :
    ∀ {h k : ℕ} (M : Family h k), faithful (applyMate M) →
      (∀ {X : Type} {A : Study X h k} {P : Model A}, observes A P → Local (outer P)) →
      ∃ d : ℕ, ∀ F, (breaks (M F)).ncard ≤ d ∧ (differences F.data (M F)).ncard ≤ d := by
  intro h k M f good
  have one : ∃ d, ∀ F, (breaks (M F)).ncard ≤ d := by
    by_contra! big
    obtain ⟨X,A,i,b,bad⟩ := manyBreaks M big
    obtain ⟨_,no,yes⟩ := (bad.and (stays M f good A i b)).exists
    exact no yes
  have two : ∃ d, ∀ F, (differences F.data (M F)).ncard ≤ d := by
    by_contra! big
    obtain ⟨X,A,i,b,c,bad⟩ := manyDifferences M big
    obtain ⟨_,no,yes⟩ := (bad.and (repeats M f good A i b c)).exists
    exact no yes
  obtain ⟨a,u⟩ := one
  obtain ⟨b,v⟩ := two
  exact ⟨max a b,fun F ↦ ⟨(u F).trans (le_max_left _ _),(v F).trans (le_max_right _ _)⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Partners

end
