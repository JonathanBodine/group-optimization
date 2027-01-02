import GroupOptimization.DeltaModularIP.Shared.Cross.Pattern
import GroupOptimization.DeltaModularIP.Shared.Roles.Study

/-! # The spatial line and the line of cross jumps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

@[simp] theorem shift_zero (i : Role A) : shift i 0 = i := by
  have e : (fun x ↦ i.idx x + 0) = i.idx := funext fun _ ↦ add_zero _
  exact (Role.mk.injEq _ _ _ _ _ _).mpr e

theorem shift_add (i : Role A) (a b : ℤ) : shift (shift i a) b = shift i (a+b) := by
  exact (Role.mk.injEq _ _ _ _ _ _).mpr (funext fun _ ↦ add_assoc _ _ _)

theorem sampled {P : Model A} (obs : observes A P) :
    admissible (outer P) ∧ ordered P := by
  have c : consistent P := observationConsistency obs
  exact ⟨outerAdmissible P c,order P c⟩

theorem shiftedOf (ls : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      (∀ i j, spatial P i j ↔ same i j ∨ same i (shift j 1)) ∧
      ∀ i, line P.inner (shift i) (shift i))) :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      (∀ i, line (outer P) (shift i) (shift i)) ∧ whole (outer P) ∧ whole (reversed (outer P)) := by
  intro X h k A P obs
  have good (i : Role A) : line (outer P) (shift i) (shift i) :=
    induced P (sampled obs).2 _ _ ((ls obs).2 i)
  refine ⟨good,fun i ↦ ⟨_,_,good i,0,shift_zero _⟩,?_⟩
  intro i
  exact ⟨_,_,reverseLine _ _ _ (good i),-1,by simp⟩

end GroupOptimization.DeltaModularIP.Shared.Roles

end

/-! # Sampling the interiors of arbitrarily long paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem obtainModel :
    ∀ {X : Type} {h k : ℕ} (A : Study X h k), ∃ P, observes A P := by
  intro X h k A
  exact Cross.extract A.G (fun x ↦ extend (A.world x)) Role.idx Role.idx
    (Eventually.of_forall fun x ↦ (extended (A.world x)).1)
    (A.common.mono fun _ e ↦ congrArg extend e) (distant A)

theorem lines :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      (∀ i j, spatial P i j ↔ same i j ∨ same i (shift j 1)) ∧
      ∀ i, line P.inner (shift i) (shift i) := linesOf extended

theorem shifted :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      (∀ i, line (outer P) (shift i) (shift i)) ∧ whole (outer P) ∧ whole (reversed (outer P)) := shiftedOf lines

end GroupOptimization.DeltaModularIP.Shared.Roles

end

/-! # Moving coordinates and invariance under translation -/

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Filter Sample GroupOptimization.DeltaModularIP.Shared.Cross

theorem equivalences :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k},
      Equivalence (same (A := A)) ∧ Equivalence (near (A := A)) ∧
      (∀ i j : Role A, same i j → near i j) ∧ ∀ i : Role A, ∀ d, near i (shift i d) := by
  intro X h k A
  have eqv : Equivalence (same (A := A)) := by
    refine ⟨fun _ ↦ Eventually.of_forall fun _ ↦ rfl, ?_, ?_⟩
    · exact fun h ↦ h.mono fun _ e ↦ e.symm
    · exact fun h g ↦ (h.and g).mono fun _ e ↦ e.1.trans e.2
  have incl (i j : Role A) (hij : same i j) : near i j :=
    ⟨0, by rwa [shift_zero]⟩
  refine ⟨eqv, ⟨fun i ↦ incl i i (eqv.refl i), ?_, ?_⟩, incl, ?_⟩
  · rintro i j ⟨d, hd⟩
    refine ⟨-d, hd.mono ?_⟩
    intro x hx
    simp only [shift] at hx ⊢
    omega
  · rintro i j l ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨e+d, (hd.and he).mono ?_⟩
    intro x hx
    simp only [shift] at hx ⊢
    omega
  · exact fun i d ↦ ⟨-d, by rw [shift_add, add_neg_cancel, shift_zero]; exact eqv.refl i⟩

theorem moving :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} (A : Study X h k) (f : X → ℤ), moves A.G f →
      (∀ᶠ x in A.G.one, 0 ≤ f x ∧ f x ≤ ((A.world x).n : ℤ)) →
      ∃ i : Role A, i.idx = f := by
  intro X h k A f move bound
  have fixed : Sample.fixed A.G (fun x ↦ ((A.world x).n : ℤ)) :=
    A.common.mono fun _ eq ↦ congrArg (fun F : Frame h k ↦ (F.n : ℤ)) eq
  exact ⟨⟨f, move, interior A.G f _ move fixed bound⟩, rfl⟩

theorem translateOf (nr : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j, near i j →
        tied P (.inl i) (.inl j) ∧ tied P (.inl i) (.inr j) ∧
        first P i = first P j ∧ (aligned P i j → same i j))) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j u v, near i u → near j v →
        ((precedes P i j ↔ precedes P u v) ∧ first P i = first P u ∧ first P j = first P v) := by
  intro X h k A P obs i j u v hi hj
  obtain ⟨iu, _, fi, _⟩ := nr obs i u hi
  obtain ⟨jv, _, fj, _⟩ := nr obs j v hj
  obtain ⟨_, _, pre, post, _⟩ := beforeLaws P (sampled obs).2
  refine ⟨⟨?_, ?_⟩, fi, fj⟩
  · exact fun ij ↦ pre _ _ _ iu.2 (post _ _ _ ij jv.1)
  · exact fun uv ↦ pre _ _ _ iu.1 (post _ _ _ uv jv.2)

end GroupOptimization.DeltaModularIP.Shared.Roles

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Timed GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

theorem classifyOf (hit : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j, (hits P i j ↔ (outer P).jump i j = 1) ∧
        (near i j → (hits P i j ↔ spatial P i j)))) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) →
      ∀ i j, (aligned P i j ↔ hits P i (shift j (-1)) ∧ hits P i j) ∧
        (hits P i j ↔ aligned P i j ∨ aligned P i (shift j 1)) := by
  intro X h k A P obs loc i j
  obtain ⟨lines, cols, rows⟩ := shifted obs
  have span (t : ℤ) : aligned P i (shift j t) ↔ covers (outer P) (shift j) i t := by
    constructor
    · intro eq
      unfold covers
      rw [show (outer P).jump i = (outer P).jump (shift j t) from eq]
      exact ⟨(lines j t _).mpr (.inr (by omega)), (lines j t t).mpr (.inl rfl)⟩
    · intro covered
      exact funext fun c ↦ twins _ loc _ _ (lines j) i t covered c (cols c)
  have left : aligned P i j ↔ (outer P).jump i (shift j (-1)) = 1 ∧
      (outer P).jump i j = 1 := by
    simpa [covers] using span 0
  have right : aligned P i (shift j 1) ↔ (outer P).jump i j = 1 ∧
      (outer P).jump i (shift j 1) = 1 := by
    simpa [covers] using span 1
  rw [(hit obs i _).1, (hit obs i j).1]
  refine ⟨left, ?_⟩
  constructor
  · intro contact
    have rev : Local (reversed (outer P)) := ⟨loc.across, loc.bound, loc.back, loc.test⟩
    have more := second _ rev _ _ (reverseLine _ _ _ (lines j)) i (rows i) 0
      (show (outer P).jump i (shift j 0) = 1 by rwa [shift_zero])
    change (outer P).jump i (shift j (0-1)) = 1 ∨ (outer P).jump i (shift j (0+1)) = 1 at more
    simp only [zero_sub, zero_add] at more
    exact more.imp (fun prev ↦ left.mpr ⟨prev, contact⟩) (fun next ↦ right.mpr ⟨contact, next⟩)
  · exact fun side ↦ side.elim (fun eq ↦ (left.mp eq).2) (fun eq ↦ (right.mp eq).1)

theorem propagate :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ i j, aligned P i j →
        aligned P (shift i 1) (shift j (-1)) ∨ aligned P (shift i 1) (shift j 1) := by
  intro X h k A P obs loc i j same
  obtain ⟨lines, cols, rows⟩ := shifted obs
  have eq : (outer P).jump (shift i 0) = (outer P).jump (shift j 0) := by
    rw [shift_zero, shift_zero]
    exact same
  simpa only [aligned, zero_add, zero_sub] using
    neighbors _ loc cols rows _ _ _ _ (lines i) (lines j) 0 0 eq

end GroupOptimization.DeltaModularIP.Shared.Roles

/-! # Reachability and orientation for roles at a fixed displacement -/

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open GroupOptimization.DeltaModularIP.Shared.Cross

theorem nearFacts :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j, near i j →
        tied P (.inl i) (.inl j) ∧ tied P (.inl i) (.inr j) ∧
        first P i = first P j ∧ (aligned P i j → same i j) := by
  rintro X h k A P obs i j ⟨d, eq⟩
  have ord : ordered P := (sampled obs).2
  obtain ⟨inc, paths⟩ := lines obs
  have path := paths j
  have diag (u : Role A) : spatial P u u :=
    (inc u u).mpr (.inl (Filter.Eventually.of_forall fun _ ↦ rfl))
  have edge := (inc i (shift j d)).mpr (.inl eq)
  have link := (links P ord i _).1 edge
  have endLink := (links P ord j _).1 (diag j)
  have back := (lineWalk P ord _ _ path 0 d).2
  rw [shift_zero] at back
  have rows : tied P (.inl i) (.inl j) :=
    ⟨link.1.trans back.2, back.1.trans link.2⟩
  refine ⟨rows, ⟨rows.1.trans endLink.1, endLink.2.trans rows.2⟩, ?_, ?_⟩
  · obtain ⟨row, col⟩ := orientation P ord
    obtain ⟨b, orient⟩ := firstAlong P ord _ _ path
    have base := orient 0 0 (.inl rfl)
    rw [shift_zero] at base
    exact (row _ _ _ (diag i) edge).trans ((col _ _ _ edge (diag _)).trans
      ((orient d d (.inl rfl)).trans base.symm))
  · intro align
    have change := (smallChange obs i _ eq).1
    have jumps : (outer P).jump (shift j d) = (outer P).jump (shift j 0) := by
      rw [shift_zero, ← show (outer P).jump i = (outer P).jump j from align]
      funext c
      simp only [outer, Pi.add_apply, (change c).1, (change c).2.1]
    have inducedLine := (shifted obs).1 j
    have left := (inducedLine d d).mpr (.inl rfl)
    have right := (inducedLine 0 0).mpr (.inl rfl)
    rw [jumps, inducedLine] at left
    rw [← jumps, inducedLine] at right
    have zero : d = 0 := by omega
    rwa [zero, shift_zero] at eq

end GroupOptimization.DeltaModularIP.Shared.Roles

/-! # The local test for a cross jump -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem hit :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j, (hits P i j ↔ (outer P).jump i j = 1) ∧
        (near i j → (hits P i j ↔ spatial P i j)) := by
  intro X h k A P obs i j
  have jump (u v) : hits P u v ↔ (outer P).jump u v = 1 :=
    (by decide : ∀ a b : ZMod 2, a ≠ b ↔ a + b = 1) _ _
  refine ⟨jump _ _,?_⟩
  rintro ⟨d,e⟩
  have eq := (smallChange obs i _ e).1 j
  have right := (shifted obs).1 j d 0
  have left := (lines obs).2 j d 0
  rw [shift_zero,← jump,hits,← eq.1,← eq.2.1] at right
  rw [shift_zero] at left
  have base := eq.2.2 false
  have both := eq.2.2 true
  simp only [reading,Bool.false_eq_true,ite_false,ite_true] at base both
  rw [base] at both
  rw [← add_left_cancel both] at left
  exact right.trans left.symm

end GroupOptimization.DeltaModularIP.Shared.Roles

end

/-! # Order and alignment of the lines through sampled positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

theorem classify :
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) →
      ∀ i j, (aligned P i j ↔ hits P i (shift j (-1)) ∧ hits P i j) ∧
        (hits P i j ↔ aligned P i j ∨ aligned P i (shift j 1)) := classifyOf hit

theorem translate :
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j u v, near i u → near j v →
        ((precedes P i j ↔ precedes P u v) ∧ first P i = first P u ∧ first P j = first P v) := translateOf nearFacts

end GroupOptimization.DeltaModularIP.Shared.Roles

end

/-! # Cancellation of the two jumps at consecutive positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k} {P : Model A}

private theorem middle (ord : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ b, (∀ i j, toward P b i j ↔ toward P (!b) j i) ∧
        (∀ i, ¬toward P b i i) ∧ (∀ i j k, toward P b i j → toward P b j k → toward P b i k) ∧
        ∀ i j u v, near i u → near j v → (toward P b i j ↔ toward P b u v))) (dir : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j, aligned P i j → same i j ∨ precedes P i j ∨ precedes P j i)) (obs : observes A P)
    {b : Bool} {i j c : Role A} (pair : consecutive P b i j)
    (w : Role A) (aw : aligned P i w) (close : near w c) :
    (toward P b i c ∧ (near j c ∨ toward P b j c)) ∨
      ((near i c ∨ toward P (!b) i c) ∧ toward P (!b) j c) := by
  obtain ⟨_,nr,small,_⟩ := equivalences (A := A)
  have transfer (d : Bool) (u : Role A) : toward P d u w → toward P d u c :=
    ((ord obs d).2.2.2 u w u c (nr.refl _) close).mp
  have split (u : Role A) (hu : aligned P u w) :
      same u w ∨ toward P b u w ∨ toward P (!b) u w := by
    have h := dir obs u w hu
    cases b
    · exact h
    exact h.imp_right Or.symm
  by_cases lt : toward P b i w
  · refine Or.inl ⟨transfer _ _ lt,?_⟩
    rcases split j (Eq.trans (Eq.symm pair.1) aw) with eq|later|earlier
    · exact Or.inl (nr.trans (small _ _ eq) close)
    · exact Or.inr (transfer _ _ later)
    exact (pair.2.2 w aw lt (((ord obs b).1 w j).mpr earlier)).elim
  right
  have rev := ((ord obs b).1 i j).mp pair.2.1
  rcases split i aw with eq|earlier|later
  · have ne := nr.trans (small _ _ eq) close
    exact ⟨Or.inl ne,((ord obs (!b)).2.2.2 j i j c (nr.refl _) ne).mp rev⟩
  · exact (lt earlier).elim
  exact ⟨Or.inr (transfer _ _ later),
    transfer _ _ ((ord obs (!b)).2.2.1 j i w rev later)⟩

theorem cancelOf (ord : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ b, (∀ i j, toward P b i j ↔ toward P (!b) j i) ∧
        (∀ i, ¬toward P b i i) ∧ (∀ i j k, toward P b i j → toward P b j k → toward P b i k) ∧
        ∀ i j u v, near i u → near j v → (toward P b i j ↔ toward P b u v))) (dir : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j, aligned P i j → same i j ∨ precedes P i j ∨ precedes P j i)) (rd : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i c, (¬hits P i c → ∀ a b, reading P.inner i c a = seen P i c b) ∧
        (spatial P i c → ∀ b, reading P.inner i c (face P i b) = seen P i c b) ∧
        (hits P i c → ∀ b, toward P b i c → ∀ a, reading P.inner i c a = seen P i c b))) :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ b i j, consecutive P b i j → ∀ c,
      reading P.inner i c (face P i (!b)) + reading P.inner j c (face P j b) =
        P.lower i c + P.lower j c := by
  intro X h k A P obs loc b i j pair c
  have eq : (outer P).jump i c = (outer P).jump j c := congrFun pair.1 c
  have sameHit : hits P i c ↔ hits P j c := by rw [(hit obs _ _).1,(hit obs _ _).1,eq]
  have result (d : Bool) : seen P i c d + seen P j c d = P.lower i c + P.lower j c := by
    cases d
    · exact (by decide : ∀ x y z t : ZMod 2, x+y = z+t → x+z = y+t) _ _ _ _ eq
    rfl
  by_cases hc : hits P i c
  · have h' := sameHit.mp hc
    have point (u : Role A) (d : Bool) (h : hits P u c) (p : near u c ∨ toward P d u c) :
        reading P.inner u c (face P u d) = seen P u c d :=
      p.elim (fun n ↦ (rd obs u c).2.1 (((hit obs u c).2 n).mp h) d)
        (fun a ↦ (rd obs u c).2.2 h d a _)
    obtain ⟨w,al,ne⟩ : ∃ w, aligned P i w ∧ near w c := by
      rcases ((classify obs loc i c).2.mp hc) with a|a
      · exact ⟨c,a,equivalences.2.1.refl _⟩
      exact ⟨_,a,equivalences.2.1.symm (equivalences.2.2.2 c 1)⟩
    rcases middle ord dir obs pair w al ne with ⟨earlier,late⟩|⟨early,later⟩
    · rw [(rd obs _ _).2.2 hc b earlier,point _ _ h' late,result]
    rw [point _ _ hc early,(rd obs _ _).2.2 h' _ later,result]
  rw [(rd obs i c).1 hc _ true,(rd obs j c).1 (mt sameHit.mpr hc) _ true,result]

end GroupOptimization.DeltaModularIP.Shared.Roles

end

/-! # Strict orders and consecutive aligned roles -/

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open GroupOptimization.DeltaModularIP.Shared.Cross

theorem sideOrder :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ b, (∀ i j, toward P b i j ↔ toward P (!b) j i) ∧
        (∀ i, ¬toward P b i i) ∧ (∀ i j k, toward P b i j → toward P b j k → toward P b i k) ∧
        ∀ i j u v, near i u → near j v → (toward P b i j ↔ toward P b u v) := by
  intro X h k A P obs b
  obtain ⟨irr, _, _, _, chain⟩ := beforeLaws P (sampled obs).2
  refine ⟨fun i j ↦ by cases b <;> rfl, ?_, ?_, ?_⟩
  · intro i
    cases b <;> exact irr (.inl i)
  · intro i j k ij jk
    cases b
    · exact chain _ _ _ ij jk
    · exact chain _ _ _ jk ij
  · intro i j u v iu jv
    cases b
    · exact (translate obs i j u v iu jv).1
    · exact (translate obs j i v u jv iu).1

theorem directions :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j, aligned P i j → same i j ∨ precedes P i j ∨ precedes P j i := by
  intro X h k A P obs i j eq
  have self : same j j := Filter.Eventually.of_forall fun _ ↦ rfl
  have diag : spatial P j j := ((lines obs).1 j j).mpr (.inl self)
  have nearSelf : near j j := ⟨0, by rwa [shift_zero]⟩
  by_cases sp : spatial P i j
  · have nearIJ : near i j := by
      rcases ((lines obs).1 i j).mp sp with e | e
      · exact ⟨0, by rwa [shift_zero]⟩
      · exact ⟨1, e⟩
    exact .inl ((nearFacts obs i j nearIJ).2.2.2 eq)
  have ord : ordered P := (sampled obs).2
  have seen : hits P i j := by
    rw [(hit obs i j).1, show (outer P).jump i = (outer P).jump j from eq]
    exact (hit obs j j).1.mp ((hit obs j j).2 nearSelf |>.mpr diag)
  have tie := (nearFacts obs j j nearSelf).2.1
  obtain ⟨_, _, pre, post, _⟩ := beforeLaws P ord
  right
  rcases (links P ord i j).2 sp seen with e | e
  · exact .inl (post _ _ _ e.2 tie.2)
  · exact .inr (pre _ _ _ tie.1 e.2)

theorem nearest :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ b i j, consecutive P b i j → consecutive P (!b) j i ∧
        ∀ u, consecutive P b i u → same j u := by
  rintro X h k A P obs b i j ⟨ij, dir, gap⟩
  have flip := (sideOrder obs b).1
  unfold aligned at ij
  constructor
  · refine ⟨ij.symm, (flip i j).mp dir, ?_⟩
    intro u ju rev back
    exact gap u (ij.trans ju) ((flip i u).mpr back) ((flip u j).mpr rev)
  · rintro u ⟨iu, next, noMid⟩
    have choice : same j u ∨ toward P b j u ∨ toward P b u j := by
      have cmp := directions obs j u (ij.symm.trans iu)
      cases b
      · exact cmp
      · exact cmp.imp_right Or.symm
    rcases choice with same | after | prior
    · exact same
    · exact (noMid j ij dir after).elim
    · exact (gap u iu next prior).elim

end GroupOptimization.DeltaModularIP.Shared.Roles

/-! # Reading an incidence from the side prescribed by the order -/

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Timed GroupOptimization.DeltaModularIP.Shared.Cross

theorem readings :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i c, (¬hits P i c → ∀ a b, reading P.inner i c a = seen P i c b) ∧
        (spatial P i c → ∀ b, reading P.inner i c (face P i b) = seen P i c b) ∧
        (hits P i c → ∀ b, toward P b i c → ∀ a, reading P.inner i c a = seen P i c b) := by
  intro X h k A P obs i c
  have ord : ordered P := (sampled obs).2
  have diag (j : Role A) : spatial P j j :=
    ((lines obs).1 j j).mpr (.inl (equivalences.1.refl j))
  obtain ⟨choices, rule⟩ := Cross.read P ord i c
  refine ⟨?_, ?_, ?_⟩
  · intro off a b
    have eq : P.upper i c = P.lower i c := not_ne_iff.mp off
    rcases choices a with left | right
    · simp [seen, left, eq]
    · simp [seen, right, eq]
  · intro live b
    have same := (orientation P ord).1 i i c (diag i) live
    rw [(rule live).2]
    cases b <;> simp [face, first, seen, same]
  · intro _ b dir a
    obtain ⟨irrefl, _, pre, post, _⟩ := beforeLaws P ord
    have endLink := (links P ord c c).1 (diag c)
    -- A reading from the opposite side would allow a step closing a strict cycle.
    by_contra diff
    cases b
    · have back : step P (.inr c) (.inl i) := by
        intro t
        obtain ⟨s, phase⟩ : ∃ s, decide (t ≤ s) = a := by
          cases a
          · exact ⟨t-1, decide_eq_false (by omega)⟩
          · exact ⟨t, decide_eq_true le_rfl⟩
        refine ⟨s, ?_⟩
        rw [arc, phase]
        exact diff
      exact irrefl _ (post _ _ _ dir (endLink.1.tail back))
    · have back : step P (.inl i) (.inr c) := by
        intro t
        obtain ⟨s, phase⟩ : ∃ s, decide (s ≤ t) = a := by
          cases a
          · exact ⟨t+1, decide_eq_false (by omega)⟩
          · exact ⟨t, decide_eq_true le_rfl⟩
        refine ⟨s, ?_⟩
        rw [arc, phase]
        exact diff
      exact irrefl _ (pre _ _ _ (endLink.2.head back) dir)

end GroupOptimization.DeltaModularIP.Shared.Roles

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

theorem adjacentOf (so : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ b, (∀ i j, toward P b i j ↔ toward P (!b) j i) ∧
        (∀ i, ¬toward P b i i) ∧ (∀ i j k, toward P b i j → toward P b j k → toward P b i k) ∧
        ∀ i j u v, near i u → near j v → (toward P b i j ↔ toward P b u v))) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ b i j, consecutive P b i j →
      consecutive P b (shift i 1) (shift j (-1)) ∨ consecutive P b (shift i 1) (shift j 1) := by
  intro X h k A P obs loc b i j adj
  obtain ⟨lines, cols, rows⟩ := shifted obs
  have nearShift := (equivalences (A := A)).2.2.2
  have sym {u v : Role A} (h : near u v) := (equivalences (A := A)).2.1.symm h
  have move := (so obs b).2.2.2
  have rev : line (outer P) (fun a ↦ shift i (1-a)) (fun c ↦ shift i (-c)) := by
    intro a c
    rw [lines]
    omega
  have lift (u : Role A) (eq : aligned P (shift i 1) u) : ∃ v, near u v ∧ aligned P i v := by
    have start : (outer P).jump (shift i (1-0)) = (outer P).jump (shift u 0) := by
      rw [sub_zero, shift_zero]
      exact eq
    have next := neighbors _ loc cols rows _ _ _ _ rev (lines u) 0 0 start
    simp only [zero_add, sub_self, shift_zero, zero_sub] at next
    rcases next with left | right
    · exact ⟨_, nearShift u (-1), left⟩
    · exact ⟨_, nearShift u 1, right⟩
  have keep (d : ℤ) (eq : aligned P (shift i 1) (shift j d)) :
      consecutive P b (shift i 1) (shift j d) := by
    refine ⟨eq, (move _ _ _ _ (nearShift i 1) (nearShift j d)).mp adj.2.1, ?_⟩
    intro u alignedU left right
    obtain ⟨v, nearV, same⟩ := lift u alignedU
    exact adj.2.2 v same ((move _ _ _ _ (sym (nearShift i 1)) nearV).mp left)
      ((move _ _ _ _ nearV (sym (nearShift j d))).mp right)
  exact (propagate obs loc i j adj.1).imp (keep (-1)) (keep 1)

end GroupOptimization.DeltaModularIP.Shared.Roles

/-! # Consecutive aligned lines preserve adjacency and cancel paired differences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

theorem adjacent :
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ b i j, consecutive P b i j →
      consecutive P b (shift i 1) (shift j (-1)) ∨ consecutive P b (shift i 1) (shift j 1) := adjacentOf sideOrder

theorem cancel :
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ b i j, consecutive P b i j → ∀ c,
      reading P.inner i c (face P i (!b)) + reading P.inner j c (face P j b) =
        P.lower i c + P.lower j c := cancelOf sideOrder directions readings

end GroupOptimization.DeltaModularIP.Shared.Roles

end
