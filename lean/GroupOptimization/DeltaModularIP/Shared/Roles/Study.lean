import GroupOptimization.DeltaModularIP.Shared.Alignment.Twins
import GroupOptimization.DeltaModularIP.Shared.Segments.Separated

/-! # A family of finite paths and positions moving within them -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

structure Frame (h k : ℕ) where
  n : ℕ
  pos : 0 < n
  data : Signal.Road n (Fin h) (Fin h)
  inc : path data
  valid : admissible data
  layout : Segments.Layout data k

def site (F : Frame h k) (i : ℤ) : Fin (F.n+1) :=
  ⟨i.toNat % (F.n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def link (F : Frame h k) (j : ℤ) : Fin F.n :=
  ⟨j.toNat % F.n,Nat.mod_lt _ F.pos⟩

def extend (F : Frame h k) : Data ℤ ℤ (Fin h) (Fin h) :=
  Timed.sub F.data (site F) (link F)

structure Study (X : Type) (h k : ℕ) where
  G : Series X
  world : X → Frame h k
  common : ∀ᶠ z : X × X in G.pair, world z.1 = world z.2

structure Role (A : Study X h k) where
  idx : X → ℤ
  move : moves A.G idx
  room : ∀ d : ℤ, ∀ᶠ x in A.G.one, d < idx x ∧ idx x + d < ((A.world x).n : ℤ)

variable {A : Study X h k}

def shift (i : Role A) (d : ℤ) : Role A where
  idx x := i.idx x + d
  move := i.move.mono fun _ h ↦ fun e ↦ h (add_right_cancel e)
  room e := by
    filter_upwards [i.room (e + |d|)] with x hx
    have := neg_le_abs d
    have := le_abs_self d
    omega

def same (i j : Role A) := ∀ᶠ x in A.G.one, i.idx x = j.idx x

def near (i j : Role A) := ∃ d, same i (shift j d)

abbrev Model (A : Study X h k) := Pattern (Role A) (Role A) (Fin h) (Fin h)

def observes (A : Study X h k) (P : Model A) :=
  Observes A.G (fun x ↦ extend (A.world x)) Role.idx Role.idx P

end GroupOptimization.DeltaModularIP.Shared.Roles

end

/-! # Alignment at moving positions and the strict order of their lines -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def aligned (P : Model A) (i j : Role A) := (outer P).jump i = (outer P).jump j

def precedes (P : Model A) (i j : Role A) := before P (.inl i) (.inl j)

def first (P : Model A) (i : Role A) := firstBit P i i

end GroupOptimization.DeltaModularIP.Shared.Roles

end

/-! # Coordinates and cross-sample jumps of extended paths -/

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Filter Sample

variable {h k : ℕ}

theorem site_val (F : Frame h k) (i : ℤ) (a : 0 ≤ i) (b : i ≤ F.n) :
    ((site F i).val : ℤ) = i := by
  change ((i.toNat % (F.n + 1) : ℕ) : ℤ) = i
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg a]

theorem link_val (F : Frame h k) (i : ℤ) (a : 0 ≤ i) (b : i < F.n) :
    ((link F i).val : ℤ) = i := by
  change ((i.toNat % F.n : ℕ) : ℤ) = i
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg a]

theorem extended :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k), admissible (extend F) ∧
      ∀ i j : ℤ, 0 ≤ i → i ≤ F.n → 0 ≤ j → j < F.n →
        ((extend F).jump i j = 1 ↔ i = j ∨ i = j+1) := by
  intro h k F
  refine ⟨Timed.restrict F.data (site F) (link F) F.valid, ?_⟩
  intro i j ai bi aj bj
  have row := site_val F i ai bi
  have col := link_val F j aj bj
  change F.data.jump (site F i) (link F j) = 1 ↔ _
  rw [F.inc]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split <;> simp <;> omega

private theorem away (F : Frame h k) (i j : ℤ) (hi : 0 < i ∧ i + 0 < F.n)
    (hj : 0 < j ∧ j + 0 < F.n) (sep : 1 < |i - j|) : (extend F).jump i j = 0 := by
  have alt : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  apply (alt _).resolve_right
  intro one
  have := ((extended F).2 i j hi.1.le (by omega) hj.1.le (by omega)).mp one
  rw [lt_abs] at sep
  omega

theorem distant :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} (A : Study X h k) (i j : Role A),
      ∀ᶠ z : X × X in A.G.pair,
        (extend (A.world z.1)).jump (i.idx z.1) (j.idx z.2) = 0 ∧
        (extend (A.world z.2)).jump (i.idx z.2) (j.idx z.1) = 0 := by
  intro X h k A i j
  obtain ⟨left, right⟩ := separation A.G i.idx j.idx i.move 1
  filter_upwards [A.common, both A.G (i.room 0), both A.G (j.room 0), left, right]
    with z eq hi hj l r
  exact ⟨away _ _ _ hi.1 (eq.symm ▸ hj.2) l, away _ _ _ hi.2 (eq ▸ hj.1) r⟩

end GroupOptimization.DeltaModularIP.Shared.Roles

/-! # Spatial jumps on the shifts of a moving role -/

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Filter Timed GroupOptimization.DeltaModularIP.Shared.Cross

theorem linesOf (extPath : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {h k : ℕ} (F : Frame h k), admissible (extend F) ∧
      ∀ i j : ℤ, 0 ≤ i → i ≤ F.n → 0 ≤ j → j < F.n →
        ((extend F).jump i j = 1 ↔ i = j ∨ i = j+1))) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      (∀ i j, spatial P i j ↔ same i j ∨ same i (shift j 1)) ∧
      ∀ i, line P.inner (shift i) (shift i) := by
  intro X h k A P obs
  have observed (i j : Role A) : ∀ᶠ x in A.G.one,
      P.inner.jump i j = 1 ↔ i.idx x = j.idx x ∨ i.idx x = j.idx x + 1 := by
    filter_upwards [obs.diag i j false, obs.diag i j true, i.room 0, j.room 0]
      with x base total hi hj
    change (extend (A.world x)).base (i.idx x) (j.idx x) = P.inner.base i j at base
    change (extend (A.world x)).base (i.idx x) (j.idx x) +
      (extend (A.world x)).jump (i.idx x) (j.idx x) = P.inner.base i j + P.inner.jump i j at total
    rw [base] at total
    rw [← add_left_cancel total]
    exact (extPath _).2 _ _ hi.1.le (by omega) hj.1.le (by omega)
  constructor
  · intro i j
    unfold spatial same
    rw [← Ultrafilter.eventually_or]
    constructor
    · intro hit
      exact (observed i j).mono fun _ test ↦ test.mp hit
    · intro eq
      obtain ⟨x,test,atX⟩ := ((observed i j).and eq).exists
      exact test.mpr atX
  · intro i a b
    obtain ⟨x,test⟩ := (observed (shift i a) (shift i b)).exists
    simpa only [shift, add_assoc, add_right_inj] using test

end GroupOptimization.DeltaModularIP.Shared.Roles

/-! # Reading from the side facing earlier or later samples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def toward (P : Model A) (b : Bool) (i j : Role A) :=
  if b then precedes P j i else precedes P i j

def face (P : Model A) (i : Role A) (b : Bool) :=
  if b then !first P i else first P i

def seen (P : Model A) (i j : Role A) (b : Bool) :=
  if b then P.lower i j else P.upper i j

def consecutive (P : Model A) (b : Bool) (i j : Role A) :=
  aligned P i j ∧ toward P b i j ∧
    ∀ u, aligned P i u → toward P b i u → ¬toward P b u j

end GroupOptimization.DeltaModularIP.Shared.Roles

end

namespace GroupOptimization.DeltaModularIP.Shared.Roles

open Sample Timed

theorem smallChange :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j, same i j →
        (∀ c, P.upper i c = P.upper j c ∧ P.lower i c = P.lower j c ∧
          ∀ b, reading P.inner i c b = reading P.inner j c b) ∧
        (∀ r, P.upper r i = P.upper r j ∧ P.lower r i = P.lower r j ∧
          ∀ b, reading P.inner r i b = reading P.inner r j b) := by
  intro X h k A P obs i j eq
  have compare (r s c d : Role A) (rs : same r s) (cd : same c d) :
      P.upper r c = P.upper s d ∧ P.lower r c = P.lower s d ∧
      ∀ b, reading P.inner r c b = reading P.inner s d b := by
    unfold same at rs cd
    have pair := both A.G (rs.and cd)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨z, ⟨⟨hr, _⟩, _, hc⟩, left, right⟩ :=
        (pair.and ((obs.above r c false).and (obs.above s d false))).exists
      rw [← left, ← right, hr, hc]
    · obtain ⟨z, ⟨⟨_, hc⟩, hr, _⟩, left, right⟩ :=
        (pair.and ((obs.below r c false).and (obs.below s d false))).exists
      rw [← left, ← right, hr, hc]
    · intro b
      obtain ⟨x, ⟨hr, hc⟩, left, right⟩ :=
        ((rs.and cd).and ((obs.diag r c b).and (obs.diag s d b))).exists
      rw [← left, ← right, hr, hc]
  have refl (r : Role A) : same r r := Filter.Eventually.of_forall fun _ ↦ rfl
  exact ⟨fun c ↦ compare i j c c eq (refl c), fun r ↦ compare r r i j (refl r) eq⟩

end GroupOptimization.DeltaModularIP.Shared.Roles
