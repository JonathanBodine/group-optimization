import GroupOptimization.DeltaModularIP.Shared.Cross.Line

/-! # Contacts with an induced line in the jump matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

open Finset Function Filter
open scoped Classical

open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def short (A : Data R C S T) :=
  ∀ (p : ℤ → R) (q : ℤ → C), line A p q →
    ∀ c i j, A.jump (p i) c = 1 → A.jump (p j) c = 1 → |i-j| ≤ 1

def alone (A : Data R C S T) (p : ℤ → R) (c : C) (i : ℤ) :=
  ∀ j, A.jump (p j) c = 1 ↔ j = i

def covers (A : Data R C S T) (q : ℤ → C) (r : R) (i : ℤ) :=
  A.jump r (q (i-1)) = 1 ∧ A.jump r (q i) = 1

def force (A : Data R C S T) :=
  ∀ (p : ℤ → R) (q : ℤ → C), line A p q →
    ∀ c i, alone A p c i → ∀ r, A.jump r c = 1 → covers A q r i

structure Local (A : Data R C S T) : Prop where
  bound : short A
  across : short (reversed A)
  test : force A
  back : force (reversed A)

def ContactBound : Prop :=
  ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T),
    admissible A → short A

def SingleTest : Prop :=
  ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T),
    admissible A → short A → short (reversed A) → force A

def replace (p : ℤ → R) (i : ℤ) (r : R) := fun j ↦ if j = i then r else p j

end GroupOptimization.DeltaModularIP.Shared.Alignment

end

/-! # Replacing a site preserves its jump row on path columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

open Finset Function Filter
open scoped Classical

open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def carried (A : Data R C S T) (c : C) :=
  ∃ p q, line A p q ∧ ∃ i, q i = c

def whole (A : Data R C S T) := ∀ c, carried A c

end GroupOptimization.DeltaModularIP.Shared.Alignment

end

/-! # Contacts of a carried column survive replacement of a line site -/

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

open Timed GroupOptimization.DeltaModularIP.Shared.Cross

theorem secondOf (ns : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} (A : Data R C S T), Local A →
      ∀ p q u v, line A p q → line A u v → ∀ b i, ¬alone A p (v b) i)) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
      ∀ c, carried A c → ∀ i, A.jump (p i) c = 1 →
        A.jump (p (i-1)) c = 1 ∨ A.jump (p (i+1)) c = 1 := by
  rintro R C S T A loc p q path c ⟨u,v,other,b,rfl⟩ i hit
  by_contra neither
  apply ns A loc p q u v path other b i
  intro j
  refine ⟨fun hj ↦ ?_, fun eq ↦ eq.symm ▸ hit⟩
  have near := abs_le.mp (loc.bound p q path (v b) j i hj hit)
  rcases (show j = i-1 ∨ j = i ∨ j = i+1 by omega) with rfl | eq | rfl
  · exact (neither (.inl hj)).elim
  · exact eq
  · exact (neither (.inr hj)).elim

private theorem transferHit (second : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
      ∀ c, carried A c → ∀ i, A.jump (p i) c = 1 →
        A.jump (p (i-1)) c = 1 ∨ A.jump (p (i+1)) c = 1)) {R C S T : Type} {A : Data R C S T}
    (loc : Local A) {p u : ℤ → R} {q : ℤ → C} (path : line A p q) (other : line A u q)
    {i : ℤ} (agree : ∀ j, j ≠ i → p j = u j) {c : C} (hc : carried A c)
    (hit : A.jump (p i) c = 1) : A.jump (u i) c = 1 := by
  obtain ⟨j,ne,hj⟩ : ∃ j, j ≠ i ∧ A.jump (p j) c = 1 := by
    rcases second A loc p q path c hc i hit with h | h
    · exact ⟨i-1,by omega,h⟩
    · exact ⟨i+1,by omega,h⟩
  have near := abs_le.mp (loc.bound p q path c j i hj hit)
  rw [agree j ne] at hj
  have returnHit (k : ℤ) (adj : k = j-1 ∨ k = j+1) (hk : A.jump (u k) c = 1) :
      A.jump (u i) c = 1 := by
    by_cases eq : k = i
    · exact eq ▸ hk
    rw [← agree k eq] at hk
    have close := abs_le.mp (loc.bound p q path c k i hk hit)
    omega
  rcases second A loc u q other c hc j hj with h | h
  · exact returnHit _ (.inl rfl) h
  · exact returnHit _ (.inr rfl) h

theorem twinsOf (ns : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} (A : Data R C S T), Local A →
      ∀ p q u v, line A p q → line A u v → ∀ b i, ¬alone A p (v b) i)) (subRow : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} (A : Data R C S T) p q, line A p q → short (reversed A) →
      ∀ r i, covers A q r i → line A (replace p i r) q ∧ ∀ j, covers A q r j → j = i)) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
      ∀ r i, covers A q r i → ∀ c, carried A c → A.jump r c = A.jump (p i) c := by
  intro R C S T A loc p q path r i cover c hc
  have other := (subRow A p q path loc.across r i cover).1
  have agree (j) (ne : j ≠ i) : replace p i r j = p j := ite_eq_right ne
  have same : A.jump (replace p i r i) c = 1 ↔ A.jump (p i) c = 1 :=
    ⟨transferHit (secondOf ns) loc other path agree hc,
      transferHit (secondOf ns) loc path other (fun j ne ↦ (agree j ne).symm) hc⟩
  rw [show replace p i r i = r from ite_eq_left rfl] at same
  exact (by decide : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b) _ _ same

end GroupOptimization.DeltaModularIP.Shared.Alignment

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

theorem reverseLine :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T) p q, line A p q →
      line (reversed A) q (fun i ↦ p (i+1)) := by
  intro R C S T A p q path a b
  change A.jump (p (b+1)) (q a) = 1 ↔ _
  rw [path]
  omega

theorem substitute :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T) p q, line A p q → short (reversed A) →
      ∀ r i, covers A q r i → line A (replace p i r) q ∧ ∀ j, covers A q r j → j = i := by
  intro R C S T A p q path bound r i hit
  have near := bound q _ (reverseLine A p q path) r
  have exactAt (j : ℤ) : A.jump r (q j) = 1 ↔ i = j ∨ i = j+1 := by
    constructor
    · intro contact
      have left := abs_le.mp (near j (i-1) contact hit.1)
      have right := abs_le.mp (near j i contact hit.2)
      omega
    · rintro (eq | eq)
      · rw [← eq]
        exact hit.2
      · rw [show j = i-1 by omega]
        exact hit.1
  constructor
  · intro a b
    by_cases eq : a = i
    · subst a
      simpa [replace] using exactAt b
    · simpa [replace, eq] using path a b
  · intro j both
    have left := (exactAt (j-1)).mp both.1
    have right := (exactAt j).mp both.2
    omega

end GroupOptimization.DeltaModularIP.Shared.Alignment

/-! # A column of one line cannot meet a second line at just one row -/

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

theorem noSingletonOf (substRow : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T) p q, line A p q → short (reversed A) →
      ∀ r i, covers A q r i → line A (replace p i r) q ∧ ∀ j, covers A q r j → j = i)) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T), Local A →
      ∀ p q u v, line A p q → line A u v → ∀ b i, ¬alone A p (v b) i := by
  intro R C S T A loc p q u v base other b i lone
  have left := loc.test p q base (v b) i lone (u b) ((other b b).2 (.inl rfl))
  have right := loc.test p q base (v b) i lone (u (b+1)) ((other _ b).2 (.inr rfl))
  have l := (substRow A p q base loc.across (u b) i left).1
  obtain ⟨r, unique⟩ := substRow A p q base loc.across (u (b+1)) i right
  have hit := (other (b+1) (b+1)).2 (.inl rfl)
  -- Without a second contact, the two rows two steps apart would cover the same site.
  have extra : ∃ j, j ≠ i ∧ A.jump (p j) (v (b+1)) = 1 := by
    by_contra! none
    have one : alone A (replace p i (u (b+1))) (v (b+1)) i := by
      intro j
      by_cases eq : j = i
      · simp [replace, eq, hit]
      · simp [replace, eq, none j eq]
    have far := loc.test _ _ r _ _ one (u (b+1+1)) ((other _ (b+1)).2 (.inr rfl))
    have gap := loc.bound u v other (q i) b (b+1+1) left.2 far.2
    rw [abs_le] at gap
    omega
  obtain ⟨j, ne, hj⟩ := extra
  -- Replacing by the left row removes the contact at i, leaving j alone.
  have single : alone A (replace p i (u b)) (v (b+1)) j := by
    intro k
    by_cases eq : k = i
    · have miss : A.jump (u b) (v (b+1)) ≠ 1 := by
        intro e
        have := (other b (b+1)).1 e
        omega
      simp [replace, eq, miss, Ne.symm ne]
    simp only [replace, ite_eq_right eq]
    constructor
    · intro hk
      have test (t : ℤ) (ht : t ≠ i) (h : A.jump (p t) (v (b+1)) = 1) :
          A.jump (replace p i (u (b+1)) t) (v (b+1)) = 1 := by
        simpa [replace, ht] using h
      have center : A.jump (replace p i (u (b+1)) i) (v (b+1)) = 1 := by
        simpa [replace] using hit
      have dist := loc.bound _ _ r (v (b+1))
      have a := abs_le.mp (dist i j center (test j ne hj))
      have c := abs_le.mp (dist i k center (test k eq hk))
      have d := abs_le.mp (dist j k (test j ne hj) (test k eq hk))
      omega
    · rintro rfl
      exact hj
  exact ne (unique j (loc.test _ _ l _ _ single (u (b+1)) hit))

end GroupOptimization.DeltaModularIP.Shared.Alignment

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

open Timed

theorem neighborsOf (second : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
      ∀ c, carried A c → ∀ i, A.jump (p i) c = 1 →
        A.jump (p (i-1)) c = 1 ∨ A.jump (p (i+1)) c = 1)) (twins : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
      ∀ r i, covers A q r i → ∀ c, carried A c → A.jump r c = A.jump (p i) c)) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → whole A → whole (reversed A) →
      ∀ p q u v, line A p q → line A u v → ∀ i j, A.jump (p i) = A.jump (u j) →
        A.jump (p (i+1)) = A.jump (u (j-1)) ∨ A.jump (p (i+1)) = A.jump (u (j+1)) := by
  intro R C S T A loc cols rows p q u v pq uv i j same
  have rev : Local (reversed A) := ⟨loc.across, loc.bound, loc.back, loc.test⟩
  have hit : A.jump (u j) (q i) = 1 := by
    rw [← same]
    exact (pq i i).mpr (.inl rfl)
  have next (k : ℤ) (ne : k ≠ j) (contact : A.jump (u k) (q i) = 1) :
      A.jump (p (i+1)) = A.jump (u k) := by
    rcases second (reversed A) rev q _ (reverseLine A p q pq) (u k) (rows (u k)) i contact
      with left | right
    · have eq : A.jump (u k) = A.jump (u j) :=
        (funext fun c ↦ twins A loc p q pq (u k) i ⟨left, contact⟩ c (cols c)).trans same
      have kj := (uv k j).mp (by rw [eq]; exact (uv j j).mpr (.inl rfl))
      have jk := (uv j k).mp (by rw [← eq]; exact (uv k k).mpr (.inl rfl))
      omega
    · have span : covers A q (u k) (i+1) := ⟨by simpa using contact, right⟩
      exact funext fun c ↦ (twins A loc p q pq (u k) (i+1) span c (cols c)).symm
  exact (second A loc u v uv (q i) (cols (q i)) j hit).imp
    (next (j-1) (by omega)) (next (j+1) (by omega))

end GroupOptimization.DeltaModularIP.Shared.Alignment

/-! # Local tests on the two polarities and singleton exclusion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

open Finset Function Filter
open scoped Classical

open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem localTests :
    ContactBound → SingleTest →
     ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T), admissible A → Local A := by
  intro contact single R C S T _ _ A good
  have rev : admissible (reversed A) := Timed.reverse A good
  have left := contact A good
  have right := contact (reversed A) rev
  exact ⟨left,right,single A good left right,single (reversed A) rev right left⟩

theorem noSingleton :
    ∀ {R C S T : Type} (A : Data R C S T), Local A →
      ∀ p q u v, line A p q → line A u v → ∀ b i, ¬alone A p (v b) i := noSingletonOf substitute

end GroupOptimization.DeltaModularIP.Shared.Alignment

end

/-! # Contact pairs, identical jump rows and neighboring sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

open Finset Function Filter
open scoped Classical

theorem second :
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
      ∀ c, carried A c → ∀ i, A.jump (p i) c = 1 →
        A.jump (p (i-1)) c = 1 ∨ A.jump (p (i+1)) c = 1 := secondOf noSingleton

theorem twins :
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
      ∀ r i, covers A q r i → ∀ c, carried A c → A.jump r c = A.jump (p i) c := twinsOf noSingleton substitute

theorem neighbors :
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T : Type} (A : Data R C S T), Local A → whole A → whole (reversed A) →
      ∀ p q u v, line A p q → line A u v → ∀ i j, A.jump (p i) = A.jump (u j) →
        A.jump (p (i+1)) = A.jump (u (j-1)) ∨ A.jump (p (i+1)) = A.jump (u (j+1)) := neighborsOf second twins

end GroupOptimization.DeltaModularIP.Shared.Alignment

end
