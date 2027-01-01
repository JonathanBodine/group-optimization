import GeneralDeltaIP.AstraWalks.Offenders
import GeneralDeltaIP.AstraWalks.Subdivision

/-! # Coherent readings of tracks without offending contacts -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {X Y : Finset ℕ} {r s : Bool} {i j k l : ℕ} {L M : Tracks}

theorem prior.flip : prior (!r) i j ↔ prior r j i := by cases r <;> rfl

theorem prior.asymm (p : prior r i j) : ¬ prior r j i := by
  cases r <;> exact lt_asymm p

theorem no_mate (x : State V) : x ≠ mate x := by
  intro e
  have h := congrArg Prod.snd e
  simp [mate] at h

theorem orient_flip (r : Bool) (x : State V) : orient (!r) x = mate (orient r x) := by
  cases r <;> simp [orient,twin]

theorem orient_inv (r : Bool) (x : State V) : orient r (orient r x) = x := by
  cases r <;> simp [orient,twin]

namespace Tour

variable {S : Finset I} {T : Tour f S}

theorem Compatible.restrict {A B : Finset ℕ} (h : T.Compatible X Y r s) (a : A ⊆ X)
    (b : B ⊆ Y) : T.Compatible A B r s :=
  ⟨fun _ i _ j ↦ h.1 _ (a i) _ (b j),
   fun _ i _ j _ k _ l ↦ h.2 _ (a i) _ (a j) _ (b k) _ (b l)⟩

theorem Compatible.reverse (h : T.Compatible X Y r s) : T.Compatible X Y (!r) (!s) := by
  constructor
  · intro i a j b e
    rw [orient_flip,orient_flip,h.1 _ a _ b e]
  intro i a j b k c l d u v
  rw [prior.flip,prior.flip]
  exact h.2 _ b _ a _ d _ c v u

def Sorted (T : Tour f S) (L : Tracks) := ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y →
  ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ Y, ∀ l ∈ Y, ¬ T.Offending i j k l

theorem Sorted.compare (h : T.Sorted L) (sx : T.Simple L)
    (x : X ∈ L) (y : Y ∈ L) (ne : X ≠ Y)
    (a : i ∈ X) (b : j ∈ X) (c : k ∈ Y) (d : l ∈ Y)
    (u : T.Contact i k) (v : T.Contact j l) (t : i < j) :
    T.x i = T.x k ∧ T.x j = T.x l ∧ k < l ∨
    T.x i = mate (T.x k) ∧ T.x j = mate (T.x l) ∧ l < k := by
  have diff : k ≠ l := fun e ↦ t.ne (sx _ x a b
    ((show (T.x i).1 = (T.x k).1 from u).trans
      ((congrArg (fun z ↦ (T.x z).1) e).trans (Eq.symm v))))
  exact by_contra fun bad ↦ h _ x _ y ne _ a _ b _ c _ d ⟨t,diff,u,v,bad⟩

theorem Sorted.align (h : T.Sorted L) (sx : T.Simple L)
    (x : X ∈ L) (y : Y ∈ L) (ne : X ≠ Y) : ∀ r, ∃ s, T.Compatible X Y r s := by
  have comp := fun {i j k l} (a : i ∈ X) (b : j ∈ X) (c : k ∈ Y) (d : l ∈ Y)
    (u : T.Contact i k) (v : T.Contact j l) (t : i < j) ↦ h.compare sx x y ne a b c d u v t
  have same {i k l} (a : k ∈ Y) (b : l ∈ Y) (u : T.Contact i k) (v : T.Contact i l) :
      k = l := sx _ y a b ((Eq.symm u).trans v)
  have base : ∃ s, T.Compatible X Y false s := by
    by_cases eq : ∃ i ∈ X, ∃ k ∈ Y, T.x i = T.x k
    · obtain ⟨i,a,k,c,t⟩ := eq
      have u : T.Contact i k := congrArg Prod.fst t
      have all : ∀ j ∈ X, ∀ l ∈ Y, T.Contact j l → T.x j = T.x l := by
        intro j b l d v
        rcases lt_trichotomy i j with lt|e|lt
        · exact (comp a b c d u v lt).elim (fun z ↦ z.2.1)
            (fun z ↦ (no_mate _ (t.symm.trans z.1)).elim)
        · subst j
          rw [← same c d u v,t]
        exact (comp b a d c v u lt).elim (fun z ↦ z.1)
          (fun z ↦ (no_mate _ (t.symm.trans z.2.1)).elim)
      have preserve {i j k l} (a : i ∈ X) (b : j ∈ X) (c : k ∈ Y) (d : l ∈ Y)
          (u : T.Contact i k) (v : T.Contact j l) (lt : i < j) : k < l :=
        (comp a b c d u v lt).elim (fun z ↦ z.2.2)
          (fun z ↦ (no_mate _ ((all _ a _ c u).symm.trans z.1)).elim)
      refine ⟨false,all,?_⟩
      intro i a j b k c l d u v
      change i < j ↔ k < l
      refine ⟨preserve a b c d u v,fun lt ↦ ?_⟩
      rcases lt_trichotomy i j with h|h|h
      · exact h
      · subst j
        exact (lt.ne (same c d u v)).elim
      exact (lt.not_ge (preserve b a d c v u h).le).elim
    push Not at eq
    have rev {i j k l} (a : i ∈ X) (b : j ∈ X) (c : k ∈ Y) (d : l ∈ Y)
        (u : T.Contact i k) (v : T.Contact j l) (lt : i < j) : l < k :=
      (comp a b c d u v lt).elim (fun z ↦ (eq _ a _ c z.1).elim) (fun z ↦ z.2.2)
    refine ⟨true,fun _ a _ c u ↦ u.compare.resolve_left (eq _ a _ c),?_⟩
    intro i a j b k c l d u v
    change i < j ↔ l < k
    refine ⟨rev a b c d u v,fun lt ↦ ?_⟩
    rcases lt_trichotomy i j with h|h|h
    · exact h
    · subst j
      exact (lt.ne (same d c v u)).elim
    exact (lt.not_ge (rev b a d c v u h).le).elim
  obtain ⟨s,t⟩ := base
  rintro (_|_)
  · exact ⟨s,t⟩
  exact ⟨!s,t.reverse⟩

theorem Sorted.orderly (h : T.Sorted L) (layout : Layout S.card L) (s : T.Simple L) :
    T.Orderly L := ⟨layout,s,h,fun _ x _ y n ↦ h.align s x y n⟩

theorem Simple.refine (h : T.Simple L) (sub : Refines M L) : T.Simple M := by
  intro X x
  obtain ⟨Y,y,s⟩ := sub _ x
  exact (h _ y).mono s

theorem Simple.separate (h : T.Simple L) (layout : Layout S.card M)
    {A B} (a : A ∈ M) (b : B ∈ M) (ne : A ≠ B)
    (x : X ∈ L) (sx : A ⊆ X) (sy : B ⊆ Y) (u : i ∈ A) (v : j ∈ B)
    (c : T.Contact i j) : X ≠ Y := by
  rintro rfl
  have e := h _ x (sx u) (sy v) c
  exact ne (layout.unique a b (e ▸ u) v)

theorem Orderly.refine (h : T.Orderly L) (layout : Layout S.card M) (sub : Refines M L) :
    T.Orderly M := by
  refine Sorted.orderly ?_ layout (h.simple.refine sub)
  intro A a B b n i u j v k w l t bad
  obtain ⟨X,x,s⟩ := sub _ a
  obtain ⟨Y,y,r⟩ := sub _ b
  have ne := h.simple.separate layout a b n x s r u w bad.2.2.1
  exact h.good _ x _ y ne i (s u) j (s v) k (r w) l (r t) bad

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
