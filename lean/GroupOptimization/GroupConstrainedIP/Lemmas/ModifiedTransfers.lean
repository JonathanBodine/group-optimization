import GroupOptimization.GroupConstrainedIP.Lemmas.TraceInterpolation

/-!
# Transformations of splitting tables

Restrict the old trace, translate it, and add affine functions to both
the label and the price. Affinity is required only on the trace lattice.
-/

namespace GroupOptimization.Ports

open Polyhedra ResiduePatterns Finset

variable {G : Type} [AddCommGroup G] {f : Triple → G}

/-- The increment `f(t)-f(0)` is additive on W. -/
def AffineOnW (f : Triple → G) : Prop :=
  ∀ a ∈ W, ∀ t ∈ W, f (a+t) = f a + (f t - f 0)

theorem AffineOnW.sum {ι : Type*} {t : ι → Triple} (hf : AffineOnW f)
    {a : Triple} (ha : a ∈ W) (ht : ∀ i, t i ∈ W) (s : Finset ι) :
    f (a + ∑ i ∈ s, t i) = f a + ∑ i ∈ s, (f (t i) - f 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : a + ∑ i ∈ s, t i ∈ W := by
      have hd := lattice_sum (s := s) fun i _ ↦ ht i
      simp only [W,Set.mem_ofPred_eq,Pi.add_apply] at ha hd ⊢
      omega
    rw [sum_insert hi,sum_insert hi,add_comm (t i),← add_assoc,hf _ h _ (ht i),ih]
    abel

theorem AffineOnW.increment {ι : Type*} [Fintype ι] {t : ι → Triple}
    (hf : AffineOnW f) {a b : Triple} (ha : a ∈ W) (ht : ∀ i, t i ∈ W)
    (hs : ∑ i, t i = b - a) : (∑ i, (f (t i) - f 0)) = f b - f a := by
  have hsum := hf.sum ha ht univ
  rw [hs, add_sub_cancel] at hsum
  rw [hsum, add_sub_cancel_left]

/-- An interval-closed restriction, for example a box. -/
def ClosedBox (S : Set Triple) : Prop :=
  ∀ ⦃a b q⦄, a ∈ S → b ∈ S → Between a b q → q ∈ S

theorem closedBox (l u : Triple) : ClosedBox (Set.Icc l u) := by
  intro a b q ha hb h
  exact ⟨fun i ↦ (le_min (ha.1 i) (hb.1 i)).trans (h i).1,
    fun i ↦ (h i).2.trans (max_le (ha.2 i) (hb.2 i))⟩

namespace Table

variable {T U : Table G} {S : Set Triple} {v : Triple} {w : Triple → ℚ}

/-- Exact correspondence on finite entries. A restriction to all traces,
zero translation or zero affine map omits the corresponding operation. -/
def Modified (T U : Table G) (S : Set Triple) (v : Triple) (f : Triple → G)
    (w : Triple → ℚ) : Prop :=
  ∀ q h c, U.offers (q+v) (h+f q) (c+w q) ↔ q ∈ S ∧ T.offers q h c

theorem Modified.old (he : T.Modified U S v f w) {q h c} (ha : U.offers q h c) :
    ∃ a x p, a ∈ S ∧ T.offers a x p ∧ q = a+v ∧ h = x+f a ∧ c = p+w a := by
  let a := q-v
  obtain ⟨ha',ho⟩ := (he a (h-f a) (c-w a)).mp (by simpa [a] using ha)
  exact ⟨_,_,_,ha',ho,(sub_add_cancel _ _).symm,(sub_add_cancel _ _).symm,
    (sub_add_cancel _ _).symm⟩

theorem Modified.splitting (he : T.Modified U S v f w) (hs : T.Splitting)
    (hS : ClosedBox S) (hf : AffineOnW f) (hw : AffineOnW w) : U.Splitting := by
  intro q h c r k b hq hr
  obtain ⟨a,x,p,ha,h₁,rfl,rfl,rfl⟩ := he.old hq
  obtain ⟨b,y,z,hb,h₂,rfl,rfl,rfl⟩ := he.old hr
  obtain ⟨D,ht,hl,hc,hp⟩ := hs h₁ h₂
  have hz := T.lattice h₁.mem
  have hlat (i) : D.step i ∈ W := (hc i).1.1
  let L : Changes G := ⟨D.n,D.step,fun i ↦ D.label i + (f (D.step i)-f 0)⟩
  dsimp only [Table.SplittingList] at ht hl hc hp ⊢
  rw [add_sub_add_right_eq_sub]
  refine ⟨L,ht,?_,hc,?_⟩
  · dsimp only [L]
    rw [sum_add_distrib,hl,hf.increment hz hlat ht]
    abel
  intro s hn block
  change Fin D.n → Fin s at block
  obtain ⟨c,ho,hle⟩ := hp s hn block
  let e := fun j ↦ univ.filter fun i ↦ block i = j
  let a' := fun j ↦ a + ∑ i ∈ e j, D.step i
  refine ⟨fun j ↦ c j + w (a' j),fun j ↦ ?_,?_⟩
  · have hi : a' j ∈ S := by
      apply hS ha hb
      intro i
      have h := conformal_subsum (c := D.step) (fun t _ ↦ ConformalWithin (hc t).2 (hc t).1.2) (subset_univ (e j))
      rw [ht] at h
      have h' := h i
      simp only [a',Pi.add_apply,Pi.sub_apply] at h' ⊢
      omega
    have h := (he _ _ _).mpr ⟨hi,ho j⟩
    dsimp only [L]
    rw [sum_add_distrib]
    have hq : f (a' j) = f a + ∑ i ∈ e j, (f (D.step i) - f 0) := hf.sum hz hlat _
    rw [hq] at h
    convert h using 1
    · unfold a' e
      abel
    · unfold e
      abel
  · have hcost (j) : c j + w (a' j) - (p + w a) =
        (c j - p) + ∑ i ∈ e j, (w (D.step i) - w 0) := by
      rw [show w (a' j) = _ from hw.sum hz hlat (e j)]
      abel
    simp only [hcost,sum_add_distrib,e]
    rw [sum_fiberwise,hw.increment hz hlat ht]
    linarith

end Table

end GroupOptimization.Ports
