import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Layout

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Restore

open Polyhedra Matrix StarRefinement Assembly Signed Finset
open scoped Classical

variable {m l : ℕ}

def tree (l : ℕ) : Rooted (l+1) l where
  root := 0
  parent _ := 0
  child j := j.succ
  branch j := {j.succ}
  inside := by simp
  outside := by intro i; simp [(Fin.succ_ne_zero i).symm]
  start := by intro i; simp [(Fin.succ_ne_zero i).symm]
  cut := by intro i j h; simp [Ne.symm h,(Fin.succ_ne_zero i).symm]
  connected P h step u := by
    cases u using Fin.cases with
    | zero => exact h
    | succ i => exact (step i).mp h

structure Bag (m l : ℕ) where
  e : ℕ
  D : Display e
  addr : Fin e ↪ Fin m ⊕ (Fin l × Fin 3)
  mark : Fin l → Slot e

namespace Bag

variable (b : Bag m l)

def name (i : Fin b.e) : Option (Fin m) := Sum.elim some (fun _ ↦ none) (b.addr i)
def pos (a : Fin m) : Option (Fin b.e) :=
  if h : ∃ i, b.addr i = .inl a then some h.choose else none

theorem atPos {a : Fin m} {i : Fin b.e} : b.pos a = some i ↔ b.addr i = .inl a := by
  unfold pos
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun he ↦ he ▸ h.choose_spec,fun e ↦ b.addr.injective (h.choose_spec.trans e.symm)⟩
  next h => simp [show b.addr i ≠ .inl a from fun e ↦ h ⟨i,e⟩]

theorem owned (a : Fin m) : (b.pos a).isSome ↔ ∃ i, b.addr i = .inl a := by
  simp [Option.isSome_iff_exists,b.atPos]

theorem inverse (i : Fin b.e) (a : Fin m) : b.name i = some a ↔ b.pos a = some i := by
  rw [atPos,name]
  cases b.addr i <;> simp

def Active (j : Fin l) :=
  ∃ g : Fin 3 ↪ Fin b.e, b.mark j = .triple g ∧
    (∀ t, b.addr (g t) = .inr (j,t)) ∧ MarkerForm (Set.range g) b.D ∧
    ∀ w : Vec Binary 3, ∃ y, Kernel b.D y ∧ y ∘ g = w

def Vacant (j : Fin l) := b.mark j = .empty ∧ ∀ i t, b.addr i ≠ .inr (j,t)

theorem uses (j : Fin l) (h : b.Active j ∨ b.Vacant j) (i : Fin b.e) :
    i ∈ (b.mark j).uses ↔ ∃ t, b.addr i = .inr (j,t) := by
  rcases h with ⟨g,hg,eq,_,_⟩|⟨e,ne⟩
  · rw [hg]
    exact ⟨by rintro ⟨t,rfl⟩; exact ⟨_,eq _⟩,
      by rintro ⟨t,ht⟩; exact ⟨t,b.addr.injective ((eq t).trans ht.symm)⟩⟩
  rw [e]
  simp [Slot.uses,ne]

theorem partition (h : ∀ j, b.Active j ∨ b.Vacant j) (i) :
    (b.name i).isSome ↔ ∀ j, i ∉ (b.mark j).uses := by
  simp only [b.uses _ (h _),name]
  rcases b.addr i with a|⟨j,t⟩ <;> simp

theorem apart (h : ∀ j, b.Active j ∨ b.Vacant j) (j k) (hn : j ≠ k) :
    Disjoint (b.mark j).uses (b.mark k).uses := by
  refine Set.disjoint_left.mpr fun i hi hk ↦ ?_
  obtain ⟨t,ht⟩ := (b.uses _ (h _) i).mp hi
  obtain ⟨s,hs⟩ := (b.uses _ (h _) i).mp hk
  exact hn (Prod.mk.inj (Sum.inr.inj (ht.symm.trans hs))).1

theorem distinct (j) (h : b.Active j ∨ b.Vacant j) : (b.mark j).distinct := by
  rcases h with ⟨g,hg,_⟩|⟨hg,_⟩ <;> rw [hg]
  · exact g.injective
  trivial

theorem liveArity (j) (h : b.Active j) : arity (b.mark j) = 3 := by
  obtain ⟨g,hg,_⟩ := h
  rw [hg]; rfl

theorem surj (j) (h : b.Active j ∨ b.Vacant j) (v : Vec Binary b.e) :
    ∃ y, Kernel b.D y ∧ marker y (b.mark j) = marker v (b.mark j) := by
  rcases h with ⟨g,hg,_,_,sur⟩|⟨e,_⟩
  · rw [hg]
    exact sur (v ∘ g)
  refine ⟨0,?_,by rw [e]; rfl⟩
  cases b.D with
  | graphic => exact mulVec_zero _
  | matrix => exact mulVec_zero _
  | cographic => exact ⟨0,by simp⟩

theorem shapes (j) (h : b.Active j ∨ b.Vacant j) (g) (hg : b.mark j = .triple g) :
    MarkerForm (Set.range g) b.D := by
  rcases h with ⟨u,hu,_,hf,_⟩|⟨e,_⟩
  · rw [hu] at hg
    exact Slot.triple.inj hg ▸ hf
  rw [e] at hg; contradiction

def read (x : Vec Binary m) (t : Fin l → Vec Binary 3) (i : Fin b.e) : Binary :=
  Sum.elim x (fun p ↦ t p.1 p.2) (b.addr i)

theorem satisfies (x : Vec Binary m) (t : Fin l → Vec Binary 3)
    (J : Fin l → Prop) (act : ∀ j, J j → b.Active j) (vac : ∀ j, ¬J j → b.Vacant j) :
    (∃ y, Kernel b.D y ∧ (∀ a i, b.pos a = some i → y i = x a) ∧
      ∀ j, J j → marker y (b.mark j) = t j) ↔ Kernel b.D (b.read x t) := by
  constructor
  · rintro ⟨y,hy,hx,ht⟩
    suffices b.read x t = y by rwa [this]
    ext i
    rw [read]
    rcases e : b.addr i with a|⟨j,k⟩
    · exact (hx _ _ ((b.atPos).mpr e)).symm
    have hj : J j := by_contra fun hn ↦ (vac j hn).2 i k e
    obtain ⟨g,hg,eq,_⟩ := act j hj
    have he := ht j hj
    rw [hg] at he
    have hi : g k = i := b.addr.injective ((eq k).trans e.symm)
    rw [← hi]
    exact (congrFun he k).symm
  · refine fun h ↦ ⟨_,h,fun a i hi ↦ ?_,fun j hj ↦ ?_⟩
    · rw [read,(b.atPos).mp hi]; rfl
    obtain ⟨g,hg,eq,_⟩ := act j hj
    rw [hg]
    exact funext fun i ↦ by simp [marker,read,eq]

end Bag

variable (B : Fin (l+1) → Bag m l)

def join : SignedTree m (l+1) l :=
  ⟨tree l,fun u ↦ (B u).e,fun u ↦ (B u).D,fun u ↦ (B u).name,fun u ↦ (B u).pos,
    fun u ↦ (B u).mark⟩

structure Valid : Prop where
  own : ∀ a, ∃! u, ((B u).pos a).isSome
  act : ∀ u j, (join B).incident u j → (B u).Active j
  vac : ∀ u j, ¬(join B).incident u j → (B u).Vacant j

namespace Valid

theorem either (h : Valid B) (u j) : (B u).Active j ∨ (B u).Vacant j :=
  (em _).imp (h.act u j) (h.vac u j)

theorem treeOk (h : Valid B) : BinaryTree (join B) := by
  refine ⟨⟨h.own,fun u ↦ (B u).inverse,fun u ↦ (B u).partition (h.either B u),
    fun u j k hn i hi ↦ Set.disjoint_left.mp ((B u).apart (h.either B u) j k hn) hi,
    fun u j ↦ (B u).distinct _ (h.either B u j),
    fun u j hn ↦ (h.vac u j hn).1,fun j ↦ ?_⟩,fun u j ↦ (B u).surj j (h.either B u j)⟩
  exact ((B _).liveArity _ (h.act _ _ (.inl rfl))).trans
    ((B _).liveArity _ (h.act _ _ (.inr rfl))).symm

theorem projection (h : Valid B) (x) :
    BinaryProjection (join B) x ↔ ∃ t, ∀ u, Kernel (B u).D ((B u).read x t) := by
  refine exists_congr fun t ↦ forall_congr' fun u ↦ ?_
  exact (B u).satisfies x t ((join B).incident u) (h.act u) (h.vac u)

end Valid
end GroupOptimization.GroupConstrainedIP.Restore
