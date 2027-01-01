import GeneralDeltaIP.Paper3.DiamondCross
import GeneralDeltaIP.WallGraphSector.Results
import GeneralDeltaChallenges.WallGraphModel

/-!
# Positioning directed tracks on satisfied graph edges
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
variable {w : Bits (Tile n)} {u : Bits (Place n)} {A B X K : Set (Place n)} {e : Tile n}
variable {w' : Bits (Tile n)} {u' : Bits (Place n)} {h v : ℕ → ℕ}

open WallGraph Grid Interior
variable {E P : Type} {a b : E → P} {S : Set E} {i j k l : Fin (m+1)}

structure Placement (w : Bits (Tile n)) (u : Bits (Place n)) (a b : E → P) (S : Set E) where
  f : ℕ → ℕ → P
  separate : ∀ {x y p q : ℕ}, x ≤ 2*n → y ≤ 2*n → (x+y)%2 = 0 →
    p ≤ 2*n → q ≤ 2*n → (p+q)%2 = 0 → f x y = f p q → x = p ∧ y = q
  edge : ∀ e, fitted w u e → Adj a b S
    (f (corner e).1.val (corner e).2.val) (f (middle e).1.val (middle e).2.val)

namespace Placement

variable (F : Placement w u a b S)

def transpose : Placement (rotate w) (rotate u) a b S where
  f := fun y x ↦ F.f x y
  separate := by
    intro x y p q hx hy h hp hq h' eq
    exact (F.separate hy hx (by omega) hq hp (by omega) eq).symm
  edge := by
    intro e fit
    apply F.edge e.swap
    simpa [fitted_iff,corner,middle,rotate] using fit

theorem path (t : Track w u h) (x : ℕ) (bound : x < 2*n) :
    Adj a b S (F.f x (h x)) (F.f (x+1) (h (x+1))) := by
  obtain ⟨e,fit,from',to'⟩ := t.arc x bound
  have link : Adj a b S (F.f (entry e).1.val (entry e).2.val) (F.f (exit e).1.val (exit e).2.val) := by
    unfold entry exit
    split
    · exact (F.edge e fit).flip
    exact F.edge e fit
  rw [from',to',place_fst (by omega),place_snd (t.valid _ (by omega)),
    place_fst (by omega),place_snd (t.valid _ bound)] at link
  exact link

variable (H : Lines w u m) (V : Lines w' u' m)

def lane (i j : Fin (m+1)) : Set P :=
  {p | ∃ x, H.Segment V i j x ∧ F.f x (H.h i x) = p}

theorem same {p} (first : p ∈ F.lane H V i j) (second : p ∈ F.lane H V k l) :
    i = k ∧ j = l := by
  obtain ⟨x,hx,rfl⟩ := first
  obtain ⟨y,hy,eq⟩ := second
  obtain ⟨rfl,eq'⟩ := F.separate hy.1 ((H.path k).valid y hy.1) ((H.path k).even y hy.1)
    hx.1 ((H.path i).valid x hx.1) ((H.path i).even x hx.1) eq
  have ik := (H.order _ hx.1).injective eq'
  subst k
  exact ⟨rfl,H.unique V hx hy⟩

theorem tied (i j) : Tied a b S (F.lane H V i j) := by
  intro g local'
  have const (x : ℕ) (hx : H.Segment V i j x) :
      g (F.f (H.start V i j) (H.h i (H.start V i j))) = g (F.f x (H.h i x)) := by
    obtain ⟨last,bound,high⟩ := hx
    induction x, bound using Nat.le_induction with
    | base => rfl
    | succ x prev ih =>
      have low : H.Segment V i j x := ⟨by omega,prev,fun k hk ↦ Nat.lt_of_succ_lt (high k hk)⟩
      exact (ih low.1 low.2.2).trans (local' _ ⟨x,low,rfl⟩ _
        ⟨x+1,⟨last,Nat.le_succ_of_le prev,high⟩,rfl⟩ (F.path (H.path i) x last))
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (const x hx).symm.trans (const y hy)

theorem cross (i : Fin (m+1)) (j : Fin m) :
    ∃ p ∈ F.lane H V i j.castSucc, ∃ q ∈ F.lane H V i j.succ, Adj a b S p q := by
  obtain ⟨x,lo,hi⟩ := H.adjacent V i j
  exact ⟨_,⟨x,lo,rfl⟩,_,⟨x+1,hi,rfl⟩,F.path (H.path i) x hi.1⟩

end Placement

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
