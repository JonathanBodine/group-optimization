import GeneralDeltaIP.Paper3.DiamondImprove

/-!
# Simultaneous directed linkages in quadratically many cut flips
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

def Line (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) (A B : Set (Place n)) :=
  TrackNet.Split (arrows w u) (front n) (back n) A B ∧ (A ∩ B).ncard ≤ m

theorem search (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :
    Pack w u m ∨ ∃ A B, Line w u m A B := by
  by_cases yes : Pack w u m
  · exact .inl yes
  right
  apply TrackNet.menger
  intro k D h
  by_contra! hi
  let f := Fin.castLE (show m+1 ≤ k from hi)
  have inj : Injective f := Fin.castLE_injective _
  exact yes ⟨D ∘ f,fun _ _ ne ↦ h.1 (inj.ne ne),fun i ↦ h.2 (f i)⟩

def rotate {α β : Type} (p : Bits (α × β)) : Bits (β × α) := p ∘ Prod.swap

@[simp] theorem twice {α β : Type} (p : Bits (α × β)) : rotate (rotate p) = p := rfl

theorem rotate_score (w : Bits (Tile n)) (u : Bits (Place n)) :
    score (rotate w) (rotate u) = score w u := by
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro e
  simp [fitted_iff,corner,middle,rotate]

def Both (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :=
  Pack w u m ∧ Pack (rotate w) (rotate u) m

inductive Update (w : Bits (Tile n)) (m : ℕ) (u : Bits (Place n)) : Bits (Place n) → Prop where
  | across {A B : Set (Place n)} : Line w u m A B → Update w m u (flip u (A \ back n))
  | along {A B : Set (Place n)} : Line (rotate w) (rotate u) m A B →
      Update w m u (rotate (flip (rotate u) (A \ back n)))

theorem improve {v : Bits (Place n)} (width : 8*m < n) (h : Update w m u v) :
    score w u < score w v := by
  cases h with
  | across h => exact improves width h.1 h.2
  | along h =>
    have better := improves width h.1 h.2
    rwa [← rotate_score w u,← rotate_score w (rotate _),twice]

theorem run (w : Bits (Tile n)) (width : 8*m < n) :
    ∃ u : Bits (Place n), Both w u m ∧ ∃ t ≤ 4*n^2, Relation.ReflTransGen (Update w m) 0 u ∧ ∃ f : ℕ → Bits (Place n),
      f 0 = 0 ∧ f t = u ∧ (∀ i < t, Update w m (f i) (f (i+1))) ∧
      (t:ℤ) ≤ score w u := by
  suffices ∀ b : ℕ, ∀ v : Bits (Place n), 4*(n:ℤ)^2 - score w v ≤ b →
      ∃ u, Both w u m ∧ ∃ t ≤ b, Relation.ReflTransGen (Update w m) v u ∧ ∃ f : ℕ → Bits (Place n),
        f 0 = v ∧ f t = u ∧ (∀ i < t, Update w m (f i) (f (i+1))) ∧ (t:ℤ) ≤ score w u - score w v by
    have non := (score_bounds w 0).1
    obtain ⟨u,good,t,bound,steps,f,start,stop,next,paid⟩ := this (4*n^2) 0 (by push_cast; omega)
    exact ⟨u,good,t,bound,steps,f,start,stop,next,by omega⟩
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro v enough
    have step : Both w v m ∨ ∃ x, Update w m v x := by
      rcases search w v m with ok|⟨_,_,h⟩
      · rcases search (rotate w) (rotate v) m with ready|⟨_,_,h⟩
        · exact .inl ⟨ok,ready⟩
        exact .inr ⟨_,.along h⟩
      exact .inr ⟨_,.across h⟩
    rcases step with ok|⟨x,h⟩
    · exact ⟨v,ok,0,by simp,.refl,fun _ ↦ v,rfl,rfl,by simp,by simp⟩
    have pay := improve width h
    have := (score_bounds w x).2
    obtain ⟨u,good,t,bound,steps,f,start,stop,next,paid⟩ := ih (b-1) (by omega) x (by omega)
    refine ⟨u,good,t+1,by omega,steps.head h,(fun j ↦ Nat.casesOn j v f),rfl,stop,?_,by omega⟩
    intro i hi
    cases i with
    | zero => change Update w m v (f 0)
              rwa [start]
    | succ i => exact next i (by omega)

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
