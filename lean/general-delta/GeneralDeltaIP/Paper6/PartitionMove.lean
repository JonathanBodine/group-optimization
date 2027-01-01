import GeneralDeltaIP.Paper6.PartitionTests

/-! # Selecting the first successful closure -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions

open Finset Matrix Function Binary Block
open GroupSFM GroupSFM.Machine BinaryCode RecoverRegular
open scoped Classical

variable {n m d : ℕ} {U : Space n} {K S X : Finset (Fin n)} {p q : Fin n → Fin n}
  {B C : Mat n} {b : Bool}

def possible (L : Roster (limit b)) (B : Mat n) (K : Finset (Fin n)) (q p : Fin n → Fin n) :=
  ∃ j, passes K b q p (L.table B p j)

def step (L : Roster (limit b)) (B : Mat n) (K : Finset (Fin n)) (q p : Fin n → Fin n) :=
  if h : ∃ j, passes K b q p (L.table B p j) then
    merge p (↑(L.table B p (Machine.pick h))) (Machine.pick (pick_spec h).2)
  else p

def loop (L : Roster (limit b)) (B : Mat n) (K : Finset (Fin n)) (q p : Fin n → Fin n) :
    ℕ → (Fin n → Fin n)
  | 0 => p
  | t+1 => step L B K q (loop L B K q p t)

variable {L : Roster (limit b)}

theorem takes (ls : Lists L) (shown : Shown U B) (ok : possible L B K q p) :
    ∃ S x, Move U K b q p S x ∧ step L B K q p = merge p S x := by
  unfold possible at ok
  have ans := pick_spec ok
  obtain ⟨w,thin⟩ := ls.valid B p (Machine.pick ok)
  have starts := pick_spec ans.2
  refine ⟨_,_,⟨starts.1,starts.2,w,?_,?_,?_⟩,dite_eq_left ok⟩
  · rwa [shown] at thin
  · intro eq
    simpa [allowed,eq] using ans.1
  · intro eq
    simpa [allowed,eq] using ans.1

theorem covers (ls : Lists L) (shown : Shown U B) {D : Set (Fin n)} {x : Fin n}
    (move : Move U K b q p D x) : possible L B K q p := by
  obtain ⟨y,hy,diff⟩ := move.other
  have hx := move.hit
  obtain ⟨a,c,d,ha,hc,hd,tri⟩ :
      ∃ a c d, a ∈ D ∧ c ∈ D ∧ d ∈ D ∧
        (b = true → q a ≠ q c ∧ q a ≠ q d ∧ q c ≠ q d) := by
    by_cases e : b = true
    · obtain ⟨a,ha,c,hc,d,hd,ds⟩ := (move.upper e).2
      exact ⟨a,c,d,ha,hc,hd,fun _ ↦ ds⟩
    exact ⟨x,x,x,hx,hx,hx,fun h ↦ (e h).elim⟩
  let X : Finset (Fin n) := {x,y,a,c,d}
  have sub : X ⊆ D.toFinset := by
    intro z hz
    simp only [X,mem_insert,mem_singleton] at hz
    rw [Set.mem_toFinset]
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
  have size : X.card ≤ 5 := by
    have h₁ := card_insert_le x ({y,a,c,d} : Finset (Fin n))
    have h₂ := card_insert_le y ({a,c,d} : Finset (Fin n))
    have h₃ := card_insert_le a ({c,d} : Finset (Fin n))
    have h₄ := card_insert_le c ({d} : Finset (Fin n))
    rw [card_singleton] at h₄
    unfold X
    omega
  have fit : (rect B D.toFinset D.toFinsetᶜ).rank ≤ limit b := by
    rw [shown,RecoverRegular.order,Set.coe_toFinset]
    exact move.thin
  obtain ⟨j,keep,inside⟩ := ls.covers B p D.toFinset
    (by rw [Set.coe_toFinset]; exact move.whole) fit X sub ⟨x,by simp [X]⟩ size
  have inc : ↑(L.table B p j) ⊆ D := fun _ h ↦ Set.mem_toFinset.mp (inside h)
  refine ⟨j,?_,x,keep (by simp [X]),y,keep (by simp [X]),diff⟩
  unfold allowed
  split
  · next e =>
    exact ⟨(move.upper e).1.mono_right inc,
      a,keep (by simp [X]),c,keep (by simp [X]),d,keep (by simp [X]),tri e⟩
  next e =>
    intro i hi k hk
    exact move.lower (by simpa using e) ⟨hi.1,inc hi.2⟩ ⟨hk.1,inc hk.2⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions
