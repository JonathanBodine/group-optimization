import GeneralDeltaIP.AstraWalks.RectangleK

/-! # K.5. Every lightest linkage with many dense references gives an anchored fence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

theorem denseFence : DenseFence := by
  refine ⟨adequate,?_⟩
  intro r b k w par V I _ f A D d m n Q ref S _ P light η pos hη bound large
  obtain ⟨l,B,e,h⟩ := Readings.linkage d ref.1
  have h' : Reads Q B e := h
  rw [← graph d h'] at light
  obtain ⟨u,t⟩ := timed d (Readings.symmetric d h) (Tracks.underlying B) light
  obtain ⟨a,c,J,big,good,four⟩ := passes (η := η) h' t _ large
  obtain ⟨nt,le,_⟩ := counts par n
  have lk : 8*(horizontals r b k w : ℝ) ≤ η*n :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_left 8 le) bound
  have hn : 0 < n := by
    by_contra! bad
    have : 0 < (horizontals r b k w : ℝ) := by exact_mod_cast nt
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,mul_zero] at lk
    linarith
  have big' : ⌈(budget r b k w n : ℝ) * (8/η)^horizontals r b k w⌉₊ < J.card := by
    apply lt_of_le_of_lt (Nat.ceil_mono _) big
    have : 1 ≤ (8:ℝ)/η := (le_div_iff₀ pos).mpr (by linarith)
    gcongr
  obtain ⟨U,Z,sub,card,many,hit⟩ := pick_rows pos hn (budget r b k w n) _ lk
    (fun j ↦ touches P B u c (e (j,a))) J big' four
  exact rectangle par d.1 t hn (oriented h' ref a) (orient e a) rfl c Z
    (fun j hj x hx g k a' ↦ good j (sub hj) a x hx g k (.inl a')) U card many hit

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
