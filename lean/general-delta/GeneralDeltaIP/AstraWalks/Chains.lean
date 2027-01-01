import GeneralDeltaIP.AstraWalks.Assemble
import GeneralDeltaIP.AstraWalks.Crossings

/-! # Closing parallel chains and restricting a family to a sublist -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {J : Type} {S : Finset I} {T : Tour f S} {C : Series} {m n i : ℕ}

namespace Tour

theorem parallelChains : ParallelChains := by
  intro V I f S T a L w o C u J _ t p
  by_contra! big
  obtain ⟨D,⟨B⟩⟩ := makeFrame o C u t p big (Nat.zero_lt_succ _)
  obtain ⟨s,next⟩ := D.successors
  obtain ⟨M⟩ := Wiring.match_exists D.read s
  have limit := Frame.closed w next M (B.all_routes _)
  rw [Fintype.card_fin,listSize] at limit
  omega

end Tour

def Thread.trim (t : Thread) (i n : ℕ) : Thread where
  arrive k := if k = 0 then t.leave i else t.arrive (i+k)
  leave k := if k = 0 then t.leave i else if k+1 = n then t.arrive (i+k) else t.leave (i+k)

theorem Thread.trim_first (t : Thread) (i n : ℕ) : (t.trim i n).leave 0 = t.leave i := by
  simp [trim]

theorem Thread.trim_last (t : Thread) (i n : ℕ) :
    (t.trim i (n+2)).arrive (n+1) = t.arrive (i+(n+1)) := by simp [trim]

theorem Thread.trim_sub (t : Thread) (i n k : ℕ) : (t.trim i n).span k ⊆ t.span (i+k) := by
  refine (interval_span _ _).span ?_ ?_
  · by_cases h : k = 0
    · subst k
      simpa only [span,trim,ite_true,Nat.add_zero] using t.dep i
    simpa only [span,trim,ite_eq_right h] using t.arr (i+k)
  by_cases h : k = 0
  · subst k
    simpa only [span,trim,ite_true,Nat.add_zero] using t.dep i
  by_cases v : k+1 = n
  · simpa only [span,trim,ite_eq_right h,ite_eq_left v] using t.arr (i+k)
  simpa only [span,trim,ite_eq_right h,ite_eq_right v] using t.dep (i+k)

namespace Tour

variable {t : J → Thread}

theorem Parallel.trim (p : T.Parallel C m t) (i n : ℕ) (pos : 0 < n) (le : i+n ≤ m)
    (B : Series) (sub : ∀ k < n, C (i+k) ⊆ B k) :
    T.Parallel B n (fun j ↦ (t j).trim i n) := by
  constructor
  · intro j
    have z := p.valid j
    constructor
    · intro k hk
      obtain ⟨a,b⟩ := z.points (i+k) (by omega)
      have x := sub _ hk a
      have y := sub _ hk b
      by_cases eq : k = 0
      · subst k
        simpa [Thread.trim] using y
      simp only [Thread.trim,ite_eq_right eq]
      exact ⟨x,by split <;> assumption⟩
    · intro k hk
      have link := z.link (i+k) (by omega)
      cases k <;> simpa [Thread.trim,Nat.add_assoc,show _ ≠ n from hk.ne] using link
    · simp [Thread.trim]
    simp only [Thread.trim,Nat.sub_add_cancel pos,ite_true]
  intro k hk j l ne
  exact (p.sep (i+k) (by omega) ne).mono ((t j).trim_sub ..) ((t l).trim_sub ..)

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
