import GeneralDeltaChallenges.MatesCompress

namespace GroupOptimization.GeneralDeltaIP.Mates

open Timed Signal

theorem endpointOf (ng : NoGrowth) (enc : Encode) (words : BookWords) : EndpointBound := by
  intro S T _ _ k
  by_contra! unbounded
  choose n P M paths good few small large using unbounded
  choose D coded using fun r ↦ enc (P r) (M r) (small r)
  let seq : ℕ → ℕ := Nat.rec 0 (fun _ r ↦ n r)
  have inc : StrictMono (fun i ↦ n (seq i)) :=
    strictMono_nat_of_lt_succ fun i ↦ large (n (seq i))
  obtain ⟨i, j, lt, g, embed⟩ := words (fun i ↦ n (seq i)) (fun i ↦ M (seq i))
    (fun i ↦ D (seq i)) k (fun i ↦ few (seq i))
  exact (inc lt).not_ge (ng embed (coded (seq i)) (coded (seq j)) (paths (seq j)) (good (seq j)))

end GroupOptimization.GeneralDeltaIP.Mates
