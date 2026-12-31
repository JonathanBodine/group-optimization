import GeneralDeltaChallenges.TransferSlots
import GeneralDeltaIP.ConsoleKit.Results

/-! # Implementing register operations in either slot order -/

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Timed Console Signal Wiring

variable {n : ℕ} {C S T : Type} [Fintype T] {P : Data (Rows n Unit) C S T}
    {o : Offset (Rows n Unit) T} {u : Shift n T} {L : Slots n} {l r : Fin n}

private theorem chainSteps {f g : Step} (hf : execute P o u L l r f)
    (hg : execute P o u L l r g) : execute P o u L l r (g ∘ f) := by
  apply weaken (Console.seq hf hg)
  rintro x z a b ⟨c, ⟨first, keep⟩, second, last⟩
  exact ⟨second.trans (congrArg g first), fun t off ↦ (last t off).trans (keep t off)⟩

private theorem expandFixed {a b : Cell n} {i j : Fin n} (h : fixed i j a b)
    (hi : l ≤ i ∧ i ≤ r) (hj : l ≤ j ∧ j ≤ r) : fixed l r a b := by
  intro t off
  apply h
  unfold betweenSites at *
  omega

private theorem rightStep {h : State n} (relays : Relays P o h) (ord : ordered L l r) :
    execute P o u L l r (sendRight (h L.near + h L.across)) := by
  apply weaken (relays L.near L.across)
  rintro x z a b ⟨aux, same, change, keep⟩
  unfold ordered at ord
  refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
  unfold fixed at keep
  simp (disch := unfold betweenSites; omega) only [inspect, sendRight, aux, same, change, keep,
    Registers.mk.injEq, true_and, and_true]
  ac_rfl

private theorem leftStep {h : State n} (relays : Relays P o h) (ord : ordered L l r) :
    execute P o u L l r (sendLeft (h L.near + h L.across)) := by
  apply weaken (relays L.across L.near)
  rintro x z a b ⟨aux, same, change, keep⟩
  unfold ordered at ord
  refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
  unfold fixed at keep
  simp (disch := unfold betweenSites; omega) only [inspect, sendLeft, aux, same, change, keep,
    Registers.mk.injEq, true_and, and_true]
  ac_rfl

private theorem sameStep {h : State n} (relays : Relays P o h) (i j : Fin n)
    (eq : h i = h j) : performs P o (fun _ _ a b ↦
      auxValue b = auxValue a ∧ sites b i = sites a i ∧ sites b j = sites a i ∧ fixed i j a b) := by
  apply weaken (relays i j)
  rintro x z a b ⟨aux, same, change, keep⟩
  rw [eq, CharTwo.add_self_eq_zero, zero_mul, add_zero] at change
  exact ⟨aux, same, change, keep⟩

private theorem saveStep (access : Access) {h : State n} (relays : Relays P o h)
    (terminal : Terminal P o u L.tip) (ord : ordered L l r) (align : aligned L h) :
    execute P o u L l r (save (h L.near + h L.across)) := by
  rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) (h L.near + h L.across) with zero | one
  · have eq : h L.tip = h L.across :=
      align.2.2.1.symm.trans ((by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ zero)
    apply weaken (access P o h u L.tip L.across relays terminal eq).2
    rintro x z a b ⟨aux, change, keep⟩
    unfold ordered at ord
    refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
    unfold fixed at keep
    simp (disch := unfold betweenSites; omega) [inspect, save, aux, change, keep, zero,
      add_right_comm (u x z), CharTwo.add_self_eq_zero]
  · have eq : save 1 = sendRight 1 := by
      funext a
      simp [save, sendRight, add_comm]
    rw [one, eq, ← one]
    exact rightStep relays ord

theorem implementOf (access : Access) : Implement := by
  intro n C S T _ P o h u L l r relays terminal ord align
  obtain ⟨put, get⟩ := access P o h u L.tip L.near relays terminal align.2.2.1.symm
  refine ⟨fun hf hg ↦ chainSteps hf hg, saveStep access relays terminal ord align,
    ?park, ?fetch, ?put, ?get, ?inside, ?outside, ?further, rightStep relays ord, leftStep relays ord⟩
  case put =>
    apply weaken put
    rintro x z a b ⟨aux, same, keep⟩
    unfold ordered at ord
    refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
    unfold fixed at keep
    simp (disch := unfold betweenSites; omega) [inspect, loadExtra, aux, same, keep]
  case get =>
    apply weaken get
    rintro x z a b ⟨aux, change, keep⟩
    unfold ordered at ord
    refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
    unfold fixed at keep
    simp (disch := unfold betweenSites; omega) [inspect, unloadExtra, aux, change, keep,
      add_right_comm (u x z), CharTwo.add_self_eq_zero]
  case' park => apply weaken (sameStep relays _ _ align.2.2.2)
  case' fetch => apply weaken (sameStep relays _ _ align.2.2.2.symm)
  case' inside => apply weaken (sameStep relays _ _ align.2.1)
  case' outside => apply weaken (sameStep relays _ _ align.2.1.symm)
  case' further => apply weaken (sameStep relays _ _ align.1.symm)
  all_goals
    rintro x z a b ⟨aux, same, change, keep⟩
    unfold ordered at ord
    refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
    unfold fixed at keep
    simp (disch := unfold betweenSites; omega) [inspect, stash, restore, inward, outward,
      moveFar, aux, same, change, keep]

end GroupOptimization.GeneralDeltaIP.Transfer
