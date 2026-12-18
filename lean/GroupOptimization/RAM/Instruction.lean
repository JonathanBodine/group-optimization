import GroupOptimization.RAM.Access

/-!
# A charged implementation of each successful scalar RAM instruction

The instruction is fixed at program construction. Only the registers and
the projection length can vary between inputs. The proof for division
obtains a nonzero divisor from the successful RAM transition.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open RAMSim OAI.Optimization.LinearProgramming.RAM

variable {Ω : Type*} {E : Env Ω} {U : Ω → ℕ} {s t : Ω → Registers}

theorem instruction (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hb : ∀ u, Bounded (U u) (s u)) (i : Instr) (hi : ∀ u, ceiling i < U u)
    (he : ∀ u, execInstr i (s u) = some (t u)) :
    SP E (fun u ↦ .registers (U u) (t u)) := by
  have rd := fun j (h : j ≤ ceiling i) ↦ hs.readData (const E j) (fun u ↦ h.trans_lt (hi u))
  have ra := fun j (h : j ≤ ceiling i) ↦ hs.readAddress (const E j) (fun u ↦ h.trans_lt (hi u))
  cases i <;> simp only [ceiling, execInstr, Rat.cast_id, Option.some.injEq] at rd ra he
  case div j a b =>
    have hn (u : Ω) : (s u).data b ≠ 0 := by
      intro hz
      simpa only [hz, ↓reduceIte, reduceCtorEq] using he u
    simp only [hn, ↓reduceIte, Option.some.injEq] at he
    rw [← funext he]
    exact hs.writeData (const E j)
      ((rd a (by omega)).divQ
        (rd b (by omega)) hn)
  all_goals rw [← funext he]
  case const j q => exact hs.writeData (const E j) (literal E q)
  case copy j a => exact hs.writeData (const E j) (rd a (by omega))
  case add j a b =>
    exact hs.writeData (const E j)
      ((rd a (by omega)).addQ (rd b (by omega)))
  case sub j a b =>
    exact hs.writeData (const E j)
      ((rd a (by omega)).subQ (rd b (by omega)))
  case mul j a b =>
    exact hs.writeData (const E j)
      ((rd a (by omega)).mulQ (rd b (by omega)))
  case load j a =>
    have h := ra a (by omega)
    exact hs.writeData (const E j) (hs.readData h (fun u ↦ (hb u).index a))
  case store a j =>
    exact hs.writeData (ra a (by omega))
      (rd j (by omega))
  case addrConst j a => exact hs.writeAddress (const E j) (const E a)
  case addrCopy j a =>
    exact hs.writeAddress (const E j) (ra a (by omega))
  case incr j a =>
    exact hs.writeAddress (const E j) ((ra a (by omega)).add (one E))
  case decr j a =>
    exact hs.writeAddress (const E j) ((ra a (by omega)).sub (one E))
  case addrLoad j a =>
    have h := ra a (by omega)
    exact hs.writeAddress (const E j) (hs.readAddress h (fun u ↦ (hb u).index a))
  case addrStore a j =>
    exact hs.writeAddress (ra a (by omega))
      (ra j (by omega))
  case branchLT a b y n =>
    have h := (rd a (by omega)).ltQ
      (rd b (by omega))
    exact hs.setPC (h.iteIdx (const E y) (const E n))
  case branchAddrLT a b y n =>
    have h := (ra a (by omega)).lt
      (ra b (by omega))
    exact hs.setPC (h.iteIdx (const E y) (const E n))
  case jump j => exact hs.setPC (const E j)
  case halt tag => exact hs.setTag tag

end GroupOptimization.GroupSFM.Machine.Run
