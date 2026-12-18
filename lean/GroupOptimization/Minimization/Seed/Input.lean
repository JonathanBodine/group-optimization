import GroupOptimization.Minimization.Seed.Simulation
import GroupOptimization.Minimization.Seed.Solver

namespace GroupOptimization.GroupSFM.Machine.Seed

open Restricted

def data (I : Restricted) : Value :=
  .pair (.pair (.mask I.d.required) (.mask I.d.excluded)) (.list Value.arc I.d.arcs)

def raw (I : Restricted) : Value :=
  .pair (.idx (I.n+1)) (.pair (data I) (.pair (.mask I.P) (.mask I.Q)))

/-- Subtract the length of the required mask from the unary size.
This also produces one when the ground set is empty. -/
def initial : Code :=
  let w := right.comp right
  let n := (w.comp left).comp (.prim .len)
  let one := (left.pair n).comp (.prim .sub)
  .pair (.pair one one) (.pair (.pair (binary left .lt) (right.comp left)) w)

theorem initial_short {o : Oracle} {n N B : ℕ} {d : Value} {P Q : Finset (Fin n)}
    (hw : d.words + 4*n ≤ N) (hd : d.width ≤ B) :
    let w := Value.pair (.mask P) (.mask Q)
    let source := Value.pair (.idx (n+1)) (.pair d w)
    Short o N B source initial (.pair (seed false) (.pair (.pair (.bit false) d) w)) 44 := by
  intro w source
  have a : Short o N B source left (.idx (n+1)) 1 := by
    apply Short.prim rfl <;> simp [source,w,Value.words,Value.width] <;> omega
  have b : Short o N B source right (.pair d w) 1 := by
    apply Short.prim rfl <;> simp [source,w,Value.words,Value.width] <;> omega
  have c : Short o N B (.pair d w) right w 1 := by
    apply Short.prim rfl <;> simp [w,Value.words,Value.width] <;> omega
  have e : Short o N B (.pair d w) left d 1 := by
    apply Short.prim rfl <;> (try simp [w,Value.words,Value.width]) <;> omega
  have g : Short o N B w left (.mask P) 1 := by
    apply Short.prim rfl <;> simp [w,Value.words,Value.width]; omega
  have l : Short o N B (.mask P) (.prim .len) (.idx n) 1 := by
    apply Short.prim rfl <;> simp [Value.words,Value.width]; omega
  have sub : Short o N B (.pair (.idx (n+1)) (.idx n)) (.prim .sub) (.idx 1) 1 := by
    apply Short.prim (by simp [Prim.eval]) <;> simp [Value.words,Value.width]; omega
  have lt : Short o N B (.pair (.idx (n+1)) (.idx (n+1))) (.prim .lt) (.bit false) 1 := by
    apply Short.prim (by simp [Prim.eval]) <;> simp [Value.words,Value.width]; omega
  have mask := b.comp c
  have count := (mask.comp g).comp l
  have one := (a.pair count (by simp only [Value.words]; omega) (Nat.zero_le _) (Nat.zero_le _)).comp sub
  have units := one.pair one (by simp [Value.words]) (Nat.zero_le _) (Nat.zero_le _)
  have flag := (a.pair a (by simp only [Value.words]; omega) (Nat.zero_le _) (Nat.zero_le _)).comp lt
  have desc := flag.pair (b.comp e) (by simp only [Value.words]; omega) (Nat.zero_le _) hd
  have body := desc.pair mask (by simp [w,Value.words]; omega)
    (by simp [Value.width,hd]) (by simp [w,Value.width])
  have full := units.pair body (by simp [w,Value.words]; omega)
    (by simp [Value.width]) (by simp [w, Value.width, hd])
  exact full

theorem initial_run (I : Restricted) (hem : I.d.empty = false) {N B : ℕ}
    (hw : I.input.words ≤ N) (hd : I.input.width ≤ B) :
    Short I.oracle N B (raw I) initial (.pair (seed false) I.input) 44 := by
  change (Value.pair (.pair (.bit I.d.empty) (data I)) (.pair (.mask I.P) (.mask I.Q))).words ≤ N at hw
  change (Value.pair (.pair (.bit I.d.empty) (data I)) (.pair (.mask I.P) (.mask I.Q))).width ≤ B at hd
  change Short _ _ _ _ _ (.pair (seed false)
    (.pair (.pair (.bit I.d.empty) (data I)) (.pair (.mask I.P) (.mask I.Q)))) _
  rw [hem]
  simp only [Value.words, Value.width, Value.mask_words] at hw hd
  exact initial_short (d := data I) (P := I.P) (Q := I.Q) (by omega) (by omega)

theorem restriction :
    ∃ (p : Code) (c b : ℕ), ∀ I : Restricted, I.d.empty = false →
      ∃ (t : Cost) (a : Reply (Fin I.n) ℚ), Exec I.oracle p (raw I) t (.minimumReply a) ∧
        Answer I.family I.f a ∧ t.time ≤ (I.dim+2)^c ∧ t.bits ≤ (I.dim+t.seen+2)^b := by
  obtain ⟨a, ⟨p, t, h, fit, _⟩, ha⟩ := solve
  have hu : Time dim (fun I ↦ unitCost (t I).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  have bound : Time dim (fun I ↦ (t I).time * factor (t I).time + 45 * unitCost (t I).time) :=
    (fit.time.mul ((Small.const 64).mul hu)).add ((Small.const 45).mul hu)
  obtain ⟨c,hc⟩ := bound.bound
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  refine ⟨.comp initial p,c,b,fun I hem ↦ ?_⟩
  have hi : Trace I.oracle false p I.input (t I) (.minimumReply (a I)) := h I
  obtain ⟨r, hr, rt, rb, rs⟩ := hi.simulate (le_max_right (t I).bits 3) le_rfl (le_max_left _ _)
  obtain ⟨q, hq, qt, qb, qs⟩ := initial_run I hem hi.sized.2.1
    (hi.sized.2.2.1.trans (le_max_left _ 3))
  refine ⟨_, a I, .comp hq hr, ha I, le_trans ?_ (hc I), ?_⟩
  · have := positiveCost (t I).time
    simp only [Cost.join]
    omega
  · simp only [Cost.join, qs, rs, Nat.zero_max]
    exact (max_le qb rb).trans (hb I _ ⟨trivial, le_rfl⟩)

end GroupOptimization.GroupSFM.Machine.Seed
