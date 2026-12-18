import GroupOptimization.Minimization.Seed.Labels

namespace GroupOptimization.GroupSFM.Machine.Seed

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {P : Ω → ℕ → Prop}

theorem Run.sumIdxArray {x : ∀ u, Fin (n u) → ℕ}
    (v : Run E (fun u ↦ .vec (n u) fun i ↦ .idx (x u i)) P) :
    SP E (fun u ↦ .idx (∑ i, x u i)) := by
  refine v.sumArray (G := fun _ ↦ ℕ) (x := x) (enc := fun _ ↦ .idx)
    (.zero E) ⟨?_, .const 0⟩ fun _ _ a b ↦ a.add b
  refine (v.words.pull Sigma.fst).mono fun i ↦ ?_
  have h : upto (x i.1) i.2.val ≤ ∑ j, (x i.1 j + 1) := by
    apply Finset.sum_le_sum
    intro j _
    split <;> omega
  simp only [Value.words]
  omega

theorem Run.sumIdx {x : ∀ u, Fin (n u) → ℕ}
    (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .idx (x i.1 i.2))) :
    SP E (fun u ↦ .idx (∑ i, x u i)) :=
  (count.vec (x := fun u i ↦ .idx (x u i)) body).sumIdxArray


namespace Run

variable {X : ∀ u, Finset (Fin (n u))}

theorem card (hx : Run E (fun u ↦ .mask (X u)) P) : SP E (fun u ↦ .idx (X u).card) := by
  have h := hx.len.sumIdx (x := fun u i ↦ if i ∈ X u then 1 else 0)
    fun D l hj ↦ (((hx.pull l).mem hj).ite (one D) (zero D)).congr fun _ ↦ by split <;> rfl
  exact h.congr fun u ↦ by simp


variable {C : Ω → Prop} [DecidablePred C]

theorem iteIdx {x y : Ω → ℕ} (h : SP E (fun u ↦ .bit (decide (C u))))
    (hx : SP E (fun u ↦ .idx (x u))) (hy : SP E (fun u ↦ .idx (y u))) :
    SP E (fun u ↦ .idx (if C u then x u else y u)) :=
  (h.ite hx hy).congr fun _ ↦ by split <;> rfl


theorem bit (b : Bool) : SP E (fun _ ↦ .bit b) := by
  cases b
  · exact no E
  · exact yes E

theorem bitList (f : Bool → Bool) (l : List Bool) :
    SP E (fun _ ↦ .ofList (fun b ↦ .bit (f b)) l) := by
  let e : Bool → Value := fun b ↦ .bit (f b)
  induction l with
  | nil => exact nil E (fun _ ↦ e)
  | cons b l ih =>
    have a : SP E (fun _ ↦ .list e [b]) :=
      singleton (A := fun _ ↦ Bool) (e := fun _ ↦ e) (a := fun _ ↦ b) (bit (f b))
    exact append (A := fun _ ↦ Bool) (e := fun _ ↦ e) (x := fun _ ↦ [b]) (y := fun _ ↦ l) a ih

theorem binaryConst (z : ℤ) : SP E (fun _ ↦ .signedBinary z) := by
  cases z with
  | ofNat n => exact (no E).both (bitList id n.bits)
  | negSucc n => exact (yes E).both (bitList (!·) n.bits)

/-- Bounded lookup in a fixed finite list. -/
theorem lookup (f : ℕ → ℤ) (hn : SP E (fun u ↦ .idx (n u))) (k : ℕ) :
    SP E (fun u ↦ .signedBinary (f (min (n u) k))) := by
  induction k with
  | zero =>
    exact (binaryConst (E := E) (f 0)).congr fun u ↦ by simp
  | succ k ih =>
    refine (((Run.const E k).lt hn).ite (binaryConst (f (k+1))) ih).congr fun u ↦ ?_
    split
    · rw [min_eq_right (by omega)]
    · rw [min_eq_left (by omega),min_eq_left (by omega)]

theorem binaryDiff {m : Ω → ℕ} (a : SP E (fun u ↦ .idx (n u)))
    (b : SP E (fun u ↦ .idx (m u))) (k : ℕ) (ha : ∀ u, n u ≤ k) (hb : ∀ u, m u ≤ k) :
    SP E (fun u ↦ .signedBinary ((n u : ℤ) - m u)) := by
  have pos := lookup Int.ofNat (a.sub b) k
  have neg := lookup Int.negSucc ((b.sub a).sub (one E)) k
  refine ((a.lt b).ite neg pos).congr fun u ↦ ?_
  have := ha u
  have := hb u
  split <;> congr 1
  · omega
  · rw [Int.ofNat_eq_natCast]; omega

end Run

end GroupOptimization.GroupSFM.Machine.Seed
