import GeneralDeltaIP.Paper1.LPCode
import GeneralDeltaIP.Paper1.Period

/-! # An input-only loop limit independent of the period -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

variable {R K : ℕ}

def base (K n : ℕ) : ℕ := 2 * radius K n + 1

def fuel (K R n : ℕ) : ℕ := (base K n)^R + base K n

theorem card_sites (h : I.ranged K) (hr : I.J.r ≤ R) :
    I.sites.card ≤ (base K I.J.n)^R := by
  let l := radius K I.J.n
  have b (v : ↥I.sites) (j : Fin I.J.r) : |v.val j| ≤ (l : ℤ) := by
    obtain ⟨y,hy,he⟩ := mem_image.mp v.2
    rw [← he]
    exact h.1 y (mem_filter.mp hy).2 j
  let f : ↥I.sites → Fin I.J.r → Fin (base K I.J.n) := fun v j ↦
    ⟨(v.val j + l).toNat,by
      have := abs_le.mp (b v j)
      change _ < 2 * l + 1
      omega⟩
  have inj : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    funext j
    have h := congrArg Fin.val (congrFun he j)
    have hv := abs_le.mp (b v j)
    have hw := abs_le.mp (b w j)
    simp only [f] at h
    omega
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at le
  exact le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)

theorem base_admits (h : I.ranged K) : I.admits (base K I.J.n) := by
  apply exact_only
  rintro y ⟨hy,z,hz⟩
  funext j
  have hle := dev_le h hy j
  have dv : ((base K I.J.n : ℕ) : ℤ) ∣ I.dev y j := divides.mp ⟨z,hz⟩ j
  have he : I.dev y j = 0 := by
    by_contra hn
    have he := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr dv)
    unfold base at he
    omega
  exact sub_eq_zero.mp he

theorem room (h : I.ranged K) (hr : I.J.r ≤ R) (pre : I.Prefix m xs qs) :
    qs.length < fuel K R I.J.n :=
  (queries_le pre).trans (Nat.add_le_add (card_sites h hr)
    (no_earlier pre (Nat.succ_pos _) (base_admits h)))

theorem fuel_code (K R : ℕ) {n : Ω → ℕ} (h : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ .idx (fuel K R (n i)) := by
  have a := h.add (Run.one E)
  have b := ((Run.const E 2).mul (((Run.const E K).mul a).mul a)).add (Run.one E)
  have p (r : ℕ) : SP E fun i ↦ .idx ((base K (n i))^r) := by
    induction r with
    | zero => simpa using Run.one E
    | succ r ih => simp only [pow_succ]; exact ih.mul b
  exact (p R).add b

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
