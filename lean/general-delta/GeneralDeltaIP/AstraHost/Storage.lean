import GeneralDeltaIP.AstraHost.Count

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # A polynomial bound on configurations at every iteration -/

open GroupSFM.Machine

variable {Ω : Type} {N n p m : Ω → ℕ}

def Limited (N : Ω → ℕ) (x : Ω → Value) :=
  Time N (fun i ↦ (x i).words) ∧ ∀ i, (x i).width ≤ 4

namespace Limited

theorem both {x y : Ω → Value} (a : Limited N x) (b : Limited N y) :
    Limited N (fun i ↦ .pair (x i) (y i)) :=
  ⟨(a.1.add b.1).add (.const 1), fun i ↦ max_le (a.2 i) (b.2 i)⟩

theorem idx (h : Time N n) : Limited N (fun i ↦ .idx (n i)) :=
  ⟨h.add (.const 1),fun _ ↦ Nat.zero_le _⟩

theorem vec {x : ∀ i, Fin (n i) → Value} (h : Time N n)
    (b : Limited (fun i : Steps n ↦ N i.1) (fun i ↦ x i.1 i.2)) :
    Limited N (fun i ↦ .vec (n i) (x i)) :=
  ⟨((Small.sum (f := fun i j ↦ (x i j).words) b.1 h).add h).add (.const 1),
    fun i ↦ Finset.sup_le fun j _ ↦ b.2 ⟨i,j⟩⟩

theorem ns {x : ∀ i, Fin (p i) → Fin (n i)} (hp : Time N p) (hn : Time N n) :
    Limited N (fun i ↦ numbers (x i)) :=
  vec hp (idx ((hn.pull Sigma.fst).mono fun u ↦ (x u.1 u.2).isLt.le))

theorem mat {A : ∀ i, Mat ℤ (p i) (n i)} (hp : Time N p) (hn : Time N n)
    (h : ∀ i j k, |A i j k| ≤ 1) : Limited N (fun i ↦ tab (A i)) := by
  constructor
  · change Time N (fun i ↦ (Value.mat (overQ (A i))).words)
    simp only [Value.mat_words]
    exact ((hp.mul ((hn.add hn).add (.const 1))).add hp).add (.const 1)
  refine fun i ↦ Value.mat_width (A := overQ (A i)) fun j k ↦ ?_
  obtain ⟨a,e⟩ := (sign_iff_abs_le _).mpr (h i j k)
  change RationalTape.ratSize (A i j k : ℚ) ≤ 4
  rw [← e]
  cases a <;> decide

theorem config {r : ∀ i, Round (m i)} (hm : Time N (fun i ↦ m i+1))
    (hp : Time N (fun i ↦ (r i).C.p)) (he : Time N (fun i ↦ (r i).C.e))
    (hd : Time N (fun i ↦ (r i).C.d)) (hn : Time N (fun i ↦ (r i).C.n))
    (ht : Time N (fun i ↦ (r i).C.t)) : Limited N (fun i ↦ (r i).C.code) := by
  have z := fun i ↦ (r i).valid.ternary
  have a := mat hd hn (fun i ↦ (z i).2.2.1)
  have w := mat hd hm (fun i ↦ (z i).2.2.2.1)
  have M := mat hp he (fun i ↦ (z i).1)
  have P := mat hd he (fun i ↦ (z i).2.1)
  refine ((idx hn).both (a.both w)).both
    (M.both (P.both ((ns hp he).both ((ns he ht).both (vec ht ?_)))))
  exact mat (hd.pull Sigma.fst) (.const 3) fun u ↦ (z u.1).2.2.2.2 u.2

end Limited

end GroupOptimization.GeneralDeltaIP.Astra.Host
