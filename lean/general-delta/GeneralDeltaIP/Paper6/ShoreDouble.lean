import GeneralDeltaIP.Paper6.ShoreCertificate

/-! # Linear support bound on every doubled circulation, including isolated vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Moves

variable {n m : ℕ} {f : Fin m → Dart (Fin n)} {d : Fin n → ℤ}

theorem columnMass (d : Dart (Fin n)) : (∑ j, |d.val j|) ≤ 2 := by
  have single (v : State (Fin n)) : (∑ j, |atom v j|) = 1 := by
    simp [atom,apply_ite abs,sgn_abs]
  calc
    _ ≤ ∑ j, (|atom d.tail j| + |atom d.head j|) :=
      sum_le_sum fun j _ ↦ abs_sub _ _
    _ = _ := by rw [sum_add_distrib,single,single]; norm_num

theorem fluxMass (f : Fin m → Dart (Fin n)) {x : Fin m → ℤ} (hx : bits x) :
    (∑ v, |flux f x v|) ≤ 2 * m := by
  calc
    _ ≤ ∑ v, ∑ i, |x i * Values f i v| := by
      refine sum_le_sum fun v _ ↦ ?_
      rw [flux_apply]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (2:ℤ) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ ↦ ?_
      rcases hx i with eq|eq
      · simp [eq]
      simpa only [eq,one_mul,Values] using columnMass (f i)
    _ = _ := by simp [mul_comm]

theorem links {z : Edge n m → ℤ} (bz : bits z) (hz : flux (double f d) z = 0) :
    (∑ u, both z u) ≤ 2 * m := by
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun j _ ↦ ?_) (fluxMass f (x := first z) (fun j ↦ bz (.inl j)))
  have eq := congrFun hz (.inl j)
  rw [left,Pi.zero_apply] at eq
  have ht := le_abs_self (flux f (first z) j)
  have hh := neg_le_abs (flux f (first z) j)
  unfold Moves.sign at eq
  split at eq <;> linarith

theorem support {z : Fin (edges n m).n → ℤ} (hz : good (graph f d) z) :
    gain z ≤ (4:ℤ)*m := by
  let y := unpack (n := n) (m := m) z
  have eq : z = pack y := by ext; simp [y,pack,unpack]
  rw [eq,pack_good] at hz
  have a := (mass_bound (x := first y) fun j ↦ hz.1 (.inl j)).2
  have b := (mass_bound (x := second y) fun j ↦ hz.1 (.inr (.inl j))).2
  have c := links hz.1 hz.2
  rw [eq,show gain (pack y) = ∑ i, y i from (edges n m).e.sum_comp y,
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  change gain (first y) + (gain (second y) + ∑ u, both y u) ≤ _
  linarith

theorem changeBound {x y : Fin (edges n m).n → ℤ}
    (hx : good (graph f d) x) (hy : good (graph f d) y) :
    gain (toggle x y) ≤ (8:ℤ)*m := by
  have a := support hx
  have b := support hy
  refine le_trans (b := gain x + gain y) ?_ (by linarith)
  unfold gain
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rcases hx.1 i with p|p <;> rcases hy.1 i with q|q <;> simp [toggle,p,q]

namespace Job

def reduce (J : Job) : J.Double where
  N := (edges J.n J.m).n
  V := (vertices J.n).n
  ε := (edges J.n J.m).e
  ν := (vertices J.n).e
  f := graph J.f J.d
  w := Pricing.weights J.c
  c := pack (weights J.d (Pricing.weights J.c))
  same := Moves.compare J.c
  data := by
    intro i v
    rw [graph_value]
    generalize (edges J.n J.m).e i = e
    generalize (vertices J.n).e v = a
    rcases e with e|e|⟨r,k⟩ <;> rcases a with a|a
    · exact embed_val _ Sum.inl_injective _ _
    · simp [double,Values,embed,Dart.val,atom]
    · simp [double,Values,embed,Dart.val,atom]
    · exact embed_val _ Sum.inr_injective _ _
    · exact link_left J.d r a
    exact link_right J.d r a
  weights := by
    intro i
    unfold pack
    generalize (edges J.n J.m).e i = e
    rcases e with e|e|⟨r,k⟩ <;> rfl

end Job

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shore
