import GeneralDeltaIP.FlowGlue.Split

/-! # Grouping edge losses by table and projecting the dual price -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

abbrev Cert (n : ℕ) (D : Fin s → Gadget) := Report (V n D) (E D)

def quote (t : Cert n D) : Quote n s where
  scale := t.scale
  price v := t.price (pub D v)
  R := ∑ i, ∑ j, t.loss (addr D i j)
  loss i := ∑ j, t.loss (addr D i j)
  count := (blocks (widths D)).n * (full n (sizes D)).n
  active l := t.active (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  shore l := project (t.shore (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)

theorem price_extend (t : Cert n D) (d : Fin n → ℤ) :
    t.price ⬝ᵥ extend D d = (quote t).price ⬝ᵥ d := by
  rw [dotProduct,← (full n (sizes D)).e.symm.sum_comp (fun v ↦ t.price v * extend D d v),
    Fintype.sum_sum_type]
  simp [dotProduct,extend,quote,pub]

variable {p : Setup A D} {t : Cert n D}

theorem edge_bound (p : Setup A D)
    (h : t.Valid (Moves.orient p.graph u) (Moves.price (weights D) u))
    (hu : bits u) (hv : bits v) (e : E D) :
    t.price ⬝ᵥ (v e • Values p.graph e) - t.price ⬝ᵥ (u e • Values p.graph e) ≤
      t.scale * (weights D e * v e - weights D e * u e) + t.loss e := by
  have he := h.bound e
  have pos := h.nonneg e
  have change : Values (Moves.orient p.graph u) e =
      if u e = 0 then Values p.graph e else -Values p.graph e := by
    ext j
    rw [Moves.change]
    split <;> rfl
  rw [change] at he
  rcases hu e with a|a <;> rcases hv e with b|b <;> simp [a,b,Moves.price] at he ⊢ <;> linarith

theorem bound (h : t.Valid (Moves.orient p.graph u) (Moves.price (weights D) u))
    (ok : Valid A T r) (base : Base D T u x) (other : Realizes D T v y)
    (i : Fin s) (cheap : (D i).price (part v i) ≤ (T i).c (y i)) :
    -(quote t).loss i ≤ (quote t).scale * ((T i).c (y i) - (T i).c (x i)) -
      (quote t).price ⬝ᵥ emit (A i) ((T i).q (y i) - (T i).q (x i)) := by
  have diff := sum_le_sum (s := univ) fun j ↦ fun _ ↦
    edge_bound p h base.valid.binary other.binary (addr D i j)
  have he (j) : weights D (addr D i j) = (D i).cost j :=
    congrFun (part_pack (fun i ↦ (D i).cost) i) j
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← dotProduct_sum,he] at diff
  rw [← price_extend,← piece_change base.valid other ok,piece_eq p,piece_eq p,dotProduct_sub]
  have le := mul_le_mul_of_nonneg_left (sub_le_sub cheap (base.cheap i)) h.pos.le
  unfold Gadget.price at le
  simp only [quote,part] at le ⊢
  linarith

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
