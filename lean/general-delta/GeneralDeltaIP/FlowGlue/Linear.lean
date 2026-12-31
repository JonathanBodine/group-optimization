import GeneralDeltaIP.FlowGlue.Slots

/-! # Expressing global flux by signed terminal contributions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}

def extend (D : Fin s → Gadget) (d : Fin n → ℤ) (v : V n D) :=
  Sum.elim d (fun _ ↦ 0) ((full n (sizes D)).e v)

@[simp] theorem extend_pub (d : Fin n → ℤ) (v) : extend D d (pub D v) = d v := by
  simp [extend,pub]

@[simp] theorem extend_priv (d : Fin n → ℤ) (i j) : extend D d (priv n D i j) = 0 := by
  simp [extend,priv]

def boundary (A : Fin s → Path n) (D : Fin s → Gadget) (i : Fin s) (q : Triple) :=
  ∑ k, q k • atom (place A D i k)

def target (A : Fin s → Path n) (D : Fin s → Gadget) (d : Fin n → ℤ) :=
  extend D d - ∑ i, boundary A D i (D i).base

def piece (A : Fin s → Path n) (D : Fin s → Gadget) (i : Fin s) (x : Fin (D i).m → ℤ) :=
  ∑ v, net (D i).tail (D i).head x v • atom (slot A D i v)

theorem piece_eq (h : Setup A D) (i : Fin s) (x : Fin (D i).m → ℤ) :
    piece A D i x = ∑ j, x j • Values h.graph (addr D i j) := by
  ext v
  simp only [piece,net,inc,FlowScalar.unit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [sub_mul,sum_sub_distrib,ite_mul,Values,Dart.val,Setup.localArc,mul_sub]

theorem global (h : Setup A D) (x : E D → ℤ) :
    flux h.graph x = ∑ i, piece A D i (part x i) := by
  unfold flux
  rw [edges D]
  exact sum_congr rfl fun i _ ↦ (piece_eq h i _).symm

theorem place_extend {i : Fin s} {q : Triple} (miss : ∀ j, A i j = none → q j = 0) :
    boundary A D i q = extend D (emit (A i) q) := by
  funext v
  obtain ⟨u,rfl⟩ := (full n (sizes D)).e.symm.surjective v
  rcases u with u|⟨l,k⟩
  · change boundary A D i q (pub D u) = extend D (emit (A i) q) (pub D u)
    rw [extend_pub]
    simp only [boundary,emit,Finset.sum_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    cases hj : A i j with
    | none => simp [miss j hj]
    | some p =>
      rcases p with ⟨w,b⟩
      simp [place,hj,atom,Terminals.pin,Gain.Reading.unit,sgn,Stable.Box.act,pub]
  change boundary A D i q (priv n D l k) = extend D (emit (A i) q) (priv n D l k)
  rw [extend_priv,boundary,Finset.sum_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  cases hj : A i j with
  | none => simp [miss j hj]
  | some p => simp [place,hj,atom,priv,pub]

theorem piece_allowed (i : Fin s) {x : Fin (D i).m → ℤ} (hx : (D i).Allowed x) :
    piece A D i x + boundary A D i (D i).base = boundary A D i ((D i).key x) := by
  unfold piece
  rw [Fin.sum_univ_add]
  simp only [hx.2,zero_smul,sum_const_zero,add_zero,first,boundary,Gadget.key,
    add_smul,sum_add_distrib]
  exact add_comm .. 

theorem slot_priv (i l : Fin s) (j : Fin (D i).n) (k : Fin (3+(D l).n)) :
    atom (slot A D l k) (priv n D i (j.natAdd 3)) =
      if (⟨l,k⟩ : Index (sizes D)) = ⟨i,j.natAdd 3⟩ then 1 else 0 := by
  induction k using Fin.addCases with
  | left k =>
    have ne : (⟨l,k.castAdd (D l).n⟩ : Index (sizes D)) ≠ ⟨i,j.natAdd 3⟩ := by
      intro e
      have e' := congrArg (fun u : Index (sizes D) ↦ u.2.val) e
      simp at e'
      omega
    rw [ite_eq_right ne,first]
    unfold place
    split
    · simp [atom,priv,pub]
    simp [atom,priv,ne.symm]
  | right k => simp [atom,sgn,priv,eq_comm]

theorem base_zero (i l : Fin s) (j : Fin (D i).n) :
    boundary A D l (D l).base (priv n D i (j.natAdd 3)) = 0 := by
  rw [boundary,Finset.sum_apply]
  refine sum_eq_zero fun k _ ↦ ?_
  have ne : (⟨l,k.castAdd (D l).n⟩ : Index (sizes D)) ≠ ⟨i,j.natAdd 3⟩ := by
    intro e
    have eq := congrArg (fun u : Index (sizes D) ↦ u.2.val) e
    simp at eq
    omega
  rw [Pi.smul_apply,← first (D := D),slot_priv,ite_eq_right ne,smul_zero]

theorem private_net (h : Setup A D) {x : E D → ℤ} {d : Fin n → ℤ}
    (ok : flux h.graph x = target A D d) (i : Fin s) (j : Fin (D i).n) :
    net (D i).tail (D i).head (part x i) (j.natAdd 3) = 0 := by
  rw [global,target] at ok
  let v := priv n D i (j.natAdd 3)
  have e := congrFun ok v
  simp only [v,Pi.sub_apply,Finset.sum_apply,base_zero,sum_const_zero,sub_zero,
    piece,Pi.smul_apply,smul_eq_mul,slot_priv,mul_ite,mul_one,mul_zero] at e
  let a := fun p : Index (sizes D) ↦ net (D p.1).tail (D p.1).head (part x p.1) p.2
  have eq : ∑ p : Index (sizes D), (if p = ⟨i,j.natAdd 3⟩ then a p else 0) = 0 := by
    rw [Fintype.sum_sigma]
    exact e.trans (extend_priv d i (j.natAdd 3))
  simpa [a] using eq

theorem extend_sum (D : Fin s → Gadget) (z : Fin s → Fin n → ℤ) :
    ∑ i, extend D (z i) = extend D (∑ i, z i) := by
  funext v
  obtain ⟨u,rfl⟩ := (full n (sizes D)).e.symm.surjective v
  rcases u with v|⟨i,j⟩ <;> simp [extend,Finset.sum_apply]

theorem extend_inj (D : Fin s → Gadget) :
    Function.Injective (extend (n := n) D) := by
  intro x y h
  exact funext fun j ↦ by simpa using congrFun h (pub D j)

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
