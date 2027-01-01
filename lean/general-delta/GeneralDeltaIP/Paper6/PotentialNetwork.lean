import GeneralDeltaIP.Paper6.PotentialCorners

/-! # Replacing each three-terminal table by its signed-potential rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Planar

namespace Component

abbrev Plans (J : Component) := Fin J.s → Data

variable (J : Component) (D : J.Plans)

def slots := ∑ i, ((D i).p * (D i).m + 1)
def extra := J.s * J.slots D
abbrev N := J.n + J.extra D

def limit := J.C.k + ∑ i, (D i).p

def addr (j : Fin J.s) (x : (D j).Face) : Fin (J.slots D) :=
  ⟨ordinal (D j) x,(ordinal_lt _ _).trans_le
    (single_le_sum (f := fun i ↦ (D i).p*(D i).m+1) (fun _ _ ↦ Nat.zero_le _) (mem_univ j))⟩

def vertex (j : Fin J.s) (x : (D j).Face) : Fin (J.N D) :=
  (finProdFinEquiv (j,J.addr D j x)).natAdd J.n

def terminal (j : Fin J.s) (a : Fin 3) : Site (J.N D) :=
  (J.p j a).map (J.orig (J.extra D))

def mesh (j : Fin J.s) (i : Fin (D j).a) : Tube (J.N D) :=
  ⟨J.vertex D j ((D j).start i),some (J.vertex D j ((D j).stop i),true),0,1,(D j).c i⟩

def port (j : Fin J.s) (a : Fin 3) : Tube (J.N D) :=
  ⟨J.vertex D j ((D j).anchor a),J.terminal D j a,(D j).shift a,(D j).shift a,0⟩

def extension (j : Fin J.s) := (Panel.batch (fun i ↦ (J.mesh D j i).row (J.limit D)) (J.limit D)).merge
    (Panel.batch (fun i ↦ (J.port D j i).row (J.limit D)) (J.limit D))

def panel := (J.publicRows (J.extra D) (J.limit D)).merge (Panel.batch (J.extension D) (J.limit D))
def expanded := (J.panel D).system (J.limit D)

def height (z : Fin (J.N D) → ℤ) (j : Fin J.s) : (D j).Corner → ℤ :=
  Sum.elim (z ∘ J.vertex D j) (fun i ↦ value (J.project z) (J.p j i))

def flux (z : Fin (J.N D) → ℤ) (j : Fin J.s) :=
  (D j).tension.gradient (J.height D z j)

theorem mesh_sound (j : Fin J.s) (h : (D j).tension.loopless) (i) : (J.mesh D j i).sound := by
  rintro _ e
  cases e
  intro he
  apply h (.inl i)
  change J.vertex D j ((D j).start i) = J.vertex D j ((D j).stop i) at he
  have eq := congrArg Fin.val he
  simp only [vertex,Fin.val_natAdd,Nat.add_left_cancel_iff] at eq
  have same := finProdFinEquiv.injective (Fin.ext eq)
  exact congrArg Sum.inl (ordinal_inj _ (congrArg Fin.val (congrArg Prod.snd same)))

theorem port_sound (j : Fin J.s) (i) : (J.port D j i).sound := by
  intro v e h
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp e
  have eq := congrArg Fin.val h
  change J.n + _ = w.1.val at eq
  omega

theorem mesh_grad (z : Fin (J.N D) → ℤ) (j : Fin J.s) (i) :
    (J.mesh D j i).grad z = J.flux D z j (.inl i) := rfl

theorem port_grad (z : Fin (J.N D) → ℤ) (j : Fin J.s) (i) :
    (J.port D j i).grad z = J.flux D z j (.inr i) := by
  change value z (J.terminal D j i) - _ = value (J.project z) (J.p j i) - _
  rw [terminal]
  cases J.p j i <;> rfl

theorem extension_ok (z : Fin (J.N D) → ℤ) (j : Fin J.s) (h : (D j).tension.loopless)
    (b : Panel.within (J.limit D) z) :
    (J.extension D j).ok z ↔ (D j).allowed (D j).shift (J.flux D z j) := by
  rw [extension,Panel.merge_ok,Panel.batch_ok _ _ b,Panel.batch_ok _ _ b]
  simp_rw [Tube.row_ok _ _ (J.mesh_sound D j h _) b,Tube.row_ok _ _ (J.port_sound D j _) b,
    mesh_grad,port_grad]
  constructor
  · rintro ⟨e,f⟩
    exact ⟨fun a ↦ Sum.rec (fun i ↦ (e i).1) (fun i ↦ (f i).1) a,
      fun a ↦ Sum.rec (fun i ↦ (e i).2) (fun i ↦ (f i).2) a⟩
  rintro ⟨a,b⟩
  exact ⟨fun i ↦ ⟨a (.inl i),b (.inl i)⟩,fun i ↦ ⟨a (.inr i),b (.inr i)⟩⟩

theorem expanded_ok (z : Fin (J.N D) → ℤ) (h : ∀ j, (D j).tension.loopless) :
    holds (J.expanded D) z ↔ Panel.within (J.limit D) z ∧ holds J.C (J.project z) ∧
      ∀ j, (D j).allowed (D j).shift (J.flux D z j) := by
  rw [expanded,Panel.system_ok,panel,Panel.merge_ok]
  refine and_congr_right fun b ↦ ?_
  rw [public_ok _ _ _ _ b,Panel.batch_ok _ _ b]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ J.extension_ok D z j (h j) b

theorem extension_pay (z : Fin (J.N D) → ℤ) (j : Fin J.s) :
    (J.extension D j).pay z = -((D j).cost (J.flux D z j)) := by
  simp only [extension,Panel.merge_pay,Panel.batch_pay,Tube.row_pay,
    Data.cost,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mesh,port,zero_mul,neg_zero,
    sum_const_zero,add_zero,sum_neg_distrib]
  rfl

theorem expanded_pay (z : Fin (J.N D) → ℤ) :
    (J.panel D).profit ⬝ᵥ z = J.w ⬝ᵥ J.project z - ∑ j, (D j).cost (J.flux D z j) := by
  change (J.panel D).pay z = _
  rw [panel,Panel.merge_pay,public_pay,Panel.batch_pay]
  simp_rw [extension_pay,sum_neg_distrib,sub_eq_add_neg]

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
