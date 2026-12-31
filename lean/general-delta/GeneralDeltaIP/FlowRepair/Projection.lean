import GeneralDeltaIP.FlowRepair.Network

/-! # Projection and local bounds from balance at the private copies -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

private def imagePin (J : Instance G) : J.Wide → Fin J.n → ℤ
  | .inl v => atom (v,true)
  | .inr p => atom (loc p)

private def collapse (J : Instance G) : (J.Wide → ℤ) →+ (Fin J.n → ℤ) where
  toFun z := ∑ v, z v • J.imagePin v
  map_zero' := by simp
  map_add' := by intros; simp [add_smul,sum_add_distrib]

omit [AddCommGroup G] in
private theorem collapse_atom (J : Instance G) (x : State J.Wide) :
    J.collapse (atom x) = sgn x.2 • J.imagePin x.1 := by
  rcases x with ⟨v|v,b⟩ <;> simp [collapse,atom]

omit [AddCommGroup G] in
private theorem collapse_join (p : J.Slot) (b : Bool) : J.collapse (join p b).val = 0 := by
  rw [Dart.val,map_sub,collapse_atom,collapse_atom]
  ext v
  cases b <;> cases e : (loc p).2 <;>
    simp [join,port,embed,mate,imagePin,sgn,atom,e] <;> split <;> simp

namespace Roots

variable {U : Finset E} {H : AddSubgroup G} {S : Finset (J.Edge U)}

omit [AddCommGroup G] in
private theorem collapse_link (R : J.Roots E) (u : E) :
    J.collapse (R.link u).val = Values R.dart u := by
  rw [Dart.val,map_sub,collapse_atom,collapse_atom]
  simp [link,port,imagePin,src_eq,dst_eq,sgn,Values,Dart.val]

def picked (S : Finset (J.Edge U)) := univ.filter fun u : U ↦ Sum.inl u ∈ S

omit [AddCommGroup G] in
private theorem split_edges {M : Type} [AddCommMonoid M] (S : Finset (J.Edge U))
    (f : J.Edge U → M) :
    (∑ a ∈ S, f a) = (∑ u ∈ picked S, f (.inl u)) +
      ∑ p : J.Slot, ∑ b : Bool, if Sum.inr (p,b) ∈ S then f (.inr (p,b)) else 0 := by
  rw [picked,sum_filter,← Fintype.sum_prod_type' (fun p b ↦
    if Sum.inr (p,b) ∈ S then f (.inr (p,b)) else 0)]
  have eq : S = univ.filter (· ∈ S) := by simp
  conv =>
    lhs
    rw [eq,sum_filter,Fintype.sum_sum_type]

theorem picked_gain (R : J.Roots E) (H : AddSubgroup G) (S : Finset (J.Edge U)) :
    (∑ e ∈ S, R.label U H e) = QuotientAddGroup.mk' H (∑ u ∈ picked S, R.gain u.val) := by
  rw [split_edges]
  simp [label]

omit [AddCommGroup G] in
theorem picked_values (bal : (∑ e ∈ S, Values (R.network U) e) = 0) :
    (∑ u ∈ picked S, Values R.dart u.val) = 0 := by
  have eq := congrArg J.collapse bal
  rw [split_edges] at eq
  simpa [Values,network,map_sum,apply_ite J.collapse,collapse_link,collapse_join] using eq

def bucket (R : J.Roots E) (S : Finset (J.Edge U)) (i : Fin J.s) :=
  (picked S).filter fun u : U ↦ R.table u = i

omit [AddCommGroup G] in
private theorem link_at (R : J.Roots E) (p : J.Slot) (u : E) :
    (R.link u).val (.inr p) =
      if R.table u = p.val.1 then rootKey (R.plus u) (R.minus u) p.val.2 else 0 := by
  by_cases e : R.table u = p.val.1
  · simp [Dart.val,link,atom,port,sgn,Subtype.ext_iff,src,dst,Prod.ext_iff,e,rootKey]
  simp [Dart.val,link,atom,port,Subtype.ext_iff,src,dst,Prod.ext_iff,e,Ne.symm e]

omit [AddCommGroup G] in
private theorem copy_bound (p : J.Slot)
    (bal : (∑ e ∈ S, Values (R.network U) e) = 0) :
    |(∑ u ∈ R.bucket S p.val.1, rootKey (R.plus u.val) (R.minus u.val)) p.val.2| ≤ 1 := by
  have conn (q : J.Slot) (b : Bool) :
      (join q b).val (.inr p) = if q = p then sgn b else 0 := by
    simp [Dart.val,atom,join,port,embed,eq_comm]
  have eq := congrFun bal (.inr p)
  rw [split_edges] at eq
  simp only [Pi.add_apply,Finset.sum_apply,Values,network,link_at,ite_apply,conn,
    Pi.zero_apply] at eq
  have aux (q : J.Slot) (b : Bool) :
      (if Sum.inr (q,b) ∈ S then if q = p then sgn b else 0 else 0) =
        if q = p then (if Sum.inr (p,b) ∈ S then sgn b else 0) else 0 := by
    by_cases e : q = p <;> simp [e]
  simp only [aux,← ite_sum_zero] at eq
  rw [bucket,Finset.sum_apply,sum_filter]
  rw [sum_ite_eq' _ p] at eq
  simp only [mem_univ,ite_true,Fintype.sum_bool,sgn] at eq
  simp only [Bool.false_eq_true,ite_false] at eq
  rw [abs_le]
  split_ifs at eq <;> omega

omit [AddCommGroup G] in
theorem picked_bound (i : Fin J.s) (k : Fin 3)
    (bal : (∑ e ∈ S, Values (R.network U) e) = 0) :
    |(∑ u ∈ R.bucket S i, rootKey (R.plus u.val) (R.minus u.val)) k| ≤ 1 := by
  by_cases ex : (J.A i k).isSome
  · exact copy_bound ⟨(i,k),ex⟩ bal
  rw [Finset.sum_apply,sum_eq_zero]
  · simp
  intro u hu
  have eq : R.table u = i := (mem_filter.mp hu).2
  have a : k ≠ R.plus u := by
    rintro rfl
    simp [← eq,R.atPlus] at ex
  have b : k ≠ R.minus u := by
    rintro rfl
    simp [← eq,R.atMinus] at ex
  simp [rootKey,a,b]

end Roots

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
