import GroupOptimization.CongruencySubmodular.Lemmas.IsolationByMembership
import GroupOptimization.Minimization.Groups
import GroupOptimization.CongruencySubmodular.PositiveTransversal

/-!
# The uniform optimization target

An instance includes the mathematical group and an arbitrary enumeration for interpreting
the explicit group table and returned slots. The computation sees only the table, the code
of zero, the vertex labels and the presentation. It has no access to the proof of
submodularity. The oracle may be extended arbitrarily away from its legal domain.
-/

namespace GroupOptimization.GroupSFM

open Machine

universe w

/-- Family, oracle and labelled finite group for Theorem 1.1. -/
structure Problem where
  n : ℕ
  m : ℕ
  G : Type w
  add : AddCommGroup G
  e : Fin m ≃ G
  g : Fin n → G
  d : Presentation (Fin n)
  f : Finset (Fin n) → ℚ
  submodular : SubmodularOn d.family f

namespace Problem

attribute [instance] add

instance instDecidableEq (I : Problem) : DecidableEq I.G :=
  I.e.symm.injective.decidableEq

instance instFintype (I : Problem) : Fintype I.G :=
  Fintype.ofEquiv _ I.e

theorem order (I : Problem) : Fintype.card I.G = I.m := by
  rw [← Fintype.card_congr I.e, Fintype.card_fin]

theorem positive (I : Problem) : 0 < I.m := (I.e.symm 0).pos

/-- A dense bit representation of the two vertex sets, a raw arc list, and
the group table and labels written as unary indices. -/
def input (I : Problem) : Value :=
  .pair (.presentation I.d) (.pair (.group I.e) (.labels I.e I.g))

def oracle (I : Problem) : Oracle := ⟨I.n, fun X ↦ X ∈ I.d.family, I.f⟩

/-- Every mask and value can be decoded in group table order. -/
def output (I : Problem) (a : I.G → Reply (Fin I.n) ℚ) : Value :=
  .vec I.m fun i ↦ .reply (a (I.e i))

def base (I : Problem) : ℕ := 2 + I.n + I.d.arcs.length

def depth (I : Problem) : ℕ := 12 * (I.m - 1)

/-- A proof parameter dominating the dimensions and the number of pin sets.
The code never needs this number or a bound on the size of the answers. -/
def dim (I : Problem) : ℕ := I.base ^ (12 * I.m)

/-- The label algorithm uses Lemma 2.1 over the finite group in its input.
Transport to a small copy for the universal transversal bound. -/
theorem isolate (I : Problem) {r : I.G} {S : Finset (Fin I.n)}
    (hs : MinimalOpt I.d.family I.f I.g r S) :
    ∃ P Q : Finset (Fin I.n), P ⊆ S ∧ Disjoint S Q ∧ P.card ≤ I.depth ∧ Q.card ≤ I.depth ∧
      LeastOptimizer (pin I.d.family P Q) I.f S := by
  classical
  let : Small.{0} I.G := small_of_injective I.e.symm.injective
  let q := (Shrink.addEquiv.{0} (α := I.G)).symm
  let f := fun X ↦ (I.f X : ℝ)
  have hf : SubmodularOn I.d.family f := by
    intro X Y hx hy
    unfold f
    exact_mod_cast I.submodular hx hy
  have hL : Positive.RingFamily I.d.family :=
    ⟨fun _ hx _ hy ↦ I.d.ring.union hx hy, fun _ hx _ hy ↦ I.d.ring.inter hx hy⟩
  have bound : I.depth ∈ Positive.transversalBounds (Shrink.{0} I.G) := by
    unfold depth
    rw [← I.order, Fintype.card_congr q.toEquiv]
    exact fun V _ _ ↦ CongruencySubmodular.positiveTransversal V _
  have mem (X) : X ∈ fiber I.d.family (q ∘ I.g) (q r) ↔
      X ∈ I.d.family ∧ (∑ i ∈ X, I.g i) = r := by
    rw [mem_fiber, ← q.injective.eq_iff (a := ∑ i ∈ X, I.g i) (b := r),map_sum]
    rfl
  have opt : Minimizes (fiber I.d.family (q ∘ I.g) (q r)) f S := by
    refine ⟨(mem S).mpr ⟨hs.1,hs.2.1⟩,fun X hx ↦ ?_⟩
    obtain ⟨hx,he⟩ := (mem X).mp hx
    exact (Rat.cast_le (K := ℝ)).mpr (hs.2.2 X hx he).1
  have minimal : Minimal (Minimizes (fiber I.d.family (q ∘ I.g) (q r)) f) S := by
    refine ⟨opt,fun X hx ↦ ?_⟩
    obtain ⟨hm,he⟩ := (mem X).mp hx.1
    exact (hs.2.2 X hm he).2 ((Rat.cast_le (K := ℝ)).mp (hx.2 opt.1))
  obtain ⟨P,Q,hp,hq,pc,qc,least⟩ := CongruencySubmodular.isolationByMembership
    _ _ _ hL _ hf _ _ _ minimal _ bound
  refine ⟨P,Q,hp,hq,pc,qc,⟨least.1.1,fun X hx ↦ (Rat.cast_le (K := ℝ)).mp (least.1.2 hx)⟩,?_⟩
  intro X hx hle
  exact least.2 ⟨hx,fun Y hy ↦ le_trans ((Rat.cast_le (K := ℝ)).mpr hle) (least.1.2 hy)⟩

private theorem base_le (I : Problem) : I.base ≤ I.dim := by
  have := I.positive
  exact Nat.le_self_pow (by omega) _

private theorem vertices : Time dim n := Small.base.mono fun I ↦
  (show I.n ≤ I.base from by unfold base; omega).trans I.base_le

private theorem arcs : Time dim (fun I ↦ I.d.arcs.length) := Small.base.mono fun I ↦
  (show I.d.arcs.length ≤ I.base from by unfold base; omega).trans I.base_le

private theorem group_size : Time dim m := by
  refine Small.base.mono fun I ↦ (Nat.lt_two_pow_self (n := I.m)).le.trans ?_
  exact (Nat.pow_le_pow_left (show 2 ≤ I.base by unfold base; omega) _).trans
    (Nat.pow_le_pow_right (by unfold base; omega) (by omega))

theorem choices_size : Time dim (fun I ↦ (I.n + 1)^I.depth) := by
  refine Small.base.mono fun I ↦ ?_
  unfold dim depth
  exact (Nat.pow_le_pow_left (show I.n + 1 ≤ I.base by unfold base; omega) _).trans
    (Nat.pow_le_pow_right (by unfold base; omega) (by omega))

private theorem pres_words : Time dim (fun I ↦ (Value.presentation I.d).words) := by
  have hw := (vertices.add vertices).add (.const 1)
  have ha := ((arcs.mul hw).add arcs).add (.const 1)
  refine (((Small.const 1).add ((((hw.add hw).add (.const 1)).add ha).add (.const 1))).add
    (.const 1)).mono fun I ↦ ?_
  have hb := Value.list_words (xs := I.d.arcs) (enc := Value.arc)
    (w := I.n + I.n + 1) fun a _ ↦ by
      simp only [Value.arc, Value.words]
      exact Nat.add_le_add_right (Nat.add_le_add a.1.isLt a.2.isLt) _
  simp only [Value.presentation, Value.words, Value.mask_words]
  omega

private theorem label_words : Time dim (fun I ↦ (Value.labels I.e I.g).words) := by
  refine (((vertices.mul group_size).add vertices).add (.const 1)).mono fun I ↦ ?_
  simp only [Value.labels, Value.words, Value.groupIndex]
  gcongr
  calc
    _ ≤ ∑ _i : Fin I.n, I.m := Finset.sum_le_sum fun i _ ↦ (I.e.symm (I.g i)).isLt
    _ = _ := by simp

private theorem group_words : Time dim (fun I ↦ (Value.group I.e).words) := by
  have hw := ((group_size.mul group_size).add group_size).add (.const 1)
  have hv := ((group_size.mul hw).add group_size).add (.const 1)
  refine ((group_size.add hv).add (.const 1)).mono fun I ↦ ?_
  simp only [Value.group, Value.words, Value.element]
  apply Nat.add_le_add_right
  refine Nat.add_le_add (I.e.symm 0).isLt ?_
  gcongr
  calc
    _ ≤ ∑ _i : Fin I.m, (I.m * I.m + I.m + 1) := by
      apply Finset.sum_le_sum
      intro i _
      gcongr
      calc
        _ ≤ ∑ _j : Fin I.m, I.m :=
          Finset.sum_le_sum fun j _ ↦ (I.e.symm (I.e i + I.e j)).isLt
        _ = _ := by simp
    _ = _ := by simp

/-- Root environment. There is no hypothesis restricting the length of future replies. -/
def env : Env Problem :=
  ⟨oracle, dim, input, fun _ _ ↦ True,
    (pres_words.add ((group_words.add label_words).add (.const 1))).add (.const 1), by
      refine (Small.const 0).mono fun I ↦ ?_
      simp [input, Value.presentation, Value.list, Value.arc, Value.group, Value.labels,
        Value.element, Value.groupIndex, Value.width]⟩

/-- Polynomial bounds in dim imply the linear-in-m exponent of Theorem 1.1. -/
theorem exponent (I : Problem) (B k : ℕ) :
    (I.dim + B + 2)^k ≤ (I.base + B)^(13*k*I.m) := by
  have h := I.positive
  have hb : 2 ≤ I.base := by unfold base; omega
  have he : I.dim + B + 2 ≤ (I.base+B)^(13*I.m) := by
    have hd : I.dim ≤ (I.base+B)^(12*I.m) := Nat.pow_le_pow_left (by omega) _
    have hq : I.base+B ≤ (I.base+B)^(12*I.m) := Nat.le_self_pow (by omega) _
    calc
      _ ≤ (I.base+B)^(12*I.m) * 2 := by omega
      _ ≤ (I.base+B)^(12*I.m) * (I.base+B) := Nat.mul_le_mul_left _ (by omega)
      _ = (I.base+B)^(12*I.m+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show 13*k*I.m = 13*I.m*k from Nat.mul_right_comm .., pow_mul]
  exact Nat.pow_le_pow_left he k

end Problem

end GroupOptimization.GroupSFM
