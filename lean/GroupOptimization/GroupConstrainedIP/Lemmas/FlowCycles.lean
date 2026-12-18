import GroupOptimization.GroupConstrainedIP.Lemmas.SplittingAndOptimization
import GroupOptimization.Graphic.Cycles
import GroupOptimization.Graphic.Net

/-!
# Decomposing a residual flow into simple cycles

The graph distinguishes separate copies of the same arc, and records a
separate position for each increment of each splitting list.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.FlowCycles

open Graphic GainGraphs Ports ResiduePatterns Polyhedra Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] {T : Table G} {q : Triple} {h : G} {c : ℚ}

theorem unitNet_presentation {q : Triple} (hq : q ∈ UnitTransferOrZero) :
    ∃ x y : Fin 3, q = unitNet x y := by
  have hs : q 0 + q 1 + q 2 = 0 := hq.1
  have a := abs_le.mp (hq.2 0)
  have b := abs_le.mp (hq.2 1)
  have d := abs_le.mp (hq.2 2)
  simp only [Fin.exists_fin_succ, funext_iff, Fin.forall_fin_succ]
  norm_num [unitNet]
  omega

structure Parts (T : Table G) (q : Triple) (h : G) (c : ℚ) extends Changes G where
  src : Fin n → Fin 3
  dst : Fin n → Fin 3
  price : Fin n → ℚ
  shape : ∀ i, step i = unitNet (src i) (dst i)
  trace : ∑ i, step i = q
  gain : ∑ i, label i = h
  signed : ∀ i, step i ∈ UnitTransferOrZero ∧ ConformalTo (step i) q
  row : ∀ i, T.offers (step i) (label i) (price i)
  cost : ∑ i, price i ≤ c
  split : Split T ⟨0,0,0⟩ ⟨q,h,c⟩ toChanges
  shared : ∃ i : Fin 3, ∃ v : ℤ, |v| = 1 ∧ ∀ a, step a ≠ 0 → step a i = v

theorem partsOfSplit [Fintype G] (split : T.Splitting) (U : Changes G) (hs : Split T ⟨0,0,0⟩ ⟨q,h,c⟩ U)
    (hn : ∀ i, 0 ≤ (T.row i).c) :
    ∃ D : Parts T q h c, D.toChanges = U := by
  have pos : ∀ ⦃a b t⦄, T.offers a b t → 0 ≤ t := by
    rintro a b t ⟨i,hi⟩
    exact (show 0 ≤ (T.row i).c from hn i) |>.trans (by rw [hi])
  have keep := hs
  obtain ⟨first,last,ht,hg,hf,hp⟩ := hs
  have tr : Transfers (q-0) (List.ofFn U.step) := by
    refine ⟨by rw [List.sum_ofFn]; exact ht,?_⟩
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact hf i
  obtain ⟨i,v,hv,h⟩ :=
    ((splittingAndInterpolation T).2 split).1 _ _ _ _ _ _ first last _ _ tr tr |>.2
  simp only [sub_zero,zero_add] at ht hg hf hp
  choose x y xy using fun i ↦ unitNet_presentation (hf i).1
  obtain ⟨p,ho,he⟩ := hp (U.n+1) (Nat.succ_pos _) Fin.castSucc
  refine ⟨⟨U,x,y,fun i ↦ p i.castSucc,xy,ht,hg,hf,?_,?_,keep,?_⟩,rfl⟩
  · intro i
    simpa [sum_filter] using ho i.castSucc
  · rw [Fin.sum_univ_castSucc] at he
    exact (le_add_of_nonneg_right (pos (ho _))).trans he
  · exact ⟨i,v,hv,fun a ha ↦ h _ (List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨a,rfl⟩,by simpa using ha⟩)⟩

namespace Parts

variable (D : Parts T q h c)

theorem nz (i) : D.step i ≠ 0 ↔ D.src i ≠ D.dst i := by
  rw [D.shape]
  constructor
  · intro hn he
    exact hn (by ext; simp [unitNet,he])
  · intro hn he
    have := congrFun he (D.src i)
    simp [unitNet,Ne.symm hn] at this

theorem head_tail {i} (hi : D.step i ≠ 0) :
    D.step i (D.src i) = 1 ∧ D.step i (D.dst i) = -1 := by
  have hne := (D.nz i).mp hi
  simp [D.shape,unitNet,hne,Ne.symm hne]

theorem directed {i j} (hi : D.step i ≠ 0) (hj : D.step j ≠ 0) :
    D.src i ≠ D.dst j := by
  intro he
  have hp := (D.head_tail hi).1
  have hq := (D.head_tail hj).2
  rw [← he] at hq
  have a := (D.signed i).2 (D.src i)
  have b := (D.signed j).2 (D.src i)
  rw [hp] at a
  rw [hq] at b
  simp only [one_mul, neg_mul] at a b
  omega

theorem common {i j} (hi : D.step i ≠ 0) (hj : D.step j ≠ 0) :
    D.src i = D.src j ∨ D.dst i = D.dst j := by
  obtain ⟨t,v,hv,all⟩ := D.shared
  have a := all i hi
  have b := all j hj
  rw [D.shape] at a b
  simp only [unitNet] at a b
  split_ifs at a b <;> grind

end Parts

section Tokens

variable {G : Type} [AddCommGroup G] {n e k : ℕ} {P : TableGraph G n e k}
  {A : TableAssignment G e k}

structure Inventory (P : TableGraph G n e k) (A : TableAssignment G e k) where
  parts : ∀ j, Parts (P.table j) (A.q j) (A.h j) (A.c j)

namespace Inventory

variable (D : Inventory P A)

abbrev Token :=
  (Σ i, Fin (A.x i).toNat) ⊕ (Σ j, Fin (D.parts j).n)

def arc (i : Fin e) (a : Fin (A.x i).toNat) : D.Token := .inl ⟨i,a⟩

def transfer (j : Fin k) (a : Fin (D.parts j).n) : D.Token := .inr ⟨j,a⟩

def values {α : Type} (x : Fin e → α) (y : ∀ j, Fin (D.parts j).n → α) : D.Token → α
  | .inl v => x v.1
  | .inr v => y v.1 v.2

def graph : GainMultidigraph (Fin n) D.Token G where
  tail := D.values P.D.tail (fun j a ↦ P.terminals j ((D.parts j).src a))
  head := D.values P.D.head (fun j a ↦ P.terminals j ((D.parts j).dst a))
  gain := D.values P.D.gain (fun j ↦ (D.parts j).label)


def active : Finset D.Token :=
  univ.filter fun a ↦ D.values (fun _ ↦ true)
    (fun j b ↦ decide ((D.parts j).step b ≠ 0)) a

@[simp] theorem active_arc (i a) : D.arc i a ∈ D.active := by simp [active,arc,values]

@[simp] theorem active_transfer (j a) :
    D.transfer j a ∈ D.active ↔ (D.parts j).step a ≠ 0 := by
  simp [active,transfer,values]

variable (S : Finset D.Token)

def stock (i : Fin e) := univ.filter fun a ↦ D.arc i a ∈ S

def used (j : Fin k) := univ.filter fun a ↦ D.transfer j a ∈ S

def counts (i : Fin e) : ℤ := (D.stock S i).card

def traces (j : Fin k) : Triple := ∑ a ∈ D.used S j, (D.parts j).step a

theorem sum_tokens {α : Type} [AddCommMonoid α] (f : D.Token → α) :
    ∑ a ∈ S, f a =
      (∑ i, ∑ a ∈ D.stock S i, f (D.arc i a)) + ∑ j, ∑ a ∈ D.used S j, f (D.transfer j a) := by
  have he : S = univ.filter (fun a ↦ a ∈ S) := by ext; simp
  conv => lhs; rw [he, sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  congr 1
  · exact sum_congr rfl fun i _ ↦ by rw [stock,sum_filter]; rfl
  · exact sum_congr rfl fun j _ ↦ by rw [used,sum_filter]; rfl

theorem sum_values {α : Type} [AddCommGroup α] (x : Fin e → α)
    (y : ∀ j, Fin (D.parts j).n → α) :
    ∑ a ∈ S, D.values x y a =
      (∑ i, D.counts S i • x i) + ∑ j, ∑ a ∈ D.used S j, y j a := by
  rw [D.sum_tokens]
  simp only [arc,transfer,values,counts,sum_const,natCast_zsmul]

theorem counts_le (i) : D.counts S i ≤ ((A.x i).toNat : ℤ) := by
  unfold counts
  exact_mod_cast (card_le_univ (D.stock S i)).trans_eq (Fintype.card_fin _)

@[simp] theorem counts_active (h : ∀ i, 0 ≤ A.x i) : D.counts D.active = A.x := by
  ext i
  simp [counts,stock,Int.toNat_of_nonneg (h i)]

@[simp] theorem traces_active : D.traces D.active = A.q := by
  ext j : 1
  rw [← (D.parts j).trace]
  apply sum_subset (subset_univ _)
  intro a _ ha
  by_contra hn
  exact ha (mem_filter.mpr ⟨mem_univ _,(D.active_transfer _ _).mpr hn⟩)

theorem send_unitNet (f : Fin 3 → Fin n) (a b : Fin 3) :
    send f (unitNet a b) = unitNet (f a) (f b) := by
  ext v
  rw [send_apply,←sum_filter]
  simp [unitNet,sum_sub_distrib]

theorem tokens_net (S : Finset D.Token) :
    (∑ a ∈ S, unitArc D.graph a) = boundary P.D.tail P.D.head (D.counts S) +
      ∑ j, send (P.terminals j) (D.traces S j) := by
  have he : unitArc D.graph = D.values (fun i ↦ unitNet (P.D.tail i) (P.D.head i))
      (fun j a ↦ send (P.terminals j) ((D.parts j).step a)) := by
    funext t
    rcases t with ⟨i,a⟩|⟨j,a⟩
    · rfl
    · simp only [unitArc,GainMultidigraph.src,GainMultidigraph.dst,graph,values,(D.parts j).shape,send_unitNet]
  rw [he,D.sum_values]
  congr 1
  · ext v
    simp [unitNet,boundary_apply,send_apply,zsmul_eq_mul,mul_sub,sum_sub_distrib]
  · simp only [traces,map_sum]

theorem cycles (hx : ∀ i, 0 ≤ A.x i) (ha : ResidualFlow P A) :
    Nonempty (Cycles D.graph D.active) := by
  apply Cycles.of_balance
  rw [D.tokens_net,D.traces_active,D.counts_active hx]
  exact ha.1.2

end Inventory
end Tokens

theorem ends_perm {V E G : Type} {D : GainMultidigraph V E G} (C : SimpleCycle D) :
    (C.arcs.map D.src).Perm (C.arcs.map D.dst) := by
  have h := follows_vertices C.follows
  rw [C.closed] at h
  apply List.Perm.cons_inv (a := C.start)
  exact List.IsRotated.cons_append_singleton.perm.trans (List.Perm.of_eq h)

namespace Inventory

variable {G : Type} [AddCommGroup G] {n e k : ℕ} {P : TableGraph G n e k}
  {A : TableAssignment G e k} {D : Inventory P A} (Z : Cycles D.graph D.active)

theorem arc_once {l : Fin Z.count} {i a b}
    (ha : D.arc i a ∈ (Z.cycle l).arcs) (hb : D.arc i b ∈ (Z.cycle l).arcs) :
    a = b := by
  have h : D.arc i a = D.arc i b :=
    List.inj_on_of_nodup_map (Z.cycle l).nodupVerts ha hb rfl
  simpa [arc] using h

theorem transfer_once {l : Fin Z.count} {j a b}
    (ha : D.transfer j a ∈ (Z.cycle l).arcs) (hb : D.transfer j b ∈ (Z.cycle l).arcs) :
    a = b := by
  have h : D.transfer j a = D.transfer j b := by
    have hn := ((ends_perm (Z.cycle l)).nodup_iff).mp (Z.cycle l).nodupVerts
    rcases (D.parts j).common ((D.active_transfer _ _).mp (Z.mem ha))
        ((D.active_transfer _ _).mp (Z.mem hb)) with h|h
    · exact List.inj_on_of_nodup_map (Z.cycle l).nodupVerts ha hb (congrArg (P.terminals j) h)
    · exact List.inj_on_of_nodup_map hn ha hb (congrArg (P.terminals j) h)
  simpa [transfer] using h

theorem ordinary (hs : Function.Injective (fun ji : Fin k × Fin 3 ↦ P.terminals ji.1 ji.2)) (l : Fin Z.count) :
    ∃ i a, D.arc i a ∈ (Z.cycle l).arcs := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (Z.cycle l).nonempty
  rcases x with ⟨i,a⟩|⟨j,b⟩
  · exact ⟨i,a,hx⟩
  change D.transfer j b ∈ _ at hx
  have h := (ends_perm (Z.cycle l)).mem_iff.mp (List.mem_map_of_mem hx)
  obtain ⟨y,hy,he⟩ := List.mem_map.mp h
  rcases y with ⟨i,a⟩|⟨j',b'⟩
  · exact ⟨i,a,hy⟩
  change D.transfer j' b' ∈ _ at hy
  change P.terminals j' ((D.parts j').dst b') = P.terminals j ((D.parts j).src b) at he
  obtain ⟨rfl,e⟩ := Prod.mk.inj (hs (a₁ := (j',(D.parts j').dst b'))
    (a₂ := (j,(D.parts j).src b)) he)
  exact ((D.parts _).directed ((D.active_transfer _ _).mp (Z.mem hx))
    ((D.active_transfer _ _).mp (Z.mem hy)) e.symm).elim

theorem card_active {ι : Type} (s : Finset ι) (a : ι → D.Token)
    (inc : ∀ i ∈ s, a i ∈ D.active)
    (atMost : ∀ l i j, a i ∈ (Z.cycle l).arcs → a j ∈ (Z.cycle l).arcs → i = j) :
    s.card ≤ Z.count := by
  have all (i : s) : ∃ l, a i ∈ (Z.cycle l).arcs := by
    have h : a i ∈ Z.arcs univ := by rw [Z.all]; exact inc _ i.property
    simpa using Z.arc_iff.mp h
  choose f hf using all
  have inj : Function.Injective f := by
    intro i j h
    exact Subtype.ext (atMost _ _ _ (hf i) (h.symm ▸ hf j))
  simpa using Fintype.card_le_of_injective f inj

theorem units (i) : (A.x i).toNat ≤ Z.count := by
  simpa using card_active Z univ (D.arc i) (fun a _ ↦ D.active_arc _ _)
    (fun _ _ _ ↦ arc_once Z)

theorem steps (j) : (D.used D.active j).card ≤ Z.count :=
  card_active Z _ (D.transfer j) (fun _ h ↦ (mem_filter.mp h).2) (fun _ _ _ ↦ transfer_once Z)

theorem coordinate (j i) : |A.q j i| ≤ (Z.count : ℤ) := by
  have he : A.q j = ∑ a ∈ D.used D.active j, (D.parts j).step a :=
    congrFun D.traces_active.symm j
  rw [he]
  change |(∑ a ∈ D.used D.active j, ((D.parts j).step a : Fin 3 → ℤ)) i| ≤ _
  simp only [ResiduePatterns.Triple, Polyhedra.Vec, Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul (D.used D.active j)
    (fun a ↦ |(D.parts j).step a i|) 1 fun a _ ↦ ((D.parts j).signed a).1.2 i
  exact h.trans (by simpa using (Int.ofNat_le.mpr (steps Z j)))

end Inventory
end GroupOptimization.GroupConstrainedIP.FlowCycles
