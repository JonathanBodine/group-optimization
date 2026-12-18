import GroupOptimization.RAM.LiteralLift

import GroupOptimization.GroupConstrainedIP.Lemmas.VertexPotentials
import GroupOptimization.CongruencySubmodular.MinimizationWithTables
import GroupOptimization.RAM.Selection

/-!
# Theorem 6.1. Optimization over potentials
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {n e k m : ℕ}

/-- Section 6.3. The anchor is zero and is omitted on the tape, including when it is
the only vertex. The selected traces and labels follow in table order. -/
def potentialOutput (g : Fin m ≃ G) (a : Fin n) (φ : Fin n → ℤ) (X : TableAssignment G e k) :=
  tableOutput g ((List.ofFn φ).eraseIdx a.val).get X

/-- Theorem 6.1. Return a cheapest labelled assignment or report infeasibility.
Read the success bit before the assignment. The predicate levels describes the permitted potentials. -/
def PotentialOptimum (g : Fin m ≃ G) (P : TableGraph G n e k) (a : Fin n)
    (levels : (Fin n → ℤ) → Prop) (out : Value) : Prop :=
  let F := fun φ X ↦ levels φ ∧ Labelled P (.inr a) φ X
  (out = noResult ∧ ∀ φ X, ¬F φ X) ∨
    ∃ φ X, out = withResult (potentialOutput g a φ X) ∧ F φ X ∧
      ∀ ψ Y, F ψ Y → P.cost X ≤ P.cost Y

/-- Section 6.3. A chain has 2(m−1) elements. Its selected prefix has length
φ(v) − φ₀(v) + m−1. A table reads the three lengths at its terminals via Q.
The anchor equation forces its selected length to be m−1. -/
def ChainLevels (m : ℕ) (φ₀ φ : Fin n → ℤ) :=
  ∀ v, ∃ t : ℕ, t ≤ 2 * (m-1) ∧ φ v = φ₀ v - (↑(m-1) : ℤ) + t

/-- Section 6.3. Supply an ordinary optimum as the center of the chains. A single
integer program implements the application of minimization with tables, including
the restricted ordinary minimizations. All costs and labels come from the graph. -/
def ThreeChainApplication (solve : ICode) (d b C : ℕ) (g : Fin m ≃ G)
    (P : TableGraph G n e k) (a : Fin n) (input : Value) :=
  ∀ φ₀ X, Ordinary P (.inr a) φ₀ X →
    (∀ ψ Y, Ordinary P (.inr a) ψ Y → P.cost X ≤ P.cost Y) →
    let data := Value.pair input (.integerVector ((List.ofFn φ₀).eraseIdx a.val).get)
    Runs solve d b P.dimensions data (PotentialOptimum g P a (ChainLevels m φ₀)) C

open Polyhedra GroupSFM Height Finset CongruencySubmodular
open scoped Classical

/-! ### The potential box as a ring family -/

private abbrev optimizationOverPotentials_aux_sets (n r : ℕ) := Finset (Fin (2*r*n))

private def optimizationOverPotentials_aux_chain (r : ℕ) (v : Fin n) :=
  (List.finRange (2*r)).map fun i ↦ pack i v

private def optimizationOverPotentials_aux_count {r : ℕ} (S : optimizationOverPotentials_aux_sets n r) (v : Fin n) :=
  (S ∩ (optimizationOverPotentials_aux_chain r v).toFinset).card

private def optimizationOverPotentials_aux_read {r : ℕ} (x : Vec ℤ n) (S : optimizationOverPotentials_aux_sets n r) : Vec ℤ n :=
  fun v ↦ x v - (r : ℤ) + optimizationOverPotentials_aux_count S v

private def optimizationOverPotentials_aux_write (r : ℕ) (x y : Vec ℤ n) : optimizationOverPotentials_aux_sets n r :=
  univ.filter fun a ↦
    let t := finProdFinEquiv.symm a
    x t.2 - (r : ℤ) + t.1.val < y t.2

section
variable {r : ℕ} {x y : Vec ℤ n} {S : optimizationOverPotentials_aux_sets n r}

private theorem optimizationOverPotentials_aux_mem (i : Fin (2*r)) (v : Fin n) :
    pack i v ∈ optimizationOverPotentials_aux_write r x y ↔ x v - (r : ℤ) + i.val < y v := by
  simp only [optimizationOverPotentials_aux_write,mem_filter,mem_univ,true_and,pack,Equiv.symm_apply_apply]

private theorem optimizationOverPotentials_aux_nodup (r : ℕ) (v : Fin n) : (optimizationOverPotentials_aux_chain r v).Nodup :=
  (List.nodup_finRange _).map (fun _ _ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).1)

private theorem optimizationOverPotentials_aux_prefix (hy : ChainLevels (r+1) x y) (v : Fin n) :
    ∃ t : ℕ, t ≤ 2*r ∧ y v = x v - (r : ℤ) + t ∧
      optimizationOverPotentials_aux_write r x y ∩ (optimizationOverPotentials_aux_chain r v).toFinset
        = ((optimizationOverPotentials_aux_chain r v).take t).toFinset := by
  obtain ⟨t,ht,he⟩ := hy v
  refine ⟨t,ht,he,?_⟩
  ext a
  simp only [mem_inter,List.mem_toFinset,List.mem_take_iff_getElem]
  have hc : (optimizationOverPotentials_aux_chain r v).length = 2*r := by simp [optimizationOverPotentials_aux_chain]
  have H (i) (hi : i < (optimizationOverPotentials_aux_chain r v).length) :
      (optimizationOverPotentials_aux_chain r v)[i] = pack ⟨i,by omega⟩ v := by simp [optimizationOverPotentials_aux_chain]
  change y v = x v - (r : ℤ) + t at he
  constructor
  · rintro ⟨ha,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    rw [H i hi,optimizationOverPotentials_aux_mem] at ha
    exact ⟨i,by simp only at ha; omega,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨?_,List.getElem_mem _⟩
    rw [H,optimizationOverPotentials_aux_mem]
    simp only
    omega

private theorem optimizationOverPotentials_aux_read_write (hy : ChainLevels (r+1) x y) :
    optimizationOverPotentials_aux_read x (optimizationOverPotentials_aux_write r x y) = y := by
  funext v
  obtain ⟨t,ht,he,h⟩ := optimizationOverPotentials_aux_prefix hy v
  rw [optimizationOverPotentials_aux_read,optimizationOverPotentials_aux_count,h,
    List.toFinset_card_of_nodup ((optimizationOverPotentials_aux_nodup r v).sublist (List.take_sublist ..)),
    List.length_take, show (optimizationOverPotentials_aux_chain r v).length = 2*r by simp [optimizationOverPotentials_aux_chain],min_eq_left ht,he]

private theorem optimizationOverPotentials_aux_range (x : Vec ℤ n) (S : optimizationOverPotentials_aux_sets n r) :
    ChainLevels (r+1) x (optimizationOverPotentials_aux_read x S) := by
  intro v
  refine ⟨optimizationOverPotentials_aux_count S v,?_,rfl⟩
  exact (card_le_card (inter_subset_right (s₁ := S) (s₂ := (optimizationOverPotentials_aux_chain r v).toFinset))).trans
    (by rw [List.toFinset_card_of_nodup (optimizationOverPotentials_aux_nodup r v)]; simp [optimizationOverPotentials_aux_chain])

private def optimizationOverPotentials_aux_family (P : TableGraph G n e k) (a : Fin n) (x : Vec ℤ n) (r : ℕ) :=
  univ.filter fun S : optimizationOverPotentials_aux_sets n r ↦ optimizationOverPotentials_aux_write r x (optimizationOverPotentials_aux_read x S) = S ∧
    ∃ X, Ordinary P (.inr a) (optimizationOverPotentials_aux_read x S) X

private def optimizationOverPotentials_aux_obj (P : TableGraph G n e k) (x : Vec ℤ n) (S : optimizationOverPotentials_aux_sets n r) :=
  potentialCost P (optimizationOverPotentials_aux_read x S)

variable {P : TableGraph G n e k} {a : Fin n}

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_member :
    S ∈ optimizationOverPotentials_aux_family P a x r ↔ optimizationOverPotentials_aux_write r x (optimizationOverPotentials_aux_read x S) = S ∧
      ∃ X, Ordinary P (.inr a) (optimizationOverPotentials_aux_read x S) X := by simp [optimizationOverPotentials_aux_family]

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_in (hy : ChainLevels (r+1) x y) (h : ∃ X, Ordinary P (.inr a) y X) :
    optimizationOverPotentials_aux_write r x y ∈ optimizationOverPotentials_aux_family P a x r :=
  optimizationOverPotentials_aux_member.mpr (by rw [optimizationOverPotentials_aux_read_write hy]; exact ⟨rfl,h⟩)

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_chain_ok (v : Fin n) :
    Tables.Chain (optimizationOverPotentials_aux_family P a x r) (optimizationOverPotentials_aux_chain r v) := by
  refine ⟨optimizationOverPotentials_aux_nodup _ _, fun S h ↦ ?_⟩
  obtain ⟨t,_,_,ht⟩ := optimizationOverPotentials_aux_prefix (optimizationOverPotentials_aux_range x S) v
  rw [(optimizationOverPotentials_aux_member.mp h).1] at ht
  exact ⟨t,ht⟩

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_meet_join {T : optimizationOverPotentials_aux_sets n r}
    (hs : S ∈ optimizationOverPotentials_aux_family P a x r) (ht : T ∈ optimizationOverPotentials_aux_family P a x r) :
    optimizationOverPotentials_aux_read x (S ∩ T) = optimizationOverPotentials_aux_read x S ⊓ optimizationOverPotentials_aux_read x T ∧
    optimizationOverPotentials_aux_read x (S ∪ T) = optimizationOverPotentials_aux_read x S ⊔ optimizationOverPotentials_aux_read x T ∧
    optimizationOverPotentials_aux_write r x (optimizationOverPotentials_aux_read x (S ∩ T)) = S ∩ T ∧
      optimizationOverPotentials_aux_write r x (optimizationOverPotentials_aux_read x (S ∪ T)) = S ∪ T := by
  have hl : optimizationOverPotentials_aux_write r x (optimizationOverPotentials_aux_read x S ⊓ optimizationOverPotentials_aux_read x T) = S ∩ T := by
    conv_rhs => rw [← (optimizationOverPotentials_aux_member.mp hs).1, ← (optimizationOverPotentials_aux_member.mp ht).1]
    ext i
    simp [optimizationOverPotentials_aux_write]
  have hu : optimizationOverPotentials_aux_write r x (optimizationOverPotentials_aux_read x S ⊔ optimizationOverPotentials_aux_read x T) = S ∪ T := by
    conv_rhs => rw [← (optimizationOverPotentials_aux_member.mp hs).1, ← (optimizationOverPotentials_aux_member.mp ht).1]
    ext i
    simp [optimizationOverPotentials_aux_write]
  have h (v : Fin n) :
      x v - (r : ℤ) ≤ optimizationOverPotentials_aux_read x S v ∧ optimizationOverPotentials_aux_read x S v ≤ x v + r ∧
      x v - (r : ℤ) ≤ optimizationOverPotentials_aux_read x T v ∧ optimizationOverPotentials_aux_read x T v ≤ x v + r := by
    obtain ⟨_,hb,he⟩ := optimizationOverPotentials_aux_range x S v
    obtain ⟨_,hf,hg⟩ := optimizationOverPotentials_aux_range x T v
    omega
  have h' {z : Vec ℤ n} (hz : ∀ v, x v - (r : ℤ) ≤ z v ∧ z v ≤ x v + r) :
      ChainLevels (r+1) x z := fun v ↦ by
    have := hz v
    exact ⟨(z v - x v + r).toNat,by omega,by omega⟩
  have l := optimizationOverPotentials_aux_read_write
    (h' (z := optimizationOverPotentials_aux_read x S ⊓ optimizationOverPotentials_aux_read x T) fun v ↦ by
    have := h v; rw [Pi.inf_apply]; omega)
  have u := optimizationOverPotentials_aux_read_write
    (h' (z := optimizationOverPotentials_aux_read x S ⊔ optimizationOverPotentials_aux_read x T) fun v ↦ by
    have := h v; rw [Pi.sup_apply]; omega)
  rw [hl] at l
  rw [hu] at u
  exact ⟨l,u,l.symm ▸ hl,u.symm ▸ hu⟩

private theorem optimizationOverPotentials_aux_ring [Fintype G] (hp : GraphProblem P (.inr a)) :
    Positive.RingFamily (optimizationOverPotentials_aux_family P a x r) ∧
      SubmodularOn (optimizationOverPotentials_aux_family P a x r) (optimizationOverPotentials_aux_obj P x) := by
  have h {S T : optimizationOverPotentials_aux_sets n r} (hs : S ∈ optimizationOverPotentials_aux_family P a x r)
      (ht : T ∈ optimizationOverPotentials_aux_family P a x r) :
      S ∩ T ∈ optimizationOverPotentials_aux_family P a x r ∧ S ∪ T ∈ optimizationOverPotentials_aux_family P a x r ∧
      optimizationOverPotentials_aux_obj P x (S ∩ T) + optimizationOverPotentials_aux_obj P x (S ∪ T) ≤
        optimizationOverPotentials_aux_obj P x S + optimizationOverPotentials_aux_obj P x T := by
    obtain ⟨l,u,e₁,e₂⟩ := optimizationOverPotentials_aux_meet_join hs ht
    obtain ⟨hl,hu,hle,_⟩ := uncrossingWithPenalties P a hp _ _
      (optimizationOverPotentials_aux_member.mp hs).2 (optimizationOverPotentials_aux_member.mp ht).2
    exact ⟨optimizationOverPotentials_aux_member.mpr ⟨e₁,l.symm ▸ hl⟩,optimizationOverPotentials_aux_member.mpr ⟨e₂,u.symm ▸ hu⟩,
      by simp only [optimizationOverPotentials_aux_obj,l,u]; exact hle⟩
  exact ⟨⟨fun _ hs _ ht ↦ (h hs ht).2.1,fun _ hs _ ht ↦ (h hs ht).1⟩,
    fun _ _ hs ht ↦ (h hs ht).2.2⟩
end

/-! ### Three terminal lists and their prices

Store a row for every triple of lengths. Slots whose traces do not match repeat
the default, so the option arrays can be tabulated without compaction. -/

open ResiduePatterns
private abbrev optimizationOverPotentials_aux_tri (r : ℕ) := Fin (2*r+1) × Fin (2*r+1) × Fin (2*r+1)
private def optimizationOverPotentials_aux_triples (r : ℕ) : List (optimizationOverPotentials_aux_tri r) :=
  List.finRange _ ×ˢ List.finRange _ ×ˢ List.finRange _

section
variable {r : ℕ}
private def optimizationOverPotentials_aux_lengths (t : optimizationOverPotentials_aux_tri r) (i : Fin 3) : ℕ :=
  if i.val = 0 then t.1.val else if i.val = 1 then t.2.1.val else t.2.2.val

private def optimizationOverPotentials_aux_best (T : Ports.Table G) (q : Triple) (i : Fin T.size) :=
  ∀ j, (T.row j).q = q → (T.row i).q = q ∧ (T.row i).c ≤ (T.row j).c

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_exists (T : Ports.Table G) (q : Triple) : ∃ i, optimizationOverPotentials_aux_best T q i := by
  by_cases h : q ∈ T.domain
  · obtain ⟨_,i,hi⟩ := Ports.Table.cost_mem h
    refine ⟨i,fun j hj ↦ ?_⟩
    rw [hi]
    exact ⟨rfl,Ports.Table.offers.cost_le (h := (T.row j).h) ⟨j,by rw [← hj]⟩⟩
  exact ⟨⟨0,T.nonempty⟩,fun j hj ↦ False.elim (h (hj ▸ T.row_mem j))⟩

private def optimizationOverPotentials_aux_free (T : Ports.Table G) (q : Triple) := T.row (pick (optimizationOverPotentials_aux_exists T q))

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_free_spec {T : Ports.Table G} {q : Triple} (h : q ∈ T.domain) :
    (optimizationOverPotentials_aux_free T q).q = q ∧ (optimizationOverPotentials_aux_free T q).c = traceCost T q := by
  obtain ⟨_,i,hi⟩ := Ports.Table.cost_mem h
  obtain ⟨hq,hc⟩ := pick_spec (optimizationOverPotentials_aux_exists T q) i (by rw [hi])
  rw [hi] at hc
  exact ⟨hq,le_antisymm hc (Ports.Table.offers.cost_le
    (h := (optimizationOverPotentials_aux_free T q).h) ⟨pick (optimizationOverPotentials_aux_exists T q),
      congrArg (fun z ↦ Ports.Entry.mk z (optimizationOverPotentials_aux_free T q).h (optimizationOverPotentials_aux_free T q).c) hq⟩)⟩

private def optimizationOverPotentials_aux_option (T : Ports.Table G) (q : Triple) (i : Fin T.size) : G × ℚ :=
  if (T.row i).q = q then ((T.row i).h, (T.row i).c - (optimizationOverPotentials_aux_free T q).c)
  else ((optimizationOverPotentials_aux_free T q).h,0)

private def optimizationOverPotentials_aux_trace (v : Fin 3 → Fin n) (x : Vec ℤ n) (l : Fin 3 → ℕ) : Triple :=
  fun i ↦ (x (v (i-1)) + l (i-1)) - (x (v i) + l i)

private def optimizationOverPotentials_aux_row (T : Ports.Table G) (v : Fin 3 → Fin n) (x : Vec ℤ n)
    (t : optimizationOverPotentials_aux_tri r) : Tables.Row G ℚ 3 :=
  let q := optimizationOverPotentials_aux_trace v x (optimizationOverPotentials_aux_lengths t)
  ⟨optimizationOverPotentials_aux_lengths t, (optimizationOverPotentials_aux_free T q).h,
    (List.finRange T.size).map (optimizationOverPotentials_aux_option T q)⟩

private def optimizationOverPotentials_aux_table (P : TableGraph G n e k) (x : Vec ℤ n) (r : ℕ) (j : Fin k) :
    Tables.Table (Fin (2*r*n)) G ℚ 3 :=
  ⟨fun i ↦ optimizationOverPotentials_aux_chain r (P.terminals j i),
    (optimizationOverPotentials_aux_triples r).map (optimizationOverPotentials_aux_row (P.table j) (P.terminals j) x)⟩

variable {P : TableGraph G n e k} {x : Vec ℤ n} {a : Fin n} {S : optimizationOverPotentials_aux_sets n r}
omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_pattern (P : TableGraph G n e k) (x : Vec ℤ n) (j : Fin k) (S : optimizationOverPotentials_aux_sets n r) :
    ∃ t ∈ optimizationOverPotentials_aux_triples r,
      optimizationOverPotentials_aux_lengths t = (optimizationOverPotentials_aux_table P x r j).pattern S := by
  let l := (optimizationOverPotentials_aux_table P x r j).pattern S
  have hl (i : Fin 3) : l i ≤ 2*r := by
    let v := P.terminals j i
    change optimizationOverPotentials_aux_count S v ≤ _
    unfold optimizationOverPotentials_aux_count
    refine (card_le_card inter_subset_right).trans ?_
    rw [List.toFinset_card_of_nodup (optimizationOverPotentials_aux_nodup r v)]
    simp [optimizationOverPotentials_aux_chain]
  let t (i) := (⟨l i,Nat.lt_succ_of_le (hl i)⟩ : Fin (2*r+1))
  refine ⟨(t 0,t 1,t 2),by simp [optimizationOverPotentials_aux_triples],?_⟩
  funext i
  fin_cases i <;> rfl

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_valid (P : TableGraph G n e k) (a : Fin n) (x : Vec ℤ n) (r : ℕ) (j : Fin k) :
    (optimizationOverPotentials_aux_table P x r j).Valid (optimizationOverPotentials_aux_family P a x r) := by
  refine ⟨fun i ↦ optimizationOverPotentials_aux_chain_ok _,?_,?_,?_⟩
  · change (List.map _ (List.map _ (optimizationOverPotentials_aux_triples r))).Nodup
    rw [List.map_map]
    change ((optimizationOverPotentials_aux_triples r).map optimizationOverPotentials_aux_lengths).Nodup
    refine List.Nodup.map ?_ ((List.nodup_finRange _).product
      ((List.nodup_finRange _).product (List.nodup_finRange _)))
    intro t u h
    exact Prod.ext (Fin.ext (congrFun h 0)) (Prod.ext (Fin.ext (congrFun h 1))
      (Fin.ext (congrFun h 2)))
  · intro S _
    obtain ⟨t,ht,he⟩ := optimizationOverPotentials_aux_pattern P x j S
    exact ⟨_,List.mem_map_of_mem ht,he⟩
  · intro row hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    constructor
    · intro i
      change optimizationOverPotentials_aux_lengths t i ≤ (optimizationOverPotentials_aux_chain r _).length
      simp only [optimizationOverPotentials_aux_chain,List.length_map,List.length_finRange,optimizationOverPotentials_aux_lengths]
      split_ifs <;> omega
    · intro w hw
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
      unfold optimizationOverPotentials_aux_option
      split
      · rename_i h
        exact sub_nonneg.mpr (pick_spec (optimizationOverPotentials_aux_exists _ _) i h).2
      · exact le_rfl

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_domain (h : S ∈ optimizationOverPotentials_aux_family P a x r) (j : Fin k) :
    Q P (optimizationOverPotentials_aux_read x S) j ∈ (P.table j).domain := by
  obtain ⟨X,hX⟩ := (optimizationOverPotentials_aux_member.mp h).2
  rw [← hX.1.2.2]
  exact (hX.2.2.2 j).mem

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_options {T : Ports.Table G} {q : Triple} (h : q ∈ T.domain) (w : G × ℚ) :
    w ∈ ((optimizationOverPotentials_aux_free T q).h, (0 : ℚ)) :: (List.finRange T.size).map (optimizationOverPotentials_aux_option T q) ↔
    T.offers q w.1 (traceCost T q + w.2) := by
  obtain ⟨hq,hc⟩ := optimizationOverPotentials_aux_free_spec h
  have hf : T.offers q (optimizationOverPotentials_aux_free T q).h (traceCost T q + 0) := by
    rw [add_zero,← hc]
    exact ⟨pick (optimizationOverPotentials_aux_exists T q),
      congrArg (fun z ↦ Ports.Entry.mk z (optimizationOverPotentials_aux_free T q).h (optimizationOverPotentials_aux_free T q).c) hq⟩
  rw [List.mem_cons,List.mem_map]
  constructor
  · rintro (rfl|⟨i,_,rfl⟩)
    · exact hf
    unfold optimizationOverPotentials_aux_option
    split
    · rename_i hi
      simp only [hc,add_sub_cancel]
      exact ⟨i,by rw [← hi]⟩
    exact hf
  · rintro ⟨i,hi⟩
    exact Or.inr ⟨i,List.mem_finRange _,by simp [optimizationOverPotentials_aux_option,hi,hc]⟩

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_offers (h : S ∈ optimizationOverPotentials_aux_family P a x r) (j : Fin k) (w : G × ℚ) :
    (optimizationOverPotentials_aux_table P x r j).Offers S w ↔ PenaltyOffer P j (optimizationOverPotentials_aux_read x S) w.1 w.2 := by
  have H (t : optimizationOverPotentials_aux_tri r) (ht : optimizationOverPotentials_aux_lengths t = (optimizationOverPotentials_aux_table P x r j).pattern S) :
      optimizationOverPotentials_aux_trace (P.terminals j) x (optimizationOverPotentials_aux_lengths t) = Q P (optimizationOverPotentials_aux_read x S) j := by
    rw [ht]
    funext i
    simp only [optimizationOverPotentials_aux_trace,Q,optimizationOverPotentials_aux_table,Tables.Table.pattern,
      optimizationOverPotentials_aux_read,optimizationOverPotentials_aux_count]
    omega
  constructor
  · rintro ⟨row,hr,he,hw⟩
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    simp only [optimizationOverPotentials_aux_row,H t he] at hw
    exact (optimizationOverPotentials_aux_options (optimizationOverPotentials_aux_domain h j) w).mp hw
  · intro hw
    obtain ⟨t,ht,he⟩ := optimizationOverPotentials_aux_pattern P x j S
    refine ⟨_,List.mem_map_of_mem ht,he,?_⟩
    simp only [optimizationOverPotentials_aux_row,H t he]
    exact (optimizationOverPotentials_aux_options (optimizationOverPotentials_aux_domain h j) w).mpr hw

private theorem optimizationOverPotentials_aux_uncross [Fintype G] (hp : GraphProblem P (.inr a)) :
    Tables.Uncross (optimizationOverPotentials_aux_family P a x r) (optimizationOverPotentials_aux_table P x r) (-optimizationOverPotentials_aux_obj P x) := by
  intro j S hs T ht w z hw hz
  obtain ⟨l,u,_,_⟩ := optimizationOverPotentials_aux_meet_join hs ht
  obtain ⟨_,_,_,h⟩ := uncrossingWithPenalties P a hp _ _
    (optimizationOverPotentials_aux_member.mp hs).2 (optimizationOverPotentials_aux_member.mp ht).2
  obtain ⟨p,q,b,c,hp',hq',he,hc⟩ :=
    h j _ _ _ _ ((optimizationOverPotentials_aux_offers hs j w).mp hw) ((optimizationOverPotentials_aux_offers ht j z).mp hz)
  have ring := (optimizationOverPotentials_aux_ring (x := x) (r := r) hp).1
  refine ⟨(p,b),(q,c),(optimizationOverPotentials_aux_offers (ring.2 hs ht) _ _).mpr ?_,
    (optimizationOverPotentials_aux_offers (ring.1 hs ht) _ _).mpr ?_,he,?_⟩
  · rw [l]; exact hp'
  · rw [u]; exact hq'
  · simp only [Tables.slack,Pi.neg_apply,optimizationOverPotentials_aux_obj,l,u]
    linarith
end

/-! ### Label and cost identities -/

section
variable {r : ℕ}
private def optimizationOverPotentials_aux_diff (P : TableGraph G n e k) (x : Vec ℤ n) :=
  fun i ↦ x (P.D.head i) - x (P.D.tail i)

private def optimizationOverPotentials_aux_offset (P : TableGraph G n e k) (x : Vec ℤ n) := IP.evaluate P.D.gain (optimizationOverPotentials_aux_diff P x)

private def optimizationOverPotentials_aux_inc (P : TableGraph G n e k) (f : Fin e → Fin n) (v : Fin n) :=
  ∑ i, if f i = v then P.D.gain i else 0

private def optimizationOverPotentials_aux_weight (P : TableGraph G n e k) (r : ℕ) (i : Fin (2*r*n)) :=
  let v := (finProdFinEquiv.symm i).2
  optimizationOverPotentials_aux_inc P P.D.head v - optimizationOverPotentials_aux_inc P P.D.tail v

private theorem optimizationOverPotentials_aux_base (P : TableGraph G n e k) (x : Vec ℤ n) (S : optimizationOverPotentials_aux_sets n r) :
    optimizationOverPotentials_aux_offset P x + ∑ i ∈ S, optimizationOverPotentials_aux_weight P r i =
      optimizationOverPotentials_aux_offset P (optimizationOverPotentials_aux_read x S) := by
  have inc (f : Fin e → Fin n) :
      ∑ i ∈ S, optimizationOverPotentials_aux_inc P f (finProdFinEquiv.symm i).2 =
        ∑ j, optimizationOverPotentials_aux_count S (f j) • P.D.gain j := by
    unfold optimizationOverPotentials_aux_inc
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    have h : S.filter (fun i ↦ f j = (finProdFinEquiv.symm i).2) =
        S ∩ (optimizationOverPotentials_aux_chain r (f j)).toFinset := by
      ext i
      simp only [mem_filter,mem_inter,optimizationOverPotentials_aux_chain,List.mem_toFinset,List.mem_map,
        List.mem_finRange,true_and,pack,← Equiv.eq_symm_apply]
      simp
    rw [← sum_filter,h,sum_const,optimizationOverPotentials_aux_count]
  simp only [optimizationOverPotentials_aux_weight,sum_sub_distrib,inc,optimizationOverPotentials_aux_offset,IP.evaluate]
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← natCast_zsmul,← natCast_zsmul,← sub_smul,← add_smul]
  congr 1
  unfold optimizationOverPotentials_aux_diff optimizationOverPotentials_aux_read
  omega

private def optimizationOverPotentials_aux_recover (P : TableGraph G n e k) (y : Vec ℤ n) (w : Tables.Choices G ℚ k) :
    TableAssignment G e k :=
  ⟨optimizationOverPotentials_aux_diff P y,Q P y,fun j ↦ (w j).1,fun j ↦ traceCost (P.table j) (Q P y j) + (w j).2⟩

private def optimizationOverPotentials_aux_feas (P : TableGraph G n e k) (a : Fin n) (x : Vec ℤ n) (S : optimizationOverPotentials_aux_sets n r)
    (w : Tables.Choices G ℚ k) :=
  Tables.Feasible (optimizationOverPotentials_aux_family P a x r) (optimizationOverPotentials_aux_weight P r)
    (optimizationOverPotentials_aux_offset P x) P.target (optimizationOverPotentials_aux_table P x r) S w

variable {P : TableGraph G n e k} {a : Fin n} {x y : Vec ℤ n} {S : optimizationOverPotentials_aux_sets n r}
private theorem optimizationOverPotentials_aux_decode {w : Tables.Choices G ℚ k} (hf : optimizationOverPotentials_aux_feas P a x S w) :
    Labelled P (.inr a) (optimizationOverPotentials_aux_read x S) (optimizationOverPotentials_aux_recover P (optimizationOverPotentials_aux_read x S) w) ∧
    P.cost (optimizationOverPotentials_aux_recover P (optimizationOverPotentials_aux_read x S) w) =
      optimizationOverPotentials_aux_obj P x S + Tables.penalties w := by
  obtain ⟨X,hX⟩ := (optimizationOverPotentials_aux_member.mp hf.1).2
  have he : X.x = optimizationOverPotentials_aux_diff P (optimizationOverPotentials_aux_read x S) := hX.1.2.1
  refine ⟨⟨⟨⟨hX.1.1,rfl,rfl⟩,hX.2.1.trans_eq he,he.symm.trans_le hX.2.2.1,
    fun j ↦ (optimizationOverPotentials_aux_offers hf.1 j _).mp (hf.2.1 j)⟩,?_⟩,?_⟩
  · have h := hf.2.2
    rw [Tables.total,optimizationOverPotentials_aux_base] at h
    exact h
  · simp only [TableGraph.cost,optimizationOverPotentials_aux_recover,sum_add_distrib,← add_assoc]
    rfl

private theorem optimizationOverPotentials_aux_encode {Y : TableAssignment G e k}
    (hl : ChainLevels (r+1) x y) (hy : Labelled P (.inr a) y Y) :
    ∃ S : optimizationOverPotentials_aux_sets n r, ∃ w, optimizationOverPotentials_aux_feas P a x S w ∧
      optimizationOverPotentials_aux_obj P x S + Tables.penalties w = P.cost Y := by
  let w := fun j ↦ (Y.h j,Y.c j - traceCost (P.table j) (Q P y j))
  have hs := optimizationOverPotentials_aux_in hl (a := a) (P := P) ⟨Y,hy.1⟩
  refine ⟨_,w,⟨hs,?_,?_⟩,?_⟩
  · intro j
    apply (optimizationOverPotentials_aux_offers hs _ _).mpr
    rw [optimizationOverPotentials_aux_read_write hl]
    simp only [PenaltyOffer,w,add_sub_cancel]
    rw [← hy.1.1.2.2]
    exact hy.1.2.2.2 j
  · rw [Tables.total,optimizationOverPotentials_aux_base,optimizationOverPotentials_aux_read_write hl]
    have h := hy.2
    rw [totalLabel,hy.1.1.2.1] at h
    exact h
  · rw [optimizationOverPotentials_aux_obj,optimizationOverPotentials_aux_read_write hl,potentialCost,TableGraph.cost,hy.1.1.2.1]
    simp only [Tables.penalties,w,sum_sub_distrib]
    abel

private theorem optimizationOverPotentials_aux_global [Fintype G] {g : Fin (Fintype.card G) ≃ G} {out : Value}
    (hp : GraphProblem P (.inr a)) {X : TableAssignment G e k}
    (hx : Ordinary P (.inr a) x X) (hm : ∀ z Z, Ordinary P (.inr a) z Z → P.cost X ≤ P.cost Z)
    (ho : PotentialOptimum g P a (ChainLevels (Fintype.card G) x) out) :
    PotentialOptimum g P a (fun _ ↦ True) out := by
  have near (y Y) (hy : Labelled P (.inr a) y Y) :
      ∃ z Z, (ChainLevels (Fintype.card G) x z ∧ Labelled P (.inr a) z Z) ∧ P.cost Z ≤ P.cost Y := by
    obtain ⟨z,Z,hz,ht,hle,hb⟩ := boundedChangeOfPotentials P a hp x X hx hm ⟨y,Y,hy⟩
    refine ⟨z,Z,⟨?_,hz,ht⟩,hle y Y hy.1 hy.2⟩
    intro v
    have := hb v
    exact ⟨(z v - x v + ↑(Fintype.card G - 1)).toNat,by omega,by omega⟩
  rcases ho with ⟨he,hn⟩|⟨z,Z,he,hz,hle⟩
  · refine .inl ⟨he,fun y Y hy ↦ ?_⟩
    obtain ⟨v,V,hv,_⟩ := near y Y hy.2
    exact hn v V hv
  · refine .inr ⟨z,Z,he,⟨trivial,hz.2⟩,fun y Y hy ↦ ?_⟩
    obtain ⟨v,V,hv,h⟩ := near y Y hy.2
    exact (hle v V hv).trans h
end

/-! ### Intervals for inclusions and exclusions -/

private def optimizationOverPotentials_aux_any (n : ℕ) : Bounds (Fin n) := ⟨fun _ ↦ none,fun _ ↦ none⟩

section
variable {r : ℕ} {x y : Vec ℤ n} {P : TableGraph G n e k} {a : Fin n}
  {S T : optimizationOverPotentials_aux_sets n r} {X : TableAssignment G e k}

private def optimizationOverPotentials_aux_limit (x : Vec ℤ n) (S : optimizationOverPotentials_aux_sets n r) (v : Fin n) (lower : Bool)
    (i : Fin (2*r+1)) : ℤ :=
  if h : i.val < 2*r then
    if pack ⟨i.val,h⟩ v ∈ S then x v - (r : ℤ) + i.val + (if lower then 1 else 0)
    else x v + (if lower then -(r : ℤ) else r)
  else x v + (if lower then -(r : ℤ) else r)

private def optimizationOverPotentials_aux_bounds (x : Vec ℤ n) (S T : optimizationOverPotentials_aux_sets n r) : Bounds (Fin n) :=
  ⟨fun v ↦ some (univ.sup' univ_nonempty (optimizationOverPotentials_aux_limit x S v true)),
   fun v ↦ some (univ.inf' univ_nonempty (optimizationOverPotentials_aux_limit x T v false))⟩

private theorem optimizationOverPotentials_aux_bounds_iff :
    (optimizationOverPotentials_aux_bounds x S T).holds (intVec ℝ y) ↔
      ChainLevels (r+1) x y ∧ S ⊆ optimizationOverPotentials_aux_write r x y ∧ Disjoint (optimizationOverPotentials_aux_write r x y) T := by
  simp only [Bounds.holds,RealIntervals,optimizationOverPotentials_aux_bounds,Option.some.injEq,forall_eq',intVec,
    Int.cast_le,sup'_le_iff,le_inf'_iff,mem_univ,forall_true_left]
  constructor
  · rintro ⟨hl,hu⟩
    refine ⟨fun v ↦ ?_,?_,?_⟩
    · have l := hl v (Fin.last _)
      have u := hu v (Fin.last _)
      simp [optimizationOverPotentials_aux_limit] at l u
      exact ⟨(y v - x v + ↑r).toNat,by omega,by omega⟩
    · intro j
      obtain ⟨⟨i,v⟩,rfl⟩ := finProdFinEquiv.surjective j
      intro h
      have l := hl v i.castSucc
      change pack i v ∈ S at h
      simp [optimizationOverPotentials_aux_limit,i.isLt,h] at l
      rw [← pack,optimizationOverPotentials_aux_mem]
      omega
    · rw [disjoint_left]
      intro j
      obtain ⟨⟨i,v⟩,rfl⟩ := finProdFinEquiv.surjective j
      intro hy h
      have u := hu v i.castSucc
      change pack i v ∈ T at h
      simp [optimizationOverPotentials_aux_limit,i.isLt,h] at u
      rw [← pack,optimizationOverPotentials_aux_mem] at hy
      omega
  · rintro ⟨hb,hl,hu⟩
    constructor <;> intro v i <;> obtain ⟨_,ht,he⟩ := hb v <;> simp only [optimizationOverPotentials_aux_limit, Bool.false_eq_true, ↓reduceIte]
    · split_ifs with hi hj
      · have := (optimizationOverPotentials_aux_mem _ _).mp (hl hj)
        simp only at this
        omega
      all_goals omega
    · split_ifs with hi hj
      · have := mt (optimizationOverPotentials_aux_mem _ _).mpr (disjoint_right.mp hu hj)
        simp only at this
        omega
      all_goals omega

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_open (B : Bounds (Fin n)) :
    Restricted P (.inr a) B (fun _ ↦ optimizationOverPotentials_aux_any 3) y X ↔
      Ordinary P (.inr a) y X ∧ B.holds (intVec ℝ y) := by
  simp [Restricted,optimizationOverPotentials_aux_any,Bounds.holds,RealIntervals]

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_pin
    (h : Restricted P (.inr a) (optimizationOverPotentials_aux_bounds x S T) (fun _ ↦ optimizationOverPotentials_aux_any 3) y X) :
    ChainLevels (r+1) x y ∧ optimizationOverPotentials_aux_write r x y ∈ pin (optimizationOverPotentials_aux_family P a x r) S T := by
  obtain ⟨ho,hb⟩ := (optimizationOverPotentials_aux_open _).mp h
  obtain ⟨hl,hh⟩ := optimizationOverPotentials_aux_bounds_iff.mp hb
  exact ⟨hl,mem_filter.mpr ⟨optimizationOverPotentials_aux_in hl ⟨X,ho⟩,hh⟩⟩

omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_unpin {U : optimizationOverPotentials_aux_sets n r}
    (h : U ∈ pin (optimizationOverPotentials_aux_family P a x r) S T) :
    ∃ Y, Restricted P (.inr a) (optimizationOverPotentials_aux_bounds x S T) (fun _ ↦ optimizationOverPotentials_aux_any 3)
      (optimizationOverPotentials_aux_read x U) Y ∧
      P.cost Y = optimizationOverPotentials_aux_obj P x U := by
  obtain ⟨hu,hp⟩ := mem_filter.mp h
  obtain ⟨he,X,hX⟩ := optimizationOverPotentials_aux_member.mp hu
  choose l hl using fun j ↦ Ports.Table.cost_mem (optimizationOverPotentials_aux_domain hu j)
  refine ⟨⟨X.x,Q P (optimizationOverPotentials_aux_read x U),l,fun j ↦ traceCost (P.table j) (Q P (optimizationOverPotentials_aux_read x U) j)⟩,
    (optimizationOverPotentials_aux_open _).mpr ⟨⟨⟨hX.1.1,hX.1.2.1,rfl⟩,hX.2.1,hX.2.2.1,hl⟩,
      optimizationOverPotentials_aux_bounds_iff.mpr ⟨optimizationOverPotentials_aux_range _ _,by rw [he]; exact hp⟩⟩,?_⟩
  simp only [TableGraph.cost,hX.1.2.1]
  rfl

omit [AddCommGroup G] in
omit [AddCommGroup G] in
private theorem optimizationOverPotentials_aux_answer
    (h : Restricted P (.inr a) (optimizationOverPotentials_aux_bounds x S T) (fun _ ↦ optimizationOverPotentials_aux_any 3) y X)
    (hm : ∀ z Z, Restricted P (.inr a) (optimizationOverPotentials_aux_bounds x S T) (fun _ ↦ optimizationOverPotentials_aux_any 3) z Z →
      P.cost X ≤ P.cost Z) :
    GroupSFM.Answer (pin (optimizationOverPotentials_aux_family P a x r) S T) (optimizationOverPotentials_aux_obj P x)
      (some (optimizationOverPotentials_aux_write r x y, P.cost X)) := by
  obtain ⟨hl,hu⟩ := optimizationOverPotentials_aux_pin h
  have least {U} (hh : U ∈ pin (optimizationOverPotentials_aux_family P a x r) S T) : P.cost X ≤ optimizationOverPotentials_aux_obj P x U := by
    obtain ⟨Y,hy,he⟩ := optimizationOverPotentials_aux_unpin hh
    exact (hm _ _ hy).trans_eq he
  have he : P.cost X = optimizationOverPotentials_aux_obj P x (optimizationOverPotentials_aux_write r x y) := by
    refine le_antisymm (least hu) ?_
    rw [optimizationOverPotentials_aux_obj,optimizationOverPotentials_aux_read_write hl,potentialCost,TableGraph.cost,h.1.1.2.1]
    refine add_le_add le_rfl (sum_le_sum fun j _ ↦ ?_)
    rw [← h.1.1.2.2]
    exact (h.1.2.2.2 j).cost_le
  exact ⟨⟨hu,fun _ hh ↦ he.symm.trans_le (least hh)⟩,he⟩
end

open Certificates

/-! ### Polynomial bounds with degrees depending on the order

The proof dimensions include a coefficient for the given group. The machine
does not read these dimensions. -/

private structure optimizationOverPotentials_aux_Scale (Ω : Type 1) where
  m : Ω → ℕ
  t : Ω → ℕ
  w : Ω → ℕ
  le : ∀ i, t i ≤ w i

local notation "Scale" => optimizationOverPotentials_aux_Scale

private def optimizationOverPotentials_aux_Scale.pull {Ω Δ : Type 1} (B : Scale Ω) (f : Δ → Ω) : Scale Δ :=
  ⟨fun i ↦ B.m (f i), fun i ↦ B.t (f i), fun i ↦ B.w (f i), fun i ↦ B.le (f i)⟩

private def optimizationOverPotentials_aux_Bound {Ω : Type 1} (m n x : Ω → ℕ) :=
  ∃ d : ℕ → ℕ, Computable d ∧ ∀ i, x i ≤ (n i + 2) ^ d (m i)

local notation "Bound" => optimizationOverPotentials_aux_Bound

namespace optimizationOverPotentials_aux_Bound

variable {Ω Δ : Type 1} {m n x y : Ω → ℕ}

private theorem mono (h : Bound m n y) (le : ∀ i, x i ≤ y i) : Bound m n x := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,fun i ↦ (le i).trans (h i)⟩

private theorem pull (h : Bound m n x) (f : Δ → Ω) :
    Bound (fun i ↦ m (f i)) (fun i ↦ n (f i)) (fun i ↦ x (f i)) := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,fun i ↦ h (f i)⟩

private theorem base : Bound m n n := ⟨fun _ ↦ 1,.const _,fun i ↦ by simp⟩

private theorem const (a : ℕ) : Bound m n (fun _ ↦ a) :=
  ⟨fun _ ↦ a,.const _,fun i ↦ (Nat.lt_two_pow_self (n := a)).le.trans
    (Nat.pow_le_pow_left (by omega) _)⟩

private theorem add (a : Bound m n x) (b : Bound m n y) : Bound m n fun i ↦ x i + y i := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,k⟩ := b
  refine ⟨fun j ↦ d j + e j + 1,Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp hd he) (.const 1), fun i ↦ ?_⟩
  have u := (h i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ (e (m i))))
  have v := (k i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ (d (m i))))
  rw [pow_succ]
  exact (Nat.add_le_add u v).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private theorem mul (a : Bound m n x) (b : Bound m n y) : Bound m n fun i ↦ x i * y i := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,k⟩ := b
  exact ⟨fun j ↦ d j + e j,Primrec.nat_add.to_comp.comp hd he,fun i ↦ by
    rw [pow_add]; exact Nat.mul_le_mul (h i) (k i)⟩

private theorem pow (a : Bound m n x) {e : ℕ → ℕ} (he : Computable e) :
    Bound m n fun i ↦ x i ^ e (m i) := by
  obtain ⟨d,hd,h⟩ := a
  exact ⟨fun j ↦ d j * e j,Primrec.nat_mul.to_comp.comp hd he,fun i ↦ by
    rw [pow_mul]; exact Nat.pow_le_pow_left (h i) _⟩

private theorem max (a : Bound m n x) (b : Bound m n y) : Bound m n fun i ↦ max (x i) (y i) :=
  (a.add b).mono fun _ ↦ by omega

private theorem bits {B : Scale Ω} (a : Bound B.m B.t x) : Bound B.m B.w x := by
  obtain ⟨d,hd,h⟩ := a
  exact ⟨d,hd,fun i ↦ (h i).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (B.le i) _) _)⟩

private theorem casesOn {P : Ω → Prop}
    (a : Bound (fun i : Subtype P ↦ m i.val) (fun i ↦ n i.val) (fun i ↦ x i.val))
    (b : Bound (fun i : {j // ¬ P j} ↦ m i.val) (fun i ↦ n i.val) (fun i ↦ x i.val)) :
    Bound m n x := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,k⟩ := b
  refine ⟨fun j ↦ d j + e j,Primrec.nat_add.to_comp.comp hd he,fun i ↦ ?_⟩
  by_cases hi : P i
  · exact (h ⟨i,hi⟩).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))
  exact (k ⟨i,hi⟩).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))

end optimizationOverPotentials_aux_Bound

private def optimizationOverPotentials_aux_Prog {Ω : Type 1} (B : Scale Ω) (x y : Ω → Value) :=
  ∃ (p : ICode) (a : Ω → Cost), (∀ i, IExec p (x i) (a i) (y i)) ∧
    Bound B.m B.t (fun i ↦ (a i).time) ∧ Bound B.m B.w (fun i ↦ (a i).bits)

local notation "Prog" => optimizationOverPotentials_aux_Prog

namespace optimizationOverPotentials_aux_Prog

variable {Ω Δ : Type 1} {B : Scale Ω} {s x y : Ω → Value}

private theorem congr (h : Prog B s x) (e : ∀ i, x i = y i) : Prog B s y := funext e ▸ h

private theorem pull (h : Prog B s x) (f : Δ → Ω) :
    Prog (B.pull f) (fun i ↦ s (f i)) (fun i ↦ x (f i)) := by
  obtain ⟨p,a,h,t,w⟩ := h
  exact ⟨p,fun i ↦ a (f i),fun i ↦ h (f i),t.pull f,w.pull f⟩

private theorem words (h : Prog B s x) : Bound B.m B.t (fun i ↦ (x i).words) := by
  obtain ⟨_,_,h,t,_⟩ := h
  exact t.mono fun i ↦ (Seed.Euclidean.integer_sized (h i)).2.2.2.1

private theorem width (h : Prog B s x) : Bound B.m B.w (fun i ↦ (x i).width) := by
  obtain ⟨_,_,h,_,w⟩ := h
  exact w.mono fun i ↦ (Seed.Euclidean.integer_sized (h i)).2.2.2.2

private theorem comp (h : Prog B s x) (k : Prog B x y) : Prog B s y := by
  obtain ⟨p,a,h,t,w⟩ := h
  obtain ⟨q,b,k,u,v⟩ := k
  exact ⟨.comp p q,_,fun i ↦ .comp (h i) (k i),(t.add u).add (.const 1),w.max v⟩

private theorem pair (h : Prog B s x) (k : Prog B s y) :
    Prog B s (fun i ↦ .pair (x i) (y i)) := by
  have r := h.words
  have l := k.words
  have c := ((((optimizationOverPotentials_aux_Bound.const 1).add r).add l).add
    ((r.add l).add (.const 1))).pow (.const 2)
  have z := h.width.max k.width
  obtain ⟨p,a,h,t,w⟩ := h
  obtain ⟨q,b,k,u,v⟩ := k
  exact ⟨.pair p q,_,fun i ↦ .pair (h i) (k i),((t.add u).add (.const 1)).add c,(w.max v).max z⟩

private theorem act (ht : Bound B.m B.t (fun i ↦ (x i).words))
    (hw : Bound B.m B.w (fun i ↦ (x i).width))
    (h : Act (make (fun i ↦ (x i).words) x Small.base) y) : Prog B x y := by
  obtain ⟨p,a,he,t,e,w⟩ := h
  obtain ⟨d,k⟩ := Time.bound t
  exact ⟨p,a,he,((ht.add (.const 2)).pow (.const d)).mono k,
    (((ht.bits (B := B) |>.add hw).add (.const 2)).pow (.const e)).mono
      fun i ↦ w i (x i).width le_rfl⟩

private theorem after (h : Prog B s x)
    (k : Act (make (fun i ↦ (x i).words) x Small.base) y) : Prog B s y :=
  h.comp (act h.words h.width k)

private theorem fst (h : Prog B s (fun i ↦ .pair (x i) (y i))) : Prog B s x :=
  h.after (Act.arg _ rfl).fst

private theorem snd (h : Prog B s (fun i ↦ .pair (x i) (y i))) : Prog B s y :=
  h.after (Act.arg _ rfl).snd

end optimizationOverPotentials_aux_Prog

namespace optimizationOverPotentials_aux_Prog

variable {Ω : Type 1} {B : Scale Ω} {s x y : Ω → Value} {n : Ω → ℕ}

private theorem call {q : ICode} {d e : ℕ → ℕ} {C r : Ω → ℕ} {P : Ω → Value → Prop}
    (h : Prog B s x) (hd : Computable d) (he : Computable e)
    (hc : Bound B.m B.t C) (hr : Bound B.m B.t r)
    (run : ∀ i, Runs q (d (B.m i)) (e (B.m i)) (r i) (x i) (P i) (C i)) :
    ∃ z, Prog B s z ∧ ∀ i, P i (z i) := by
  choose t z a _ b c v using run
  refine ⟨z,h.comp ⟨q,t,a,(hc.mul ((hr.add (.const 2)).pow hd)).mono b,?_⟩,v⟩
  exact ((hc.bits (B := B)).mul ((((hr.bits (B := B)).add h.width).add (.const 2)).pow he)).mono c

private theorem branch {P : Ω → Prop} [DecidablePred P]
    (h : Prog B s (fun i ↦ .bit (decide (P i))))
    (a : Prog (B.pull (Subtype.val : Subtype P → Ω)) (fun i ↦ s i.val) (fun i ↦ y i.val))
    (b : Prog (B.pull (Subtype.val : {i // ¬P i} → Ω)) (fun i ↦ s i.val) (fun i ↦ y i.val)) :
    Prog B s y := by
  obtain ⟨p,t,h,ht,hw⟩ := h
  obtain ⟨q,u,a,at',aw⟩ := a
  obtain ⟨r,v,b,bt,bw⟩ := b
  let c := fun i ↦ if hi : P i then u ⟨i,hi⟩ else v ⟨i,hi⟩
  have ea (i : Subtype P) : c i.val = u i := dite_eq_left i.property
  have eb (i : {i // ¬P i}) : c i.val = v i := dite_eq_right i.property
  have ct : Bound B.m B.t fun i ↦ (c i).time :=
    optimizationOverPotentials_aux_Bound.casesOn (P := P)
      (at'.mono fun i ↦ (congrArg Cost.time (ea i)).le)
      (bt.mono fun i ↦ (congrArg Cost.time (eb i)).le)
  have cw : Bound B.m B.w fun i ↦ (c i).bits :=
    optimizationOverPotentials_aux_Bound.casesOn (P := P)
      (aw.mono fun i ↦ (congrArg Cost.bits (ea i)).le)
      (bw.mono fun i ↦ (congrArg Cost.bits (eb i)).le)
  refine ⟨.branch p q r,fun i ↦ (t i).join (c i),?_,(ht.add ct).add (.const 1),hw.max cw⟩
  intro i
  have k := h i
  dsimp only at k ⊢
  by_cases hi : P i
  · rw [decide_eq_true hi] at k
    rw [show c i = _ from ea ⟨i,hi⟩]
    exact .branchT k (a ⟨i,hi⟩)
  rw [decide_eq_false hi] at k
  rw [show c i = _ from eb ⟨i,hi⟩]
  exact .branchF k (b ⟨i,hi⟩)

private theorem idx (h : Prog B s (fun i ↦ .idx (n i))) : Bound B.m B.t n :=
  h.words.mono fun _ ↦ Nat.le_succ _

private theorem many {a : Steps n → Cost}
    (hn : Bound B.m B.t n)
    (ht : Bound (B.pull Sigma.fst).m (B.pull Sigma.fst).t (fun i ↦ (a i).time))
    (hw : Bound (B.pull Sigma.fst).m (B.pull Sigma.fst).w (fun i ↦ (a i).bits)) :
    let c := fun i ↦ Cost.many (fun j ↦ a ⟨i,j⟩)
    Bound B.m B.t (fun i ↦ (c i).time) ∧ Bound B.m B.w (fun i ↦ (c i).bits) := by
  obtain ⟨d,hd,t⟩ := ht
  obtain ⟨e,he,w⟩ := hw
  have sum : Bound B.m B.t (fun i ↦ ∑ j, (a ⟨i,j⟩).time) := by
    refine (hn.mul (((optimizationOverPotentials_aux_Bound.base).add (.const 2)).pow hd)).mono fun i ↦ ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin (n i) ↦ (B.t i + 2)^d (B.m i))
        (f := fun j ↦ (a ⟨i,j⟩).time) (fun j _ ↦ t ⟨i,j⟩))
  exact ⟨sum.add ((hn.add (.const 1)).pow (.const 2)),
    e,he,fun i ↦ Finset.sup_le (s := Finset.univ) (f := fun j ↦ (a ⟨i,j⟩).bits) fun j _ ↦ w ⟨i,j⟩⟩

private theorem tab {f : ∀ i, Fin (n i) → Value}
    (hn : Prog B s (fun i ↦ .idx (n i)))
    (body : Prog (B.pull Sigma.fst) (fun i : Steps n ↦ .pair (s i.1) (.idx i.2.val))
      (fun i ↦ f i.1 i.2)) : Prog B s (fun i ↦ .vec _ (f i)) := by
  obtain ⟨p,a,run,ht,hw⟩ := body
  obtain ⟨t,w⟩ := many hn.idx ht hw
  obtain ⟨q,b,count,bt,bw⟩ := hn
  exact ⟨.tab q p,_,fun i ↦ .tab (count i) (fun j ↦ run ⟨i,j⟩),(bt.add t).add (.const 1),bw.max w⟩

private theorem loop {f : Ω → ℕ → Value}
    (hn : Prog B s (fun i ↦ .idx (n i))) (init : Prog B s (fun i ↦ f i 0))
    (body : Prog (B.pull Sigma.fst) (fun i : Steps n ↦
      .pair (s i.1) (.pair (.idx i.2.val) (f i.1 i.2.val))) (fun i ↦ f i.1 (i.2.val+1))) :
    Prog B s (fun i ↦ f i (n i)) := by
  obtain ⟨p,a,run,ht,hw⟩ := body
  obtain ⟨t,w⟩ := many hn.idx ht hw
  obtain ⟨q,b,count,bt,bw⟩ := hn
  obtain ⟨r,c,start,ct,cw⟩ := init
  exact ⟨.loop q r p,_,fun i ↦ .loop (y := f i) (count i) (start i) (fun j ↦ run ⟨i,j⟩),
    (bt.add ((ct.add t).add (.const 1))).add (.const 1),bw.max (cw.max w)⟩

end optimizationOverPotentials_aux_Prog

/-! ### Substitution of the ordinary solver

The minimization program returns either a bit or a pair whose first entry
is a mask of even length. Represent each bit internally by a singleton vector
paired with the bit. Thus the length of the first field always distinguishes
these two replies, including on a ground set of size zero.

First specialize the universal execution guarantee to replies obtained from
ordinary optimization. Then induct on the minimization program to replace
each request with the program for that restriction. The induction carries
the original graph input alongside the current argument, so even a nested
request can use the graph and the center of the chains. -/

private def optimizationOverPotentials_aux_tag : Value → Value
  | .bit b => .pair (.vec 1 fun _ ↦ .bit true) (.bit b)
  | .pair a b => .pair (optimizationOverPotentials_aux_tag a) (optimizationOverPotentials_aux_tag b)
  | .vec n f => .vec n fun i ↦ optimizationOverPotentials_aux_tag (f i)
  | .idx i => .idx i
  | .rat a => .rat a

private theorem optimizationOverPotentials_aux_volume (x : Value) :
    (optimizationOverPotentials_aux_tag x).words ≤ 5*x.words ∧ (optimizationOverPotentials_aux_tag x).width = x.width := by
  induction x with
  | bit b => simp [optimizationOverPotentials_aux_tag,Value.words,Value.width]
  | pair x y i j =>
    simp only [optimizationOverPotentials_aux_tag,Value.words,Value.width,i.2,j.2,and_true]; omega
  | vec n f ih =>
    simp only [optimizationOverPotentials_aux_tag,Value.words,Value.width,fun i ↦ (ih i).2,and_true]
    have h := sum_le_sum (s := univ) fun i _ ↦ (ih i).1
    rw [← mul_sum] at h
    omega
  | idx i | rat i => simp [optimizationOverPotentials_aux_tag,Value.words,Value.width]

private abbrev optimizationOverPotentials_aux_rel := Value → Cost → Value → Prop

private def optimizationOverPotentials_aux_run (c : optimizationOverPotentials_aux_rel) : Code → optimizationOverPotentials_aux_rel
  | .prim p => fun x a y ↦ Exec silent (.prim p) x a y
  | .ask => c
  | .pair p q => fun x a y ↦ ∃ b d z w, optimizationOverPotentials_aux_run c p x b z ∧ optimizationOverPotentials_aux_run c q x d w ∧
      a = .pair b d z w ∧ y = .pair z w
  | .comp p q => fun x a y ↦ ∃ b d z, optimizationOverPotentials_aux_run c p x b z ∧ optimizationOverPotentials_aux_run c q z d y ∧ a = .join b d
  | .branch p q r => fun x a y ↦ ∃ b d v, optimizationOverPotentials_aux_run c p x b (.bit v) ∧
      (if v then optimizationOverPotentials_aux_run c q x d y else optimizationOverPotentials_aux_run c r x d y) ∧ a = .join b d
  | .tab p q => fun x a y ↦ ∃ (b : Cost) (n : ℕ) (d : Fin n → Cost) (f : Fin n → Value),
      optimizationOverPotentials_aux_run c p x b (.idx n) ∧ (∀ i, optimizationOverPotentials_aux_run c q (.pair x (.idx i.val)) (d i) (f i)) ∧
      a = .join b (.many d) ∧ y = .vec n f
  | .loop p q r => fun x a y ↦ ∃ (b d : Cost) (n : ℕ) (t : Fin n → Cost) (f : ℕ → Value),
      optimizationOverPotentials_aux_run c p x b (.idx n) ∧ optimizationOverPotentials_aux_run c q x d (f 0) ∧
      (∀ i, optimizationOverPotentials_aux_run c r (.pair x (.pair (.idx i.val) (f i.val))) (t i) (f (i.val+1))) ∧
      a = .join b (.join d (.many t)) ∧ y = f n

section
variable {c call : optimizationOverPotentials_aux_rel} {x : Value}

private theorem optimizationOverPotentials_aux_extract (sub : ∀ q, (∃ a y, call q a y) → ∃ a y, call q a y ∧ c q a y)
    (p : Code) : RunSpec.extracts (WithRequests call p) (optimizationOverPotentials_aux_run c p) := by
  induction p with
  | prim => exact fun _ _ h ↦ h
  | ask =>
    intro x post h
    obtain ⟨a,y,hc,he⟩ := sub x h.1
    exact ⟨a,y,he,h.2 _ _ hc⟩
  | pair p q i j =>
    intro x post h
    rw [WithRequests,RunSpec.pair] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    obtain ⟨b,z,hz,h⟩ := j _ _ h
    exact ⟨_,_,⟨_,_,_,_,hy,hz,rfl,rfl⟩,h⟩
  | comp p q i j =>
    intro x post h
    rw [WithRequests,RunSpec.comp] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    obtain ⟨b,z,hz,h⟩ := j _ _ h
    exact ⟨_,_,⟨_,_,_,hy,hz,rfl⟩,h⟩
  | branch p q r i j k =>
    intro x post h
    rw [WithRequests,RunSpec.branch] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    cases y with
    | bit v =>
      cases v
      · obtain ⟨b,z,hz,h⟩ := k _ _ h
        exact ⟨_,_,⟨_,_,false,hy,hz,rfl⟩,h⟩
      · obtain ⟨b,z,hz,h⟩ := j _ _ h
        exact ⟨_,_,⟨_,_,true,hy,hz,rfl⟩,h⟩
    | _ => contradiction
  | tab p q i j =>
    intro x post h
    rw [WithRequests,RunSpec.tab] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    cases y with
    | idx n =>
      obtain ⟨b,z,hz,h⟩ := RunSpec.tab_extract j (x := x) (n := n) h
      exact ⟨_,_,⟨_,_,_,_,hy,hz,rfl,rfl⟩,h⟩
    | _ => contradiction
  | loop p q r i j k =>
    intro x post h
    rw [WithRequests,RunSpec.loop] at h
    obtain ⟨a,y,hy,h⟩ := i _ _ h
    cases y with
    | idx n =>
      obtain ⟨b,z,hz,h⟩ := j _ _ h
      obtain ⟨t,f,hf,ht,hres⟩ := RunSpec.loop_extract k (init := z) (x := x) (n := n) h
      subst z
      exact ⟨_,_,⟨_,_,_,_,_,hy,hz,ht,rfl,rfl⟩,hres⟩
    | _ => contradiction

private theorem optimizationOverPotentials_aux_sizes {Z : ℕ} (req : ∀ q t y, c q t y →
    q.words ≤ t.time ∧ q.width ≤ t.bits ∧ t.seen ≤ Z)
    {p a y} (h : optimizationOverPotentials_aux_run c p x a y) :
    x.words ≤ a.time ∧ x.width ≤ a.bits ∧ a.seen ≤ Z := by
  induction p generalizing x a y with
  | prim p =>
    have e : Exec silent (.prim p) x a y := h
    have v := Seed.Euclidean.rational_sized e
    exact ⟨v.2.1,v.2.2.1,(Seed.noQueries e).2.le.trans (Nat.zero_le _)⟩
  | ask => exact req _ _ _ h
  | pair p q i j =>
    obtain ⟨_,_,_,_,hp,hq,rfl,rfl⟩ := h
    specialize i hp
    specialize j hq
    simp only [Cost.pair,Cost.join]; omega
  | comp p q i j =>
    obtain ⟨_,_,_,hp,hq,rfl⟩ := h
    specialize i hp
    specialize j hq
    simp only [Cost.join]; omega
  | branch p q r i j k =>
    obtain ⟨_,d,v,hp,hq,rfl⟩ := h
    have hd : d.seen ≤ Z := by
      split at hq
      · exact (j hq).2.2
      · exact (k hq).2.2
    specialize i hp
    simp only [Cost.join]; omega
  | tab p q i j =>
    obtain ⟨_,_,d,_,hp,hq,rfl,rfl⟩ := h
    have hd : (Cost.many d).seen ≤ Z := Finset.sup_le (s := univ) fun v _ ↦ (j (hq v)).2.2
    specialize i hp
    simp only [Cost.join]; omega
  | loop p q r i j k =>
    obtain ⟨_,_,_,d,_,hp,hq,hr,rfl,rfl⟩ := h
    have hd : (Cost.many d).seen ≤ Z := Finset.sup_le (s := univ) fun v _ ↦ (k (hr v)).2.2
    specialize i hp
    specialize j hq
    simp only [Cost.join]; omega
end

namespace optimizationOverPotentials_aux_Prog
variable {Ω : Type 1} {B : Scale Ω} {s x y : Ω → Value}

private theorem stage (h : Prog B s x) (seed : Prog B s (fun _ ↦ Seed.seed true))
    (next : ISP (make (fun i ↦ (x i).words) x Small.base) y) : Prog B s y := by
  obtain ⟨q,a,he,t,e,w⟩ := Seed.Integral.simulated next
  obtain ⟨d,k⟩ := Time.bound t
  exact (seed.pair h).comp ⟨q,a,he,((h.words.add (.const 2)).pow (.const d)).mono k,
    (((h.words.bits (B := B) |>.add h.width).add (.const 2)).pow (.const e)).mono
      fun i ↦ w i (x i).width le_rfl⟩

private theorem post (h : Prog B s x) (seed : Prog B s (fun _ ↦ Seed.seed true))
    (next : SP (make (fun i ↦ (x i).words) x Small.base) y) : Prog B s y :=
  h.stage seed (next.integer (fun _ ↦ rfl))

private theorem source (hw : Bound B.m B.t (fun i ↦ ((x i).pair (y i)).words))
    (hb : Bound B.m B.w (fun i ↦ ((x i).pair (y i)).width)) :
    Prog B (fun i ↦ .pair (x i) (y i)) (fun i ↦ .pair (x i) (y i)) :=
  act hw hb (Act.arg _ rfl)

end optimizationOverPotentials_aux_Prog

private def optimizationOverPotentials_aux_strip (op : Prim) (x : Value) :=
  match op with
  | .not | .and | .or => x
  | _ => optimizationOverPotentials_aux_tag x

private def optimizationOverPotentials_aux_wrap (op : Prim) (x : Value) :=
  match op with
  | .not | .and | .or | .lt | .eq | .leQ => x
  | _ => optimizationOverPotentials_aux_tag x

private theorem optimizationOverPotentials_aux_eval {op : Prim} {x y : Value} (h : op.eval x = some y) :
    (LiteralLift.liftOp op).eval (optimizationOverPotentials_aux_strip op x) = some (optimizationOverPotentials_aux_wrap op y) := by
  cases op <;> cases x <;> simp only [Prim.eval] at h <;> try contradiction
  all_goals first
    | (obtain rfl := Option.some.inj h; rfl)
    | (rename_i a b; cases a <;> cases b <;> simp only at h <;> try contradiction)
  all_goals try (obtain rfl := Option.some.inj h; rfl)
  all_goals split at h <;> try contradiction
  all_goals rename_i hi; obtain rfl := Option.some.inj h
  all_goals simp [LiteralLift.liftOp,optimizationOverPotentials_aux_strip,optimizationOverPotentials_aux_wrap,
    optimizationOverPotentials_aux_tag,WithLiterals.Prim.eval,hi]

private theorem optimizationOverPotentials_aux_bit_program {Ω : Type*} {E : Env Ω} {b : Ω → Bool}
    (h : SP E (fun i ↦ .bit (b i))) : SP E (fun i ↦ optimizationOverPotentials_aux_tag (.bit (b i))) :=
  ((Run.one E).vec (x := fun _ _ ↦ .bit true) fun D _ _ ↦ Run.yes D).both h

private theorem optimizationOverPotentials_aux_primitive {Ω : Type 1} {E : Env Ω} {p : Prim} {x y : Ω → Value}
    (hx : SP E (fun i ↦ optimizationOverPotentials_aux_tag (x i))) (he : ∀ i, p.eval (x i) = some (y i)) :
    SP E (fun i ↦ optimizationOverPotentials_aux_tag (y i)) := by
  have before : SP E (fun i ↦ optimizationOverPotentials_aux_strip p (x i)) := by
    cases p <;> try exact hx
    · have h (i) : ∃ b, x i = .bit b := by
        have hi := he i
        cases h : x i <;> rw [h] at hi <;> first | exact ⟨_,rfl⟩ | contradiction
      choose b hb using h
      simp only [hb,optimizationOverPotentials_aux_strip,optimizationOverPotentials_aux_tag] at hx ⊢
      exact hx.snd
    all_goals
      have h (i) : ∃ b d, x i = .pair (.bit b) (.bit d) := by
        have hi := he i
        cases h : x i <;> rw [h] at hi <;> try contradiction
        rename_i a b
        cases a <;> cases b <;> first | exact ⟨_,_,rfl⟩ | contradiction
      choose b d hb using h
      simp only [hb,optimizationOverPotentials_aux_strip,optimizationOverPotentials_aux_tag] at hx ⊢
      exact hx.fst.snd.both hx.snd.snd
  have out := before.inst (LiteralLift.liftOp p) (fun i ↦ optimizationOverPotentials_aux_eval (he i))
  cases p <;> try exact out
  all_goals
    have h (i) : ∃ b, y i = .bit b := by
      have hi := he i
      revert hi
      generalize x i = z
      cases z <;> intro hi <;> simp only [Prim.eval] at hi <;> try contradiction
      first
        | exact ⟨_,(Option.some.inj hi).symm⟩
        | rename_i a b; cases a <;> cases b <;> first | exact ⟨_,(Option.some.inj hi).symm⟩ | contradiction
    choose b hb using h
    simp only [hb,optimizationOverPotentials_aux_wrap] at out ⊢
    exact optimizationOverPotentials_aux_bit_program out

private def optimizationOverPotentials_aux_fit {Ω : Type 1} (B : Scale Ω) (t : Ω → Cost) :=
  Bound B.m B.t (fun i ↦ (t i).time) ∧ Bound B.m B.w (fun i ↦ (t i).bits)

namespace optimizationOverPotentials_aux_fit
variable {Ω Δ : Type 1} {B : Scale Ω} {t a b : Ω → Cost}

private theorem pull (h : optimizationOverPotentials_aux_fit B t) (f : Δ → Ω) : optimizationOverPotentials_aux_fit (B.pull f) (fun i ↦ t (f i)) :=
  ⟨h.1.pull f,h.2.pull f⟩

private theorem left (h : optimizationOverPotentials_aux_fit B (fun i ↦ (a i).join (b i))) : optimizationOverPotentials_aux_fit B a :=
  ⟨h.1.mono fun _ ↦ (Nat.le_add_right ..).trans (Nat.le_succ _),
    h.2.mono fun _ ↦ le_max_left ..⟩

private theorem right (h : optimizationOverPotentials_aux_fit B (fun i ↦ (a i).join (b i))) : optimizationOverPotentials_aux_fit B b :=
  ⟨h.1.mono fun _ ↦ (Nat.le_add_left ..).trans (Nat.le_succ _),
    h.2.mono fun _ ↦ le_max_right ..⟩

private theorem steps {n : Ω → ℕ} {d : ∀ i, Fin (n i) → Cost}
    (h : optimizationOverPotentials_aux_fit B (fun i ↦ Cost.many (d i))) :
    optimizationOverPotentials_aux_fit (B.pull Sigma.fst) (fun i : Steps n ↦ d i.1 i.2) :=
  ⟨(h.1.pull Sigma.fst).mono fun i ↦ (Cost.many_le (a := d i.1) i.2).1,
    (h.2.pull Sigma.fst).mono fun i ↦ (Cost.many_le (a := d i.1) i.2).2.2⟩
end optimizationOverPotentials_aux_fit

section
variable {Ω Δ : Type 1} {B : Scale Ω} {s : Ω → Value} {c : Ω → optimizationOverPotentials_aux_rel}

private def optimizationOverPotentials_aux_service (B : Scale Ω) (s : Ω → Value) (c : Ω → optimizationOverPotentials_aux_rel) :=
  ∀ (Δ : Type 1) (f : Δ → Ω) (z x y : Δ → Value) (a : Δ → Cost),
    Prog (B.pull f) z (fun i ↦ s (f i)) → Prog (B.pull f) z (fun i ↦ optimizationOverPotentials_aux_tag (x i)) →
    (∀ i, c (f i) (x i) (a i) (y i)) → Prog (B.pull f) z (fun i ↦ optimizationOverPotentials_aux_tag (y i))

set_option maxHeartbeats 1800000 in
private theorem optimizationOverPotentials_aux_simulate (seed : Prog B s (fun _ ↦ Seed.seed true))
    (serve : optimizationOverPotentials_aux_service B s c)
    {Z : Ω → ℕ} (req : ∀ i q t y, c i q t y → q.words ≤ t.time ∧ q.width ≤ t.bits ∧ t.seen ≤ Z i)
    (p : Code) {f : Δ → Ω} {z x y : Δ → Value} {a : Δ → Cost}
    (src : Prog (B.pull f) z z) (base : Prog (B.pull f) z (fun i ↦ s (f i)))
    (hx : Prog (B.pull f) z (fun i ↦ optimizationOverPotentials_aux_tag (x i)))
    (he : ∀ i, optimizationOverPotentials_aux_run (c (f i)) p (x i) (a i) (y i)) (ha : optimizationOverPotentials_aux_fit (B.pull f) a) :
    Prog (B.pull f) z (fun i ↦ optimizationOverPotentials_aux_tag (y i)) := by
  induction p generalizing Δ with
  | prim op =>
    refine hx.post (base.comp (seed.pull f)) (optimizationOverPotentials_aux_primitive (p := op) (Run.arg _) fun i ↦ ?_)
    have hi : Exec silent (.prim op) (x i) (a i) (y i) := he i
    generalize a i = t at hi
    cases hi with | prim h => exact h
  | ask => exact serve _ f z x y a base hx he
  | pair p q ih jh =>
    simp only [optimizationOverPotentials_aux_run] at he
    choose b d v w hp hq ht hy using he
    have h : optimizationOverPotentials_aux_fit (B.pull f) (fun i ↦ (b i).join (d i)) :=
      ⟨ha.1.mono fun i ↦ by rw [ht]; exact Nat.le_add_right ..,
        ha.2.mono fun i ↦ by rw [ht]; exact le_max_left ..⟩
    exact ((ih src base hx hp h.left).pair (jh src base hx hq h.right)).congr
      fun i ↦ by rw [hy]; rfl
  | comp p q ih jh =>
    simp only [optimizationOverPotentials_aux_run] at he
    choose b d v hp hq ht using he
    rw [funext ht] at ha
    exact jh src base (ih src base hx hp ha.left) hq ha.right
  | branch p q r ih jh kh =>
    simp only [optimizationOverPotentials_aux_run] at he
    choose b d v hp hq ht using he
    rw [funext ht] at ha
    have test : Prog (B.pull f) z (fun i ↦ .pair (.vec 1 fun _ ↦ .bit true) (.bit (v i))) :=
      ih src base hx hp ha.left
    let P := fun i ↦ v i = true
    have hh : Prog (B.pull f) z (fun i ↦ .bit (decide (P i))) :=
      test.snd.congr fun i ↦ by simp [P]
    apply hh.branch
    · let l := (Subtype.val : Subtype P → Δ)
      exact jh (f := f ∘ l) (src.pull l) (base.pull l) (hx.pull l)
        (fun i ↦ by have h := hq i.val; rw [ite_eq_left i.property] at h; exact h) (ha.right.pull l)
    · let l := (Subtype.val : {i // ¬P i} → Δ)
      exact kh (f := f ∘ l) (src.pull l) (base.pull l) (hx.pull l)
        (fun i ↦ by have h := hq i.val; rw [ite_eq_right i.property] at h; exact h) (ha.right.pull l)
  | tab p q ih jh =>
    simp only [optimizationOverPotentials_aux_run] at he
    choose b n d v hp hq ht hy using he
    rw [funext ht] at ha
    have hn : Prog (B.pull f) z (fun i ↦ .idx (n i)) := ih src base hx hp ha.left
    let l := (Sigma.fst : Steps n → Δ)
    have arg : Prog ((B.pull f).pull l) (fun i ↦ .pair (z i.1) (.idx i.2.val))
        (fun i ↦ .pair (z i.1) (.idx i.2.val)) :=
      optimizationOverPotentials_aux_Prog.source (((src.words.pull l).add ((hn.idx.pull l).mono fun i ↦ i.2.isLt)).add
        (.const 1)) ((src.width.pull l).max (.const 0))
    refine (hn.tab (f := fun i j ↦ optimizationOverPotentials_aux_tag (v i j)) ?_).congr fun i ↦ by rw [hy]; rfl
    exact jh (f := f ∘ l) (x := fun i ↦ .pair (x i.1) (.idx i.2.val)) arg (arg.fst.comp (base.pull l))
      ((arg.fst.comp (hx.pull l)).pair arg.snd) (fun i ↦ hq i.1 i.2) ha.right.steps
  | loop p q r ih jh kh =>
    simp only [optimizationOverPotentials_aux_run] at he
    choose b d n t v hp hq hr ht hy using he
    rw [funext ht] at ha
    have hn : Prog (B.pull f) z (fun i ↦ .idx (n i)) := ih src base hx hp ha.left
    have init := jh src base hx hq ha.right.left
    let l := (Sigma.fst : Steps n → Δ)
    let state := fun i : Steps n ↦ optimizationOverPotentials_aux_tag (v i.1 i.2.val)
    have mem (i : Steps n) : (state i).words ≤ 5*(t i.1 i.2).time ∧
        (state i).width ≤ (t i.1 i.2).bits := by
      have sz := optimizationOverPotentials_aux_sizes (req (f i.1)) (hr i.1 i.2)
      have h := optimizationOverPotentials_aux_volume (v i.1 i.2.val)
      simp only [Value.words,Value.width] at sz
      unfold state
      omega
    have hh := ha.right.right.steps
    have arg : Prog ((B.pull f).pull l)
        (fun i ↦ .pair (z i.1) (.pair (.idx i.2.val) (state i)))
        (fun i ↦ .pair (z i.1) (.pair (.idx i.2.val) (state i))) :=
      optimizationOverPotentials_aux_Prog.source (((src.words.pull l).add ((((hn.idx.pull l).mono fun i ↦ i.2.isLt).add
        (((optimizationOverPotentials_aux_Bound.const 5).mul hh.1).mono fun i ↦ (mem i).1)).add (.const 1))).add (.const 1))
        ((src.width.pull l).max ((optimizationOverPotentials_aux_Bound.const 0).max (hh.2.mono fun i ↦ (mem i).2)))
    refine (hn.loop (f := fun i j ↦ optimizationOverPotentials_aux_tag (v i j)) init ?_).congr fun i ↦ by rw [hy]
    exact kh (f := f ∘ l) (x := fun i ↦ .pair (x i.1) (.pair (.idx i.2.val) (v i.1 i.2.val))) arg (arg.fst.comp (base.pull l))
      ((arg.fst.comp (hx.pull l)).pair arg.snd) (fun i ↦ hr i.1 i.2) hh
end

/-! ### Constructing the explicit tables -/

section
variable {Ω : Type 1} {E : Env Ω} {n e k r m : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)]
  [∀ u, Fintype (G u)] {g : ∀ u, Fin (Fintype.card (G u)) ≃ G u} {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}
  {x : ∀ u, Vec ℤ (n u)} {a : ∀ u, Fin (n u)}

private theorem optimizationOverPotentials_aux_prev {i : Ω → Fin 3} (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .idx (i u - 1).val) := by
  refine ((hi.eq (Run.zero E)).ite (Run.const E 2) (hi.sub (Run.one E))).congr fun u ↦ ?_
  generalize i u = j
  fin_cases j <;> rfl

private theorem optimizationOverPotentials_aux_trace_prog {v : ∀ u, Fin 3 → Fin (n u)} {l : Ω → Fin 3 → ℕ}
    (hx : SP E (fun u ↦ .heights (x u)))
    (hv : SP E (fun u ↦ .vec 3 fun i ↦ .idx (v u i).val))
    (hl : SP E (fun u ↦ .vec 3 fun i ↦ .idx (l u i))) :
    SP E (fun u ↦ .heights (optimizationOverPotentials_aux_trace (v u) (x u) (l u))) := by
  refine (Run.const E 3).vector fun _ b hi ↦ ?_
  have prev := optimizationOverPotentials_aux_prev hi
  have hh := ((hx.pull b).entry ((hv.pull b).get prev)).addQ ((hl.pull b).get prev).castQ
  have hk := ((hx.pull b).entry ((hv.pull b).get hi)).addQ ((hl.pull b).get hi).castQ
  exact (hh.subQ hk).congr fun i ↦ by simp [optimizationOverPotentials_aux_trace]

private def optimizationOverPotentials_aux_tuple {r : ℕ} (t : optimizationOverPotentials_aux_tri r) :=
  Value.pair (.idx t.1.val) (.pair (.idx t.2.1.val) (.idx t.2.2.val))

private theorem optimizationOverPotentials_aux_length_prog {t : ∀ u, optimizationOverPotentials_aux_tri (r u)}
    (ht : SP E (fun u ↦ optimizationOverPotentials_aux_tuple (t u))) :
    SP E (fun u ↦ .vec 3 fun i ↦ .idx (optimizationOverPotentials_aux_lengths (t u) i)) := by
  refine (Run.const E 3).vec fun D l hi ↦ ?_
  have h := (hi.eq (Run.one D)).iteIdx (ht.snd.fst.pull l) (ht.snd.snd.pull l)
  exact (hi.eq (Run.zero D)).iteIdx (ht.fst.pull l) h

omit [∀ u, AddCommGroup (G u)] in
private theorem optimizationOverPotentials_aux_option_prog {T : ∀ u, Ports.Table (G u)} {q : Ω → Triple}
    {c : ∀ u, IP.Fractions (T u).size}
    (hc : ∀ u i, (c u).val i = ((T u).row i).c)
    (ht : SP E (fun u ↦ menu (g u) (T u) (c u)))
    (hq : SP E (fun u ↦ .heights (q u))) :
    SP E (fun u ↦ .pair (.groupIndex (g u) (optimizationOverPotentials_aux_free (T u) (q u)).h)
      (.ofList (Tables.optionInput (g u)) ((List.finRange (T u).size).map
        (optimizationOverPotentials_aux_option (T u) (q u))))) := by
  have prices : SP E (fun u ↦ .rats fun i ↦ ((T u).row i).c) :=
    ht.snd.fractionValues.congr fun u ↦ congrArg Value.rats (funext (hc u))
  have eq : SP E (fun u ↦ .vec (T u).size fun i ↦ .bit (decide (((T u).row i).q = q u))) :=
    ht.fst.len.vec fun _ l hi ↦ ((ht.fst.pull l).get hi).fst.heightsEq (hq.pull l)
  let b := fun u ↦ pick (optimizationOverPotentials_aux_exists (T u) (q u))
  have hi : SP E (fun u ↦ .idx (b u).val) := by
    refine ht.fst.len.selectIndex (R := fun u ↦ optimizationOverPotentials_aux_best (T u) (q u))
      (fun u ↦ optimizationOverPotentials_aux_exists _ _) fun D l hi ↦ ?_
    have a := (eq.pull l).get hi
    have d := (prices.pull l).entry hi
    refine ((eq.len.pull l).all (R := fun u j ↦ ((T u.1).row j).q = q u.1 →
      ((T u.1).row u.2).q = q u.1 ∧ ((T u.1).row u.2).c ≤ ((T u.1).row j).c) ?_).iff
      fun _ ↦ Iff.rfl
    intro F t hj
    exact ((eq.pull (t.trans l)).get hj).imp ((a.pull t).conj
      ((d.pull t).leQ ((prices.pull (t.trans l)).entry hj)))
  have free := (ht.fst.get (i := b) hi).snd
  have val := prices.entry (j := b) hi
  refine free.both (ht.fst.len.finRange.listMap (B := fun u ↦ G u × ℚ)
    (f := fun u ↦ optimizationOverPotentials_aux_option (T u) (q u)) (d := fun u ↦ Tables.optionInput (g u)) ?_)
  intro D l hj
  let j := fun u : Steps (fun u ↦ (List.finRange (T u).size).length) ↦
    (List.finRange (T u.1).size).get u.2
  have hit := (eq.pull l).get (i := j) hj
  have cost := ((prices.pull l).entry (j := j) hj).subQ (val.pull l)
  have offer := ((ht.fst.pull l).get (i := j) hj).snd.both cost
  refine (hit.ite offer ((free.pull l).both (Run.zeroQ D))).congr fun u ↦ ?_
  simp only [Tables.optionInput,optimizationOverPotentials_aux_option,optimizationOverPotentials_aux_free,b,j]
  split <;> rfl

omit [∀ u, AddCommGroup (G u)] in
private theorem optimizationOverPotentials_aux_table_prog {j : ∀ u, Fin (k u)}
    (ht : SP E (fun u ↦ (P u).tableInput (g u) (j u)))
    (hr : SP E (fun u ↦ .idx (r u))) (hx : SP E (fun u ↦ .heights (x u))) :
    SP E (fun u ↦ Tables.tableInput (g u) (optimizationOverPotentials_aux_table (P u) (x u) (r u) (j u))) := by
  have hl := (Run.const E 2).mul hr
  have hm := (hl.add (Run.one E)).finRange
  have triples : SP E (fun u ↦ .list optimizationOverPotentials_aux_tuple (optimizationOverPotentials_aux_triples (r u))) :=
    hm.product (hm.product hm)
  unfold Tables.tableInput
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine (Run.const E 3).vec fun D l hi ↦ ?_
    have hv := (ht.fst.pull l).get hi
    refine (hl.finRange.pull l).listMap (E := D) (B := fun u ↦ Fin (2*r u.1*n u.1))
      (d := fun _ i ↦ .idx i.val)
      (f := fun u i ↦ pack i ((P u.1).terminals (j u.1) u.2)) ?_
    exact fun _ t ha ↦ (hx.len.pull (t.trans l)).packIndex ha (hv.pull t)
  · refine triples.listMap (B := fun u ↦ Tables.Row (G u) ℚ 3)
      (d := fun u ↦ Tables.rowInput (g u))
      (f := fun u ↦ optimizationOverPotentials_aux_row ((P u).table (j u)) ((P u).terminals (j u)) (x u)) ?_
    intro _ l h
    have lengths := optimizationOverPotentials_aux_length_prog h
    have q := optimizationOverPotentials_aux_trace_prog (hx.pull l) (ht.fst.pull l) lengths
    exact lengths.both (optimizationOverPotentials_aux_option_prog (fun u ↦ (P u.1).displayed (j u.1)) (ht.snd.pull l) q)

private theorem optimizationOverPotentials_aux_inc_prog {f : ∀ u, Fin (e u) → Fin (n u)}
    (hg : SP E (fun u ↦ .group (g u)))
    (hw : SP E (fun u ↦ .labels (g u) (P u).D.gain))
    (hf : SP E (fun u ↦ .vec (e u) fun i ↦ .idx (f u i).val))
    (hv : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .element (g u) (optimizationOverPotentials_aux_inc (P u) (f u) (a u))) := by
  let X := fun u ↦ univ.filter fun i ↦ f u i = a u
  have hm : SP E (fun u ↦ .mask (X u)) := by
    refine hf.len.mask fun _ l hi ↦ ?_
    exact (((hf.pull l).get hi).eqFin (hv.pull l)).iff fun i ↦ by simp [X]
  exact (hg.labelSum hw hm).congr fun u ↦ by simp [optimizationOverPotentials_aux_inc,X,sum_filter]

private theorem optimizationOverPotentials_aux_prepare (hs : ∀ u, E.oracle u = silent)
    (hp : SP E (fun u ↦ (P u).input (g u))) (hx : SP E (fun u ↦ .heights (x u)))
    (hr : SP E (fun u ↦ .idx (r u))) :
    ISP E (fun u ↦ Tables.input (g u) (optimizationOverPotentials_aux_weight (P u) (r u)) (optimizationOverPotentials_aux_offset (P u) (x u))
      (P u).target (optimizationOverPotentials_aux_table (P u) (x u) (r u))) := by
  let L := fun u ↦ (⟨_,G u,inferInstance,g u,(P u).D.gain,(P u).target⟩ : Labelling.{0} (e u))
  have h : SP E (fun u ↦ (L u).input) := hp.snd.fst
  have hg : SP E (fun u ↦ .group (g u)) := h.labellingGroup
  have arcs := hp.snd.snd.fst.fst
  have diff : SP E (fun u ↦ .heights (optimizationOverPotentials_aux_diff (P u) (x u))) := by
    refine arcs.len.vector fun _ l hi ↦ ?_
    have ends := (arcs.pull l).get hi
    exact (((hx.pull l).entry ends.snd).subQ ((hx.pull l).entry ends.fst)).congr
      fun u ↦ by simp [optimizationOverPotentials_aux_diff]
  have hlen := (Run.const E 2).mul hr
  have weights : SP E (fun u ↦ .labels (g u) (optimizationOverPotentials_aux_weight (P u) (r u))) := by
    refine (hlen.mul hx.len).vec fun D l hi ↦ ?_
    have hv := (hx.len.pull l).unpackVertex (hlen.pull l) hi
    have arr := arcs.pull l
    exact (hg.pull l).groupSub
      (optimizationOverPotentials_aux_inc_prog (E := D) (P := fun u ↦ P u.1) (hg.pull l) (hp.snd.fst.snd.fst.pull l)
        (arr.len.vec fun _ t ha ↦ ((arr.pull t).get ha).snd) hv)
      (optimizationOverPotentials_aux_inc_prog (E := D) (P := fun u ↦ P u.1) (hg.pull l) (hp.snd.fst.snd.fst.pull l)
        (arr.len.vec fun _ t ha ↦ ((arr.pull t).get ha).fst) hv)
  have tables := hp.snd.snd.snd
  have out : SP E (fun u ↦ .vec (k u) fun j ↦ Tables.tableInput (g u)
      (optimizationOverPotentials_aux_table (P u) (x u) (r u) j)) :=
    tables.len.vec fun _ l hi ↦ optimizationOverPotentials_aux_table_prog ((tables.pull l).get hi) (hr.pull l) (hx.pull l)
  exact ((h.fst.both weights).integer hs).pair (((h.evaluateZ diff hs).pair
    (h.snd.snd.integer hs)).pair (out.integer hs))
end

/-! ### The anchor and the masks -/

def withoutAnchor (a : Fin n) (x : Vec ℤ n) :=
  Value.integerVector ((List.ofFn x).eraseIdx a.val).get

private theorem optimizationOverPotentials_aux_trim_length (a : Fin n) (x : Vec ℤ n) :
    ((List.ofFn x).eraseIdx a.val).length = n-1 := by
  simp [List.length_eraseIdx_of_lt,a.isLt]

section
variable {Ω : Type 1} {E : Env Ω} {n r : Ω → ℕ} {x y : ∀ u, Vec ℤ (n u)}
  {a : ∀ u, Fin (n u)} {S : ∀ u, optimizationOverPotentials_aux_sets (n u) (r u)}

private theorem optimizationOverPotentials_aux_trim_prog (ha : SP E (fun i ↦ .idx (a i).val))
    (hx : SP E (fun i ↦ .heights (x i))) :
    SP E (fun i ↦ withoutAnchor (a i) (x i)) := by
  let len := fun i ↦ ((List.ofFn (x i)).eraseIdx (a i).val).length
  have hlen : SP E (fun i ↦ .idx (len i)) :=
    (hx.len.sub (Run.one E)).congr fun i ↦ by rw [show len i = _ from optimizationOverPotentials_aux_trim_length _ _]
  let j := fun i : Steps len ↦ (⟨if i.2.val < (a i.1).val then i.2.val else i.2.val + 1,by
    have h := i.2.isLt
    have he : len i.1 = n i.1 - 1 := optimizationOverPotentials_aux_trim_length _ _
    split <;> omega⟩ : Fin (n i.1))
  refine hlen.vector fun D l hi ↦ ?_
  have h := (hi.lt (ha.pull l)).iteIdx hi (hi.add (Run.one D))
  refine ((hx.pull l).entry (j := j) h).congr fun i ↦ ?_
  simp only [List.get_eq_getElem,List.getElem_eraseIdx,j]
  split <;> simp

theorem restoreAnchor (hn : SP E (fun i ↦ .idx (n i)))
    (ha : SP E (fun i ↦ .idx (a i).val)) (hx : SP E (fun i ↦ withoutAnchor (a i) (x i)))
    (hz : ∀ i, x i (a i) = 0) : SP E (fun i ↦ .heights (x i)) := by
  refine hn.vector fun D l hi ↦ ?_
  refine (hi.eqFin (ha.pull l)).branchOn ?_ ?_
  · intro F _
    exact (Run.zeroQ F).congr fun i ↦ by rw [i.2,hz]; simp
  · intro F t
    let C := fun i : Steps n ↦ ¬ i.2 = a i.1
    let j := fun i : Subtype C ↦
      (⟨if i.1.2.val < (a i.1.1).val then i.1.2.val else i.1.2.val-1,by
        rw [optimizationOverPotentials_aux_trim_length]
        have h : i.1.2 ≠ a i.1.1 := i.2
        split <;> omega⟩ : Fin ((List.ofFn (x i.1.1)).eraseIdx (a i.1.1).val).length)
    have h := hi.pull t
    have hj := (h.lt (ha.pull (t.trans l))).iteIdx h (h.sub (Run.one F))
    refine ((hx.pull (t.trans l)).entry (j := j) hj).congr fun i ↦ ?_
    have hne : i.1.2 ≠ a i.1.1 := i.2
    simp only [List.get_eq_getElem,List.getElem_eraseIdx,j]
    split_ifs <;> try omega
    all_goals simp only [List.getElem_ofFn]
    congr 3
    apply Fin.ext
    simp only
    omega

private theorem optimizationOverPotentials_aux_column {n : ℕ} {v : Fin n} {r : ℕ} {i : Fin (2*r*n)} :
    i ∈ (optimizationOverPotentials_aux_chain r v).toFinset ↔ (finProdFinEquiv.symm i).2 = v := by
  simp only [optimizationOverPotentials_aux_chain,List.mem_toFinset,List.mem_map,List.mem_finRange,true_and,pack,
    ← Equiv.eq_symm_apply]
  simp [eq_comm]

private theorem optimizationOverPotentials_aux_read_prog (hx : SP E (fun i ↦ .heights (x i)))
    (hr : SP E (fun i ↦ .idx (r i))) (hs : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .heights (optimizationOverPotentials_aux_read (x i) (S i))) := by
  refine hx.len.vector fun D l hv ↦ ?_
  have height := ((Run.const E 2).mul hr).pull l
  have hm : SP D (fun u ↦ .mask (optimizationOverPotentials_aux_chain (r u.1) u.2).toFinset) := by
    refine (height.mul (hx.len.pull l)).mask fun _ t hi ↦ ?_
    exact (((hx.len.pull (t.trans l)).unpackVertex (height.pull t) hi).eqFin (hv.pull t)).iff
      fun _ ↦ optimizationOverPotentials_aux_column.symm
  have h := ((hs.pull l).inter hm).card
  exact ((((hx.pull l).entry hv).subQ (hr.castQ.pull l)).addQ h.castQ).congr fun i ↦ by
    simp [optimizationOverPotentials_aux_read,optimizationOverPotentials_aux_count]

private theorem optimizationOverPotentials_aux_write_prog (hx : SP E (fun i ↦ .heights (x i)))
    (hr : SP E (fun i ↦ .idx (r i))) (hy : SP E (fun i ↦ .heights (y i))) :
    SP E (fun i ↦ .mask (optimizationOverPotentials_aux_write (r i) (x i) (y i))) := by
  have height := (Run.const E 2).mul hr
  refine (height.mul hx.len).mask fun D l hi ↦ ?_
  have hv := (hx.len.pull l).unpackVertex (height.pull l) hi
  let R := fun (i : Steps (fun u ↦ 2*r u*n u)) (j : Fin (2*r i.1)) ↦
    pack j (finProdFinEquiv.symm i.2).2 = i.2
  have h (i) : ∃ j, R i j := ⟨_,finProdFinEquiv.apply_symm_apply _⟩
  have hlev := (height.pull l).selectIndex (R := R) h fun _ t hj ↦
    ((hx.len.pull (t.trans l)).packIndex hj (hv.pull t)).eqFin (hi.pull t)
  have hh := (((hx.pull l).entry hv).subQ (hr.castQ.pull l)).addQ hlev.castQ
  refine (hh.ltQ ((hy.pull l).entry hv)).iff fun i ↦ ?_
  have he : pick (h i) = (finProdFinEquiv.symm i.2).1 :=
    congrArg Prod.fst ((Equiv.eq_symm_apply _).mpr (pick_spec (h i)))
  simp only [optimizationOverPotentials_aux_write,mem_filter,mem_univ,true_and,he]
  norm_cast

private theorem optimizationOverPotentials_aux_tag_mask (hs : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ optimizationOverPotentials_aux_tag (.mask (S i))) := by
  simp only [Value.mask,optimizationOverPotentials_aux_tag]
  exact hs.len.vec fun _ l hi ↦ optimizationOverPotentials_aux_bit_program ((hs.pull l).get hi)

private theorem optimizationOverPotentials_aux_untag_mask (hs : SP E (fun i ↦ optimizationOverPotentials_aux_tag (.mask (S i)))) :
    SP E (fun i ↦ .mask (S i)) := by
  simp only [Value.mask,optimizationOverPotentials_aux_tag] at hs
  exact hs.len.vec fun _ l hi ↦ ((hs.pull l).get hi).snd
end

section
variable {Ω : Type 1} {E : Env Ω} {n r : Ω → ℕ} {x : ∀ u, Vec ℤ (n u)}
  {S T : ∀ u, optimizationOverPotentials_aux_sets (n u) (r u)} {v : ∀ u, Fin (n u)}

private theorem optimizationOverPotentials_aux_limit_prog (lower : Bool) (hx : SP E (fun i ↦ .heights (x i)))
    (hr : SP E (fun i ↦ .idx (r i))) (hs : SP E (fun i ↦ .mask (S i)))
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .heights (optimizationOverPotentials_aux_limit (x i) (S i) (v i) lower)) := by
  have size := (Run.const E 2).mul hr
  have val := hx.entry hv
  have base : SP E (fun i ↦ .rat ((x i (v i) + (if lower then -(r i : ℤ) else ↑(r i)) : ℤ) : ℚ)) := by
    cases lower
    · exact (val.addQ hr.castQ).congr fun i ↦ by simp
    · exact (val.subQ hr.castQ).congr fun i ↦ by simp [sub_eq_add_neg]
  have inc : SP E (fun _ ↦ .rat ((if lower then 1 else 0 : ℤ) : ℚ)) := by
    cases lower
    · exact (Run.zeroQ E).congr fun _ ↦ by simp
    · exact (Run.oneQ E).congr fun _ ↦ by simp
  refine (size.add (Run.one E)).vector fun D l hi ↦ ?_
  refine (hi.lt (size.pull l)).branchOn ?_ ?_
  · intro F t
    let j := fun i : {i : Steps (fun u ↦ 2*r u+1) // i.2.val < 2*r i.1} ↦
      (⟨i.1.2.val,i.2⟩ : Fin (2*r i.1.1))
    have p := t.trans l
    have idx := (hx.len.pull p).packIndex (i := j) (hi.pull t) (hv.pull p)
    have hit := (hs.pull p).mem idx
    have alt := (((val.subQ hr.castQ).pull p).addQ (hi.castQ.pull t)).addQ (inc.pull p)
    refine (hit.ite alt (base.pull p)).congr fun i ↦ ?_
    simp only [optimizationOverPotentials_aux_limit,dite_eq_left i.property,j]
    split <;> simp
  · intro F t
    exact (base.pull (t.trans l)).congr fun i ↦ by rw [optimizationOverPotentials_aux_limit,dite_eq_right i.property]

private theorem optimizationOverPotentials_aux_bounds_prog (hx : SP E (fun i ↦ .heights (x i)))
    (hr : SP E (fun i ↦ .idx (r i))) (hs : SP E (fun i ↦ .mask (S i)))
    (ht : SP E (fun i ↦ .mask (T i))) :
    SP E (fun i ↦ (optimizationOverPotentials_aux_bounds (x i) (S i) (T i)).input) := by
  unfold Bounds.input
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
    (hx.len.vec fun D l hv ↦ ?_) (hx.len.vec fun D l hv ↦ ?_)
  · exact (Run.yes D).both ((optimizationOverPotentials_aux_limit_prog true (hx.pull l) (hr.pull l) (hs.pull l) hv).supInt
      fun _ ↦ univ_nonempty)
  · exact (Run.yes D).both ((optimizationOverPotentials_aux_limit_prog false (hx.pull l) (hr.pull l) (ht.pull l) hv).infInt
      fun _ ↦ univ_nonempty)

private theorem optimizationOverPotentials_aux_any_prog (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ (optimizationOverPotentials_aux_any (n i)).input) := by
  have h : SP E (fun i ↦ .ends fun _ : Fin (n i) ↦ none) :=
    hn.vec fun D _ _ ↦ (Run.no D).both ((Run.zeroQ D).congr fun _ ↦ by simp)
  exact h.both h

private theorem optimizationOverPotentials_aux_price {c : Ω → IP.Fractions 1} (h : SP E (fun i ↦ priceReply (c i))) :
    SP E (fun i ↦ .rat ((c i).val 0)) := by
  have b : SP E (fun i ↦ .pair (.bit (decide ((c i).val = 0)))
      (if (c i).val = 0 then .bit false else .fractions (c i))) :=
    h.congr fun i ↦ by unfold priceReply; split <;> simp_all only [decide_true,decide_false]
  refine b.fst.branchOn ?_ ?_
  · intro D _
    exact (Run.zeroQ D).congr fun i ↦ by rw [i.2]; rfl
  · intro D l
    have v : SP D (fun i ↦ .fractions (c i.1)) :=
      (b.snd.pull l).congr fun i ↦ ite_eq_right i.2
    exact v.fractionValues.entry (j := fun _ ↦ 0) (Run.zero D)
end

/-! ### Uniform subroutines on numbered instances -/

private structure optimizationOverPotentials_aux_Instance where
  G : Type
  add : AddCommGroup G
  fin : Fintype G
  g : Fin (Fintype.card G) ≃ G
  n : ℕ
  e : ℕ
  k : ℕ
  P : TableGraph G n e k
  a : Fin n
  valid : GraphProblem P (.inr a)

attribute [local instance] optimizationOverPotentials_aux_Instance.add optimizationOverPotentials_aux_Instance.fin
local notation "Job" => optimizationOverPotentials_aux_Instance

namespace optimizationOverPotentials_aux_Instance
private def orderSize (I : Job) := Fintype.card I.G
private def r (I : Job) := I.orderSize - 1
private def raw (I : Job) := Value.pair (I.P.input I.g) (.idx I.a.val)
private def ordinary (I : Job) (B : Bounds (Fin I.n)) :=
  potentialInput I.g I.P (fun _ ↦ optimizationOverPotentials_aux_any 3) I.a B
private def reply (I : Job) (B : Bounds (Fin I.n)) :=
  OrdinaryReply I.g I.P (.inr I.a) B (fun _ ↦ optimizationOverPotentials_aux_any 3)

private def domain (I : Job) (x : Vec ℤ I.n) := optimizationOverPotentials_aux_family I.P I.a x I.r
private def front (I : Job) (x : Vec ℤ I.n) :=
  Tables.input I.g (optimizationOverPotentials_aux_weight I.P I.r)
    (optimizationOverPotentials_aux_offset I.P x) I.P.target (optimizationOverPotentials_aux_table I.P x I.r)
private def result (I : Job) (x : Vec ℤ I.n) :=
  Tables.Result I.g (I.domain x) (optimizationOverPotentials_aux_weight I.P I.r) (optimizationOverPotentials_aux_offset I.P x) I.P.target
    (optimizationOverPotentials_aux_table I.P x I.r) (optimizationOverPotentials_aux_obj I.P x)
private def calls (I : Job) (x : Vec ℤ I.n) :=
  oracleCall (I.domain x) (optimizationOverPotentials_aux_obj I.P x) (Tables.depth I.orderSize 3)

private theorem order (I : Job) : I.r+1 = I.orderSize :=
  Nat.sub_add_cancel (Fintype.card_pos (α := I.G))

private theorem plain (I : Job) (x : Vec ℤ I.n) : optimizationOverPotentials_aux_tag (I.front x) = I.front x := by
  simp only [front,Tables.input,Tables.tableInput,Tables.rowInput,Tables.optionInput,
    Value.labels,Value.ofList,Value.fixedTable,Value.groupIndex,optimizationOverPotentials_aux_tag]

private theorem size (I : Job) (x : Vec ℤ I.n) :
    Tables.size (optimizationOverPotentials_aux_table I.P x I.r) ≤ (I.front x).words := by
  let T := optimizationOverPotentials_aux_table I.P x I.r
  have h (j : Fin I.k) : (∑ i, ((T j).chains i).length) +
      ((T j).rows.map fun row ↦ 1 + row.others.length).sum ≤
      (Tables.tableInput I.g (T j)).words := by
    have rows : ((T j).rows.map fun row ↦ 1 + row.others.length).sum ≤
        (Value.ofList (Tables.rowInput I.g) (T j).rows).words := by
      generalize (T j).rows = l
      rw [Value.ofList,Value.words,← Fin.sum_ofFn (fun i ↦ (Tables.rowInput I.g (l.get i)).words)]
      have e : List.ofFn (fun i ↦ (Tables.rowInput I.g (l.get i)).words) =
          l.map fun r ↦ (Tables.rowInput I.g r).words := by
        exact (List.map_ofFn (f := l.get) (g := fun r ↦ (Tables.rowInput I.g r).words)).symm.trans
          (by rw [List.ofFn_get])
      rw [e]
      clear e
      refine le_trans ?_ (Nat.le_add_right _ _ |>.trans (Nat.le_succ _))
      induction l with
      | nil => exact le_rfl
      | cons a l ih =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
        refine Nat.add_le_add ?_ ih
        simp only [Tables.rowInput,Value.words,Value.ofList]
        omega
    have chain : (∑ i, ((T j).chains i).length) ≤
        (Value.vec 3 fun i ↦ Value.ofList (fun v ↦ .idx v.val) ((T j).chains i)).words := by
      rw [Value.words]
      refine le_trans (sum_le_sum fun i _ ↦ ?_) ((Nat.le_add_right ..).trans (Nat.le_succ _))
      simp only [Value.ofList,Value.words]; omega
    exact (Nat.add_le_add chain rows).trans (Nat.le_succ _)
  have hh := sum_le_sum (s := univ) fun j _ ↦ h j
  change Tables.size T ≤ (Tables.input I.g _ _ _ T).words
  rw [Tables.size,Tables.input,Value.words,Value.words,Value.words,Value.labels,
    Value.words,Value.words,Value.words]
  omega
end optimizationOverPotentials_aux_Instance

private structure optimizationOverPotentials_aux_Ord where
  code : ICode
  d : ℕ → ℕ
  b : ℕ → ℕ
  hd : Computable d
  hb : Computable b
  coeff : ∀ (G : Type) [AddCommGroup G] [Fintype G], ℕ
  run : ∀ (I : Job) (B : Bounds (Fin I.n)),
    Runs code (d I.orderSize) (b I.orderSize) I.P.dimensions (I.ordinary B) (I.reply B) (coeff I.G)

private theorem optimizationOverPotentials_aux_ordinary_solver : Nonempty optimizationOverPotentials_aux_Ord := by
  obtain ⟨_,q,d,b,hd,hb,h⟩ := optimizationWithoutLabel
  choose c hc using h
  exact ⟨⟨q,d,b,hd,hb,c,fun I B ↦
    (hc I.G I.g I.P (fun _ ↦ optimizationOverPotentials_aux_any 3) I.valid.1).2 I.valid.2 I.a B⟩⟩

private def optimizationOverPotentials_aux_scale {Ω : Type 1} (A : optimizationOverPotentials_aux_Ord) (I : Ω → Job) (s : Ω → Value) : Scale Ω :=
  let N := fun i ↦ (I i).P.dimensions + A.coeff (I i).G
  ⟨fun i ↦ (I i).orderSize, N,fun i ↦ N i + (s i).width,fun _ ↦ Nat.le_add_right ..⟩

section
variable {Ω : Type 1} {I : Ω → Job} {s : Ω → Value} {A : optimizationOverPotentials_aux_Ord}

private theorem optimizationOverPotentials_aux_dim (A : optimizationOverPotentials_aux_Ord) (I : Ω → Job) (s : Ω → Value) :
    Bound (optimizationOverPotentials_aux_scale A I s).m (optimizationOverPotentials_aux_scale A I s).t (fun i ↦ (I i).P.dimensions) :=
  optimizationOverPotentials_aux_Bound.base.mono fun _ ↦ Nat.le_add_right ..

private theorem optimizationOverPotentials_aux_coeff (A : optimizationOverPotentials_aux_Ord) (I : Ω → Job) (s : Ω → Value) :
    Bound (optimizationOverPotentials_aux_scale A I s).m (optimizationOverPotentials_aux_scale A I s).t (fun i ↦ A.coeff (I i).G) :=
  optimizationOverPotentials_aux_Bound.base.mono fun _ ↦ Nat.le_add_left ..

private theorem optimizationOverPotentials_aux_words (A : optimizationOverPotentials_aux_Ord) (I : Ω → Job) (s : Ω → Value) :
    Bound (optimizationOverPotentials_aux_scale A I s).m (optimizationOverPotentials_aux_scale A I s).t (fun i ↦ (I i).raw.words) := by
  refine ((optimizationOverPotentials_aux_coeff A I s).mul (((optimizationOverPotentials_aux_dim A I s).add (.const 2)).pow A.hd)).mono fun i ↦ ?_
  obtain ⟨_,_,he,_,ht,_,_⟩ := A.run (I i) (optimizationOverPotentials_aux_any _)
  refine le_trans (le_trans ?_ (Seed.Euclidean.integer_sized he).2.1) ht
  simp only [optimizationOverPotentials_aux_Instance.ordinary,optimizationOverPotentials_aux_Instance.raw,potentialInput,Value.words]
  omega

variable {src : Ω → Value}
private theorem optimizationOverPotentials_aux_call {J : ∀ i, Bounds (Fin (I i).n)}
    (h : Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ (I i).ordinary (J i))) :
    ∃ y, Prog (optimizationOverPotentials_aux_scale A I s) src y ∧ ∀ i, (I i).reply (J i) (y i) :=
  h.call A.hd A.hb (optimizationOverPotentials_aux_coeff A I s) (optimizationOverPotentials_aux_dim A I s) (fun i ↦ A.run _ (J i))

private theorem optimizationOverPotentials_aux_run_ordinary {J : ∀ i, Bounds (Fin (I i).n)}
    (base : Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ (I i).raw))
    (seed : Prog (optimizationOverPotentials_aux_scale A I s) src (fun _ ↦ Seed.seed true))
    (hj : Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ (J i).input)) :
    ∃ y, Prog (optimizationOverPotentials_aux_scale A I s) src y ∧ ∀ i, (I i).reply (J i) (y i) := by
  apply optimizationOverPotentials_aux_call
  have hk := base.fst.snd.snd.snd
  refine base.fst.pair (optimizationOverPotentials_aux_Prog.pair ?_ (base.snd.pair hj))
  exact hk.post seed ((Run.arg _).len.vec fun D _ _ ↦ optimizationOverPotentials_aux_any_prog (Run.const D 3))
end

private theorem optimizationOverPotentials_aux_branch {Ω : Type 1} {B : Scale Ω} {s : Ω → Value}
    {α : Ω → Type} {enc : ∀ i, α i → Value} {ok : ∀ i, α i → Prop}
    {P : Ω → Prop} [DecidablePred P] (h : Prog B s (fun i ↦ .bit (decide (P i))))
    (yes : ∃ f : ∀ i : Subtype P, α i.val, Prog (B.pull Subtype.val)
      (fun i ↦ s i.val) (fun i ↦ enc i.val (f i)) ∧ ∀ i, ok i.val (f i))
    (no : ∃ f : ∀ i : {i // ¬P i}, α i.val, Prog (B.pull Subtype.val)
      (fun i ↦ s i.val) (fun i ↦ enc i.val (f i)) ∧ ∀ i, ok i.val (f i)) :
    ∃ f : ∀ i, α i, Prog B s (fun i ↦ enc i (f i)) ∧ ∀ i, ok i (f i) := by
  obtain ⟨a,ha,ea⟩ := yes
  obtain ⟨b,hb,eb⟩ := no
  refine ⟨fun i ↦ if hi : P i then a ⟨i,hi⟩ else b ⟨i,hi⟩,
    h.branch (ha.congr fun i ↦ by dsimp only; rw [dite_eq_left i.2])
      (hb.congr fun i ↦ by dsimp only; rw [dite_eq_right i.2]),fun i ↦ ?_⟩
  dsimp only
  split
  · exact ea ⟨i,by assumption⟩
  · exact eb ⟨i,by assumption⟩

namespace optimizationOverPotentials_aux_Instance
private def success (I : Job) (J : Bounds (Fin I.n)) :=
  ∃ y Y, Restricted I.P (.inr I.a) J (fun _ ↦ optimizationOverPotentials_aux_any 3) y Y

private theorem flag (I : Job) {J : Bounds (Fin I.n)} {out : Value} (h : I.reply J out) :
    ∃ z, out = .pair (.bit (decide (I.success J))) z := by
  rcases h with ⟨rfl,hn⟩|⟨y,Y,c,u,v,hf,_,rfl,_⟩
  · rw [decide_eq_false (show ¬I.success J from hn)]
    exact ⟨_,rfl⟩
  rw [decide_eq_true (show I.success J from ⟨_,_,hf⟩)]
  exact ⟨_,rfl⟩

private theorem ok (I : Job) {J : Bounds (Fin I.n)} {out : Value} (h : I.reply J out)
    (hs : I.success J) :
    ∃ y Y, ∃ (c : IP.Fractions 1) (z : Value),
      out = withResult (.pair (potentialOutput I.g I.a y Y) (.pair (priceReply c) z)) ∧
      Restricted I.P (.inr I.a) J (fun _ ↦ optimizationOverPotentials_aux_any 3) y Y ∧ c.val 0 = I.P.cost Y ∧
      ∀ v V, Restricted I.P (.inr I.a) J (fun _ ↦ optimizationOverPotentials_aux_any 3) v V → I.P.cost Y ≤ I.P.cost V := by
  rcases h with ⟨_,hn⟩|⟨y,Y,c,u,v,hf,hc,rfl,_,hm,_⟩
  · exact False.elim (hn hs)
  exact ⟨y,Y,c,_,rfl,hf,hc,hm⟩

private abbrev Mask (I : Job) := optimizationOverPotentials_aux_sets I.n I.r
private abbrev Slot (I : Job) := Option (I.Mask × ℚ)
private def query (I : Job) (S T : I.Mask) := Value.pair (.mask S) (.mask T)

private def correct (I : Job) (x : Vec ℤ I.n) (S T : I.Mask) :=
  GroupSFM.Answer (pin (I.domain x) S T) (optimizationOverPotentials_aux_obj I.P x)
end optimizationOverPotentials_aux_Instance

section
variable {Ω : Type 1} {I : Ω → Job} {s src : Ω → Value} {A : optimizationOverPotentials_aux_Ord}
    {x : ∀ i, Vec ℤ (I i).n}

private theorem optimizationOverPotentials_aux_flag {B : Scale Ω} {out : Ω → Value} {J : ∀ i, Bounds (Fin (I i).n)}
    (p : Prog B src out) (h : ∀ i, (I i).reply (J i) (out i)) :
    Prog B src (fun i ↦ .bit (decide ((I i).success (J i)))) := by
  choose z hz using fun i ↦ (I i).flag (h i)
  exact (p.congr hz).fst

private theorem optimizationOverPotentials_aux_restricted {S T : ∀ i, (I i).Mask}
    (base : Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ (I i).raw))
    (seed : Prog (optimizationOverPotentials_aux_scale A I s) src (fun _ ↦ Seed.seed true))
    (hx : Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ .heights (x i)))
    (hq : Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ optimizationOverPotentials_aux_tag ((I i).query (S i) (T i)))) :
    ∃ f : ∀ i, (I i).Slot, Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ optimizationOverPotentials_aux_tag (.minimumReply (f i))) ∧
      ∀ i, (I i).correct (x i) (S i) (T i) (f i) := by
  let J := fun i ↦ optimizationOverPotentials_aux_bounds (x i) (S i) (T i)
  have hr : Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ .idx (I i).r) :=
    base.fst.snd.fst.fst.post seed ((Run.arg _).len.sub (Run.one _))
  have hj : Prog (optimizationOverPotentials_aux_scale A I s) src (fun i ↦ (J i).input) := by
    refine (hx.pair (hr.pair hq)).post seed ?_
    have h := Run.arg (make _ (fun i ↦ Value.pair (.heights (x i))
      (.pair (.idx (I i).r) (optimizationOverPotentials_aux_tag ((I i).query (S i) (T i))))) Small.base)
    exact optimizationOverPotentials_aux_bounds_prog h.fst h.snd.fst (optimizationOverPotentials_aux_untag_mask h.snd.snd.fst)
      (optimizationOverPotentials_aux_untag_mask h.snd.snd.snd)
  obtain ⟨out,p,ok⟩ := optimizationOverPotentials_aux_run_ordinary (J := J) base seed hj
  let C := fun i ↦ (I i).success (J i)
  refine optimizationOverPotentials_aux_branch (α := fun i ↦ (I i).Slot) (enc := fun _ z ↦ optimizationOverPotentials_aux_tag (.minimumReply z))
    (ok := fun i ↦ (I i).correct (x i) (S i) (T i)) (P := C) (optimizationOverPotentials_aux_flag p ok) ?_ ?_
  · let l := (Subtype.val : Subtype C → Ω)
    choose y Y c z he hf hc hm using fun i : Subtype C ↦ (I i.val).ok (ok i.val) i.2
    refine ⟨fun i ↦ some (optimizationOverPotentials_aux_write (I i.val).r (x i.val) (y i), (I i.val).P.cost (Y i)), ?_,
      fun i ↦ optimizationOverPotentials_aux_answer (hf i) (hm i)⟩
    have ans := ((p.pull l).congr he).snd
    have data := ((base.pull l).pair ((hx.pull l).pair ((hr.pull l).pair ans)))
    refine data.post (seed.pull l) ?_
    let value := fun i : Subtype C ↦ Value.pair (I i.val).raw (.pair (.heights (x i.val))
      (.pair (.idx (I i.val).r) (.pair (potentialOutput (I i.val).g (I i.val).a (y i) (Y i))
        (.pair (priceReply (c i)) (z i)))))
    let E := make (fun i ↦ (value i).words) value Small.base
    have a : SP E value := Run.arg _
    have b := a.snd.snd.snd
    have hy := restoreAnchor (a := fun i ↦ (I i.val).a) (x := y) a.fst.fst.fst a.fst.snd b.fst.fst
      fun i ↦ (hf i).1.1.1
    have mask := optimizationOverPotentials_aux_tag_mask (optimizationOverPotentials_aux_write_prog a.snd.fst a.snd.snd.fst hy)
    have cost := (optimizationOverPotentials_aux_price b.snd.fst).congr (y := fun i ↦ .rat ((I i.val).P.cost (Y i)))
      fun i ↦ by rw [hc]
    simp only [Value.minimumReply,Option.toList_some,Value.ofList,optimizationOverPotentials_aux_tag]
    refine (Run.one E).vec fun _ t _ ↦ ((mask.both cost).pull t).congr fun i ↦ ?_
    rw [show i.2 = 0 from Fin.eq_zero _]
    rfl
  · let l := (Subtype.val : {i // ¬C i} → Ω)
    refine ⟨fun _ ↦ none,?_,fun i ↦ ?_⟩
    · refine (seed.pull l).post (seed.pull l) ?_
      exact (Run.zero _).vec fun D _ _ ↦ (Run.arg D).congr fun i ↦ i.2.elim0
    · apply eq_empty_iff_forall_notMem.mpr
      intro U hU
      obtain ⟨Y,hY,_⟩ := optimizationOverPotentials_aux_unpin (P := (I i.val).P) (a := (I i.val).a) (x := x i.val) hU
      exact i.2 ⟨_,_,hY⟩
end

section
variable {Ω : Type 1} {I : Ω → Job} {s : Ω → Value} {A : optimizationOverPotentials_aux_Ord}
    {x : ∀ i, Vec ℤ (I i).n}

private theorem optimizationOverPotentials_aux_engine
    (src : Prog (optimizationOverPotentials_aux_scale A I s) s s)
    (base : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ (I i).raw))
    (seed : Prog (optimizationOverPotentials_aux_scale A I s) s (fun _ ↦ Seed.seed true))
    (hx : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ .heights (x i))) :
    ∃ (c : Ω → optimizationOverPotentials_aux_rel) (Z : Ω → ℕ),
      optimizationOverPotentials_aux_service (optimizationOverPotentials_aux_scale A I s) s c ∧
      Bound (optimizationOverPotentials_aux_scale A I s).m (optimizationOverPotentials_aux_scale A I s).w Z ∧
      (∀ i q t y, c i q t y → q.words ≤ t.time ∧ q.width ≤ t.bits ∧ t.seen ≤ Z i) ∧
      ∀ i q, (∃ a y, (I i).calls (x i) q a y) → ∃ a y, (I i).calls (x i) q a y ∧ c i q a y := by
  let B := optimizationOverPotentials_aux_scale A I s
  let Δ := Σ i, (I i).Mask × (I i).Mask
  let l := (Sigma.fst : Δ → Ω)
  let S := fun i : Δ ↦ i.2.1
  let T := fun i : Δ ↦ i.2.2
  let q := fun i : Δ ↦ (I i.1).query (S i) (T i)
  let data := fun i : Δ ↦ (s i.1).pair (optimizationOverPotentials_aux_tag (q i))
  have nq : Bound (B.pull l).m (B.pull l).t (fun i ↦ (q i).words) := by
    have h : Bound B.m B.t (fun i ↦ (I i).n) :=
      (optimizationOverPotentials_aux_dim A I s).mono fun _ ↦ by unfold TableGraph.dimensions; omega
    have r : Bound B.m B.t (fun i ↦ (I i).r) :=
      base.fst.snd.fst.fst.words.mono fun i ↦ by
        simp only [Value.fixedTable,Value.words,optimizationOverPotentials_aux_Instance.r,optimizationOverPotentials_aux_Instance.orderSize]; omega
    have a := (((optimizationOverPotentials_aux_Bound.const 2).mul r).mul h).pull l
    refine (((optimizationOverPotentials_aux_Bound.const 4).mul a).add (.const 3)).mono fun i ↦ ?_
    simp [q,optimizationOverPotentials_aux_Instance.query,Value.mask,Value.words,l]
    ring_nf
    omega
  have qw : Bound (B.pull l).m (B.pull l).w (fun i ↦ (optimizationOverPotentials_aux_tag (q i)).width) :=
    (optimizationOverPotentials_aux_Bound.const 0).mono fun i ↦ by
      rw [(optimizationOverPotentials_aux_volume _).2]
      simp [q,optimizationOverPotentials_aux_Instance.query,Value.mask,Value.width]
  have arg : Prog (B.pull l) data data := optimizationOverPotentials_aux_Prog.source
    (((src.words.pull l).add (((optimizationOverPotentials_aux_Bound.const 5).mul nq).mono fun i ↦
      (optimizationOverPotentials_aux_volume (q i)).1)).add (.const 1)) ((src.width.pull l).max qw)
  obtain ⟨ans,prog,ok⟩ := optimizationOverPotentials_aux_restricted (A := A) (I := I ∘ l) (s := s ∘ l)
    (S := S) (T := T) (x := fun i ↦ x (l i)) (arg.fst.comp (base.pull l))
    (arg.fst.comp (seed.pull l)) (arg.fst.comp (hx.pull l)) arg.snd
  obtain ⟨d,hd,hb⟩ := prog.width
  let Z := fun i ↦ (B.w i+2)^d (B.m i)
  let c : Ω → optimizationOverPotentials_aux_rel := fun i v t y ↦ ∃ U V : (I i).Mask,
    v = (I i).query U V ∧ y = .minimumReply (ans ⟨i,U,V⟩) ∧ t = .answer v y
  refine ⟨c,Z,?_,⟨d,hd,fun _ ↦ le_rfl⟩,?_,?_⟩
  · intro D f z v w a hsrc hv h
    choose U V hu hw _ using h
    let g := fun i ↦ (⟨f i,U i,V i⟩ : Δ)
    have h' : Prog (B.pull f) z (fun i ↦ optimizationOverPotentials_aux_tag (q (g i))) :=
      hv.congr fun i ↦ congrArg optimizationOverPotentials_aux_tag (hu i)
    exact ((hsrc.pair h').comp (prog.pull g)).congr fun i ↦ congrArg optimizationOverPotentials_aux_tag (hw i).symm
  · rintro i v t y ⟨U,V,rfl,rfl,rfl⟩
    refine ⟨?_,le_max_left ..,?_⟩
    · exact ((Nat.le_add_right ..).trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    · exact (optimizationOverPotentials_aux_volume _).2.ge.trans (hb ⟨i,U,V⟩)
  · rintro i v ⟨t,y,U,V,reply,rfl,⟨hu,hv,_⟩,_,_⟩
    let j : Δ := ⟨i,U,V⟩
    exact ⟨_,_,⟨U,V,ans j,rfl,⟨hu,hv,ok j⟩,rfl,rfl⟩,U,V,rfl,rfl,rfl⟩

private theorem optimizationOverPotentials_aux_tables
    (src : Prog (optimizationOverPotentials_aux_scale A I s) s s)
    (base : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ (I i).raw))
    (seed : Prog (optimizationOverPotentials_aux_scale A I s) s (fun _ ↦ Seed.seed true))
    (hx : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ .heights (x i))) :
    ∃ out : Ω → Value, Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ optimizationOverPotentials_aux_tag (out i)) ∧
      ∀ i, (I i).result (x i) (out i) := by
  obtain ⟨p,d,b,hd,hb,ht⟩ := minimizationWithTables.1
  let B := optimizationOverPotentials_aux_scale A I s
  have front : Prog B s (fun i ↦ (I i).front (x i)) := by
    refine (base.fst.pair hx).stage seed ?_
    let y := fun i ↦ Value.pair ((I i).P.input (I i).g) (.heights (x i))
    let E := make (fun i ↦ (y i).words) y Small.base
    have h : SP E y := Run.arg _
    exact optimizationOverPotentials_aux_prepare (fun _ ↦ rfl) h.fst h.snd (h.fst.snd.fst.fst.len.sub (Run.one _))
  obtain ⟨c,Z,serve,hZ,req,sub⟩ := optimizationOverPotentials_aux_engine src base seed hx
  have H (i) := ht (I i).G (I i).g 3 (by decide) _ ((I i).domain (x i))
    (optimizationOverPotentials_aux_ring (I i).valid).1 (optimizationOverPotentials_aux_weight (I i).P (I i).r)
    (optimizationOverPotentials_aux_offset (I i).P (x i)) (I i).P.target _
    (optimizationOverPotentials_aux_table (I i).P (x i) (I i).r)
    (optimizationOverPotentials_aux_valid _ _ _ _) (optimizationOverPotentials_aux_obj (I i).P (x i))
    (optimizationOverPotentials_aux_ring (I i).valid).2 (optimizationOverPotentials_aux_uncross (I i).valid)
  choose a out he ok using fun i ↦ optimizationOverPotentials_aux_extract (sub i) p ((I i).front (x i)) _ (H i)
  refine ⟨out,optimizationOverPotentials_aux_simulate seed serve req p (f := id) src src
    (front.congr (y := fun i ↦ optimizationOverPotentials_aux_tag ((I i).front (x i))) fun i ↦ ((I i).plain _).symm)
    he ?_,fun i ↦ (ok i).1⟩
  have size := (optimizationOverPotentials_aux_Bound.const 2).add
    (front.words.mono fun i ↦ (I i).size (x i))
  have hc : Computable (fun i : ℕ ↦ ((i,3) : ℕ × ℕ)) := Computable.id.pair (.const 3)
  have seen : Bound B.m B.w (fun i ↦ (a i).seen) :=
    hZ.mono fun i ↦ (optimizationOverPotentials_aux_sizes (req i) (he i)).2.2
  exact ⟨(size.pow (hd.comp hc)).mono fun i ↦ (ok i).2.2.1,
    (((size.bits (B := B)).add (front.width.max seen)).pow (hb.comp hc)).mono
      fun i ↦ (ok i).2.2.2⟩
end

/-! ### Reading the optimizing member and its labels -/

namespace optimizationOverPotentials_aux_Instance

private def limited (I : Job) (x : Vec ℤ I.n) :=
  PotentialOptimum I.g I.P I.a (ChainLevels I.orderSize x)

private def full (I : Job) := PotentialOptimum I.g I.P I.a (fun _ ↦ True)

private def chosen (I : Job) (U : I.Mask) (w : Tables.Choices I.G ℚ I.k) :=
  Value.pair (.mask U) (.vec I.k fun j ↦ Tables.optionInput I.g (w j))

variable {I : Job} {x : Vec ℤ I.n} {out : Value}

private theorem status (h : I.result x out) :
    ∃ (l : ℕ) (v : Fin l → Value) (z : Value), optimizationOverPotentials_aux_tag out = .pair (.vec l v) z ∧
      (l = 1 ↔ out = .bit false) := by
  rcases h with ⟨rfl,_⟩ | ⟨U,w,_,rfl⟩
  · exact ⟨1,_,_,rfl,iff_of_true rfl rfl⟩
  exact ⟨2*I.r*I.n,_,_,rfl,by simp only [reduceCtorEq,iff_false]; rw [mul_assoc]; omega⟩

private theorem negative (h : I.result x out) (he : out = .bit false) : I.limited x noResult := by
  refine .inl ⟨rfl,fun y Y hy ↦ ?_⟩
  have hl := hy.1
  rw [← I.order] at hl
  obtain ⟨U,w,hf,_⟩ := optimizationOverPotentials_aux_encode hl hy.2
  rcases h with ⟨_,hn⟩|⟨_,_,_,ho⟩
  · exact hn U w hf
  cases he.symm.trans ho

private theorem positive (h : I.result x out) (he : out ≠ .bit false) :
    ∃ (U : I.Mask) (w : Tables.Choices I.G ℚ I.k), out = I.chosen U w ∧
      I.limited x (withResult (potentialOutput I.g I.a (optimizationOverPotentials_aux_read x U)
        (optimizationOverPotentials_aux_recover I.P (optimizationOverPotentials_aux_read x U) w))) := by
  rcases h with ⟨ho,_⟩|⟨U,w,hf,ho⟩
  · exact False.elim (he ho)
  obtain ⟨hy,hc⟩ := optimizationOverPotentials_aux_decode (P := I.P) (a := I.a) (x := x) (S := U) (w := w) hf.1
  refine ⟨U,w,ho,.inr ⟨_,_,rfl,⟨?_,hy⟩,fun y Y hY ↦ ?_⟩⟩
  · rw [← I.order]; exact optimizationOverPotentials_aux_range _ _
  · have hl := hY.1
    rw [← I.order] at hl
    obtain ⟨V,t,ht,eq⟩ := optimizationOverPotentials_aux_encode hl hY.2
    exact hc.trans_le ((hf.2 V t ht).trans_eq eq)
end optimizationOverPotentials_aux_Instance

section
variable {Ω : Type 1} {I : Ω → Job} {s : Ω → Value} {A : optimizationOverPotentials_aux_Ord}
    {x : ∀ i, Vec ℤ (I i).n}

private theorem optimizationOverPotentials_aux_output {E : Env Ω} {S : ∀ i, (I i).Mask}
    {w : ∀ i, Tables.Choices (I i).G ℚ (I i).k}
    (h : SP E (fun i ↦ (I i).raw))
    (hx : SP E (fun i ↦ .heights (x i)))
    (ho : SP E (fun i ↦ optimizationOverPotentials_aux_tag ((I i).chosen (S i) (w i)))) :
    SP E (fun i ↦ withResult (potentialOutput (I i).g (I i).a (optimizationOverPotentials_aux_read (x i) (S i))
      (optimizationOverPotentials_aux_recover (I i).P (optimizationOverPotentials_aux_read (x i) (S i)) (w i)))) := by
  have hr : SP E (fun i ↦ .idx (I i).r) := h.fst.snd.fst.fst.len.sub (Run.one _)
  have hy := optimizationOverPotentials_aux_read_prog hx hr (optimizationOverPotentials_aux_untag_mask (S := S) ho.fst)
  have a := h.fst.snd.snd.snd
  have hh : SP E (fun i ↦ .labels (I i).g fun j ↦ (w i j).1) := by
    simp only [optimizationOverPotentials_aux_Instance.chosen,optimizationOverPotentials_aux_tag,Tables.optionInput,Value.groupIndex] at ho
    exact a.len.vec fun _ t hj ↦ ((ho.snd.pull t).get hj).fst
  refine (Run.yes E).both ((optimizationOverPotentials_aux_trim_prog h.snd hy).both ((a.len.vec ?_).both hh))
  intro D l hj
  have v := ((a.pull l).get hj).fst
  refine (Run.const D 3).vector fun F t hi ↦ ?_
  have z := hy.pull (t.trans l)
  exact ((z.entry ((v.pull t).get (optimizationOverPotentials_aux_prev hi))).subQ
    (z.entry ((v.pull t).get hi))).congr fun i ↦ by simp [optimizationOverPotentials_aux_recover,Q]

private theorem optimizationOverPotentials_aux_chains
    (src : Prog (optimizationOverPotentials_aux_scale A I s) s s)
    (base : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ (I i).raw))
    (seed : Prog (optimizationOverPotentials_aux_scale A I s) s (fun _ ↦ Seed.seed true))
    (given : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ withoutAnchor (I i).a (x i)))
    (hz : ∀ i, x i (I i).a = 0) :
    ∃ y, Prog (optimizationOverPotentials_aux_scale A I s) s y ∧ ∀ i, (I i).limited (x i) (y i) := by
  have hx : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ .heights (x i)) := by
    refine (base.pair given).post seed ?_
    let z := fun i ↦ Value.pair (I i).raw (withoutAnchor (I i).a (x i))
    let E := make (fun i ↦ (z i).words) z Small.base
    have h : SP E z := Run.arg _
    exact restoreAnchor h.fst.fst.fst h.fst.snd h.snd hz
  obtain ⟨out,p,ok⟩ := optimizationOverPotentials_aux_tables src base seed hx
  choose n v z he ht using fun i ↦ optimizationOverPotentials_aux_Instance.status (ok i)
  let C := fun i ↦ out i = Value.bit false
  have h : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ .bit (decide (C i))) :=
    ((p.congr he).fst.post seed ((Run.arg _).len.eq (Run.one _))).congr
      fun i ↦ by simp [C,ht i]
  refine optimizationOverPotentials_aux_branch (α := fun _ ↦ Value) (enc := fun _ ↦ id)
    (ok := fun i ↦ (I i).limited (x i)) h ?_ ?_
  · let l := (Subtype.val : Subtype C → Ω)
    exact ⟨fun _ ↦ noResult,(seed.pull l).post (seed.pull l) ((Run.no _).both (Run.no _)),
      fun i ↦ optimizationOverPotentials_aux_Instance.negative (ok _) i.2⟩
  · let l := (Subtype.val : {i // ¬ C i} → Ω)
    choose U w hu hw using fun i : {i // ¬ C i} ↦ optimizationOverPotentials_aux_Instance.positive (ok i.1) i.2
    refine ⟨_,?_,hw⟩
    have val := (p.pull l).congr (fun i ↦ congrArg optimizationOverPotentials_aux_tag (hu i))
    refine ((base.pull l).pair ((hx.pull l).pair val)).post (seed.pull l) ?_
    let y := fun i : {i // ¬ C i} ↦ Value.pair (I i.1).raw
      (.pair (.heights (x i.1)) (optimizationOverPotentials_aux_tag ((I i.1).chosen (U i) (w i))))
    have a : SP (make (fun i ↦ (y i).words) y Small.base) y := Run.arg _
    exact optimizationOverPotentials_aux_output (I := I ∘ l) (S := U) (w := w) a.fst a.snd.fst a.snd.snd

private theorem optimizationOverPotentials_aux_full
    (src : Prog (optimizationOverPotentials_aux_scale A I s) s s)
    (base : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ (I i).raw))
    (seed : Prog (optimizationOverPotentials_aux_scale A I s) s (fun _ ↦ Seed.seed true)) :
    ∃ y, Prog (optimizationOverPotentials_aux_scale A I s) s y ∧ ∀ i, (I i).full (y i) := by
  let J := fun i ↦ optimizationOverPotentials_aux_any (I i).n
  have hj : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ (J i).input) :=
    base.fst.fst.post seed (optimizationOverPotentials_aux_any_prog (Run.arg _))
  obtain ⟨out,p,ok⟩ := optimizationOverPotentials_aux_run_ordinary (J := J) base seed hj
  have H (i y Y) : Restricted (I i).P (.inr (I i).a) (J i) (fun _ ↦ optimizationOverPotentials_aux_any 3) y Y ↔
      Ordinary (I i).P (.inr (I i).a) y Y := by
    rw [optimizationOverPotentials_aux_open]; simp [J,optimizationOverPotentials_aux_any,Bounds.holds,RealIntervals]
  let C := fun i ↦ (I i).success (J i)
  refine optimizationOverPotentials_aux_branch (α := fun _ ↦ Value) (enc := fun _ ↦ id)
    (ok := fun i ↦ (I i).full) (P := C) (optimizationOverPotentials_aux_flag p ok) ?_ ?_
  · let l := (Subtype.val : Subtype C → Ω)
    choose y Y c z he hf hc hm using fun i : Subtype C ↦ (I i.val).ok (ok i.val) i.2
    have witness := ((p.pull l).congr he).snd.fst
    let D := fun i : Subtype C ↦ (I (l i)).orderSize = 1
    have one : Prog ((optimizationOverPotentials_aux_scale A I s).pull l) (s ∘ l) (fun i ↦ .bit (decide (D i))) :=
      (base.pull l).fst.snd.fst.fst.post (seed.pull l) ((Run.arg _).len.eq (Run.one _))
    refine optimizationOverPotentials_aux_branch (α := fun _ ↦ Value) (enc := fun _ ↦ id)
      (ok := fun i ↦ (I (l i)).full) (P := D) one ?_ ?_
    · let t := (Subtype.val : Subtype D → Subtype C)
      have success := ((p.pull l).congr he).fst
      refine ⟨_,(success.pull t).pair (witness.pull t),fun i ↦ ?_⟩
      have hs : Subsingleton (I (l i.1)).G :=
        Fintype.card_le_one_iff_subsingleton.mp (le_of_eq i.2)
      exact .inr ⟨y i.1,Y i.1,rfl,⟨trivial,(hf i.1).1,hs.elim _ _⟩,
        fun _ _ h ↦ hm i.1 _ _ ((H _ _ _).mpr h.2.1)⟩
    · let t := (Subtype.val : {i // ¬D i} → Subtype C)
      let f := l ∘ t
      obtain ⟨v,hv,ho⟩ := optimizationOverPotentials_aux_chains (A := A) (I := I ∘ f) (s := s ∘ f) (x := fun i ↦ y (t i))
        (src.pull f) (base.pull f) (seed.pull f) (witness.fst.pull t) (fun i ↦ (hf (t i)).1.1.1)
      exact ⟨v,hv,fun i ↦ optimizationOverPotentials_aux_global (I (f i)).valid (hf (t i)).1
        (fun _ _ h ↦ hm (t i) _ _ ((H _ _ _).mpr h)) (ho i)⟩
  · let l := (Subtype.val : {i // ¬C i} → Ω)
    exact ⟨fun _ ↦ noResult,(seed.pull l).post (seed.pull l) ((Run.no _).both (Run.no _)),
      fun i ↦ .inl ⟨rfl,fun y Y h ↦ i.2 ⟨y,Y,(H i.1 _ _).mpr h.2.1⟩⟩⟩
end

/-! ### Starting with a displayed denominator or no prices -/

namespace optimizationOverPotentials_aux_Prog

variable {Ω : Type 1} {B : Scale Ω} {s : Ω → Value} {n m : Ω → ℕ}
    {f : ∀ i, Fin (n i) → Value}

private theorem seed {w : ∀ i, IP.Fractions (n i)}
    (h : Prog B s (fun i ↦ .fractions (w i))) (pos : ∀ i, 0 < n i) :
    Prog B s (fun _ ↦ Seed.seed true) := by
  let y := fun i ↦ Value.fractions (w i)
  let E := make (fun i ↦ (y i).words) y Small.base
  have a : Act E y := Act.arg _ rfl
  exact h.after (Act.begin (E := E) (fun _ ↦ rfl) a a pos ((Run.one E).both (Run.oneQ E)))

private theorem empty (h : Prog B s (fun i ↦ .vec _ (f i))) :
    Prog B s (fun i ↦ .bit (decide (n i = 0))) :=
  (h.pair h).after (Act.arg _ rfl).fst.len.empty

private theorem bool (h : Prog B s (fun i ↦ .idx (n i))) (b : Bool) :
    Prog B s (fun _ ↦ .bit b) :=
  (h.pair h).after ((Act.arg _ rfl).fst.bool b)

private theorem zero (h : Prog B s (fun i ↦ .idx (n i))) : Prog B s (fun _ ↦ .idx 0) := by
  apply (h.pair h).after
  exact (Act.arg _ rfl).reg .sub .sub (fun _ ↦ by simp [WithLiterals.Prim.eval])
    (fun _ ↦ by simp [Prim.eval])

private theorem get {j : ∀ i, Fin (n i)} (h : Prog B s (fun i ↦ .vec _ (f i)))
    (a : Prog B s (fun i ↦ .idx (j i).val)) : Prog B s (fun i ↦ f i (j i)) := by
  apply (h.pair a).after
  exact (Act.arg _ rfl).reg .get .get (fun _ ↦ by simp [WithLiterals.Prim.eval])
    (fun _ ↦ by simp [Prim.eval])

private theorem eq (h : Prog B s (fun i ↦ .idx (n i))) (k : Prog B s (fun i ↦ .idx (m i))) :
    Prog B s (fun i ↦ .bit (decide (n i = m i))) :=
  (h.pair k).after ((Act.arg _ rfl).reg .eq .eq (fun _ ↦ rfl) (fun _ ↦ rfl))

end optimizationOverPotentials_aux_Prog

namespace optimizationOverPotentials_aux_Instance

private def vacant (I : Job) :=
  let z := Value.integerVector I.P.lo
  if I.P.target = 0 then withResult (.pair z (.pair z z)) else noResult

private theorem vacant_ok (I : Job) (he : I.e = 0) (hk : I.k = 0)
    (L : Vec ℤ I.n → Prop)
    (existsL : ∃ x, L x ∧ x I.a = 0) : PotentialOptimum I.g I.P I.a L I.vacant := by
  obtain ⟨G,add,fin,g,n,e,k,P,a,h⟩ := I
  change e = 0 at he
  change k = 0 at hk
  subst e k
  have hc : P.D.Connected := h.2
  unfold ArcEndpoints.Connected at hc
  have hb : (SimpleGraph.fromRel fun u v ↦ ∃ i, P.D.tail i = u ∧ P.D.head i = v) = ⊥ := by
    ext u v
    simp [SimpleGraph.fromRel]
  rw [hb] at hc
  have hs := SimpleGraph.preconnected_bot_iff_subsingleton.mp hc.preconnected
  have hn : n ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.mpr hs
  let X : TableAssignment G 0 0 := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩
  have hz (Y : TableAssignment G 0 0) : totalLabel P Y = 0 := by
    simp [totalLabel,IP.evaluate]
  change PotentialOptimum g P a L (if P.target = 0 then withResult _ else noResult)
  split
  next ht =>
    obtain ⟨x,hx,ha⟩ := existsL
    refine .inr ⟨x,X,?_,⟨hx,⟨⟨ha,funext fun i ↦ i.elim0,funext fun i ↦ i.elim0⟩,
      fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩,(hz X).trans ht.symm⟩,?_⟩
    · unfold potentialOutput tableOutput
      congr 2
      · apply Value.vec_eq (by rw [optimizationOverPotentials_aux_trim_length]; exact (Nat.sub_eq_zero_of_le hn).symm)
        exact fun i _ _ ↦ i.elim0
      · congr 1 <;> exact Value.vec_eq rfl fun i _ _ ↦ i.elim0
    · intro _ Y _
      simp [TableGraph.cost,IP.evaluate]
  next ht => exact .inl ⟨rfl,fun _ Y hy ↦ ht (hy.2.2.symm.trans (hz Y))⟩

end optimizationOverPotentials_aux_Instance

section
variable {Ω : Type 1} {I : Ω → Job} {s : Ω → Value} {A : optimizationOverPotentials_aux_Ord}

-- A label is zero exactly when adding it to itself leaves it unchanged.
private theorem optimizationOverPotentials_aux_vacant {B : Scale Ω} (base : Prog B s (fun i ↦ (I i).raw)) :
    Prog B s (fun i ↦ (I i).vacant) := by
  let a := fun i ↦ (I i).g.symm (I i).P.target
  let C := fun i ↦ (I i).P.target = 0
  have t := base.fst.snd.fst.snd.snd
  have g := base.fst.snd.fst.fst
  have test : Prog B s (fun i ↦ .bit (decide (C i))) := by
    refine (((g.get (j := a) t).get (j := a) t).eq t).congr fun i ↦ ?_
    simp [a,C,← Fin.ext_iff]
  apply test.branch
  · let l := (Subtype.val : Subtype C → Ω)
    have z := (base.pull l).fst.snd.snd.fst.snd.fst.fst
    exact (((base.pull l).snd.bool true).pair (z.pair (z.pair z))).congr
      fun i ↦ by rw [optimizationOverPotentials_aux_Instance.vacant,ite_eq_left i.2]; rfl
  · let l := (Subtype.val : {i // ¬C i} → Ω)
    have z := (base.pull l).snd.bool false
    exact (z.pair z).congr fun i ↦ by rw [optimizationOverPotentials_aux_Instance.vacant,ite_eq_right i.2]; rfl

private theorem optimizationOverPotentials_aux_start {ok : Ω → Value → Prop}
    (base : Prog (optimizationOverPotentials_aux_scale A I s) s (fun i ↦ (I i).raw))
    (vac : ∀ i, (I i).e = 0 → (I i).k = 0 → ok i (I i).vacant)
    (main : ∀ {Δ : Type 1} (f : Δ → Ω),
      Prog ((optimizationOverPotentials_aux_scale A I s).pull f) (s ∘ f) (fun _ ↦ Seed.seed true) →
      ∃ y, Prog ((optimizationOverPotentials_aux_scale A I s).pull f) (s ∘ f) y ∧ ∀ i, ok (f i) (y i)) :
    ∃ y, Prog (optimizationOverPotentials_aux_scale A I s) s y ∧ ∀ i, ok i (y i) := by
  let C := fun i ↦ (I i).e = 0
  refine optimizationOverPotentials_aux_branch (α := fun _ ↦ Value) (enc := fun _ ↦ id)
    (ok := ok) (P := C) base.fst.snd.snd.fst.fst.empty ?_ ?_
  · let l := (Subtype.val : Subtype C → Ω)
    let D := fun i : Subtype C ↦ (I (l i)).k = 0
    have menus := (base.pull l).fst.snd.snd.snd
    refine optimizationOverPotentials_aux_branch (α := fun _ ↦ Value) (enc := fun _ ↦ id)
      (ok := ok ∘ l) (P := D) menus.empty ?_ ?_
    · let f := (l ∘ (Subtype.val : Subtype D → Subtype C))
      exact ⟨_,optimizationOverPotentials_aux_vacant (I := I ∘ f) (base.pull f),fun i ↦ vac _ i.1.2 i.2⟩
    · let t := (Subtype.val : {i // ¬D i} → Subtype C)
      let f := l ∘ t
      let j := fun i ↦ (⟨0,Nat.pos_of_ne_zero i.2⟩ : Fin (I (f i)).k)
      have a := (menus.pull t).get (j := j) (base.pull f).snd.zero
      exact main f (a.snd.snd.seed fun i ↦ ((I (f i)).P.table (j i)).nonempty)
  · let l := (Subtype.val : {i // ¬C i} → Ω)
    exact main l ((base.pull l).fst.snd.snd.fst.snd.snd.seed fun i ↦ Nat.pos_of_ne_zero i.2)

end

/-! ### Uniform programs and the common coefficient -/

private theorem optimizationOverPotentials_aux_solver (A : optimizationOverPotentials_aux_Ord) :
    ∃ y, Prog (optimizationOverPotentials_aux_scale A id optimizationOverPotentials_aux_Instance.raw)
      optimizationOverPotentials_aux_Instance.raw y ∧ ∀ i : Job, i.full (y i) := by
  have src : Prog (optimizationOverPotentials_aux_scale A id optimizationOverPotentials_aux_Instance.raw)
      optimizationOverPotentials_aux_Instance.raw optimizationOverPotentials_aux_Instance.raw :=
    optimizationOverPotentials_aux_Prog.source (x := fun i : Job ↦ i.P.input i.g) (y := fun i ↦ .idx i.a.val)
      (optimizationOverPotentials_aux_words A id _) (optimizationOverPotentials_aux_Bound.base.mono fun _ ↦ Nat.le_add_left ..)
  refine optimizationOverPotentials_aux_start (I := id) (A := A) (ok := optimizationOverPotentials_aux_Instance.full) src ?_ ?_
  · exact fun i he hk ↦ i.vacant_ok he hk _ ⟨0,trivial,rfl⟩
  · exact fun f h ↦ optimizationOverPotentials_aux_full (I := f) (s := optimizationOverPotentials_aux_Instance.raw ∘ f) (A := A)
      (src.pull f) (src.pull f) h

private abbrev optimizationOverPotentials_aux_Centered := Σ I : Job, {x : Vec ℤ I.n // x I.a = 0}

private def optimizationOverPotentials_aux_data (i : optimizationOverPotentials_aux_Centered) :=
  i.1.raw.pair (withoutAnchor i.1.a i.2.val)

private theorem optimizationOverPotentials_aux_subroutine (A : optimizationOverPotentials_aux_Ord) :
    ∃ y, Prog (optimizationOverPotentials_aux_scale A Sigma.fst optimizationOverPotentials_aux_data) optimizationOverPotentials_aux_data y ∧
      ∀ i : optimizationOverPotentials_aux_Centered, i.1.limited i.2.val (y i) := by
  let B := optimizationOverPotentials_aux_scale A Sigma.fst optimizationOverPotentials_aux_data
  have hn : Bound B.m B.t (fun i ↦ i.1.n) :=
    (optimizationOverPotentials_aux_dim A Sigma.fst optimizationOverPotentials_aux_data).mono fun i ↦ by unfold TableGraph.dimensions; omega
  have hw : Bound B.m B.t (fun i ↦ (withoutAnchor i.1.a i.2.val).words) := by
    refine ((hn.add hn).add (.const 1)).mono fun i ↦ ?_
    simp [withoutAnchor,Value.integerVector,Value.rats,Value.words,optimizationOverPotentials_aux_trim_length]
    omega
  have src : Prog B optimizationOverPotentials_aux_data optimizationOverPotentials_aux_data :=
    optimizationOverPotentials_aux_Prog.source (x := fun i : optimizationOverPotentials_aux_Centered ↦ i.1.raw)
      (y := fun i ↦ withoutAnchor i.1.a i.2.val)
      (((optimizationOverPotentials_aux_words A Sigma.fst optimizationOverPotentials_aux_data).add hw).add (.const 1))
      (optimizationOverPotentials_aux_Bound.base.mono fun _ ↦ Nat.le_add_left ..)
  refine optimizationOverPotentials_aux_start (I := Sigma.fst) (A := A) (s := optimizationOverPotentials_aux_data)
    (ok := fun i ↦ i.1.limited i.2.val) src.fst ?_ ?_
  · intro i he hk
    refine i.1.vacant_ok he hk _ ⟨i.2.val,fun v ↦ ?_,i.2.property⟩
    exact ⟨i.1.orderSize-1,by omega,by omega⟩
  · exact fun f h ↦ optimizationOverPotentials_aux_chains (A := A) (I := Sigma.fst ∘ f) (s := optimizationOverPotentials_aux_data ∘ f)
      (x := fun i ↦ (f i).2.val) (src.pull f) (src.fst.pull f) h (src.snd.pull f)
      (fun i ↦ (f i).2.property)

private theorem optimizationOverPotentials_aux_factor {z n c w d h k : ℕ}
    (hz : z ≤ (n+c+w+2)^d) (hk : d ≤ k) (hh : d ≤ h) :
    z ≤ (c+1)^h * (n+w+2)^k := by
  have le : n+c+w+2 ≤ (c+1)*(n+w+2) := by
    rw [add_mul,one_mul]
    have := Nat.le_mul_of_pos_right c (show 0 < n+w+2 by omega)
    omega
  refine hz.trans ((Nat.pow_le_pow_left le _).trans ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hh) (Nat.pow_le_pow_right (by omega) hk)

/-- Theorem 6.1 (Optimization over potentials).
For fixed G and explicit tables satisfying Definition 4.1, solve (3.1)–(3.2). Return optimal
integral potentials, traces and labels, or report infeasibility, in deterministic strongly
polynomial time. Both the full algorithm and its three-chain subroutine work uniformly
over numbered groups with degrees computable from the order and a common coefficient per G. -/
theorem optimizationOverPotentials :
    ∃ (p chains : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      let d := time (Fintype.card G)
      let b := bits (Fintype.card G)
      ∀ {n e k : ℕ} (g : Fin (Fintype.card G) ≃ G)
        (P : TableGraph G n e k) (anchor : Fin n), P.Valid → P.D.Connected →
        let input := Value.pair (P.input g) (.idx anchor.val)
        ThreeChainApplication chains d b C g P anchor input ∧
        Runs p d b P.dimensions input (PotentialOptimum g P anchor (fun _ ↦ True)) C := by
  obtain ⟨A⟩ := optimizationOverPotentials_aux_ordinary_solver
  obtain ⟨y,⟨p,t,run,⟨d,hd,ht⟩,⟨b,hb,hw⟩⟩,ok⟩ := optimizationOverPotentials_aux_solver A
  obtain ⟨z,⟨q,u,exec,⟨d',hd',hu⟩,⟨b',hb',hv⟩⟩,good⟩ := optimizationOverPotentials_aux_subroutine A
  let D := fun m ↦ d m + d' m
  let B := fun m ↦ b m + b' m
  refine ⟨p,q,D,B,Primrec.nat_add.to_comp.comp hd hd',Primrec.nat_add.to_comp.comp hb hb',?_⟩
  intro G add fin
  let m := Fintype.card G
  let c := A.coeff G
  refine ⟨(c+1)^(D m + B m),?_⟩
  dsimp only
  intro n e k g P a valid connected
  let I : Job := ⟨G,add,fin,g,n,e,k,P,a,valid,connected⟩
  constructor
  · intro x X hx _
    let i : optimizationOverPotentials_aux_Centered := ⟨I,x,hx.1.1⟩
    refine ⟨u i,z i,exec i,(Seed.Integral.noCalls (exec i)).1,?_,?_,good i⟩
    · exact optimizationOverPotentials_aux_factor (w := 0) (n := P.dimensions) (c := c) (d := d' m) (hu i)
        (Nat.le_add_left ..) ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
    · exact optimizationOverPotentials_aux_factor (n := P.dimensions) (c := c) (w := (optimizationOverPotentials_aux_data i).width) (d := b' m)
        (hv i) (Nat.le_add_left ..) ((Nat.le_add_left ..).trans (Nat.le_add_left ..))
  · refine ⟨t I,y I,run I,(Seed.Integral.noCalls (run I)).1,?_,?_,ok I⟩
    · exact optimizationOverPotentials_aux_factor (w := 0) (n := P.dimensions) (c := c) (d := d m) (ht I)
        (Nat.le_add_right ..) ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    · exact optimizationOverPotentials_aux_factor (n := P.dimensions) (c := c) (w := I.raw.width) (d := b m)
        (hw I) (Nat.le_add_right ..) ((Nat.le_add_right ..).trans (Nat.le_add_left ..))

end GroupConstrainedIP

end GroupOptimization
