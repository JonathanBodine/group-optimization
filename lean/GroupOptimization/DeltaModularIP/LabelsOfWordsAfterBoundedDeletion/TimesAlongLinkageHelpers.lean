import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.Definitions
import GroupOptimization.DeltaModularIP.Shared.Flow.TimeChoice

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

/- The integral split flow can also be recorded as a permutation. A copy of
the terminal is inserted between consecutive paths, and unused states are fixed.
The column for a state is indexed by its mate, making the costs symmetric. -/
private def timesAlongLinkage_aux_star : Fin n ⊕ State V → Fin n ⊕ State V
  | .inl i => .inl i
  | .inr x => .inr (mate x)

omit [Fintype V] in
private lemma timesAlongLinkage_aux_inv :
    Function.Involutive (timesAlongLinkage_aux_star (n := n) (V := V)) := by
  rintro (i | x)
  · rfl
  · exact congrArg Sum.inr (signsAlongTheDoubleCover_aux_mate x)

omit [Fintype E] [Fintype V] in
private lemma timesAlongLinkage_aux_rev (R : Fin k → Path Ψ) (e : E) (x y : State V) :
    weight R e (mate y) (mate x) = weight R e x y := by
  have iff : OnTraversal R e (mate y) (mate x) ↔ OnTraversal R e x y := by
    simp only [OnTraversal, signsAlongTheDoubleCover_aux_mate, or_comm]
  simp only [weight,iff]

private def timesAlongLinkage_aux_allowed (D : DenseContacts H q d b₀ r₀ n k η) :
    Fin n ⊕ State V → Fin n ⊕ State V → ℕ → Prop
  | .inl _, .inl _, _ => False
  | .inr x, .inl _, w | .inl _, .inr x, w => x ∈ mates D.S ∧ w = 0
  | .inr x, .inr y, w => (y = mate x ∧ w = 0) ∨
      ∃ e, D.Ψ.arc e x (mate y) ∧ weight D.R e x (mate y) = w

omit [Fintype E] [Fintype V] in
private lemma timesAlongLinkage_aux_flip (D : DenseContacts H q d b₀ r₀ n k η)
    {x y : Fin n ⊕ State V} {w : ℕ} (h : timesAlongLinkage_aux_allowed D x y w) :
    timesAlongLinkage_aux_allowed D y x w := by
  cases x <;> cases y <;> try exact h
  rename_i x y
  rcases h with ⟨rfl,rfl⟩ | ⟨e,ha,rfl⟩
  · exact Or.inl ⟨(signsAlongTheDoubleCover_aux_mate _).symm,rfl⟩
  · refine Or.inr ⟨e,?_,?_⟩
    · simpa only [signsAlongTheDoubleCover_aux_mate] using (D.closed.2 _ _ _).mp ha
    · simpa only [signsAlongTheDoubleCover_aux_mate] using timesAlongLinkage_aux_rev D.R e x (mate y)

private def timesAlongLinkage_aux_price (D : DenseContacts H q d b₀ r₀ n k η)
    (x y : Fin n ⊕ State V) : ℕ :=
  if timesAlongLinkage_aux_allowed D x y 0 then 0
  else if timesAlongLinkage_aux_allowed D x y 1 then 1 else totalWeight D.R D.P + 1

omit [Fintype V] [Fintype E] in
private lemma timesAlongLinkage_aux_price_le (D : DenseContacts H q d b₀ r₀ n k η)
    {x y : Fin n ⊕ State V} {w : ℕ} (h : timesAlongLinkage_aux_allowed D x y w) :
    timesAlongLinkage_aux_price D x y ≤ w := by
  have bound : w ≤ 1 := by
    cases x <;> cases y <;> simp only [timesAlongLinkage_aux_allowed] at h
    · omega
    · omega
    · rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
      · decide
      · unfold weight; split <;> decide
  unfold timesAlongLinkage_aux_price
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl <;> simp [h]
  split <;> decide

omit [Fintype E] in
private lemma timesAlongLinkage_aux_assign (D : DenseContacts H q d b₀ r₀ n k η) :
    ∃ (τ : Fin n ⊕ State V → Fin n ⊕ State V) (p : Fin n ⊕ State V → ℝ),
      Function.Bijective τ ∧
      (∀ x y w, timesAlongLinkage_aux_allowed D x y w → p x + p y ≤ w) ∧
      2 * ∑ x, p x = ∑ x, (timesAlongLinkage_aux_price D x
        (timesAlongLinkage_aux_star (τ x)) : ℝ) := by
  let I := Fin n ⊕ State V
  let cost := fun x y ↦ (timesAlongLinkage_aux_price D x y : ℤ)
  have sym (x y) : cost x y = cost y x := by
    have h (w) : timesAlongLinkage_aux_allowed D x y w ↔ timesAlongLinkage_aux_allowed D y x w :=
      ⟨timesAlongLinkage_aux_flip D,timesAlongLinkage_aux_flip D⟩
    simp only [cost,timesAlongLinkage_aux_price,h]
  obtain ⟨σ,u,bij,_,ok,hit⟩ := Flow.assignment (fun _ _ : I ↦ True) Finset.univ
    (fun _ _ _ ↦ trivial) cost sym ⟨id,Set.bijOn_id _,fun _ _ ↦ trivial⟩
  have perm : Function.Bijective σ := by
    simpa only [Finset.coe_univ,Set.bijOn_univ] using bij
  let p := fun x ↦ (u x : ℝ) / 2
  refine ⟨timesAlongLinkage_aux_star ∘ σ,p,
    timesAlongLinkage_aux_inv.bijective.comp perm,?_,?_⟩
  · intro x y w h
    have a := ok x (Finset.mem_univ _) y (Finset.mem_univ _) trivial
    have b : cost x y ≤ (w : ℤ) := by unfold cost; exact_mod_cast timesAlongLinkage_aux_price_le D h
    have le : u x + u y ≤ 2*(w : ℤ) := by omega
    have : (u x : ℝ) + u y ≤ 2*(w : ℝ) := by exact_mod_cast le
    unfold p
    linarith
  · have step (x) : p x + p (σ x) =
        (timesAlongLinkage_aux_price D x (timesAlongLinkage_aux_star
          ((timesAlongLinkage_aux_star ∘ σ) x)) : ℝ) := by
      rw [Function.comp_apply, timesAlongLinkage_aux_inv (σ x)]
      have a := hit x (Finset.mem_univ _)
      have : (u x : ℝ) + u (σ x) = 2*(timesAlongLinkage_aux_price D x (σ x) : ℝ) := by
        exact_mod_cast a
      unfold p
      linarith
    simp_rw [← step]
    have ep : (∑ x, p (σ x)) = ∑ x, p x := Equiv.sum_comp (Equiv.ofBijective σ perm) p
    rw [Finset.sum_add_distrib, ep, two_mul]

private def timesAlongLinkage_aux_pay (D : DenseContacts H q d b₀ r₀ n k η)
    (i : Fin n) (j : Fin (D.P i).length) : ℝ :=
  weight D.R ((D.P i).edge j) ((D.P i).vertex j.castSucc) ((D.P i).vertex j.succ)

private def timesAlongLinkage_aux_val (D : DenseContacts H q d b₀ r₀ n k η)
    (p : Fin n ⊕ State V → ℝ) (i : Fin n) :=
  2 * p (.inl i) + ∑ j, (p (.inr ((D.P i).vertex j)) + p (.inr (mate ((D.P i).vertex j))))

omit [Fintype E] [Fintype V] in
private lemma timesAlongLinkage_aux_path (D : DenseContacts H q d b₀ r₀ n k η)
    (p : Fin n ⊕ State V → ℝ)
    (ok : ∀ x y w, timesAlongLinkage_aux_allowed D x y w → p x + p y ≤ w) (i : Fin n) :
    timesAlongLinkage_aux_val D p i ≤ ∑ j, timesAlongLinkage_aux_pay D i j ∧
    (timesAlongLinkage_aux_val D p i = ∑ j, timesAlongLinkage_aux_pay D i j →
      p (.inl i) + p (.inr (mate (D.P i).first)) = 0 ∧
      p (.inl i) + p (.inr (D.P i).last) = 0 ∧
      ∀ j : Fin (D.P i).length, p (.inr ((D.P i).vertex j.castSucc)) +
        p (.inr (mate ((D.P i).vertex j.succ))) = timesAlongLinkage_aux_pay D i j) := by
  have a : p (.inl i) + p (.inr (mate (D.P i).first)) ≤ 0 := by
    simpa only [Nat.cast_zero] using ok (.inl i) (.inr (mate (D.P i).first)) 0
      ⟨⟨_,(D.lightest.1.1 i).1,rfl⟩,rfl⟩
  have b : p (.inl i) + p (.inr (D.P i).last) ≤ 0 := by
    simpa only [Nat.cast_zero] using ok (.inl i) (.inr (D.P i).last) 0
      ⟨(D.lightest.1.1 i).2,rfl⟩
  let t := fun j : Fin (D.P i).length ↦ p (.inr ((D.P i).vertex j.castSucc)) +
    p (.inr (mate ((D.P i).vertex j.succ)))
  have le (j) : t j ≤ timesAlongLinkage_aux_pay D i j := by
    apply ok
    right
    rw [signsAlongTheDoubleCover_aux_mate]
    exact ⟨_,(D.P i).inside.2 j,rfl⟩
  have eq : timesAlongLinkage_aux_val D p i = p (.inl i) + p (.inr (mate (D.P i).first)) +
      (p (.inl i) + p (.inr (D.P i).last)) + ∑ j, t j := by
    unfold timesAlongLinkage_aux_val
    rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc (fun j ↦ p (.inr ((D.P i).vertex j))),
      Fin.sum_univ_succ (fun j ↦ p (.inr (mate ((D.P i).vertex j))))]
    simp only [t, Finset.sum_add_distrib, Walk.first, Walk.last]
    ring
  have c := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ le j)
  refine ⟨by linarith, fun e ↦ ⟨by linarith, by linarith, ?_⟩⟩
  exact fun j ↦ (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ ↦ le j)).mp
    (by linarith) j (Finset.mem_univ _)

omit [Fintype E] in
private lemma timesAlongLinkage_aux_bound (D : DenseContacts H q d b₀ r₀ n k η)
    (p : Fin n ⊕ State V → ℝ)
    (ok : ∀ x y w, timesAlongLinkage_aux_allowed D x y w → p x + p y ≤ w) :
    2 * ∑ x, p x ≤ totalWeight D.R D.P ∧
    ((totalWeight D.R D.P : ℝ) ≤ 2 * ∑ x, p x →
      (∀ i, timesAlongLinkage_aux_val D p i = ∑ j, timesAlongLinkage_aux_pay D i j) ∧
      (∀ x, (∀ i, x ∉ (D.P i).states) → p (.inr x) + p (.inr (mate x)) = 0)) := by
  let f := fun t : Σ i, Fin ((D.P i).length + 1) ↦ (D.P t.1).vertex t.2
  let B := Finset.univ.image f
  let a := fun x ↦ p (.inr x) + p (.inr (mate x))
  have nonpos (x) : a x ≤ 0 := by
    simpa only [Nat.cast_zero] using ok (.inr x) (.inr (mate x)) 0 (Or.inl ⟨rfl,rfl⟩)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ he
    obtain rfl : i = u := Classical.byContradiction fun h ↦ Set.disjoint_left.mp
      (D.lightest.1.2 h) (Set.mem_range_self j) ⟨v,he.symm⟩
    exact congrArg (Sigma.mk i) ((D.P i).simple he)
  have all : ∑ x, a x = 2 * ∑ x, p (.inr x) := by
    have perm := (Function.Involutive.bijective (signsAlongTheDoubleCover_aux_mate (V := V)))
    have eq : ∑ x, p (.inr (mate x)) = ∑ x, p (.inr x) :=
      Equiv.sum_comp (Equiv.ofBijective mate perm) (fun x ↦ p (.inr x))
    simp only [a,Finset.sum_add_distrib,eq,two_mul]
  have visits : ∑ x ∈ B, a x = ∑ i, ∑ j, a ((D.P i).vertex j) := by
    rw [Finset.sum_image inj.injOn, Fintype.sum_sigma]
  have eq : 2 * ∑ x, p x = (∑ i, timesAlongLinkage_aux_val D p i) + ∑ x ∈ Bᶜ, a x := by
    have split := Finset.sum_add_sum_compl B a
    rw [visits, all] at split
    rw [Fintype.sum_sum_type]
    unfold timesAlongLinkage_aux_val
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [a] at split ⊢
    linarith
  have npos := Finset.sum_nonpos (s := Bᶜ) fun x _ ↦ nonpos x
  have cost : (totalWeight D.R D.P : ℝ) = ∑ i, ∑ j, timesAlongLinkage_aux_pay D i j := by
    simp only [totalWeight, timesAlongLinkage_aux_pay, Nat.cast_sum]
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    (timesAlongLinkage_aux_path D p ok i).1)
  refine ⟨by linarith, fun h ↦ ⟨?_,?_⟩⟩
  · exact fun i ↦ (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ ↦
      (timesAlongLinkage_aux_path D p ok i).1)).mp (by linarith) i (Finset.mem_univ _)
  · intro x hx
    have mem : x ∈ Bᶜ := by
      apply Finset.mem_compl.mpr
      intro inB
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp inB
      exact hx i (Set.mem_range_self j)
    exact (Finset.sum_eq_zero_iff_of_nonpos (s := Bᶜ) (fun x _ ↦ nonpos x)).mp
      (by linarith) x mem

omit [Fintype V] in
private lemma timesAlongLinkage_aux_unique
    {τ : Fin n ⊕ State V → Fin n ⊕ State V} (inj : Function.Injective τ)
    (i j : Fin n) (a b : ℕ)
    (hi : ∀ t, 0 < t → t ≤ a → ∀ k, τ^[t] (.inl i) ≠ .inl k)
    (hj : ∀ t, 0 < t → t ≤ b → ∀ k, τ^[t] (.inl j) ≠ .inl k)
    (he : τ^[a] (.inl i) = τ^[b] (.inl j)) : i = j ∧ a = b := by
  have lt {i j : Fin n} {a b : ℕ}
      (h : ∀ t, 0 < t → t ≤ b → ∀ k, τ^[t] (.inl j) ≠ .inl k)
      (e : τ^[a] (.inl i) = τ^[b] (.inl j)) (l : a < b) : False := by
    rw [show b = a + (b-a) by omega, Function.iterate_add_apply] at e
    exact h (b-a) (by omega) (by omega) i ((inj.iterate a) e.symm)
  obtain rfl : a = b := le_antisymm (le_of_not_gt (lt hi he.symm)) (le_of_not_gt (lt hj he))
  exact ⟨Sum.inl.inj ((inj.iterate a) he),rfl⟩

private lemma timesAlongLinkage_aux_trace
    {τ : Fin n ⊕ State V → Fin n ⊕ State V} (inj : Function.Injective τ)
    (i : Fin n) (no : ∀ j, τ (.inl i) ≠ .inl j) :
    ∃ (m : ℕ) (v : Fin (m+1) → State V),
      (∀ j, τ^[j.val+1] (.inl i) = .inr (v j)) ∧
      (∃ k, τ (.inr (v (Fin.last m))) = .inl k) := by
  let p (m : ℕ) := ∃ j, τ^[m+2] (.inl i) = .inl j
  have ex : ∃ m, p m := by
    by_contra hn
    have avoid (t : ℕ) (ht : 0 < t) (j) : τ^[t] (.inl i) ≠ .inl j := by
      cases t with
      | zero => omega
      | succ t =>
        cases t with
        | zero => exact no j
        | succ t => exact fun h ↦ hn ⟨t,j,h⟩
    apply not_injective_infinite_finite (fun t : ℕ ↦ τ^[t] (.inl i))
    exact fun a b h ↦ (timesAlongLinkage_aux_unique inj i i a b
      (fun t ht _ ↦ avoid t ht) (fun t ht _ ↦ avoid t ht) h).2
  let m := Nat.find ex
  have states (j : Fin (m+1)) : ∃ x, τ^[j.val+1] (.inl i) = .inr x := by
    cases h : τ^[j.val+1] (.inl i) with
    | inr x => exact ⟨x,rfl⟩
    | inl k =>
      by_cases he : j.val = 0
      · rw [he] at h
        exact (no k h).elim
      have hlt : j.val - 1 < m := by omega
      rw [show j.val+1 = j.val-1+2 by omega] at h
      exact (Nat.find_min ex hlt ⟨k,h⟩).elim
  choose v hv using states
  obtain ⟨k,hk⟩ := Nat.find_spec ex
  refine ⟨m,v,hv,k,?_⟩
  rw [← hv, ← Function.iterate_succ_apply' τ]
  exact hk

omit [Fintype V] in
private lemma timesAlongLinkage_aux_early
    {τ : Fin n ⊕ State V → Fin n ⊕ State V} {i : Fin n} {m : ℕ}
    {v : Fin (m+1) → State V}
    (h : ∀ j, τ^[j.val+1] (.inl i) = .inr (v j)) (l : Fin (m+1)) :
    ∀ t, 0 < t → t ≤ l.val+1 → ∀ k, τ^[t] (.inl i) ≠ .inl k := by
  intro t ht he k
  have eq := h ⟨t-1,by omega⟩
  rw [show (⟨t-1,by omega⟩ : Fin (m+1)).val + 1 = t from Nat.sub_add_cancel ht] at eq
  rw [eq]
  simp

omit [Fintype E] in
private lemma timesAlongLinkage_aux_extract (D : DenseContacts H q d b₀ r₀ n k η)
    {τ : Fin n ⊕ State V → Fin n ⊕ State V} (inj : Function.Injective τ)
    (c : Fin n ⊕ State V → ℕ)
    (ok : ∀ x, timesAlongLinkage_aux_allowed D x (timesAlongLinkage_aux_star (τ x)) (c x))
    (i : Fin n) :
    ∃ P : Path D.Ψ, P.first ∈ D.S ∧ P.last ∈ mates D.S ∧
      (∀ j, τ^[j.val+1] (.inl i) = .inr (P.vertex j)) ∧
      ∀ j : Fin P.length, weight D.R (P.edge j) (P.vertex j.castSucc) (P.vertex j.succ) =
        c (.inr (P.vertex j.castSucc)) := by
  have no (j) (e : τ (.inl i) = .inl j) : False := by
    have h := ok (.inl i)
    rw [e] at h
    exact h
  obtain ⟨m,v,hv,k',last⟩ := timesAlongLinkage_aux_trace inj i no
  have vi : Function.Injective v := by
    intro l r e
    have eq := (hv l).trans ((congrArg Sum.inr e).trans (hv r).symm)
    have h := (timesAlongLinkage_aux_unique inj i i _ _
      (timesAlongLinkage_aux_early hv l) (timesAlongLinkage_aux_early hv r) eq).2
    exact Fin.ext (Nat.succ.inj h)
  have start : v 0 ∈ D.S := by
    have h := ok (.inl i)
    rw [show τ (.inl i) = .inr (v 0) from hv 0] at h
    obtain ⟨⟨x,hx,he⟩,_⟩ := h
    change mate x = mate (v 0) at he
    have eq := (Function.Involutive.injective (signsAlongTheDoubleCover_aux_mate (V := V))) he
    exact eq ▸ hx
  have stop : v (Fin.last m) ∈ mates D.S := by
    have h := ok (.inr (v (Fin.last m)))
    rw [last] at h
    exact h.1
  have step (j : Fin m) : ∃ e, D.Ψ.arc e (v j.castSucc) (v j.succ) ∧
      weight D.R e (v j.castSucc) (v j.succ) = c (.inr (v j.castSucc)) := by
    have next : τ (.inr (v j.castSucc)) = .inr (v j.succ) := by
      rw [← hv, ← Function.iterate_succ_apply' τ]
      exact hv j.succ
    have h := ok (.inr (v j.castSucc))
    rw [next] at h
    simp only [timesAlongLinkage_aux_star,timesAlongLinkage_aux_allowed,
      signsAlongTheDoubleCover_aux_mate] at h
    rcases h with ⟨eq,_⟩ | h
    · have e := vi ((Function.Involutive.injective (signsAlongTheDoubleCover_aux_mate (V := V))) eq)
      exact (Nat.ne_of_gt (Nat.lt_succ_self j.val) (congrArg Fin.val e)).elim
    · exact h
  choose e he hw using step
  have sub : Set.range v ⊆ D.Ψ.states := by
    rintro _ ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => exact D.terminals.1 start
    | succ j => exact (D.Ψ.valid (he j)).2.1
  exact ⟨⟨⟨m,v,e⟩,⟨sub,he⟩,vi⟩,start,stop,hv,hw⟩

omit [Fintype E] in
private lemma timesAlongLinkage_aux_min (D : DenseContacts H q d b₀ r₀ n k η)
    {τ : Fin n ⊕ State V → Fin n ⊕ State V} (inj : Function.Injective τ) :
    totalWeight D.R D.P ≤ ∑ x, timesAlongLinkage_aux_price D x
      (timesAlongLinkage_aux_star (τ x)) := by
  let c := fun x ↦ timesAlongLinkage_aux_price D x (timesAlongLinkage_aux_star (τ x))
  by_contra! lt
  have ok (x) : timesAlongLinkage_aux_allowed D x (timesAlongLinkage_aux_star (τ x)) (c x) := by
    have le : c x < totalWeight D.R D.P :=
      (Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans_lt lt
    unfold c timesAlongLinkage_aux_price at le ⊢
    split
    · assumption
    split
    · assumption
    · split at le <;> first | contradiction | omega
  choose P hs ht hv hw using timesAlongLinkage_aux_extract D inj c ok
  have unique (i j) (l : Fin ((P i).length+1)) (r : Fin ((P j).length+1))
      (e : (P i).vertex l = (P j).vertex r) : i = j ∧ l.val = r.val := by
    have eq := (hv i l).trans ((congrArg Sum.inr e).trans (hv j r).symm)
    have h := timesAlongLinkage_aux_unique inj i j _ _
      (timesAlongLinkage_aux_early (hv i) l) (timesAlongLinkage_aux_early (hv j) r) eq
    exact ⟨h.1,Nat.succ.inj h.2⟩
  have hl : Linkage P D.S (mates D.S) := by
    refine ⟨fun i ↦ ⟨hs i,ht i⟩,fun i j h ↦ Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨l,rfl⟩ ⟨r,he⟩
    exact h (unique i j l r he.symm).1
  apply lt.not_ge
  apply le_trans (D.lightest.2 P hl)
  let f : (Σ i, Fin (P i).length) → Fin n ⊕ State V := fun x ↦
    .inr ((P x.1).vertex x.2.castSucc)
  have fi : Function.Injective f := by
    rintro ⟨i,l⟩ ⟨j,r⟩ he
    obtain ⟨rfl,h⟩ := unique i j l.castSucc r.castSucc (Sum.inr.inj he)
    exact congrArg (Sigma.mk i) (Fin.ext h)
  change totalWeight D.R P ≤ ∑ x, c x
  calc
    _ = ∑ x ∈ Finset.univ.image f, c x := by
      rw [Finset.sum_image fi.injOn, Fintype.sum_sigma]
      unfold totalWeight
      simp_rw [hw]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)

omit [Fintype E] [Fintype V] in
private lemma timesAlongLinkage_aux_arc (D : DenseContacts H q d b₀ r₀ n k η)
    (e : Arc V E) :
    e.φ.φ = e ∧ e.φ.tail = e.head.φ ∧ e.φ.head = e.tail.φ ∧
    e.φ.cost D.R = e.cost D.R ∧ e.φ.capacity n = e.capacity n ∧
    (e.Valid D.Ψ D.S → e.φ.Valid D.Ψ D.S) := by
  cases e with
  | split x =>
    simp only [Arc.φ, Arc.tail, Arc.head, Node.φ, Arc.cost, Arc.capacity, Arc.Valid,
      signsAlongTheDoubleCover_aux_mate, true_and]
    intro hx
    rw [← D.closed.1]
    exact ⟨x,hx,rfl⟩
  | step a x y =>
    simp only [Arc.φ, Arc.tail, Arc.head, Node.φ, Arc.cost, Arc.capacity, Arc.Valid,
      signsAlongTheDoubleCover_aux_mate,timesAlongLinkage_aux_rev,true_and]
    exact (D.closed.2 _ _ _).mp
  | enter x => exact ⟨by simp [Arc.φ,signsAlongTheDoubleCover_aux_mate],rfl,rfl,rfl,rfl,
      fun hx ↦ ⟨_,hx,rfl⟩⟩
  | exit x =>
    refine ⟨by simp [Arc.φ,signsAlongTheDoubleCover_aux_mate],rfl,rfl,rfl,rfl,?_⟩
    rintro ⟨y,hy,rfl⟩
    exact (show mate (mate y) ∈ D.S by rwa [signsAlongTheDoubleCover_aux_mate])

omit [Fintype E] in
private lemma timesAlongLinkage_aux_flow (D : DenseContacts H q d b₀ r₀ n k η)
    (e : Arc V E) : averageFlow D.P e.φ = averageFlow D.P e := by
  simp only [averageFlow,(timesAlongLinkage_aux_arc D e).1,add_comm]

private lemma timesAlongLinkage_aux_dual (D : DenseContacts H q d b₀ r₀ n k η) :
    ∃ f : Node V → ℝ,
      (∀ x, f x.φ = - f x) ∧
      (∀ i, ∀ e : Arc V E, e.On (D.P i) → f e.tail + e.cost D.R ≤ f e.head) ∧
      (∀ e : Arc V E, e.Valid D.Ψ D.S → (∀ x, e = .split x → ∀ i, x ∉ (D.P i).states) →
        f e.head ≤ f e.tail + e.cost D.R) := by
  obtain ⟨τ,p,bij,ok,eq⟩ := timesAlongLinkage_aux_assign D
  have ge : (totalWeight D.R D.P : ℝ) ≤ 2 * ∑ x, p x := by
    rw [eq,← Nat.cast_sum]
    exact_mod_cast timesAlongLinkage_aux_min D bij.1
  obtain ⟨tight,miss⟩ := (timesAlongLinkage_aux_bound D p ok).2 ge
  have onP (i) := (timesAlongLinkage_aux_path D p ok i).2 (tight i)
  have pos : 0 < n := by
    have hz : 0 < z (s₀ b₀ r₀) := by
      unfold z fenceK
      positivity
    have hp := D.density.1
    exact_mod_cast (lt_of_lt_of_le (by positivity) D.order : (0:ℝ) < n)
  let l : Fin n := ⟨0,pos⟩
  have term (i) (x) (hx : x ∈ mates D.S) : p (.inl i) + p (.inr x) ≤ 0 := by
    simpa only [Nat.cast_zero] using ok (.inl i) (.inr x) 0 ⟨hx,rfl⟩
  have same (i) : p (.inl i) = p (.inl l) := by
    have a := term i _ (D.lightest.1.1 l).2
    have b := term l _ (D.lightest.1.1 i).2
    linarith only [a,b,(onP i).2.1,(onP l).2.1]
  let f : Node V → ℝ
    | .source => -p (.inl l)
    | .sink => p (.inl l)
    | .minus x => p (.inr (mate x))
    | .plus x => -p (.inr x)
  refine ⟨f,?_,?_,?_⟩
  · intro x
    cases x <;> simp [f,Node.φ,signsAlongTheDoubleCover_aux_mate]
  · intro i e h
    cases e with
    | split x =>
      have a := ok (.inr x) (.inr (mate x)) 0 (Or.inl ⟨rfl,rfl⟩)
      simp only [Arc.head, Arc.tail, Arc.cost, f, Nat.cast_zero] at a ⊢
      linarith
    | step a x y =>
      obtain ⟨j,rfl,rfl,rfl⟩ := h
      have e := (onP i).2.2 j
      simp only [Arc.head, Arc.tail, Arc.cost, f, timesAlongLinkage_aux_pay] at e ⊢
      linarith
    | enter x =>
      obtain rfl : x = (D.P i).first := h
      simp only [Arc.head, Arc.tail, Arc.cost, f]
      linarith only [(onP i).1,same i]
    | exit x =>
      obtain rfl : x = (D.P i).last := h
      simp only [Arc.head, Arc.tail, Arc.cost, f]
      linarith only [(onP i).2.1,same i]
  · intro e he hn
    cases e with
    | split x =>
      simp only [Arc.head, Arc.tail, Arc.cost, f]
      linarith only [miss x (hn x rfl)]
    | step a x y =>
      have h := ok (.inr x) (.inr (mate y)) (weight D.R a x y)
        (Or.inr ⟨a, by rw [signsAlongTheDoubleCover_aux_mate]; exact he,
          by rw [signsAlongTheDoubleCover_aux_mate]⟩)
      simp only [Arc.head, Arc.tail, Arc.cost, f]
      linarith
    | enter x =>
      simp only [Arc.head, Arc.tail, Arc.cost, f]
      linarith only [term l (mate x) ⟨x,he,rfl⟩]
    | exit x =>
      simp only [Arc.head, Arc.tail, Arc.cost, f]
      linarith only [term l x he]

omit [Fintype V] [Fintype E] in
lemma timesAlongLinkage_aux_used (D : DenseContacts H q d b₀ r₀ n k η)
    (e : Arc V E) (i : Fin n) (he : e.On (D.P i)) :
    1 ≤ ({j | e.On (D.P j)}.ncard : ℝ) := by
  have h : 0 < {j | e.On (D.P j)}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,he⟩
  exact_mod_cast (show 1 ≤ {j | e.On (D.P j)}.ncard from h)

omit [Fintype V] [Fintype E] in
private lemma timesAlongLinkage_aux_under (D : DenseContacts H q d b₀ r₀ n k η)
    (x : State V) (h : averageFlow D.P (.split x) < 1) :
    (∀ i, x ∉ (D.P i).states) ∨ (∀ i, mate x ∉ (D.P i).states) := by
  by_contra! hn
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hn
  have a := timesAlongLinkage_aux_used D (.split x) i hi
  have b := timesAlongLinkage_aux_used D (.split (mate x)) j hj
  simp only [averageFlow, Arc.φ] at h
  linarith

private lemma timesAlongLinkage_aux_feasible (D : DenseContacts H q d b₀ r₀ n k η) :
    ∃ f : Node V → ℝ, ∀ ξ ζ c, Residual D ξ ζ c → f ζ ≤ f ξ + c := by
  obtain ⟨f,rev,lo,hi⟩ := timesAlongLinkage_aux_dual D
  refine ⟨f,?_⟩
  rintro ξ ζ c ⟨e,he,⟨lt,rfl,rfl,rfl⟩ | ⟨pos,rfl,rfl,rfl⟩⟩
  · by_cases split : ∃ x, e = .split x
    · obtain ⟨x,rfl⟩ := split
      rcases timesAlongLinkage_aux_under D x lt with h | h
      · exact hi _ he (fun y eq ↦ by cases eq; exact h)
      · have a := hi _ ((timesAlongLinkage_aux_arc D _).2.2.2.2.2 he)
          (fun y eq ↦ by cases eq; exact h)
        have e := timesAlongLinkage_aux_arc D (.split x)
        rw [e.2.2.1,e.2.1,e.2.2.2.1,rev,rev] at a
        linarith
    · exact hi _ he (fun x eq ↦ (split ⟨x,eq⟩).elim)
  · have used : (∃ i, e.On (D.P i)) ∨ ∃ i, e.φ.On (D.P i) := by
      by_contra! h
      have a : {i | e.On (D.P i)} = ∅ := Set.eq_empty_of_forall_notMem h.1
      have b : {i | e.φ.On (D.P i)} = ∅ := Set.eq_empty_of_forall_notMem h.2
      simp [averageFlow,a,b] at pos
    rcases used with ⟨i,h⟩ | ⟨i,h⟩
    · linarith only [lo i e h]
    · have a := lo i e.φ h
      have t := timesAlongLinkage_aux_arc D e
      rw [t.2.1,t.2.2.1,t.2.2.2.1,rev,rev] at a
      linarith

private lemma timesAlongLinkage_aux_tel (W : Walk U ℝ) (f : U → ℝ) :
    (∑ j : Fin W.length, (W.edge j + f (W.vertex j.castSucc) - f (W.vertex j.succ))) =
      (∑ j, W.edge j) + f W.first - f W.last := by
  have eq := (Fin.sum_univ_succ (fun i ↦ f (W.vertex i))).symm.trans
    (Fin.sum_univ_castSucc (fun i ↦ f (W.vertex i)))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  unfold Walk.first Walk.last
  linarith

private lemma timesAlongLinkage_aux_extend (D : DenseContacts H q d b₀ r₀ n k η)
    (W : Walk (Node V) ℝ) (inj : Function.Injective W.vertex)
    (steps : ∀ j : Fin W.length, Residual D (W.vertex j.castSucc) (W.vertex j.succ) (W.edge j))
    (ζ : Node V) (c : ℝ) (arc : Residual D W.last ζ c) :
    ∃ T : Walk (Node V) ℝ, T.last = ζ ∧ Function.Injective T.vertex ∧
      (∀ j : Fin T.length, Residual D (T.vertex j.castSucc) (T.vertex j.succ) (T.edge j)) ∧
      ∑ j, T.edge j ≤ (∑ j, W.edge j) + c := by
  by_cases seen : ζ ∈ Set.range W.vertex
  · obtain ⟨l,rfl⟩ := seen
    let a : Fin l.val → Fin W.length := Fin.castLE (by omega)
    let b : Fin (l.val+1) → Fin (W.length+1) := Fin.castLE (by omega)
    let T : Walk (Node V) ℝ := ⟨l.val,W.vertex ∘ b,W.edge ∘ a⟩
    refine ⟨T,rfl,inj.comp (fun _ _ e ↦ Fin.ext (congrArg (@Fin.val (W.length+1)) e)),
      fun j ↦ steps (a j),?_⟩
    obtain ⟨f,ok⟩ := timesAlongLinkage_aux_feasible D
    let r := fun j : Fin W.length ↦ W.edge j + f (W.vertex j.castSucc) - f (W.vertex j.succ)
    have nonneg (j) : 0 ≤ r j := by
      unfold r
      linarith only [ok _ _ _ (steps j)]
    have le : (∑ j, r (a j)) ≤ ∑ j, r j := by
      have ha : Function.Injective a := fun _ _ h ↦ Fin.ext (congrArg (@Fin.val W.length) h)
      rw [← Finset.sum_image ha.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ nonneg j)
    have h : (∑ j, T.edge j) + f T.first - f T.last ≤ (∑ j, W.edge j) + f W.first - f W.last := by
      rw [← timesAlongLinkage_aux_tel, ← timesAlongLinkage_aux_tel]
      exact le
    rw [show T.first = W.first from rfl, show T.last = W.vertex l from rfl] at h
    linarith only [h,ok _ _ _ arc]
  · let T : Walk (Node V) ℝ := ⟨W.length+1,Fin.snoc W.vertex ζ,Fin.snoc W.edge c⟩
    refine ⟨T, by simp [T,Walk.last], Fin.snoc_injective_of_injective inj seen, ?_, ?_⟩
    · intro j
      change Fin (W.length+1) at j
      cases j using Fin.lastCases with
      | last =>
        simpa only [T,Walk.last,Fin.snoc_castSucc,Fin.snoc_last,Fin.succ_last] using arc
      | cast j =>
        simpa only [T,← Fin.castSucc_succ,Fin.snoc_castSucc] using steps j
    · change (∑ j : Fin (W.length+1), (Fin.snoc W.edge c : Fin (W.length+1) → ℝ) j) ≤ _
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last,le_refl]

private def timesAlongLinkage_aux_node (Ψ : Subgraph H) (x : Node V) :=
  x = .source ∨ x = .sink ∨ ∃ y ∈ Ψ.states, x = .minus y ∨ x = .plus y

omit [Fintype V] [Fintype E] in
private lemma timesAlongLinkage_aux_nodes (D : DenseContacts H q d b₀ r₀ n k η)
    {e : Arc V E} (he : e.Valid D.Ψ D.S) :
    timesAlongLinkage_aux_node D.Ψ e.tail ∧ timesAlongLinkage_aux_node D.Ψ e.head := by
  cases e with
  | split x => exact ⟨.inr (.inr ⟨_,he,.inl rfl⟩),.inr (.inr ⟨_,he,.inr rfl⟩)⟩
  | step a x y => exact ⟨.inr (.inr ⟨_,(D.Ψ.valid he).1,.inr rfl⟩),
      .inr (.inr ⟨_,(D.Ψ.valid he).2.1,.inl rfl⟩)⟩
  | enter x => exact ⟨.inl rfl,.inr (.inr ⟨_,D.terminals.1 he,.inl rfl⟩)⟩
  | exit x =>
    obtain ⟨y,hy,rfl⟩ := he
    have m : mate y ∈ D.Ψ.states := by
      rw [← D.closed.1]
      exact ⟨y,D.terminals.1 hy,rfl⟩
    exact ⟨.inr (.inr ⟨_,m,.inr rfl⟩),.inr (.inl rfl)⟩

private lemma timesAlongLinkage_aux_diff (D : DenseContacts H q d b₀ r₀ n k η)
    (θ : Node V → ℝ) (hθ : LeastWeights D θ) {x y c} (arc : Residual D x y c) :
    θ y ≤ θ x + c := by
  have nodes : timesAlongLinkage_aux_node D.Ψ x ∧ timesAlongLinkage_aux_node D.Ψ y := by
    obtain ⟨e,he,⟨_,rfl,rfl,_⟩ | ⟨_,rfl,rfl,_⟩⟩ := arc
    · exact timesAlongLinkage_aux_nodes D he
    · exact (timesAlongLinkage_aux_nodes D he).symm
  obtain ⟨W,hw,inj,steps,eq⟩ := (hθ x nodes.1).1
  obtain ⟨T,ht,ti,ts,le⟩ := timesAlongLinkage_aux_extend D W inj steps y c (hw ▸ arc)
  rw [eq]
  exact le_trans ((hθ y nodes.2).2 (show (∑ j, T.edge j) ∈ _ from ⟨T,ht,ti,ts,rfl⟩)) le

lemma timesAlongLinkage_aux_bar (D : DenseContacts H q d b₀ r₀ n k η)
    (θ : Node V → ℝ) (hθ : LeastWeights D θ) {x y c} (arc : Residual D x y c) :
    θbar θ y ≤ θbar θ x + c := by
  have rev : Residual D y.φ x.φ c := by
    obtain ⟨e,he,h⟩ := arc
    obtain ⟨_,a,b,t,m,v⟩ := timesAlongLinkage_aux_arc D e
    refine ⟨e.φ,v he,?_⟩
    rw [timesAlongLinkage_aux_flow, a,b,t,m]
    rcases h with ⟨h,rfl,rfl,rfl⟩ | ⟨h,rfl,rfl,rfl⟩
    · exact Or.inl ⟨h,rfl,rfl,rfl⟩
    · exact Or.inr ⟨h,rfl,rfl,rfl⟩
  unfold θbar
  linarith only [timesAlongLinkage_aux_diff D θ hθ arc, timesAlongLinkage_aux_diff D θ hθ rev]

omit [Fintype V] [Fintype E] in
lemma timesAlongLinkage_aux_valid {P : Path Ψ} {a x y} (h : P.Uses a x y) :
    Ψ.arc a x y := by
  obtain ⟨j,rfl,rfl,rfl⟩ := h
  exact P.inside.2 j

end
end GroupOptimization.DeltaModularIP.Words
end
