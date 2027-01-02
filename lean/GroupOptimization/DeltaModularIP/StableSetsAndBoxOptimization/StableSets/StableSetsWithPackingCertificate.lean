import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.OddCyclePackingLP
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.StableSetGap
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.StableSetsWithPackingCertificateHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

open oddCyclePackingLP_aux_Proof

namespace stableSetsWithPackingCertificate_aux_data

open Finset

private def stableSetsWithPackingCertificate_aux_missed (S : Finset (Fin n)) (C : Piece H) : ℕ :=
  (univ.filter fun i ↦ C.vertex i ∉ S ∧ C.vertex (SignedGraph.next i) ∉ S).card

private theorem stableSetsWithPackingCertificate_aux_count (S : Finset (Fin n))
    (ind : H.IsIndepSet ↑S) (C : Piece H) :
    charge (fun i ↦ if i ∈ S then -1 else 1) C =
      (stableSetsWithPackingCertificate_aux_missed S C : ℚ) := by
  let p : Fin n → ℚ := fun i ↦ if i ∈ S then -1 else 1
  have eq : univ.filter (visits C) = univ.map C.vertex := by
    ext i
    simp [visits,Set.mem_range]
  rw [charge,← sum_filter,eq,sum_map]
  let advance := @SignedGraph.next C.length
  have val (i) : (advance i).val = if i.val + 1 = C.length then 0 else i.val + 1 := by
    change (i.val + 1) % C.length = _
    split
    next eq => rw [eq,Nat.mod_self]
    exact Nat.mod_eq_of_lt (by omega)
  have inj : Function.Injective advance := by
    intro i j e
    have h := congrArg Fin.val e
    rw [val,val] at h
    apply Fin.ext
    split_ifs at h <;> omega
  have shift : ∑ i, p (C.vertex (advance i)) = ∑ i, p (C.vertex i) :=
    Equiv.sum_comp (Equiv.ofBijective advance inj.bijective_of_finite) (p ∘ C.vertex)
  have e : ∑ i, (p (C.vertex i) + p (C.vertex (advance i))) =
      2 * (stableSetsWithPackingCertificate_aux_missed S C : ℚ) := by
    unfold stableSetsWithPackingCertificate_aux_missed
    rw [mul_comm,← nsmul_eq_mul,← sum_const, sum_filter]
    apply sum_congr rfl
    intro i _
    have adj := C.edges i
    have sep : C.vertex i ∈ S → C.vertex (advance i) ∉ S :=
      fun h₁ h₂ ↦ ind h₁ h₂ (H.ne_of_adj adj) adj
    by_cases hi : C.vertex i ∈ S
    · simp [p,hi,sep hi]
    by_cases hj : C.vertex (SignedGraph.next i) ∈ S <;> norm_num [p,hi,hj,advance]
  rw [sum_add_distrib,shift,← two_mul] at e
  exact mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) e

private theorem stableSetsWithPackingCertificate_aux_identity {S : Finset (Fin n)}
    {P : Packing H ℚ} {w : Fin n → ℤ} (ind : H.IsIndepSet ↑S) (feas : P.Feasible w) :
    ∑ j, (stableSetsWithPackingCertificate_aux_missed S (P.piece j) : ℚ) * P.coeff j =
      (∑ i, (w i : ℚ)) - 2 * weight w S := by
  let p : Fin n → ℚ := fun i ↦ if i ∈ S then -1 else 1
  calc
    _ = ∑ j, charge p (P.piece j) * P.coeff j :=
      sum_congr rfl fun j _ ↦ congrArg (· * P.coeff j)
        (stableSetsWithPackingCertificate_aux_count S ind (P.piece j)).symm
    _ = ∑ i, p i * w i := by
      simp only [charge, visits,sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← feas.2 i,mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hi : i ∈ Set.range (P.piece j).vertex <;>
        simp only [hi,↓reduceIte,zero_mul,mul_zero]
    _ = ∑ i, ((w i : ℚ) - if i ∈ S then 2 * (w i : ℚ) else 0) := by
      apply sum_congr rfl
      intro i _
      unfold p
      split <;> ring
    _ = _ := by simp [weight,sum_sub_distrib,mul_sum]

private theorem stableSetsWithPackingCertificate_aux_hit {S : Finset (Fin n)}
    {P : Packing H ℚ} {w : Fin n → ℤ} (d : ℕ) (ind : H.IsIndepSet ↑S) (feas : P.Feasible w)
    (pos : 0 < P.total) (gap : (∑ i, (w i : ℚ)) - 2 * weight w S ≤ (d : ℚ) * P.total) :
    ∃ j, Odd (P.piece j).length ∧ 0 < P.coeff j ∧
      stableSetsWithPackingCertificate_aux_missed S (P.piece j) ≤ d := by
  by_contra none
  have le : ((d : ℚ) + 1) * P.total ≤ (∑ i, (w i : ℚ)) - 2 * weight w S := by
    rw [← stableSetsWithPackingCertificate_aux_identity ind feas, Packing.total, mul_sum]
    apply sum_le_sum
    intro j _
    have nn := feas.1 j
    split
    next odd =>
      rcases nn.eq_or_lt with eq|pos
      · rw [← eq,mul_zero,mul_zero]
      have gt : d + 1 ≤ stableSetsWithPackingCertificate_aux_missed S (P.piece j) :=
        Nat.succ_le_of_lt (lt_of_not_ge (fun h ↦ none ⟨j,odd,pos,h⟩))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast gt) nn
    rw [mul_zero]
    positivity
  linarith

private def stableSetsWithPackingCertificate_aux_branch (q : ℕ) (w : Fin n → ℤ)
    (S : Finset (Fin n)) (P : Packing H ℚ) : Prop :=
  H.IsIndepSet ↑S ∧ P.Feasible w ∧ P.size ≤ n ∧ (P.total : ℝ) = θ H w ∧
    (P.total = 0 → (∑ i, (w i : ℚ)) ≤ 2 * weight w S) ∧
    ∀ j, Odd (P.piece j).length → 0 < P.coeff j →
      ∀ T : Finset (Fin n), H.IsIndepSet ↑T →
        stableSetsWithPackingCertificate_aux_missed T (P.piece j) ≤ 16 * q →
        weight w T ≤ weight w S

private theorem stableSetsWithPackingCertificate_aux_best {S : Finset (Fin n)}
    {P : Packing H ℚ} {w : Fin n → ℤ} {q : ℕ} {ω : Fin n → IP.Fractions n}
    (hH : OddPackingAtMost H q) (hω : Saturates H w ω)
    (result : stableSetsWithPackingCertificate_aux_branch q w S P) :
    MaximumStable H w S ∧ Certificate q w S P := by
  obtain ⟨ind,feas,size,lp,zero,branch⟩ := result
  let X := univ.filter fun A : Finset (Fin n) ↦ H.IsIndepSet ↑A
  obtain ⟨T,ht,best⟩ := X.exists_max_image (weight w) ⟨S,mem_filter.mpr ⟨mem_univ _,ind⟩⟩
  have opt : MaximumStable H w T :=
    ⟨(mem_filter.mp ht).2,fun A ha ↦ best A (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  have gap : (∑ i, (w i : ℚ)) - 2 * weight w T ≤ 16 * q * P.total := by
    have h := stableSetGap q H w ω T hH hω opt
    rw [← lp] at h
    exact_mod_cast h
  have le : weight w T ≤ weight w S := by
    have nn : 0 ≤ P.total := by
      unfold Packing.total
      exact sum_nonneg fun j _ ↦ by split <;> first | exact feas.1 _ | exact le_rfl
    rcases nn.eq_or_lt with hz|hp
    · have sum := stableSetsWithPackingCertificate_aux_identity opt.1 feas
      have nonneg : 0 ≤ ∑ j, (stableSetsWithPackingCertificate_aux_missed T (P.piece j) : ℚ) *
          P.coeff j := sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (feas.1 _)
      have bound := zero hz.symm
      exact Int.cast_le.mp (show (weight w T : ℚ) ≤ weight w S by linarith)
    obtain ⟨j,odd,pos,small⟩ := stableSetsWithPackingCertificate_aux_hit (16*q) opt.1
      feas hp (by simpa using gap)
    exact branch j odd pos T opt.1 small
  refine ⟨⟨ind,fun A h ↦ (opt.2 A h).trans le⟩,
    feas, size, lp, ?_⟩
  rw [le_antisymm (opt.2 S ind) le]
  exact gap

open Shared GroupConstrainedIP Certificates TrimodularIP.Program TrimodularIP.Margin
open GroupSFM RationalTape

section

variable {Ω : Type} {D : Env Ω} {N : Ω → ℕ}
  {B : ∀ i, SimpleGraph (Fin (N i))} {p : ∀ i, Fin (N i) → ℤ}
  {src out : Ω → Value}

/-- The fractional-core recursion and deletion recovery are run on the
compressed instance, independently of the supplied saturating masses. -/
private theorem stableSetsWithPackingCertificate_aux_plain {q : ℕ}
    (seed : Act D (fun _ ↦ Seed.seed true)) (arg : Act D (fun i ↦ graphInput (B i) (p i)))
    (pack : ∀ i, OddPackingAtMost (B i) q) :
    ∃ S : ∀ i, Finset (Fin (N i)), (∀ i, MaximumStable (B i) (p i) (S i)) ∧
      Act D (fun i ↦ .mask (S i)) := by
  obtain ⟨prepared,size⟩ := stableSetsWithPackingCertificate_aux_compress seed arg
  obtain ⟨S,best,code⟩ := Stable.callOrdinary q (G := fun i ↦ graph (B i))
    (A := fun _ ↦ univ) (w := fun i ↦ Pricing.weights (p i)) (Binary.arg _ _)
    (fun i ↦ stableSetGap_aux_pack (pack i))
  refine ⟨S,fun i ↦ ⟨stableSetsWithPackingCertificate_aux_ind.mp (best i).2.1,?_⟩,
    stableSetsWithPackingCertificate_aux_rescale prepared size
      (code.congr fun i ↦ Stable.bits_mask _)⟩
  intro X hX
  apply (stableSetsWithPackingCertificate_aux_order _ _ _).mp
  exact (Stable.le_alpha (subset_univ X) (stableSetsWithPackingCertificate_aux_ind.mpr hX)).trans_eq
    (best i).2.2.symm

end

section

open Shared.Stable WalkLP
open private first_use from GroupOptimization.DeltaModularIP.Shared.Stable.LP
open private last_arc from GroupOptimization.DeltaModularIP.Shared.Stable.LP

private theorem stableSetsWithPackingCertificate_aux_deterministic {W : Type}
    {D : Finset (W × W)} {s t : W} (h : Thin D s t) :
    ∀ u v w, (u,v) ∈ D → (u,w) ∈ D → v = w := by
  have terminal {F : Finset (W × W)} {x : W} (thin : Thin F s x) (y : W) :
      (x,y) ∉ F := by
    intro he
    exact (first_use thin.1 x y).elim (thin.2 _ he) (fun g ↦ thin.2 _ he g.1)
  induction D using Finset.strongInductionOn generalizing t with
  | _ D ih =>
    intro u v w hv hw
    rcases last_arc h.1 with rfl | ⟨x,hx⟩
    · exact (h.2 _ hv .refl).elim
    have thin := h.dropLast hx
    by_cases e : u = x
    · subst u
      have same (z) (hz : (x,z) ∈ D) : z = t := by
        by_contra ne
        exact terminal thin z (mem_erase.mpr ⟨by simp [ne],hz⟩)
      exact (same v hv).trans (same w hw).symm
    exact ih _ (erase_ssubset hx) thin _ _ _ (mem_erase.mpr ⟨by simp [e],hv⟩)
      (mem_erase.mpr ⟨by simp [e],hw⟩)

private abbrev stableSetsWithPackingCertificate_aux_route (n : ℕ) :=
  Finset (Node (Fin n) × Node (Fin n))

private def stableSetsWithPackingCertificate_aux_step
    (D : stableSetsWithPackingCertificate_aux_route n) (u : Node (Fin n)) :=
  if h : ∃ i, (u,(states n).e i) ∈ D then (states n).e (pick h) else u

private def stableSetsWithPackingCertificate_aux_pos
    (D : stableSetsWithPackingCertificate_aux_route n) (z : Fin n) (j : ℕ) :=
  (stableSetsWithPackingCertificate_aux_step D)^[j] (z,false)

private def stableSetsWithPackingCertificate_aux_collision
    (D : stableSetsWithPackingCertificate_aux_route n) (z : Fin n)
    (k j : Fin (n+1)) :=
  j < k ∧ (stableSetsWithPackingCertificate_aux_pos D z j.val).1 =
    (stableSetsWithPackingCertificate_aux_pos D z k.val).1

private def stableSetsWithPackingCertificate_aux_repeat
    (D : stableSetsWithPackingCertificate_aux_route n) (z : Fin n) :=
  fun k ↦ ∃ j, stableSetsWithPackingCertificate_aux_collision D z k j

private theorem stableSetsWithPackingCertificate_aux_first
    (D : stableSetsWithPackingCertificate_aux_route n) (z : Fin n) :
    ∃ k, stableSetsWithPackingCertificate_aux_repeat D z k ∧
      ∀ l, stableSetsWithPackingCertificate_aux_repeat D z l → k ≤ l := by
  let p := fun j : Fin (n+1) ↦ (stableSetsWithPackingCertificate_aux_pos D z j.val).1
  have dup : ¬ Function.Injective p := fun h ↦ by
    have := Fintype.card_le_of_injective _ h
    simp at this
  unfold Function.Injective at dup
  push Not at dup
  obtain ⟨j,k,eq,ne⟩ := dup
  have some : ∃ l, stableSetsWithPackingCertificate_aux_repeat D z l := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨k,j,lt,eq⟩
    · exact ⟨j,k,gt,eq.symm⟩
  let S := univ.filter (stableSetsWithPackingCertificate_aux_repeat D z)
  have ne : S.Nonempty := by
    obtain ⟨i,hi⟩ := some
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨_,(mem_filter.mp (S.min'_mem ne)).2,
    fun i hi ↦ S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

private def stableSetsWithPackingCertificate_aux_stop
    (D : stableSetsWithPackingCertificate_aux_route n) (z : Fin n) :=
  pick (stableSetsWithPackingCertificate_aux_first D z)

private def stableSetsWithPackingCertificate_aux_start
    (D : stableSetsWithPackingCertificate_aux_route n) (z : Fin n) :=
  pick (P := stableSetsWithPackingCertificate_aux_collision D z
    (stableSetsWithPackingCertificate_aux_stop D z))
    (pick_spec (stableSetsWithPackingCertificate_aux_first D z)).1

variable {D : stableSetsWithPackingCertificate_aux_route n} {z : Fin n}

private theorem stableSetsWithPackingCertificate_aux_prefix
    (thin : Thin D (z,false) (z,true)) :
    let p := stableSetsWithPackingCertificate_aux_pos D z
    let k := (stableSetsWithPackingCertificate_aux_stop D z).val
    (∀ i j : ℕ, i < j → j < k → (p i).1 ≠ (p j).1) ∧
      (∀ i, i < k → (p i,p (i+1)) ∈ D) ∧
      ∀ i, i < k → p i ≠ p k := by
  intro p k
  have distinct (i j : ℕ) (ij : i < j) (lt : j < k) (eq : (p i).1 = (p j).1) : False := by
    have le : k < n+1 := (stableSetsWithPackingCertificate_aux_stop D z).isLt
    have low : k ≤ j := (pick_spec (stableSetsWithPackingCertificate_aux_first D z)).2
      ⟨j,by omega⟩ ⟨⟨i,by omega⟩,ij,eq⟩
    omega
  have step (u v) (e : (u,v) ∈ D) : stableSetsWithPackingCertificate_aux_step D u = v := by
    obtain ⟨j,rfl⟩ := (states n).e.surjective v
    rw [stableSetsWithPackingCertificate_aux_step,dite_eq_left (show ∃ i, (u,(states n).e i) ∈ D
      from ⟨j,e⟩)]
    exact stableSetsWithPackingCertificate_aux_deterministic thin _ _ _
      (pick_spec (P := fun i ↦ (u,(states n).e i) ∈ D) ⟨j,e⟩) e
  have succ (j) : p (j+1) = stableSetsWithPackingCertificate_aux_step D (p j) :=
    Function.iterate_succ_apply' ..
  have reach (u) (hu : CanReach D (z,false) u) : ∃ j, p j = u := by
    induction hu with
    | refl => exact ⟨0,rfl⟩
    | tail _ e ih =>
      obtain ⟨i,rfl⟩ := ih
      exact ⟨i+1,(succ i).trans (step _ _ e)⟩
  have goal := reach _ thin.1
  let m := Nat.find goal
  have endp : p m = (z,true) := Nat.find_spec goal
  have pos : 0 < m := by
    by_contra! bad
    rw [show m = 0 by omega] at endp
    exact Bool.false_ne_true (congrArg Prod.snd endp)
  have le : k ≤ m := le_of_not_gt fun lt ↦ distinct 0 m pos lt (by rw [endp]; rfl)
  have later (i j : ℕ) (eq : p i = p j) (l : ℕ) : p (i+l) = p (j+l) := by
    induction l with
    | zero => exact eq
    | succ l ih => rw [← Nat.add_assoc, ← Nat.add_assoc,succ (i+l),succ (j+l),ih]
  have sep (i j : ℕ) (lt : i < j) (hj : j ≤ m) (eq : p i = p j) : False := by
    have he := later _ _ eq (m-j)
    rw [show j+(m-j) = m by omega,endp] at he
    have lower : m ≤ i+(m-j) := Nat.find_min' goal he
    omega
  refine ⟨distinct,?_,fun i hi ↦ sep i k hi le⟩
  intro i hi
  have ne := sep i (i+1) (by omega) (by omega)
  rw [succ] at ne ⊢
  unfold stableSetsWithPackingCertificate_aux_step at ne ⊢
  split
  next h => exact pick_spec h
  next h => exact (ne (by rw [dite_eq_right h])).elim

private def stableSetsWithPackingCertificate_aux_word
    (D : stableSetsWithPackingCertificate_aux_route n) (z : Fin n) : Value :=
  let j := (stableSetsWithPackingCertificate_aux_start D z).val
  let k := (stableSetsWithPackingCertificate_aux_stop D z).val
  .vec (k-j) fun i ↦ .idx (stableSetsWithPackingCertificate_aux_pos D z (j+i.val)).1.val

private def stableSetsWithPackingCertificate_aux_encode (C : Piece H) :=
  Value.vec C.length fun i ↦ .idx (C.vertex i).val

private def stableSetsWithPackingCertificate_aux_sum (p : Fin n → ℚ)
    (f : Node (Fin n) → Node (Fin n) → ℤ) :=
  ∑ u, ∑ v, (f u v : ℚ) * (p u.1 + p v.1)

/-- In the two-sheeted graph, the first repeated physical vertex closes
a simple odd cycle. All other traversals have nonnegative dual cost. -/
private theorem stableSetsWithPackingCertificate_aux_piece
    (thin : Thin D (z,false) (z,true))
    (valid : ∀ u v, (u,v) ∈ D → H.Adj u.1 v.1 ∧ u.2 ≠ v.2) :
    ∃ C : Piece H, Odd C.length ∧
      stableSetsWithPackingCertificate_aux_word D z = stableSetsWithPackingCertificate_aux_encode C ∧
      ∀ p : Fin n → ℚ, (∀ u v, H.Adj u v → 0 ≤ p u + p v) →
        2 * charge p C ≤ stableSetsWithPackingCertificate_aux_sum p (pulse D) := by
  let X := stableSetsWithPackingCertificate_aux_pos D z
  let k := (stableSetsWithPackingCertificate_aux_stop D z).val
  let j := (stableSetsWithPackingCertificate_aux_start D z).val
  obtain ⟨distinct,arc,ne⟩ := stableSetsWithPackingCertificate_aux_prefix thin
  have col : j < k ∧ (X j).1 = (X k).1 :=
    pick_spec (P := stableSetsWithPackingCertificate_aux_collision D z
      (stableSetsWithPackingCertificate_aux_stop D z))
      (pick_spec (stableSetsWithPackingCertificate_aux_first D z)).1
  let l := k-j
  have pos : 0 < l := Nat.sub_pos_of_lt col.1
  have alt (i : ℕ) (hi : i ≤ l) : ((X (j+i)).2 ≠ (X j).2) ↔ Odd i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have flip := (valid _ _ (arc (j+i) (show j+i < k by omega))).2
      have prev := ih (by omega)
      rw [← Nat.add_assoc,Nat.odd_add_one]
      change (X (j+i)).2 ≠ (X (j+i+1)).2 at flip
      rw [← prev]
      revert flip
      cases (X (j+i)).2 <;> cases (X (j+i+1)).2 <;> cases (X j).2 <;> decide
  have odd : Odd l := (alt l le_rfl).mp (by
    rw [show j+l=k by omega]
    exact fun e ↦ ne _ col.1 (Prod.ext col.2 e.symm))
  let v := fun i : Fin l ↦ (X (j+i.val)).1
  have inj : Function.Injective v := by
    intro a b eq
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact (distinct _ _ (Nat.add_lt_add_left h j) (show j+b.val < k by omega) eq).elim
    · exact h
    exact (distinct _ _ (Nat.add_lt_add_left h j) (show j+a.val < k by omega) eq.symm).elim
  have next (i : Fin l) : v (SignedGraph.next i) = (X (j+i.val+1)).1 := by
    unfold v SignedGraph.next
    dsimp only
    by_cases e : i.val+1 = l
    · rw [e,Nat.mod_self,add_zero,show j+i.val+1=k by omega,col.2]
    · rw [Nat.mod_eq_of_lt (show i.val+1 < l by omega),Nat.add_assoc]
  have adj (i : Fin l) : H.Adj (v i) (v (SignedGraph.next i)) := by
    rw [next]
    exact (valid _ _ (arc (j+i.val) (show j+i.val < k by omega))).1
  have three : 3 ≤ l := by
    by_contra bad
    have one : l = 1 := by rw [Nat.odd_iff] at odd; omega
    let i : Fin l := ⟨0,pos⟩
    exact (adj i).ne (congrArg v (Fin.ext (by simp [SignedGraph.next,i,one])))
  let C : Piece H := ⟨l,.inr ⟨three,odd⟩,⟨v,inj⟩,adj⟩
  refine ⟨C,odd,rfl,?_⟩
  intro p hp
  have eq : univ.filter (visits C) = univ.map C.vertex := by ext; simp [visits,Set.mem_range]
  have cost : charge p C = ∑ i, p (v i) := by rw [oddCyclePackingLP_aux_Proof.charge,← sum_filter,eq,sum_map]; rfl
  have perm : Function.Injective (@SignedGraph.next l) := by
    intro a b h
    have e := congrArg Fin.val h
    change (a.val+1)%l = (b.val+1)%l at e
    have val (i : Fin l) : (i.val+1)%l = if i.val+1=l then 0 else i.val+1 := by
      split
      next he => rw [he,Nat.mod_self]
      exact Nat.mod_eq_of_lt (by omega)
    rw [val,val] at e
    exact Fin.ext (by split_ifs at e <;> omega)
  have shift : ∑ i, p (v (SignedGraph.next i)) = ∑ i, p (v i) :=
    Equiv.sum_comp (Equiv.ofBijective _ perm.bijective_of_finite) (p ∘ v)
  let f := fun u : Node (Fin n) ↦ fun w : Node (Fin n) ↦
    (pulse D u w : ℚ) * (p u.1 + p w.1)
  have nn (u w) : 0 ≤ f u w := by
    by_cases h : (u,w) ∈ D
    · simpa [f,pulse,h] using hp _ _ (valid _ _ h).1
    simp [f,pulse,h]
  let e : Fin l ↪ Node (Fin n) :=
    ⟨fun i ↦ X (j+i.val),fun _ _ he ↦ inj (congrArg Prod.fst he)⟩
  rw [cost,two_mul]
  nth_rw 2 [← shift]
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ u ∈ univ.map e, ∑ w, f u w := by
      rw [sum_map]
      refine sum_le_sum fun i _ ↦ ?_
      have h : (e i,X (j+i.val+1)) ∈ D := arc (j+i.val) (show j+i.val < k by omega)
      refine le_trans ?_ (single_le_sum (f := f (e i)) (fun w _ ↦ nn _ w)
        (mem_univ (X (j+i.val+1))))
      rw [next]
      simp only [f,pulse,h,↓reduceIte,Int.cast_one,one_mul]
      exact le_rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ nn _ _)

end

section

open Shared.Stable WalkLP

variable {Ω : Type} {F : Env Ω} {N J : Ω → ℕ}
    {D : ∀ i, stableSetsWithPackingCertificate_aux_route (N i)}
    {z : ∀ i, Fin (N i)} {u : ∀ i, Node (Fin (N i))}

private theorem stableSetsWithPackingCertificate_aux_follow
    (data : SP F fun i ↦ (states (N i)).edges (D i))
    (key : SP F fun i ↦ (states (N i)).key (u i)) :
    SP F fun i ↦ (states (N i)).key (stableSetsWithPackingCertificate_aux_step (D i) (u i)) := by
  let R := fun i j ↦ (u i,(states (N i)).e j) ∈ D i
  have row : SP F (fun i ↦ .vec (states (N i)).n fun j ↦ .bit (decide (R i j))) := by
    refine (data.get (i := fun i ↦ (states (N i)).e.symm (u i)) key).congr fun i ↦ ?_
    simp [Numbering.table, R]
  have live := row.len.any (R := R) fun _ l j ↦ (row.pull l).get (i := fun i ↦ i.2) j
  refine live.branchOn ?_ ?_
  · intro E l
    have idx := (row.len.pull l).selectIndex (R := fun i ↦ R i.1) (fun i ↦ i.property)
      fun _ s j ↦ (row.pull (s.trans l)).get (i := fun i ↦ i.2) j
    exact idx.congr fun i ↦ by
      rw [stableSetsWithPackingCertificate_aux_step,dite_eq_left i.property,
        Numbering.key,Equiv.symm_apply_apply]
  intro E l
  exact (key.pull l).congr fun i ↦ by
    rw [stableSetsWithPackingCertificate_aux_step,dite_eq_right i.property]

private theorem stableSetsWithPackingCertificate_aux_at
    (hn : SP F fun i ↦ .idx (N i))
    (data : SP F fun i ↦ (states (N i)).edges (D i))
    (hz : SP F fun i ↦ .idx (z i).val) (j : SP F fun i ↦ .idx (J i)) :
    SP F fun i ↦ .idx (stableSetsWithPackingCertificate_aux_pos (D i) (z i) (J i)).1.val := by
  let p := fun i ↦ stableSetsWithPackingCertificate_aux_pos (D i) (z i)
  let state := fun i k ↦ (states (N i)).key (p i k)
  have store : Storage F J state (fun _ _ _ ↦ True) := by
    refine ⟨((statesCount hn).idx_time.pull Sigma.fst).mono fun i ↦ ?_,.const 0⟩
    exact ((states (N i.1)).e.symm (p i.1 i.2.val)).isLt
  have code : SP F (fun i ↦ state i (J i)) := by
    refine j.fold (s := state) (nodeKey hz false) store ?_
    intro E l k old
    exact (stableSetsWithPackingCertificate_aux_follow
      (u := fun i : Steps J ↦ p i.1 i.2.val) (data.pull l) old).congr fun i ↦ by
        simp only [state,p,stableSetsWithPackingCertificate_aux_pos,Function.iterate_succ_apply']
  exact (nodeParts hn (u := fun i ↦ p i (J i)) code).1

private theorem stableSetsWithPackingCertificate_aux_wordCode
    (hn : SP F fun i ↦ .idx (N i))
    (data : SP F fun i ↦ (states (N i)).edges (D i))
    (hz : SP F fun i ↦ .idx (z i).val) :
    SP F fun i ↦ stableSetsWithPackingCertificate_aux_word (D i) (z i) := by
  let R := fun i ↦ stableSetsWithPackingCertificate_aux_collision (D i) (z i)
  let rep := fun i ↦ stableSetsWithPackingCertificate_aux_repeat (D i) (z i)
  let k := fun i ↦ stableSetsWithPackingCertificate_aux_stop (D i) (z i)
  let j := fun i ↦ stableSetsWithPackingCertificate_aux_start (D i) (z i)
  have len := hn.add (Run.one F)
  have test : SP F (fun i ↦ .vec (N i+1) fun a ↦ .vec (N i+1) fun b ↦ .bit (decide (R i a b))) := by
    refine len.vec fun E l a ↦ (len.pull l).vec fun H r b ↦ ?_
    have x := stableSetsWithPackingCertificate_aux_at (hn.pull l) (data.pull l) (hz.pull l) a
    have y := stableSetsWithPackingCertificate_aux_at (hn.pull (r.trans l))
      (data.pull (r.trans l)) (hz.pull (r.trans l)) b
    exact ((b.lt (a.pull r)).conj (y.eqFin (x.pull r))).iff fun _ ↦ Iff.rfl
  have dup : SP F (fun i ↦ .vec (N i+1) fun a ↦ .bit (decide (rep i a))) := by
    refine len.vec fun _ l a ↦ ?_
    have row := (test.pull l).get (i := fun i ↦ i.2) a
    exact (row.len.any (R := fun i ↦ R i.1 i.2)
      fun _ r b ↦ (row.pull r).get (i := fun i ↦ i.2) b).iff fun _ ↦ Iff.rfl
  have stop : SP F (fun i ↦ .idx (k i).val) := by
    refine len.selectIndex (R := fun i a ↦ rep i a ∧ ∀ b, rep i b → a ≤ b)
      (fun i ↦ stableSetsWithPackingCertificate_aux_first _ _) fun E l a ↦ ?_
    refine ((dup.pull l).get (i := fun i ↦ i.2) a).conj
      ((len.pull l).all (R := fun i b ↦ rep i.1 b → i.2 ≤ b) ?_)
    intro H r b
    exact ((dup.pull (r.trans l)).get (i := fun i ↦ i.2) b).imp
      (((a.pull r).le b).iff fun _ ↦ Iff.rfl)
  have first : SP F (fun i ↦ .idx (j i).val) := by
    refine len.selectIndex (R := fun i ↦ R i (k i))
      (fun i ↦ (pick_spec (stableSetsWithPackingCertificate_aux_first (D i) (z i))).1) ?_
    intro E l b
    exact ((test.get (i := k) stop).pull l).get (i := fun i ↦ i.2) b
  refine (stop.sub first).vec fun _ l a ↦ ?_
  exact stableSetsWithPackingCertificate_aux_at (hn.pull l) (data.pull l) (hz.pull l)
    ((first.pull l).add a)

end

section

open Shared.Stable WalkLP
open private rhs objective from GroupOptimization.DeltaModularIP.Shared.Stable.WalkCode

variable {Ω : Type} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

private theorem stableSetsWithPackingCertificate_aux_solve {Ω : Type} {D : Env Ω} {I J : Ω → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (L : ∀ i, Stable.Numbering (I i)) (R : ∀ i, Stable.Numbering (J i))
    (P : ∀ i, FiniteLP.Problem (I i) (J i)) (B : ℕ)
    (arg : Act D (fun i ↦ ((P i).reindex (L i).e (R i).e).input))
    (small : ∀ i, (P i).Small B) (ok : ∀ i, (P i).Ok) :
    ∃ Z : ∀ i, FiniteLP.Witness (I i) (J i), (∀ i, (P i).Cert (Z i)) ∧
      Act D (fun i ↦ Value.pair (.pair (.rat (Z i).p) ((R i).weights (Z i).x))
        (.pair (.rat (Z i).q) ((L i).weights (Z i).y))) := by
  obtain ⟨q,d,e,run⟩ := FiniteLP.program B
  have dim := (indexBound arg.snd.snd.fst.len).add (indexBound arg.snd.snd.snd.len)
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := d) (e := e) arg dim fun i ↦
    run ((P i).reindex (L i).e (R i).e) (fun r c ↦ small i ((L i).e r) ((R i).e c))
      ((ok i).reindex (L i).e (R i).e)
  choose z cert he using reply
  refine ⟨fun i ↦ (z i).reindex (L i).e (R i).e,
    fun i ↦ FiniteLP.Problem.unindex _ _ (cert i), actCongr code ?_⟩
  intro i
  simp [he, FiniteLP.Witness.output, FiniteLP.Witness.reindex, Stable.Numbering.weights]

private theorem stableSetsWithPackingCertificate_aux_walk {D : Env Ω}
    (seed : Act D (fun _ ↦ Seed.seed true))
    (graph : Act D (fun i ↦ (vertices (n i)).graph (G i)))
    (set : Act D (fun i ↦ (vertices (n i)).bits (A i)))
    (weights : Act D (fun i ↦ (vertices (n i)).weights (w i)))
    (sat : ∀ i, Supported (G i) (A i) (w i)) :
    ∃ Z : ∀ i, Solution (Fin (n i)), (∀ i, (model (G i) (A i) (w i)).Cert (Z i)) ∧
      Act D (fun i ↦ (rows (n i)).weights (Z i).y) := by
  have ok := fun i ↦ validModel (G i) (A i) (w i) (sat i)
  have mat := mapAct seed (graph.pair set) fun _ e ↦ constraints (G := G) (A := A) e.fst e.snd
  have b := mapAct seed set fun _ e ↦ rhs G A w e.len
  have c := mapAct seed weights fun _ e ↦ objective G A (w := w) e
  obtain ⟨Z,cert,data⟩ := stableSetsWithPackingCertificate_aux_solve (fun i ↦ rows (n i)) (fun i ↦ columns (n i))
    (fun i ↦ model (G i) (A i) (w i)) 2 (seed.pair (mat.pair (b.pair c)))
    (fun i ↦ (ok i).2) (fun i ↦ (ok i).1)
  exact ⟨Z,cert,data.snd.snd⟩

end

section

open Shared.Stable WalkLP

variable {w : Fin n → ℤ} {Z : Solution (Fin n)}

private theorem stableSetsWithPackingCertificate_aux_traffic (u v : Node (Fin n)) {z : Fin n}
    (h : 0 < traffic (graph H) univ Z z u v) : H.Adj u.1 v.1 ∧ u.2 ≠ v.2 := by
  unfold traffic at h
  split at h
  next a => exact a.2.2
  exact (lt_irrefl _ h).elim

private theorem stableSetsWithPackingCertificate_aux_witness (cert : (model (graph H) univ w).Cert Z)
    (z : Fin n) (j : ℕ)
    (hp : 0 < (Stable.Scan.current (vertices n) (graph H) univ Z z j).1) :
    let D := Peel.path (vertices n) z (Stable.Scan.current (vertices n) (graph H) univ Z z j).2
    ∃ C : Piece H, Odd C.length ∧ stableSetsWithPackingCertificate_aux_word D z = stableSetsWithPackingCertificate_aux_encode C ∧
      ∀ p : Fin n → ℚ, (∀ u v, H.Adj u v → 0 ≤ p u + p v) →
        2 * charge p C ≤ stableSetsWithPackingCertificate_aux_sum p (pulse D) := by
  have flow := (routed _ _ _ _ cert).1 z
  obtain ⟨thin,sub⟩ := (Peel.allResiduals (vertices n) flow j).2.2.2 hp
  exact stableSetsWithPackingCertificate_aux_piece thin fun u v he ↦ stableSetsWithPackingCertificate_aux_traffic u v (Peel.mem_live.mp (sub he))

private def stableSetsWithPackingCertificate_aux_one (cert : (model (graph H) univ w).Cert Z)
    (z : Fin n) (j : ℕ) : List (Piece H) :=
  if hp : 0 < (Stable.Scan.current (vertices n) (graph H) univ Z z j).1 then
    [(stableSetsWithPackingCertificate_aux_witness cert z j hp).choose] else []

private def stableSetsWithPackingCertificate_aux_pair (H : SimpleGraph (Fin n)) (u v : Fin n) : List (Piece H) :=
  if h : H.Adj u v then [edge h] else []

private def stableSetsWithPackingCertificate_aux_pool (cert : (model (graph H) univ w).Cert Z) : List (Piece H) :=
  stableSetsWithPackingCertificate_aux_join (fun u ↦ stableSetsWithPackingCertificate_aux_join (stableSetsWithPackingCertificate_aux_pair H u)) ++
  stableSetsWithPackingCertificate_aux_join (fun z ↦ stableSetsWithPackingCertificate_aux_join (fun j : Fin ((states n).n * (states n).n) ↦ stableSetsWithPackingCertificate_aux_one cert z j.val))

variable {Ω : Type} {F : Env Ω} {N : Ω → ℕ} {B : ∀ i, SimpleGraph (Fin (N i))}
  {p : ∀ i, Fin (N i) → ℤ} {Y : ∀ i, Solution (Fin (N i))}
  {u v : ∀ i, Fin (N i)} {j : Ω → ℕ}

private theorem stableSetsWithPackingCertificate_aux_single {a : Value} {C : Piece H}
    (h : a = stableSetsWithPackingCertificate_aux_encode C) : Value.list id [a] = Value.list stableSetsWithPackingCertificate_aux_encode [C] := by
  subst a
  apply Value.vec_eq rfl
  intro i j _
  rw [Fin.eq_zero i, Fin.eq_zero j]
  rfl

private theorem stableSetsWithPackingCertificate_aux_oneCode
    (cert : ∀ i, (model (graph (B i)) univ (p i)).Cert (Y i))
    (adj : SP F (fun i ↦ (vertices (N i)).graph (graph (B i))))
    (data : SP F (fun i ↦ (rows (N i)).weights (Y i).y))
    (hz : SP F (fun i ↦ .idx (u i).val)) (hj : SP F (fun i ↦ .idx (j i))) :
    SP F fun i ↦ .list stableSetsWithPackingCertificate_aux_encode (stableSetsWithPackingCertificate_aux_one (cert i) (u i) (j i)) := by
  have set : SP F (fun i ↦ (vertices (N i)).bits univ) := by
    simp_rw [vertices,Stable.bits_mask]
    exact adj.len.univ
  have start := routeData (Z := Y) adj set data hz
  have flow := fun i ↦ (routed _ _ _ _ (cert i)).1 (u i)
  have state := Peel.stateCode Peel.allResiduals flow hz start hj
  have path := Peel.pathCode hz state.snd
  have word := stableSetsWithPackingCertificate_aux_wordCode adj.len path hz
  have take := Run.singleton (e := fun _ ↦ id) word
  refine (((Run.zeroQ F).ltQ state.fst).ite take (Run.nil F (fun _ ↦ @id Value))).congr fun i ↦ ?_
  unfold stableSetsWithPackingCertificate_aux_one
  split
  next hp =>
    have pos : 0 < (Stable.Scan.current (vertices (N i)) (graph (B i)) univ (Y i) (u i) (j i)).1 :=
      by exact_mod_cast hp
    rw [dite_eq_left pos]
    exact stableSetsWithPackingCertificate_aux_single (stableSetsWithPackingCertificate_aux_witness (cert i) (u i) (j i) pos).choose_spec.2.1
  next hp =>
    have low : ¬0 < (Stable.Scan.current (vertices (N i)) (graph (B i)) univ (Y i) (u i) (j i)).1 :=
      by exact_mod_cast hp
    rw [dite_eq_right low]
    apply Value.vec_eq rfl
    intro i
    exact Fin.elim0 i

end

section

open Shared.Stable WalkLP

variable {Ω : Type} {F : Env Ω} {N : Ω → ℕ} {B : ∀ i, SimpleGraph (Fin (N i))}
  {p : ∀ i, Fin (N i) → ℤ} {Y : ∀ i, Solution (Fin (N i))}
  {u v : ∀ i, Fin (N i)}

private theorem stableSetsWithPackingCertificate_aux_pairCode
    (adj : SP F (fun i ↦ (vertices (N i)).graph (graph (B i))))
    (a : SP F (fun i ↦ .idx (u i).val)) (b : SP F (fun i ↦ .idx (v i).val)) :
    SP F fun i ↦ .list stableSetsWithPackingCertificate_aux_encode (stableSetsWithPackingCertificate_aux_pair (B i) (u i) (v i)) := by
  have test : SP F (fun i ↦ .bit (decide ((B i).Adj (u i) (v i)))) :=
    (adj.get (i := u) a).get (i := v) b
  have word : SP F (fun i ↦ .vec 2 fun j ↦ .idx ((![u i,v i] : Fin 2 → Fin (N i)) j).val) := by
    refine (Run.const F 2).vec fun D l j ↦ ?_
    refine ((j.eq (Run.zero D)).ite (a.pull l) (b.pull l)).congr ?_
    rintro ⟨i,k⟩
    fin_cases k <;> rfl
  refine (test.ite (Run.singleton (e := fun _ ↦ id) word) (Run.nil F (fun _ ↦ @id Value))).congr ?_
  intro i
  unfold stableSetsWithPackingCertificate_aux_pair
  split
  · exact stableSetsWithPackingCertificate_aux_single rfl
  ·
    apply Value.vec_eq rfl
    intro j
    exact Fin.elim0 j

private theorem stableSetsWithPackingCertificate_aux_poolCode
    (cert : ∀ i, (model (graph (B i)) univ (p i)).Cert (Y i))
    (adj : SP F (fun i ↦ (vertices (N i)).graph (graph (B i))))
    (data : SP F (fun i ↦ (rows (N i)).weights (Y i).y)) :
    SP F fun i ↦ .list stableSetsWithPackingCertificate_aux_encode (stableSetsWithPackingCertificate_aux_pool (cert i)) := by
  have hn : SP F (fun i ↦ .idx (N i)) := adj.len
  have m := statesCount hn
  unfold stableSetsWithPackingCertificate_aux_pool
  refine Run.append (stableSetsWithPackingCertificate_aux_joinCode hn ?_) (stableSetsWithPackingCertificate_aux_joinCode hn ?_)
  · intro E l a
    refine stableSetsWithPackingCertificate_aux_joinCode (hn.pull l) fun D r b ↦ ?_
    exact stableSetsWithPackingCertificate_aux_pairCode (u := fun i ↦ i.1.2) (v := fun i ↦ i.2)
      (adj.pull (r.trans l)) (a.pull r) b
  intro E l a
  refine stableSetsWithPackingCertificate_aux_joinCode ((m.mul m).pull l) fun D r b ↦ ?_
  exact stableSetsWithPackingCertificate_aux_oneCode (u := fun i ↦ i.1.2) (j := fun i ↦ i.2.val)
    (fun i ↦ cert i.1.1) (adj.pull (r.trans l)) (data.pull (r.trans l)) (a.pull r) b

end

section

open Shared.Stable WalkLP

private theorem stableSetsWithPackingCertificate_aux_pay {z : Fin n} {k : ℤ} {f : Node (Fin n) → Node (Fin n) → ℤ}
    (p : Fin n → ℚ) (nn : ∀ u v, H.Adj u v → 0 ≤ p u + p v) (r : ℕ)
    (h : Stable.Flow f z k) (supp : ∀ u v, 0 < f u v → H.Adj u.1 v.1)
    (bound : 0 < k → (Peel.live f).card ≤ r)
    (price : ∀ j : Fin r, let s := Peel.state (vertices n) z k f j.val
      0 < s.1 → 2 ≤ stableSetsWithPackingCertificate_aux_sum p (pulse (Peel.path (vertices n) z s.2))) :
    2 * (k : ℚ) ≤ stableSetsWithPackingCertificate_aux_sum p f := by
  induction r generalizing k f with
  | zero =>
    rcases h.1.eq_or_lt with eq|pos
    · subst k
      rw [Int.cast_zero,mul_zero]
      refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
      rcases (h.2.1 u v).eq_or_lt with eq|gt
      · rw [← eq,Int.cast_zero,zero_mul]
      exact mul_nonneg (by exact_mod_cast gt.le) (nn _ _ (supp _ _ gt))
    have reach : CanReach (Peel.live f) (z,false) (z,true) := flowReach h pos
    cases reach with
    | tail _ e => exact ((card_pos.mpr ⟨_,e⟩).not_ge (bound pos)).elim
  | succ r ih =>
    let L := vertices n
    let s := Peel.next L z k f
    obtain ⟨hf,le,sub⟩ := Peel.next_spec L thinRoute h
    have tail := ih hf (fun u v hv ↦ supp u v (hv.trans_le (sub u v)))
      (fun more ↦ Nat.le_of_lt_succ
        ((Peel.next_progress L thinRoute h (more.trans_le le) more).trans_le
          (bound (more.trans_le le)))) (fun j ↦ by
            have a := price j.succ
            rw [Fin.val_succ, Peel.state_shift] at a
            exact a)
    rcases h.1.eq_or_lt with eq|pos
    · subst k
      rwa [Peel.next_zero L z h.2.1] at tail
    let D := Peel.path L z f
    let δ := Peel.amount k f D
    have paid : 2 ≤ stableSetsWithPackingCertificate_aux_sum p (pulse D) := price 0 pos
    have hδ : 0 < (δ : ℚ) := by
      exact_mod_cast Peel.amount_pos pos (Peel.path_spec L thinRoute h pos).1
    have diff : stableSetsWithPackingCertificate_aux_sum p s.2 = stableSetsWithPackingCertificate_aux_sum p f - δ * stableSetsWithPackingCertificate_aux_sum p (pulse D) := by
      simp only [stableSetsWithPackingCertificate_aux_sum,s,Peel.next,mul_sum,← sum_sub_distrib,Int.cast_sub,Int.cast_mul]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      dsimp [δ,D]
      ring
    change 2 * ((k - δ : ℤ) : ℚ) ≤ stableSetsWithPackingCertificate_aux_sum p s.2 at tail
    rw [diff,Int.cast_sub] at tail
    linarith only [tail,mul_le_mul_of_nonneg_left paid hδ.le]

private theorem stableSetsWithPackingCertificate_aux_incidence (p : Fin n → ℚ)
    (f : Fin n → Node (Fin n) → Node (Fin n) → ℤ) :
    ∑ z, stableSetsWithPackingCertificate_aux_sum p (f z) = ∑ x, p x * (Capacity f x : ℚ) := by
  simp only [Capacity,Int.cast_sum,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin n)))
    (f := fun x z ↦ ∑ b, ∑ v, p x * ((f z (x,b) v + f z v (x,b) : ℤ) : ℚ))]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← Fintype.sum_prod_type (f := fun u : Node (Fin n) ↦
    ∑ v, p u.1 * ((f z u v + f z v u : ℤ) : ℚ))]
  simp only [stableSetsWithPackingCertificate_aux_sum,Int.cast_add,mul_add,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ mul_comm _ _
  rw [sum_comm]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ mul_comm _ _

end

section

open Shared.Stable WalkLP

variable {w : Fin n → ℤ} {Z : Solution (Fin n)}

private theorem stableSetsWithPackingCertificate_aux_edge (cert : (model (graph H) univ w).Cert Z)
    {u v} (h : H.Adj u v) : edge h ∈ stableSetsWithPackingCertificate_aux_pool cert := by
  apply List.mem_append_left
  exact (stableSetsWithPackingCertificate_aux_mem _ _).mpr ⟨u,(stableSetsWithPackingCertificate_aux_mem _ _).mpr ⟨v,by simp [stableSetsWithPackingCertificate_aux_pair,h]⟩⟩

private theorem stableSetsWithPackingCertificate_aux_lower (cert : (model (graph H) univ w).Cert Z)
    (p : Fin n → ℚ)
    (cover : ∀ C ∈ stableSetsWithPackingCertificate_aux_pool cert, (if Odd C.length then 1 else 0) ≤ charge p C) :
    2 * (∑ z, (amount Z z : ℚ)) ≤ Z.q * ∑ v, p v * w v := by
  have nn : ∀ u v, H.Adj u v → 0 ≤ p u + p v := by
    intro u v adj
    have h := cover _ (stableSetsWithPackingCertificate_aux_edge cert adj)
    rw [oddCyclePackingLP_aux_edge_charge] at h
    exact le_trans (by split <;> norm_num) h
  obtain ⟨flow,cap,_⟩ := routed _ _ _ _ cert
  let f := traffic (graph H) univ Z
  calc
    _ ≤ ∑ z, stableSetsWithPackingCertificate_aux_sum p (f z) := by
      rw [mul_sum]
      refine sum_le_sum fun z _ ↦ stableSetsWithPackingCertificate_aux_pay p nn ((states n).n * (states n).n)
        (flow z) (fun u v hv ↦ (stableSetsWithPackingCertificate_aux_traffic u v hv).1) ?_ ?_
      · intro _
        have card : Fintype.card (Node (Fin n)) = (states n).n :=
          (Fintype.card_congr (states n).e.symm).trans (Fintype.card_fin _)
        simpa only [Fintype.card_prod,card,Node,Fintype.card_fin,Fintype.card_bool,
          states,vertices,Stable.Numbering.node,Stable.Numbering.prod,Stable.Numbering.fin]
          using card_le_univ (Peel.live (f z))
      intro j _ pos
      let h := stableSetsWithPackingCertificate_aux_witness cert z j.val pos
      have mem : h.choose ∈ stableSetsWithPackingCertificate_aux_pool cert := by
        apply List.mem_append_right
        exact (stableSetsWithPackingCertificate_aux_mem _ _).mpr ⟨z,(stableSetsWithPackingCertificate_aux_mem _ _).mpr ⟨j,by
          unfold stableSetsWithPackingCertificate_aux_one
          change 0 < (Stable.Scan.current (vertices n) (graph H) univ Z z j.val).1 at pos
          rw [dite_eq_left pos]
          exact List.mem_cons_self⟩⟩
      have bound := cover _ mem
      rw [ite_eq_left h.choose_spec.1] at bound
      exact le_trans (by linarith only [bound]) (h.choose_spec.2.2 p nn)
    _ = _ := by
      rw [stableSetsWithPackingCertificate_aux_incidence,mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      dsimp [f]
      rw [cap,Int.cast_mul,Int.cast_natCast]
      ring

private theorem stableSetsWithPackingCertificate_aux_upper (cert : (model (graph H) univ w).Cert Z) :
    covers H (fun v ↦ (fares Z v : ℚ) / Z.p) := by
  intro C
  have pos : 0 < C.length := by rcases C.kind with e|⟨e,_⟩ <;> omega
  let V := fun i ↦ C.vertex ⟨i % C.length, Nat.mod_lt i pos⟩
  let z := V 0
  let U : ℕ → Node (Fin n) := fun i ↦ (V i,decide (Odd i))
  let d := fun i ↦ Z.x (.inr (z, U i))
  let a := fun i ↦ fares Z (V i)
  have atV (i : Fin C.length) : V i.val = C.vertex i :=
    congrArg C.vertex (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have bound : (if Odd C.length then 2 * (Z.p : ℤ) else 0) ≤
      ∑ i : Fin C.length, (a i.val + a (i.val+1)) := by
    have adj (i : Fin C.length) : H.Adj (V i.val) (V (i.val+1)) := by
      rw [atV]
      exact C.edges i
    split
    next ho =>
      calc
        _ ≤ d 0 - d C.length := by
          have gap := cert.primal (.inl z)
          change (((model (graph H) univ w).A.map (RingHom.id ℤ)) *ᵥ Z.x) (.inl z) ≤
            (Z.p : ℤ)*(-2) at gap
          rw [root_row] at gap
          have h0 : U 0 = (z,false) := by simp [U,z]
          have h1 : U C.length = (z,true) := by simp [U,z,V,ho]
          dsimp [d]
          rw [h0,h1]
          linarith
        _ = ∑ i : Fin C.length, (d i.val - d (i.val+1)) := by
          rw [← sum_range_sub' d C.length,← Fin.sum_univ_eq_sum_range]
        _ ≤ _ := by
          refine sum_le_sum fun i _ ↦ ?_
          have e : arc (graph H) univ (U i.val) (U (i.val+1)) := by
            refine ⟨mem_univ _,mem_univ _,adj i,?_⟩
            simp only [U,ne_eq,decide_eq_decide,Nat.odd_iff]
            omega
          have h := cert.primal (.inr (z,U i.val,U (i.val+1)))
          change (((model (graph H) univ w).A.map (RingHom.id ℤ)) *ᵥ Z.x)
            (.inr (z,U i.val,U (i.val+1))) ≤ (Z.p : ℤ)*0 at h
          rw [step_row,ite_eq_left e,mul_zero,sub_nonpos] at h
          exact h
    exact sum_nonneg fun i _ ↦ physicalPrice cert (mem_univ _) (mem_univ _) (adj i)
  have eq : ∑ i : Fin C.length, a (i.val+1) = ∑ i : Fin C.length, a i.val := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib,Fin.sum_univ_eq_sum_range (fun i ↦ a (i+1) - a i),sum_range_sub]
    simp [a,V]
  rw [sum_add_distrib,eq] at bound
  have filter : univ.filter (visits C) = univ.map C.vertex := by
    ext i
    simp [visits,Set.mem_range]
  rw [oddCyclePackingLP_aux_Proof.charge,← sum_filter,filter,sum_map,← sum_div]
  apply (le_div_iff₀ (by exact_mod_cast cert.pos : 0 < (Z.p : ℚ))).mpr
  have small : (if Odd C.length then (Z.p : ℤ) else 0) ≤ ∑ i : Fin C.length, a i.val := by
    split_ifs at * <;> omega
  simp only [a,atV] at small
  rw [ite_mul,one_mul,zero_mul]
  exact_mod_cast small

end

section

open Shared.Stable WalkLP Polyhedra IP

variable {T : Fin m → Piece H} {w : Fin n → ℤ} {Z : Solution (Fin n)}

private theorem stableSetsWithPackingCertificate_aux_noFarkas (all : ∀ {i j} (h : H.Adj i j), ∃ k, T k = edge h)
    (s : Stable.Supported (graph H) univ w) {y} :
    ¬ Farkas (mat T) (intVec ℚ (rhs m w)) y := by
  rintro ⟨nn,eq,bad⟩
  obtain ⟨μ,oddCyclePackingLP_aux_loads,hw⟩ := s
  rw [oddCyclePackingLP_aux_weighted] at bad
  have bound : 0 ≤ ∑ v, Stable.mass μ v * price y v := by
    rw [Stable.chargeSum]
    refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
    by_cases zero : μ u v = 0
    · simp [zero]
    have adj : H.Adj u v := (oddCyclePackingLP_aux_loads.supported u v zero).2.2
    obtain ⟨j,hj⟩ := all adj
    have t := congrFun eq j
    rw [oddCyclePackingLP_aux_transpose_eval,hj,oddCyclePackingLP_aux_edge_charge,Pi.zero_apply,sub_eq_zero] at t
    exact mul_nonneg (oddCyclePackingLP_aux_loads.nonneg u v) ((nn _).trans_eq t.symm)
  simp_rw [hw] at bound
  exact bad.not_ge (by simpa [mul_comm] using bound)

private def stableSetsWithPackingCertificate_aux_support (a : Fractions m) := univ.filter fun j ↦ a.val j ≠ 0

private def stableSetsWithPackingCertificate_aux_keep (a : Fractions m) := (stableSetsWithPackingCertificate_aux_support a).orderEmbOfFin rfl

private def stableSetsWithPackingCertificate_aux_sparse (T : Fin m → Piece H) (a : Fractions m) : Packing H ℚ :=
  ⟨_,fun j ↦ T (stableSetsWithPackingCertificate_aux_keep a j),fun j ↦ a.val (stableSetsWithPackingCertificate_aux_keep a j)⟩

private def stableSetsWithPackingCertificate_aux_values (a : Fractions m) : Fractions (stableSetsWithPackingCertificate_aux_support a).card :=
  ⟨fun j ↦ a.num (stableSetsWithPackingCertificate_aux_keep a j),fun j ↦ a.den (stableSetsWithPackingCertificate_aux_keep a j),fun j ↦ a.pos (stableSetsWithPackingCertificate_aux_keep a j)⟩

private def stableSetsWithPackingCertificate_aux_output (T : Fin m → Piece H) (a : Fractions m) : Value :=
  .pair (.vec (stableSetsWithPackingCertificate_aux_support a).card fun j ↦ stableSetsWithPackingCertificate_aux_encode (T (stableSetsWithPackingCertificate_aux_keep a j))) (.fractions (stableSetsWithPackingCertificate_aux_values a))

private theorem stableSetsWithPackingCertificate_aux_reply {out : Value}
    (all : ∀ {i j} (h : H.Adj i j), ∃ k, T k = edge h)
    (s : Stable.Supported (graph H) univ w)
    (ans : LPReply (mat T) (intVec ℚ (rhs m w)) (intVec ℚ (gain T)) out) :
    ∃ (a : Fractions m) (p : Fin n → ℚ) (b : Value),
      out = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions a) b) ∧
      (stableSetsWithPackingCertificate_aux_sparse T a).Feasible w ∧ (stableSetsWithPackingCertificate_aux_sparse T a).size ≤ n ∧
      (∀ j, (if Odd (T j).length then 1 else 0) ≤ oddCyclePackingLP_aux_Proof.charge p (T j)) ∧
      (stableSetsWithPackingCertificate_aux_sparse T a).total = ∑ v, p v * w v := by
  rcases ans with ⟨_, _, h⟩ | ⟨_, _, _, _, ray, pos⟩ | ⟨a, b, heq, pr, nn, du, tight, vertex⟩
  · exact (stableSetsWithPackingCertificate_aux_noFarkas all s h).elim
  · exact (pos.not_ge (oddCyclePackingLP_aux_bounded ray)).elim
  obtain ⟨pos, balance⟩ := oddCyclePackingLP_aux_feasible pr
  rw [oddCyclePackingLP_aux_dot_rhs, oddCyclePackingLP_aux_weighted] at tight
  let J := stableSetsWithPackingCertificate_aux_support a
  let e := (J.orderIsoOfFin rfl).toEquiv
  have keep (g : Fin m → Prop) [DecidablePred g] :
      (∑ i, if g (stableSetsWithPackingCertificate_aux_keep a i) then a.val (stableSetsWithPackingCertificate_aux_keep a i) else 0) =
        ∑ j, if g j then a.val j else 0 := by
    let f := fun j ↦ if g j then a.val j else 0
    refine (Equiv.sum_comp e (fun j ↦ f j.val)).trans ((sum_attach J f).trans ?_)
    apply sum_subset (subset_univ J)
    intro i _ hn
    have h : a.val i = 0 := by simpa [J,stableSetsWithPackingCertificate_aux_support] using hn
    simp [f,h]
  refine ⟨a, price b.val, _, heq, ⟨fun i ↦ pos _, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      ((keep (fun j ↦ visits (T j) i)).trans (balance i))
    dsimp [stableSetsWithPackingCertificate_aux_sparse, visits]
    congr 1
  · exact oddCyclePackingLP_aux_sparse (vertex (oddCyclePackingLP_aux_full T))
  · intro j
    have h := congrFun du j
    rw [oddCyclePackingLP_aux_transpose_eval] at h
    have he : intVec ℚ (gain T) j = if Odd (T j).length then 1 else 0 := by
      simp [intVec, gain]
    exact he.symm.trans_le (h.symm.trans_le (sub_le_self _ (nn _)))
  · exact (keep (fun j ↦ Odd (T j).length)).trans tight

end

section

open Shared.Stable WalkLP

variable {w : Fin n → ℤ} {Z : Solution (Fin n)}

private theorem stableSetsWithPackingCertificate_aux_optimal {ω : Fin n → IP.Fractions n} (sat : Saturates H w ω)
    (cert : (model (graph H) univ w).Cert Z)
    {p : Fin n → ℚ} {Q : Packing H ℚ} (feas : Q.Feasible w)
    (cover : ∀ C ∈ stableSetsWithPackingCertificate_aux_pool cert, (if Odd C.length then 1 else 0) ≤
      oddCyclePackingLP_aux_Proof.charge p C)
    (eq : Q.total = ∑ v, p v * w v) :
    (Q.total : ℝ) = θ H w := by
  have low := stableSetsWithPackingCertificate_aux_lower cert p cover
  rw [← eq] at low
  let c : Fin n → ℚ := fun v ↦ (fares Z v : ℚ) / Z.p
  have high : ∑ v, c v * w v ≤ Q.total := by
    have dq : 0 < (Z.q : ℚ) := by exact_mod_cast cert.denom
    have dp : 0 < (Z.p : ℚ) := by exact_mod_cast cert.pos
    apply le_of_mul_le_mul_left _ dq
    apply le_trans _ low
    apply le_of_mul_le_mul_left _ dp
    have t : (Z.q : ℚ) * (∑ v, (w v : ℚ) * fares Z v) =
        2 * Z.p * ∑ z, (amount Z z : ℚ) := by
      exact_mod_cast (routed _ _ _ _ cert).2.2
    rw [mul_left_comm,← mul_assoc (Z.p : ℚ) 2,mul_comm (Z.p : ℚ) 2,← t]
    apply le_of_eq
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [c]
    field_simp
  obtain ⟨top,upper⟩ := oddCyclePackingLP H w ω sat
  apply le_antisymm
  · let R : Packing H ℝ := ⟨Q.size, Q.piece, fun j ↦ Q.coeff j⟩
    refine upper ⟨R, ⟨fun j ↦ Rat.cast_nonneg.mpr (feas.1 j), ?_⟩, ?_⟩
    · intro i
      rw [← Rat.cast_intCast, ← feas.2 i, Rat.cast_sum]
      apply sum_congr rfl
      intro j _
      dsimp [R]
      split_ifs <;> simp
    simp only [R, Packing.total, Rat.cast_sum]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp
  obtain ⟨R,hr,hθ⟩ := top
  rw [← hθ]
  exact (oddCyclePackingLP_aux_upper (stableSetsWithPackingCertificate_aux_upper cert) R hr).trans (Rat.cast_le.mpr high)

end

section

open Shared.Stable IP

variable {Ω : Type} {F : Env Ω} {N M : Ω → ℕ} {B : ∀ i, SimpleGraph (Fin (N i))}
    {T : ∀ i, Fin (M i) → Piece (B i)} {w : ∀ i, Fin (N i) → ℤ}
    {v : ∀ i, Fin (N i)} {C : ∀ i, Piece (B i)}

private theorem stableSetsWithPackingCertificate_aux_visits (a : SP F (fun i ↦ stableSetsWithPackingCertificate_aux_encode (C i)))
    (b : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .bit (decide (visits (C i) (v i)))) := by
  refine (a.len.any (R := fun i j ↦ (C i).vertex j = v i) ?_).iff fun _ ↦ Iff.rfl
  intro E l j
  exact ((a.pull l).get (i := fun i ↦ i.2) j).eqFin (b.pull l)

private theorem stableSetsWithPackingCertificate_aux_objective
    (pieces : SP F fun i ↦ .vec (M i) fun j ↦ stableSetsWithPackingCertificate_aux_encode (T i j)) :
    SP F fun i ↦ .integerVector (gain (T i)) := by
  refine pieces.len.vec fun E l j ↦ ?_
  have a := (pieces.pull l).get (i := fun i ↦ i.2) j
  have odd : SP E (fun i ↦ .bit (decide (Odd (T i.1 i.2).length))) := by
    refine (a.len.eq (Run.const E 2)).neg.iff fun i ↦ ?_
    rcases (T i.1 i.2).kind with e|⟨e,o⟩
    · rw [e]
      decide
    exact iff_of_true (by omega) o
  exact (odd.ite (Run.oneQ E) (Run.zeroQ E)).congr fun _ ↦ by simp [gain,apply_ite Value.rat]

private theorem stableSetsWithPackingCertificate_aux_limits
    (hm : SP F (fun i ↦ .idx (M i))) (p : SP F (fun i ↦ .integerVector (w i))) :
    SP F fun i ↦ .integerVector (rhs (M i) (w i)) := by
  let L := fun i ↦ Stable.Numbering.fin (N i)
  let g := fun i (j : Line (N i) (M i)) ↦ Value.rat (limit (w i) j)
  refine NumberLP.sumTable (fun i ↦ Stable.Numbering.fin (M i)) (fun i ↦ (L i).sum (L i))
    g (hm.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [g,limit]) ?_
  refine NumberLP.sumTable L L (fun i j ↦ g i (.inr j)) p ?_
  exact p.len.vec fun E l j ↦ ((p.pull l).entry j).negQ.congr fun _ ↦ by
    simp [g,limit,L,Stable.Numbering.fin]; rfl

private theorem stableSetsWithPackingCertificate_aux_matrix (hn : SP F fun i ↦ .idx (N i))
    (pieces : SP F fun i ↦ .vec (M i) fun j ↦ stableSetsWithPackingCertificate_aux_encode (T i j)) :
    SP F fun i ↦ .integerMatrix (mat (T i)) := by
  let L := fun i ↦ Stable.Numbering.fin (N i)
  let g := fun i (j : Line (N i) (M i)) ↦ Value.integerVector (coeff (T i) j)
  have val (p : Prop) [Decidable p] (a : ℤ) :
      (if p then Value.rat (a : ℚ) else .rat 0) =
      Value.rat ((if p then a else 0 : ℤ) : ℚ) := by split <;> simp
  have hm := pieces.len
  refine NumberLP.sumTable (fun i ↦ Stable.Numbering.fin (M i)) (fun i ↦ (L i).sum (L i)) g ?_ ?_
  · refine hm.vec fun D l a ↦ (hm.pull l).vec fun E r b ↦ ?_
    refine ((((a.pull r).eqFin b)).ite (Run.oneQ E).negQ (Run.zeroQ E)).congr ?_
    intro i
    simp only [Stable.Numbering.fin]
    rw [oddCyclePackingLP_aux_Proof.coeff]
    split <;> simp <;> assumption
  refine NumberLP.sumTable L L (fun i j ↦ g i (.inr j)) ?_ ?_
  · refine hn.vec fun D l a ↦ (hm.pull l).vec fun E r b ↦ ?_
    have hit := stableSetsWithPackingCertificate_aux_visits (F := E) (C := fun i ↦ T i.1.1 i.2) (v := fun i ↦ i.1.2)
      ((pieces.pull (r.trans l)).get (i := fun i ↦ i.2) b) (a.pull r)
    exact (hit.ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ by
      exact (show (if visits (T i.1.1 i.2) i.1.2 then Value.rat 1 else .rat 0) =
        Value.rat ((if visits (T i.1.1 i.2) i.1.2 then 1 else 0 : ℤ) : ℚ) from by
          simpa only [Int.cast_one] using val (visits (T i.1.1 i.2) i.1.2) 1)
  refine hn.vec fun D l a ↦ (hm.pull l).vec fun E r b ↦ ?_
  have hit := stableSetsWithPackingCertificate_aux_visits (F := E) (C := fun i ↦ T i.1.1 i.2) (v := fun i ↦ i.1.2)
    ((pieces.pull (r.trans l)).get (i := fun i ↦ i.2) b) (a.pull r)
  exact (hit.ite (Run.oneQ E).negQ (Run.zeroQ E)).congr fun i ↦ by
    exact (show (if visits (T i.1.1 i.2) i.1.2 then Value.rat (-1) else .rat 0) =
      Value.rat ((if visits (T i.1.1 i.2) i.1.2 then -1 else 0 : ℤ) : ℚ) from by
        simpa only [Int.cast_neg,Int.cast_one] using val (visits (T i.1.1 i.2) i.1.2) (-1))

private theorem stableSetsWithPackingCertificate_aux_outputCode {a : ∀ i, Fractions (M i)}
    (pieces : SP F fun i ↦ .vec (M i) fun j ↦ stableSetsWithPackingCertificate_aux_encode (T i j))
    (sol : SP F fun i ↦ .fractions (a i)) : SP F fun i ↦ stableSetsWithPackingCertificate_aux_output (T i) (a i) := by
  have mask : SP F (fun i ↦ .mask (stableSetsWithPackingCertificate_aux_support (a i))) := by
    refine pieces.len.vec fun E l j ↦ ?_
    refine (((sol.fst.pull l).entry j).eqQ (Run.zeroQ E)).neg.iff fun i ↦ ?_
    have pos := (a i.1).pos i.2
    simp [stableSetsWithPackingCertificate_aux_support,Fractions.val,pos.ne']
  have sorted := mask.orderedIndices (r := fun i ↦ (stableSetsWithPackingCertificate_aux_support (a i)).card) (fun _ ↦ rfl)
  have take {v : ∀ i, Fin (M i) → Value} (data : SP F fun i ↦ .vec (M i) (v i)) :
      SP F fun i ↦ .vec (stableSetsWithPackingCertificate_aux_support (a i)).card fun j ↦ v i (stableSetsWithPackingCertificate_aux_keep (a i) j) := by
    refine sorted.len.vec fun E l j ↦ ?_
    exact (data.pull l).get (i := fun i ↦ stableSetsWithPackingCertificate_aux_keep (a i.1) i.2)
      ((sorted.pull l).get (i := fun i ↦ i.2) j)
  exact (take pieces).both ((take sol.fst).both (take sol.snd))

end

section

open Shared.Stable WalkLP IP

variable {Ω : Type} {D : Env Ω} {N M : Ω → ℕ} {B : ∀ i, SimpleGraph (Fin (N i))}
    {T : ∀ i, Fin (M i) → Piece (B i)} {w : ∀ i, Fin (N i) → ℤ}

private theorem stableSetsWithPackingCertificate_aux_restrict
    (seed : Act D (fun _ ↦ Seed.seed true))
    (weights : Act D (fun i ↦ .integerVector (w i)))
    (pieces : Act D fun i ↦ .vec (M i) fun j ↦ stableSetsWithPackingCertificate_aux_encode (T i j))
    (all : ∀ i, ∀ {u v} (h : (B i).Adj u v), ∃ j, T i j = edge h)
    (sat : ∀ i, Supported (graph (B i)) univ (w i)) :
    ∃ (Q : ∀ i, Packing (B i) ℚ) (p : ∀ i, Fin (N i) → ℚ) (out : Ω → Value),
      Act D out ∧ ∀ i, (Q i).Output (out i) ∧ (Q i).Feasible (w i) ∧ (Q i).size ≤ N i ∧
      (∀ j, (if Odd (T i j).length then 1 else 0) ≤ oddCyclePackingLP_aux_Proof.charge (p i) (T i j)) ∧
      (Q i).total = ∑ v, p i v * w i v := by
  have A := mapAct seed (weights.pair pieces) fun _ h ↦ stableSetsWithPackingCertificate_aux_matrix (T := T) h.fst.len h.snd
  have b := mapAct seed (weights.pair pieces) fun _ h ↦ stableSetsWithPackingCertificate_aux_limits (w := w) h.snd.len h.fst
  have c := mapAct seed pieces fun _ h ↦ stableSetsWithPackingCertificate_aux_objective (T := T) h
  have arg := seed.fst.pair (A.pair ((Gain.PriceLP.rhsAct seed b).pair (Gain.PriceLP.rhsAct seed c)))
  have size := ((indexBound b.len).add (indexBound c.len)).add (.const 1)
  obtain ⟨q,d,e,run⟩ := linearProgramming
  obtain ⟨out,data,reply⟩ := subroutine (q := q) (d := d) (e := e) arg size fun i ↦
    run _ _ 1 (mat (T i)) (Gain.PriceLP.rhs (rhs (M i) (w i))) (Gain.PriceLP.rhs (gain (T i)))
      (oddCyclePackingLP_aux_coeff_small _)
  simp_rw [Gain.PriceLP.rhs_val] at reply
  choose a p b eq ok using fun i ↦ stableSetsWithPackingCertificate_aux_reply (all i) (sat i) (reply i)
  refine ⟨fun i ↦ stableSetsWithPackingCertificate_aux_sparse (T i) (a i),p,fun i ↦ stableSetsWithPackingCertificate_aux_output (T i) (a i),?_,
    fun i ↦ ⟨⟨stableSetsWithPackingCertificate_aux_values (a i),rfl,rfl⟩,ok i⟩⟩
  exact mapAct seed (pieces.pair (actCongr data eq).snd.fst) fun _ h ↦
    stableSetsWithPackingCertificate_aux_outputCode (T := T) (a := a) h.fst h.snd

private theorem stableSetsWithPackingCertificate_aux_certify {q : ℕ} {S : ∀ i, Finset (Fin (N i))}
    {ω : ∀ i, Fin (N i) → Fractions (N i)}
    (seed : Act D (fun _ ↦ Seed.seed true))
    (arg : Act D (fun i ↦ graphInput (B i) (w i)))
    (sat : ∀ i, Saturates (B i) (w i) (ω i))
    (pack : ∀ i, OddPackingAtMost (B i) q)
    (opt : ∀ i, MaximumStable (B i) (w i) (S i)) :
    Computes D fun i out ↦ ∃ Q : Packing (B i) ℚ, Q.Output out ∧ stableSetsWithPackingCertificate_aux_branch q (w i) (S i) Q := by
  have adj : Act D (fun i ↦ (vertices (N i)).graph (graph (B i))) := by
    refine actCongr arg.fst fun i ↦ ?_
    congr 1
  have set : Act D (fun i ↦ (vertices (N i)).bits univ) := by
    simp_rw [vertices,Stable.bits_mask]
    exact mapAct seed arg.snd fun _ h ↦ h.len.univ
  have loads := fun i ↦ oddCyclePackingLP_aux_loads (sat i)
  obtain ⟨Y,cert,data⟩ := stableSetsWithPackingCertificate_aux_walk (w := w) seed adj set arg.snd loads
  let xs := fun i ↦ stableSetsWithPackingCertificate_aux_pool (cert i)
  have list : Act D (fun i ↦ .list stableSetsWithPackingCertificate_aux_encode (xs i)) :=
    mapAct seed (adj.pair data) fun _ h ↦ stableSetsWithPackingCertificate_aux_poolCode cert h.fst h.snd
  obtain ⟨Q,p,out,code,ok⟩ := stableSetsWithPackingCertificate_aux_restrict (T := fun i ↦ (xs i).get)
    seed arg.snd list (fun i _ _ h ↦ List.mem_iff_get.mp (stableSetsWithPackingCertificate_aux_edge (cert i) h)) loads
  refine ⟨out,code,fun i ↦ ?_⟩
  obtain ⟨enc,feas,size,cover,tight⟩ := ok i
  have eq := stableSetsWithPackingCertificate_aux_optimal (sat i) (cert i) feas (p := p i) (fun C h ↦ by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
    exact cover j) tight
  refine ⟨Q i,enc,(opt i).1,feas,size,eq,?_,fun _ _ _ _ h _ ↦ (opt i).2 _ h⟩
  intro hz
  have gap := stableSetGap q _ _ _ _ (pack i) (sat i) (opt i)
  rw [← eq,hz,Rat.cast_zero,mul_zero,sub_nonpos] at gap
  exact_mod_cast gap

end

private structure stableSetsWithPackingCertificate_aux_case (q : ℕ) where
  n : ℕ
  H : SimpleGraph (Fin n)
  w : Fin n → ℤ
  pack : OddPackingAtMost H q
  ω : Option (Fin n → IP.Fractions n)
  sat : ∀ a, ω = some a → Saturates H w a

private def stableSetsWithPackingCertificate_aux_src {q : ℕ} (i : stableSetsWithPackingCertificate_aux_case q) :=
  start (.pair (graphInput i.H i.w) (.pair (.bit i.ω.isSome)
    (i.ω.elim (.bit false) fun a ↦ .vec i.n fun j ↦ .fractions (a j))))

private def stableSetsWithPackingCertificate_aux_answer {q : ℕ} (i : stableSetsWithPackingCertificate_aux_case q) (out : Value) :=
  if i.ω.isSome then
    ∃ S, ∃ P : Packing i.H ℚ, ∃ a, out = .pair (.mask S) a ∧ P.Output a ∧
      stableSetsWithPackingCertificate_aux_branch q i.w S P
  else ∃ S, out = .mask S ∧ MaximumStable i.H i.w S

private theorem stableSetsWithPackingCertificate_aux_program (q : ℕ) :
    ∃ (code : ICode) (d e : ℕ), ∀ i : stableSetsWithPackingCertificate_aux_case q, Runs code d e i.n (stableSetsWithPackingCertificate_aux_src i) (stableSetsWithPackingCertificate_aux_answer i) := by
  let Ω := stableSetsWithPackingCertificate_aux_case q
  let N := fun i : Ω ↦ i.n
  have hn : Time N N := Small.base
  have words : Time N (fun i ↦ (stableSetsWithPackingCertificate_aux_src i).words) := by
    have size := stableSetsWithPackingCertificate_aux_words (B := fun i : Ω ↦ i.H) (p := fun i ↦ i.w) hn
    have v := (hn.add hn).add (.const 1)
    have a := ((hn.mul ((v.add v).add (.const 1))).add hn).add (.const 1)
    refine ((size.add a).add (.const 8)).mono fun i ↦ ?_
    simp only [stableSetsWithPackingCertificate_aux_src,start,Value.words]
    cases i.ω <;> simp [Value.words,Value.fractions,Value.integerVector,Value.rats_words,N] <;> omega
  let D := make N stableSetsWithPackingCertificate_aux_src words
  have arg : Act D stableSetsWithPackingCertificate_aux_src := Act.arg _ rfl
  have seed : Act D (fun _ ↦ Seed.seed true) := arg.fst
  obtain ⟨S,opt,data⟩ := stableSetsWithPackingCertificate_aux_plain (B := fun i : Ω ↦ i.H) (p := fun i ↦ i.w)
    seed arg.snd.fst (fun i ↦ i.pack)
  let C := fun i : Ω ↦ i.ω.isSome = true
  have test : Act D (fun i ↦ .bit (decide (C i))) :=
    actCongr arg.snd.snd.fst fun _ ↦ by simp [C]
  have run : Computes D stableSetsWithPackingCertificate_aux_answer := by
    refine branchAct (C := C) test ?_ ?_
    · have existsMass : ∀ i : Subtype C, ∃ a, i.val.ω = some a :=
        fun i ↦ Option.isSome_iff_exists.mp i.property
      choose ω eq using existsMass
      obtain ⟨out,code,ok⟩ := stableSetsWithPackingCertificate_aux_certify (B := fun i : Subtype C ↦ i.val.H)
        (w := fun i ↦ i.val.w) (ω := ω) (S := fun i ↦ S i.val)
        (actOn seed C) (actOn arg.snd.fst C) (fun i ↦ i.val.sat _ (eq i))
        (fun i ↦ i.val.pack) (fun i ↦ opt i.val)
      refine ⟨_,(actOn data C).pair code,fun i ↦ ?_⟩
      obtain ⟨Q,hQ,branch⟩ := ok i
      rw [stableSetsWithPackingCertificate_aux_answer,ite_eq_left i.property]
      exact ⟨_,Q,_,rfl,hQ,branch⟩
    refine ⟨_,actOn data (fun i ↦ ¬ C i),fun i ↦ ?_⟩
    change stableSetsWithPackingCertificate_aux_answer i.val (.mask (S i.val))
    rw [stableSetsWithPackingCertificate_aux_answer,ite_eq_right i.property]
    exact ⟨_,rfl,opt _⟩
  obtain ⟨out,code,ok⟩ := run
  exact Act.finish (N := N) (src := stableSetsWithPackingCertificate_aux_src) (h := words) code ok

end stableSetsWithPackingCertificate_aux_data
open stableSetsWithPackingCertificate_aux_data

/-- Theorem 15.2 (Stable sets with a packing certificate). Compute a maximum-weight
stable set in strongly polynomial time. With positive weights saturated by supplied
edge masses, also give the sparse rational certificate (15.1). A bit flags the masses. -/
theorem stableSetsWithPackingCertificate (q : ℕ) (hq : 1 ≤ q) :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (w : Fin n → ℤ),
      OddPackingAtMost H q →
      (StrongRun program d e n (.pair (graphInput H w) (.pair (.bit false) (.bit false)))
        fun out ↦ ∃ S, out = .mask S ∧ MaximumStable H w S) ∧
      ∀ ω, Saturates H w ω →
        StrongRun program d e n
          (.pair (graphInput H w) (.pair (.bit true) (.vec n fun i ↦ .fractions (ω i))))
          fun out ↦ ∃ S, ∃ P : Packing H ℚ, ∃ a, out = .pair (.mask S) a ∧ MaximumStable H w S ∧
            P.Output a ∧ Certificate q w S P := by
  suffices branching :
      ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (w : Fin n → ℤ),
        OddPackingAtMost H q →
        (StrongRun program d e n (.pair (graphInput H w) (.pair (.bit false) (.bit false)))
          fun out ↦ ∃ S, out = .mask S ∧ MaximumStable H w S) ∧
        ∀ ω, Saturates H w ω →
          StrongRun program d e n
            (.pair (graphInput H w) (.pair (.bit true) (.vec n fun i ↦ .fractions (ω i))))
            fun out ↦ ∃ S, ∃ P : Packing H ℚ, ∃ a, out = .pair (.mask S) a ∧ P.Output a ∧
              stableSetsWithPackingCertificate_aux_branch q w S P by
    obtain ⟨program,d,e,run⟩ := branching
    refine ⟨program,d,e,?_⟩
    intro n H w pack
    obtain ⟨plain,certified⟩ := run H w pack
    refine ⟨plain,?_⟩
    intro ω sat
    obtain ⟨cost,out,exec,calls,time,bits,S,P,a,eq,enc,res⟩ := certified ω sat
    obtain ⟨opt,cert⟩ := stableSetsWithPackingCertificate_aux_best pack sat res
    exact ⟨cost,out,exec,calls,time,bits,S,P,a,eq,opt,enc,cert⟩
  obtain ⟨code,d,e,run⟩ := stableSetsWithPackingCertificate_aux_program q
  refine ⟨.code code,d,e,?_⟩
  intro n H w pack
  constructor
  · exact strongRun_code.mpr (run ⟨n,H,w,pack,none,fun _ h ↦ by cases h⟩)
  intro ω sat
  exact strongRun_code.mpr (run ⟨n,H,w,pack,some ω,fun _ h ↦ Option.some.inj h ▸ sat⟩)

end GroupOptimization.DeltaModularIP.StableBox
end
