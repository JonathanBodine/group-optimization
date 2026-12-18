import GroupOptimization.GroupConstrainedIP.Programs.MinorExchange
import GroupOptimization.GroupConstrainedIP.Lemmas.DependentColumnsAndRecognition
import GroupOptimization.GroupConstrainedIP.AllMinorsRestriction
import GroupOptimization.GroupConstrainedIP.InequalitiesAndCoordinateBounds

/-!
# Theorem 15.6. A restriction on rank-order minors

First choose independent columns, using the bounded Bézout exchange when
the selected rows have two different nonzero minor magnitudes. Lemma H.1
reduces the labels modulo those of the kernel and recovers every outcome.

On the full-column-rank problem a unit basis permits Theorem 15.5.
Otherwise Claims I.B and I.C give one additional variable. Theorem 15.1
handles this column, with Theorem 13.1 solving the ordinary requests.
The two opposite inequalities for the lattice equation have rank one.
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix Polyhedra Certificates MinorBounds
open scoped Classical

/-! ### Composition with a bound on group order -/

section
variable {Ω : Type 1} {g : Ω → ℕ} {x y z : Ω → Value}

/-- The code is fixed before bounding the group order. The auxiliary pair
carries the constants obtained at initialization. The bounds are preserved
under substitution into every family of polynomially sized inputs. -/
private def rankOrderMinorsRestriction_aux_uniform (g : Ω → ℕ) (x y : Ω → Value) : Prop :=
  ∃ q : ICode, ∀ {ι : Type 1} {N : ι → ℕ} {P : ι → ℕ → Prop}
    (f : ι → Ω) (a : ℕ), (∀ i, g (f i) ≤ a) → Seed.Integral.Fits N P (x ∘ f) →
    Seed.Integral.Runs N P (RowProgram.pad ∘ x ∘ f) q (y ∘ f)

private theorem rankOrderMinorsRestriction_aux_id (g : Ω → ℕ) (x : Ω → Value) :
    rankOrderMinorsRestriction_aux_uniform g x x :=
  ⟨_,fun _ _ _ h ↦ (RowProgram.pad_fits h).second⟩

private theorem rankOrderMinorsRestriction_aux_pair (h : rankOrderMinorsRestriction_aux_uniform g x y)
    (k : rankOrderMinorsRestriction_aux_uniform g x z) :
    rankOrderMinorsRestriction_aux_uniform g x (fun u ↦ .pair (y u) (z u)) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨.pair p q,fun f a he hx ↦ (h f a he hx).pair (k f a he hx)⟩

private theorem rankOrderMinorsRestriction_aux_comp (h : rankOrderMinorsRestriction_aux_uniform g x y)
    (k : rankOrderMinorsRestriction_aux_uniform g y z) :
    rankOrderMinorsRestriction_aux_uniform g x z := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  refine ⟨.comp (.pair (.rational (.prim .fst)) p) q,fun f a he hx ↦ ?_⟩
  have hy := h f a he hx
  exact ((RowProgram.pad_fits hx).first.pair hy).comp (k f a he hy.out)

private theorem rankOrderMinorsRestriction_aux_isp (g : Ω → ℕ)
    (h : ISP (RowProgram.env x) y) : rankOrderMinorsRestriction_aux_uniform g x y := by
  obtain ⟨q,t,he,ht,e,hw⟩ := Seed.Integral.simulated h
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,fun f _ _ hx ↦ ⟨t ∘ f,fun i ↦ he (f i),?_,?_⟩⟩
  · exact ((hx.1.add (.const 2)).pow d).mono fun i ↦ hd (f i)
  exact (((hx.1.of_time.add hx.2).add (.const 2)).pow e).mono fun i ↦ hw (f i) _ le_rfl

private theorem rankOrderMinorsRestriction_aux_sp (g : Ω → ℕ)
    (h : SP (RowProgram.env x) y) : rankOrderMinorsRestriction_aux_uniform g x y :=
  rankOrderMinorsRestriction_aux_isp g (h.integer fun _ ↦ rfl)

private theorem rankOrderMinorsRestriction_aux_call {q : ICode} {s d e C : Ω → ℕ}
    (hs : Time (fun u ↦ (x u).words) s)
    (hd : ∀ a, ∃ b, ∀ u, g u ≤ a → d u ≤ b ∧ e u ≤ b ∧ C u ≤ b)
    (run : ∀ u, ∃ t, IExec q (x u) t (y u) ∧ t.time ≤ C u * (s u + 2)^d u ∧
      t.bits ≤ C u * (s u + (x u).width + 2)^e u) : rankOrderMinorsRestriction_aux_uniform g x y := by
  choose t he ht hw using run
  obtain ⟨m,hm⟩ := hs.bound
  refine ⟨.comp (.rational (.prim .snd)) q,?_⟩
  intro ι N P f a ha hx
  obtain ⟨b,hb⟩ := hd a
  have hsize : Time N (s ∘ f) := ((hx.1.add (.const 2)).pow m).mono fun i ↦ hm (f i)
  refine (RowProgram.pad_fits hx).second.comp ⟨t ∘ f,fun i ↦ he (f i),?_,?_⟩
  · refine ((Small.const b).mul ((hsize.add (.const 2)).pow b)).mono fun i ↦ ?_
    obtain ⟨hd,_,hc⟩ := hb _ (ha i)
    exact (ht (f i)).trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd))
  refine ((Small.const b).mul (((hsize.of_time.add hx.2).add (.const 2)).pow b)).mono fun i ↦ ?_
  obtain ⟨_,he,hc⟩ := hb _ (ha i)
  exact (hw (f i)).trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) he))

end

local notation "Prog" => rankOrderMinorsRestriction_aux_uniform
local notation "envOf" => RowProgram.env

section
variable {Ω : Type 1} {g : Ω → ℕ} {x y z : Ω → Value}

private theorem rankOrderMinorsRestriction_aux_invoke {q : ICode} {s : Ω → ℕ} {accept : Ω → Value → Prop}
    (hs : ∀ u, s u ≤ (x u).words)
    (run : ∀ a, ∃ d e C, ∀ u, g u = a → Runs q d e (s u) (x u) (accept u) C) :
    ∃ y, Prog g x y ∧ ∀ u, accept u (y u) := by
  choose d e C h using run
  choose t y he _ ht hw ha using fun u ↦ h (g u) u rfl
  refine ⟨y,rankOrderMinorsRestriction_aux_call (q := q) (d := d ∘ g) (e := e ∘ g) (C := C ∘ g)
    (Small.base.mono hs) ?_ (fun u ↦ ⟨t u,he u,ht u,hw u⟩),ha⟩
  intro a
  refine ⟨(Finset.range (a+1)).sup (fun j ↦ d j + e j + C j),fun u hu ↦ ?_⟩
  have := Finset.le_sup (f := fun j ↦ d j + e j + C j)
    (Finset.mem_range.mpr (show g u < a+1 by omega))
  simp only [Function.comp_apply]
  omega

/-- A numbered group of given order is determined up to isomorphism by a
finite addition table. Thus a single bound suffices for all groups of this order. -/
private theorem rankOrderMinorsRestriction_aux_tables {n : Ω → ℕ} (L : ∀ u, Labelling.{0} (n u))
    {R : ℕ → ℕ → Ω → Prop}
    (mono : ∀ {d e f h u}, d ≤ f → e ≤ h → R d e u → R f h u)
    (run : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e, ∀ u,
      ((L u).G ≃+ G) → R d e u) (k : ℕ) :
    ∃ d e, ∀ u, (L u).m = k → R d e u := by
  let V := {u // (L u).m = k}
  let enc (u : V) : Fin k ≃ (L u.val).G := (finCongr u.2.symm).trans (L u.val).e
  let table (u : V) (i j : Fin k) := (enc u).symm (enc u i + enc u j)
  have localBound (t : Fin k → Fin k → Fin k) :
      ∃ b, ∀ u : V, table u = t → R b b u.val := by
    by_cases ht : ∃ v, table v = t
    · obtain ⟨v,rfl⟩ := ht
      obtain ⟨d,e,h⟩ := run (L v.val).G
      refine ⟨d+e,fun u hu ↦ mono (Nat.le_add_right _ _) (Nat.le_add_left _ _) (h u.val ?_)⟩
      refine ⟨(enc u).symm.trans (enc v),fun a b ↦ ?_⟩
      have eq := congrFun (congrFun hu ((enc u).symm a)) ((enc u).symm b)
      simpa [table] using congrArg (enc v) eq
    exact ⟨0,fun u he ↦ (ht ⟨u,he⟩).elim⟩
  choose b hb using localBound
  refine ⟨Finset.univ.sup b, Finset.univ.sup b, fun u hu ↦ ?_⟩
  let v : V := ⟨u,hu⟩
  have h := Finset.le_sup (f := b) (Finset.mem_univ (table v))
  exact mono h h (hb _ v rfl)

private theorem rankOrderMinorsRestriction_aux_group {q : ICode} {s n : Ω → ℕ}
    {accept : Ω → Value → Prop} (L : ∀ u, Labelling.{0} (n u))
    (hs : ∀ u, s u ≤ (x u).words)
    (run : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e, ∀ u,
      ((L u).G ≃+ G) → Runs q d e (s u) (x u) (accept u)) :
    ∃ y, Prog (fun u ↦ (L u).m) x y ∧ ∀ u, accept u (y u) := by
  refine rankOrderMinorsRestriction_aux_invoke (q := q) hs fun k ↦ ?_
  obtain ⟨d,e,h⟩ := rankOrderMinorsRestriction_aux_tables L (R := fun d e u ↦ Runs q d e (s u) (x u) (accept u))
    (by
      rintro d e f h u hd he ⟨t,y,h,c,a,b,r⟩
      exact ⟨t,y,h,c,a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)),
        b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)),r⟩) run k
  exact ⟨d,e,1,h⟩

private theorem rankOrderMinorsRestriction_aux_weaken {k : Ω → ℕ} (h : Prog k x y) (le : ∀ u, k u ≤ g u) :
    Prog g x y := by
  obtain ⟨q,h⟩ := h
  exact ⟨q,fun f a ha ↦ h f a (fun i ↦ (le _).trans (ha i))⟩

private theorem rankOrderMinorsRestriction_aux_parts {ι : Type 1} {N z : ι → ℕ} {P : ι → ℕ → Prop} {C : ι → Prop}
    (h : Small (fun u : {u // C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1))
    (k : Small (fun u : {u // ¬ C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1)) :
    Small N P z := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := k
  refine ⟨max d e, fun u B t ↦ ?_⟩
  by_cases hu : C u
  · exact (hd ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact (he ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

private theorem rankOrderMinorsRestriction_aux_branch {C : Ω → Prop} [DecidablePred C]
    {B : Ω → Type*} {R : ∀ u, B u → Prop} (out : ∀ u, B u → Value)
    (test : Prog g x (fun u ↦ .bit (decide (C u))))
    (yes : ∃ b : ∀ u : {u // C u}, B u.1, Prog (g ∘ Subtype.val) (x ∘ Subtype.val)
      (fun u ↦ out u.val (b u)) ∧ ∀ u, R u.1 (b u))
    (no : ∃ b : ∀ u : {u // ¬ C u}, B u.1, Prog (g ∘ Subtype.val) (x ∘ Subtype.val)
      (fun u ↦ out u.val (b u)) ∧ ∀ u, R u.1 (b u)) :
    ∃ b : ∀ u, B u, Prog g x (fun u ↦ out u (b u)) ∧ ∀ u, R u (b u) := by
  obtain ⟨p,test⟩ := test
  obtain ⟨l,⟨q,yes⟩,hl⟩ := yes
  obtain ⟨r,⟨s,no⟩,hr⟩ := no
  let b := fun u ↦ if t : C u then l ⟨u,t⟩ else r ⟨u,t⟩
  refine ⟨b,⟨.branch p q s,?_⟩,fun u ↦ by unfold b; split; exact hl ⟨u,by assumption⟩; exact hr ⟨u,by assumption⟩⟩
  intro ι N P f K hf hx
  obtain ⟨a,he,ht,hw⟩ := test f K hf hx
  let D := fun i ↦ C (f i)
  obtain ⟨v,hv,vt,vw⟩ := yes (N := fun i : {i // D i} ↦ N i.1) (P := fun i ↦ P i.1)
    (fun i ↦ ⟨f i.1,i.2⟩) K (fun i ↦ hf _) ⟨hx.1.pull Subtype.val,hx.2.pull Subtype.val⟩
  obtain ⟨w,hu,ut,uw⟩ := no (N := fun i : {i // ¬D i} ↦ N i.1) (P := fun i ↦ P i.1)
    (fun i ↦ ⟨f i.1,i.2⟩) K (fun i ↦ hf _) ⟨hx.1.pull Subtype.val,hx.2.pull Subtype.val⟩
  let t := fun i ↦ if h : D i then v ⟨i,h⟩ else w ⟨i,h⟩
  have ev : (fun i : {i // D i} ↦ t i.1) = v := funext fun i ↦ by simp [t,i.2]
  have ew : (fun i : {i // ¬D i} ↦ t i.1) = w := funext fun i ↦ by simp [t,i.2]
  rw [← ev] at vt vw
  rw [← ew] at ut uw
  have tt : Time N (fun i ↦ (t i).time) := rankOrderMinorsRestriction_aux_parts (C := D) vt ut
  have tw : Small N P (fun i ↦ (t i).bits) := rankOrderMinorsRestriction_aux_parts (C := D) vw uw
  refine ⟨fun i ↦ (a i).join (t i),?_,(ht.add tt).add (.const 1),hw.max tw⟩
  intro i
  have h := he i
  simp only [Function.comp_apply] at h ⊢
  by_cases hi : C (f i)
  · rw [decide_eq_true hi] at h
    simp only [t,b,D,dite_eq_left hi]
    exact .branchT h (hv ⟨i,hi⟩)
  rw [decide_eq_false hi] at h
  simp only [t,b,D,dite_eq_right hi]
  exact .branchF h (hu ⟨i,hi⟩)

end

/-! ### Reduction to independent columns -/

section
variable {p n s : ℕ} {A : Mat ℤ p n} {I : Fin s → Fin p} {J : Fin s → Fin n}

private def rankOrderMinorsRestriction_aux_full (F : Mat ℤ p s) :=
  (overQ F).rank = s ∧ Primitive F ∧
  ∃ a : ℤ, PermittedParameter a ∧ ∀ K, InMinorSet a (F.submatrix K id).det

private theorem rankOrderMinorsRestriction_aux_div {A : Mat ℤ p n} (hr : (overQ A).rank = s) :
    Primitive A ↔ ∀ d : ℤ, (∀ (I : Fin s → Fin p) (J : Fin s → Fin n),
      d ∣ (A.submatrix I J).det) → d ∣ 1 := by
  unfold Primitive
  rw [hr]
  dsimp only
  constructor
  · intro h d hd
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_one,← h]
    exact Finset.dvd_gcd fun _ _ ↦ Int.natAbs_dvd_natAbs.mpr (hd _ _)
  intro h
  let d := Finset.univ.gcd (fun IJ : (Fin s → Fin p) × (Fin s → Fin n) ↦
    (A.submatrix IJ.1 IJ.2).det.natAbs)
  have hd : (d : ℤ) ∣ 1 := h d fun i j ↦ by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Finset.gcd_dvd (Finset.mem_univ (i,j))
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_one] at hd
  exact Nat.eq_one_of_dvd_one hd

private theorem rankOrderMinorsRestriction_aux_extend {P : Mat ℤ n s} {Q : Mat ℤ s n}
    (h : ∀ x, A *ᵥ x = 0 ↔ A.submatrix I id *ᵥ x = 0)
    (e : A.submatrix I id * P * Q = A.submatrix I id) : A * P * Q = A := by
  ext i j
  have hx := (h ((P * Q).col j - Pi.single j 1)).mpr (by
    rw [mulVec_sub, mulVec_single_one, sub_eq_zero]
    exact congrArg (·.col j) ((Matrix.mul_assoc _ _ _).symm.trans e))
  rw [mulVec_sub,mulVec_single_one,sub_eq_zero] at hx
  rw [Matrix.mul_assoc]
  exact congrFun hx i

private theorem rankOrderMinorsRestriction_aux_det {F : Mat ℤ p s} {Q : Mat ℤ s n} (he : F * Q = A)
    (I : Fin s → Fin p) (J : Fin s → Fin n) :
    (A.submatrix I J).det = (F.submatrix I id).det * (Q.submatrix id J).det := by
  rw [← he, submatrix_mul _ _ _ id _ Function.bijective_id,det_mul]

private theorem rankOrderMinorsRestriction_aux_image {F : Mat ℤ p s} {Q : Mat ℤ s n} (hr : (overQ A).rank = s)
    (he : F * Q = A) (hp : Primitive A) {a : ℤ} (ha : PermittedParameter a)
    (hm : ∀ K, InMinorSet a (F.submatrix K id).det) : rankOrderMinorsRestriction_aux_full F := by
  have hf : (overQ F).rank = s := by
    refine le_antisymm ((rank_le_card_width _).trans (by simp)) ?_
    apply hr.symm.le.trans
    rw [← he, castMM]
    exact rank_mul_le_left _ _
  refine ⟨hf,(rankOrderMinorsRestriction_aux_div hf).mpr fun d hd ↦ (rankOrderMinorsRestriction_aux_div hr).mp hp d fun K L ↦ ?_,a,ha,hm⟩
  rw [rankOrderMinorsRestriction_aux_det he]
  exact dvd_mul_of_dvd_left (hd K id) _

private theorem rankOrderMinorsRestriction_aux_tu {F : Mat ℤ p s} {Q : Mat ℤ s n} (he : F * Q = A)
    (hi : F.submatrix I id = 1) {a : ℤ}
    (hm : ∀ (K : Fin s → Fin p) (L : Fin s → Fin n), InMinorSet a (A.submatrix K L).det)
    (hx : (Q.submatrix id J).det ≠ 0) (hy : ∃ i j, MinorExchange.alt Q J i j) :
    TotallyUnimodular F := by
  obtain ⟨i,j,hz,hd⟩ := hy
  let L := Function.update J i j
  have unit (K : Fin s → Fin p) : |(F.submatrix K id).det| ≤ 1 := by
    by_cases h : (F.submatrix K id).det = 0
    · simp [h]
    have x := hm K J
    have y := hm K L
    rw [rankOrderMinorsRestriction_aux_det he] at x y
    obtain ⟨c,b,_,_,_,hc⟩ := MinorExchange.bezout x y (mul_ne_zero h hx) (mul_ne_zero h hz)
      (by rw [abs_mul,abs_mul]; exact fun e ↦ hd (mul_left_cancel₀ (abs_ne_zero.mpr h) e))
    have hdv : (F.submatrix K id).det ∣ 1 := by
      rw [← hc]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    exact Int.le_of_dvd (by decide) ((abs_dvd _ _).mpr hdv)
  intro k f g _ hg
  obtain ⟨K,e⟩ := Affine.complete_minor hi f g hg
  rw [sign_iff_abs_le,← e]
  exact unit K

private def rankOrderMinorsRestriction_aux_good (A : Mat ℤ p n) (P : Mat ℤ n s) (Q : Mat ℤ s n) (t : Bool) :=
  Q * P = 1 ∧ A * P * Q = A ∧
    (if t then TotallyUnimodular (A * P) else rankOrderMinorsRestriction_aux_full (A * P))

private theorem rankOrderMinorsRestriction_aux_basis {A : Mat ℤ p n} (h : (overQ A).rank = n) :
    (A.submatrix (Greedy.order (overQ A) ∅ h) id).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℚ), Lattice.Inverse.detCast, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ h).2

end

section
variable {Ω : Type 1} {p n s : Ω → ℕ} {E : Env Ω}
  {A : ∀ u, Mat ℤ (p u) (n u)} {J : ∀ u, Fin (s u) → Fin (n u)}

private theorem rankOrderMinorsRestriction_aux_factors
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u)))
    (hr : ∀ u, (overQ (A u)).rank = s u)
    (hp : ∀ u, Primitive (A u)) (hm : ∀ u, RankOrderPromise (A u)) :
    ∃ (P : ∀ u, Mat ℤ (n u) (s u)) (Q : ∀ u, Mat ℤ (s u) (n u)) (t : Ω → Bool),
      SP E (fun u ↦ .pair (.bit (t u)) (.pair (.integerMatrix (P u)) (.integerMatrix (Q u)))) ∧
      ∀ u, rankOrderMinorsRestriction_aux_good (A u) (P u) (Q u) (t u) := by
  let I := fun u ↦ Greedy.order (overQ (A u)) ∅ (hr u)
  let H := fun u ↦ (A u).submatrix (I u) id
  have rows u := MinorExchange.rows (I u) (hr u) (Greedy.order_spec _ _ (hr u)).2
  have rt (u) : (overQ (H u)ᵀ).rank = s u :=
    (rank_transpose (overQ (H u))).trans (rows u).1
  let J := fun u ↦ Greedy.order (overQ (H u)ᵀ) ∅ (rt u)
  have hx (u) : ((H u).submatrix id (J u)).det ≠ 0 := by
    have h := rankOrderMinorsRestriction_aux_basis (rt u)
    rw [← transpose_submatrix,det_transpose] at h
    exact h
  have mi (u) : ∃ a, PermittedParameter a ∧
      ∀ (K : Fin (s u) → Fin (p u)) (L : Fin (s u) → Fin (n u)),
        InMinorSet a ((A u).submatrix K L).det := by
    have h := hm u
    unfold RankOrderPromise at h
    rwa [hr u] at h
  have hI := ha.greedyOrder ha.len.empty hr
  have hH : SP E (fun u ↦ .mat (overQ (H u))) := ha.pickRows hI
  have ht : SP E (fun u ↦ .mat (overQ (H u)ᵀ)) :=
    hn.vec fun _ l hj ↦ (hH.pull l).matrixColumn hj
  have hJ := ht.greedyOrder hn.empty rt
  let C := fun u ↦ ∃ i j, MinorExchange.alt (H u) (J u) i j
  have test : SP E (fun u ↦ .bit (decide (C u))) :=
    hJ.len.any (R := fun u i ↦ ∃ j, MinorExchange.alt (H u) (J u) i j) fun _ l hi ↦
      (hn.pull l).any fun _ b hj ↦ MinorExchange.test (hH.pull (b.trans l)) (hJ.pull (b.trans l))
        (hi.pull b) hj
  let l := E.on_lift C
  obtain ⟨P,_,hP,_,heq⟩ := MinorExchange.rightInverse (hH.pull l) (hn.pull l) (hJ.pull l)
    (fun u ↦ hx _) (fun u ↦ u.2) (fun u ↦ by
      obtain ⟨a,ha,h⟩ := mi u.1
      exact ⟨a,ha,h (I u.val)⟩)
  have eq := fun u ↦ (heq u).1
  have norm (u : {u // ¬ C u}) : ∃ Y : Mat ℤ (s u.1) (n u.1), (H u.1).submatrix id (J u.1) * Y = H u.1 := by
    obtain ⟨a,ha,h⟩ := mi u.1
    obtain ⟨Y,hy,_⟩ := MinorExchange.normalize ha (H := H u.val) (h (I u.val)) _ (hx _) u.2
    exact ⟨Y,hy⟩
  choose Y hY using norm
  let P' := fun u ↦ if h : C u then P ⟨u,h⟩ else coord (J u)
  let Q := fun u ↦ if h : C u then H u else Y ⟨u,h⟩
  refine ⟨P',Q,fun u ↦ decide (C u),test.both (Q := fun _ _ ↦ True) ?_,?_⟩
  · apply test.branch
    · exact (hP.both (hH.pull l)).congr fun u ↦ by simp only [P',Q,dite_eq_left u.2]; rfl
    let b := E.on_lift fun u ↦ ¬ C u
    have hb := (hH.pickColumns hJ).pull b
    have hinv := hb.invertQ fun u ↦ (Lattice.Inverse.ofDet (hx u.1)).rational_ne
    have hy : SP (E.on fun u ↦ ¬ C u) (fun u ↦ .integerMatrix (Y u)) := by
      have prod : SP (E.on fun u ↦ ¬ C u) (fun u ↦ .mat ((overQ ((H u.1).submatrix id (J u.1)))⁻¹ * overQ (H u.1))) := hinv.len.vec fun _ l hi ↦ (hn.pull (l.trans b)).vector fun _ t hj ↦
        (((hinv.pull l).line hi).pull t).dot ((hH.pull (t.trans (l.trans b))).matrixColumn hj)
      refine prod.congr fun u ↦ congrArg Value.mat ?_
      change (overQ ((H u.1).submatrix id (J u.1)))⁻¹ * overQ (H u.1) = overQ (Y u)
      conv_lhs => arg 2; rw [← hY u,castMM]
      rw [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
        (Lattice.Inverse.ofDet (hx u.1)).rational_ne),Matrix.one_mul]
    exact ((((MinorExchange.identity hn).pickColumns hJ).pull b).both hy).congr fun u ↦
      by simp only [P',Q,dite_eq_right u.2]; rfl
  intro u
  by_cases h : C u
  · simp only [P',Q,dite_eq_left h,decide_eq_true h,rankOrderMinorsRestriction_aux_good,ite_true]
    have e : H u * P ⟨u,h⟩ = 1 := eq ⟨u,h⟩
    have hf := rankOrderMinorsRestriction_aux_extend (rows u).2 (Q := H u) (P := P ⟨u,h⟩) (by
      change H u * _ * _ = _
      rw [e,Matrix.one_mul])
    obtain ⟨a,_,hm⟩ := mi u
    refine ⟨e,hf,rankOrderMinorsRestriction_aux_tu (I := I u) hf ?_ hm (hx u) h⟩
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact e
  simp only [P',Q,dite_eq_right h,decide_eq_false h,rankOrderMinorsRestriction_aux_good,Bool.false_eq_true,ite_false]
  let v : {u // ¬C u} := ⟨u,h⟩
  let B := (H u).submatrix id (J u)
  have eq : H u * coord (J u) = B := mul_submatrix_one (Equiv.refl _) _ _
  have he : B * Y v = H u := hY v
  have hf := rankOrderMinorsRestriction_aux_extend (rows u).2 (P := coord (J u)) (Q := Y v) (by
    change H u * _ * _ = H u
    rw [eq,he])
  obtain ⟨a,ha,hm⟩ := mi u
  refine ⟨?_,hf,rankOrderMinorsRestriction_aux_image (hr u) hf (hp u) ha ?_⟩
  · have e : B * (Y v * coord (J u)) = B * 1 := by
      rw [← Matrix.mul_assoc,he,eq,Matrix.mul_one]
    have t := congrArg (B.adjugate * ·) e
    simp only [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul] at t
    exact smul_right_injective _ (hx u) t
  intro K
  rw [show A u * coord (J u) = (A u).submatrix id (J u) from mul_submatrix_one (Equiv.refl _) _ _]
  exact hm K (J u)

end

/-! ### The two row exchanges selecting the preferred basis -/

section
variable {p n : ℕ} {A : Mat ℤ p n} {r : Fin n → Fin p}

private def rankOrderMinorsRestriction_aux_mag (A : Mat ℤ p n) (r : Fin n → Fin p) := |(A.submatrix r id).det|

private theorem rankOrderMinorsRestriction_aux_altExists (hf : rankOrderMinorsRestriction_aux_full A)
    (h : (A.submatrix r id).det ≠ 0) (hu : rankOrderMinorsRestriction_aux_mag A r ≠ 1) :
    ∃ i j, MinorExchange.alt Aᵀ r i j := by
  by_contra hn
  obtain ⟨a,ha,hm⟩ := hf.2.2
  have ht (K) : InMinorSet a (Aᵀ.submatrix id K).det := by
    rw [← transpose_submatrix, det_transpose]; exact hm K
  have hx : (Aᵀ.submatrix id r).det ≠ 0 := by rwa [← transpose_submatrix,det_transpose]
  obtain ⟨Y,hy,_⟩ := MinorExchange.normalize ha ht _ hx hn
  have hd : (A.submatrix r id).det ∣ 1 := (rankOrderMinorsRestriction_aux_div hf.1).mp hf.2.1 _ fun K L ↦ by
    have he : Yᵀ * A.submatrix r id = A := by
      simpa [← transpose_submatrix] using congrArg Matrix.transpose hy
    rw [rankOrderMinorsRestriction_aux_det he K L]
    have hm : (A.submatrix r id).submatrix id L = A.submatrix r id * coord L :=
      (mul_submatrix_one (Equiv.refl _) _ _).symm
    rw [hm,det_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  exact hu (Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hd))

private def rankOrderMinorsRestriction_aux_guess (x y : ℤ) :=
  if max x y = 2 * min x y - 1 then min x y - 1 else min x y

private def rankOrderMinorsRestriction_aux_swapBasis (x y : ℤ) := x = rankOrderMinorsRestriction_aux_guess x y + 1 ∨ y = rankOrderMinorsRestriction_aux_guess x y

private theorem rankOrderMinorsRestriction_aux_prefer {i : Fin n} {j : Fin p} (hf : rankOrderMinorsRestriction_aux_full A)
    (h : (A.submatrix r id).det ≠ 0) (hu : rankOrderMinorsRestriction_aux_mag A r ≠ 1)
    (hy : MinorExchange.alt Aᵀ r i j) (hv : rankOrderMinorsRestriction_aux_mag A (Function.update r i j) ≠ 1) :
    let R := Function.update r i j
    let x := rankOrderMinorsRestriction_aux_mag A r
    let y := rankOrderMinorsRestriction_aux_mag A R
    let a := rankOrderMinorsRestriction_aux_guess x y
    let s := if rankOrderMinorsRestriction_aux_swapBasis x y then R else r
    3 ≤ a ∧ (∀ K, InMinorSet a (A.submatrix K id).det) ∧ PreferredBasis A s a ∧
      (rankOrderMinorsRestriction_aux_mag A s = a ∨ rankOrderMinorsRestriction_aux_mag A s = 2*a+1) := by
  intro R x y a s
  obtain ⟨b,hb,hm⟩ := hf.2.2
  have had : GroupOptimization.Affine.Admissible b := by
    simpa [PermittedParameter,GroupOptimization.Affine.Admissible] using hb
  obtain ⟨c,hc,e⟩ := had.normalize
  have H (K) : InMinorSet c (A.submatrix K id).det := (e _).mpr (hm K)
  unfold MinorExchange.alt at hy
  simp only [← transpose_submatrix,det_transpose] at hy
  have hx : x = c ∨ x = c+1 ∨ x = 2*c+1 := by
    have := H r
    unfold x rankOrderMinorsRestriction_aux_mag
    unfold rankOrderMinorsRestriction_aux_mag at hu
    simp only [InMinorSet,← Int.natCast_natAbs] at this hu ⊢
    omega
  have hy' : y = c ∨ y = c+1 ∨ y = 2*c+1 := by
    have := H (Function.update r i j)
    unfold y R rankOrderMinorsRestriction_aux_mag
    unfold rankOrderMinorsRestriction_aux_mag at hv
    simp only [InMinorSet,← Int.natCast_natAbs] at this hv ⊢
    omega
  have ne : y ≠ x := hy.2
  have hc' : 3 ≤ c := by
    have : 1 < x := lt_of_le_of_ne (Int.add_one_le_of_lt (abs_pos.mpr h)) (Ne.symm hu)
    omega
  have eq : a = c := by unfold a rankOrderMinorsRestriction_aux_guess; split <;> omega
  refine ⟨eq.symm ▸ hc',eq.symm ▸ H,?_⟩
  have swap : rankOrderMinorsRestriction_aux_swapBasis x y ↔ x = c+1 ∨ y = c := by
    unfold rankOrderMinorsRestriction_aux_swapBasis
    rw [show rankOrderMinorsRestriction_aux_guess x y = c from eq]
  by_cases t : rankOrderMinorsRestriction_aux_swapBasis x y
  · rw [show s = R from ite_eq_left t]
    have ht := swap.mp t
    refine ⟨⟨i,r i,?_⟩,show y = a ∨ y = 2*a+1 by omega⟩
    have back : Function.update R i (r i) = r := by simp [R]
    dsimp only
    rw [back]
    change (y = a ∧ (x = a+1 ∨ x = 2*a+1)) ∨ (y = 2*a+1 ∧ x = a+1)
    omega
  rw [show s = r from ite_eq_right t]
  have ht := mt swap.mpr t
  refine ⟨⟨i,j,?_⟩,show x = a ∨ x = 2*a+1 by omega⟩
  change (x = a ∧ (y = a+1 ∨ y = 2*a+1)) ∨ (x = 2*a+1 ∧ y = a+1)
  omega

private theorem rankOrderMinorsRestriction_aux_chosen {a : ℤ} (hf : rankOrderMinorsRestriction_aux_full A) (ha : 3 ≤ a)
    (hm : ∀ K, InMinorSet a (A.submatrix K id).det) (hr : PreferredBasis A r a)
    (hd : rankOrderMinorsRestriction_aux_mag A r = a ∨ rankOrderMinorsRestriction_aux_mag A r = 2*a+1)
    (hn : ¬ ∃ i j, rankOrderMinorsRestriction_aux_mag A (Function.update r i j) = 1) :
    ChosenBasis A r a (if rankOrderMinorsRestriction_aux_mag A r = a then 1 else 2) := by
  let ν : ℤ := if rankOrderMinorsRestriction_aux_mag A r = a then 1 else 2
  let d := MinorBasis.d a ν
  have e : |(A.submatrix r id).det| = d := by
    change rankOrderMinorsRestriction_aux_mag A r = _
    unfold d MinorBasis.d MinorBasis.ζ ν
    split <;> omega
  have nz : d ≠ 0 := by change rankOrderMinorsRestriction_aux_mag A r = d at e; omega
  refine ⟨ha,by split <;> simp,hf.2.1,hm,hr,e,?_⟩
  intro i j hu
  have hv := congrFun (congrFun (Affine.numerator_cast nz e) i) j
  change (Affine.numerator A r i j : ℚ) = (d : ℚ) * MinorBasis.M A r i j at hv
  change |(d : ℚ) * MinorBasis.M A r i j| = 1 at hu
  rw [← hv, ← Int.cast_abs,Affine.entry_minor,abs_mul] at hu
  have h : (A.submatrix r id).det ≠ 0 := abs_ne_zero.mp (e.symm ▸ nz)
  rw [show |(A.submatrix r id).det.sign| = 1 by
    simp [← Int.natCast_natAbs,Int.natAbs_sign,h],one_mul] at hu
  exact hn ⟨j,i,by exact_mod_cast hu⟩

end

private def rankOrderMinorsRestriction_aux_sel {p n : ℕ} (A : Mat ℤ p n) (w : (Fin n → Fin p) × ℤ × ℤ) :=
  rankOrderMinorsRestriction_aux_mag A w.1 = 1 ∨ ChosenBasis A w.1 w.2.1 w.2.2

private def rankOrderMinorsRestriction_aux_enc {n p : ℕ} (w : (Fin n → Fin p) × ℤ × ℤ) :=
  Value.pair (.indices fun i ↦ (w.1 i).val) (.pair (.rat w.2.1) (.rat w.2.2))

section
variable {Ω : Type 1} {E : Env Ω} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
  {r : ∀ u, Fin (n u) → Fin (p u)}

private theorem rankOrderMinorsRestriction_aux_split {C : Ω → Prop} [DecidablePred C]
    (test : SP E (fun u ↦ .bit (decide (C u))))
    (yes : ∃ w : ∀ u : {u // C u}, (Fin (n u.1) → Fin (p u.1)) × ℤ × ℤ, SP (E.on C) (fun u ↦ rankOrderMinorsRestriction_aux_enc (w u)) ∧ ∀ u, rankOrderMinorsRestriction_aux_sel (A u.val) (w u))
    (no : ∃ w : ∀ u : {u // ¬C u}, (Fin (n u.1) → Fin (p u.1)) × ℤ × ℤ, SP (E.on fun u ↦ ¬C u) (fun u ↦ rankOrderMinorsRestriction_aux_enc (w u)) ∧ ∀ u, rankOrderMinorsRestriction_aux_sel (A u.val) (w u)) :
    ∃ w : ∀ u, (Fin (n u) → Fin (p u)) × ℤ × ℤ, SP E (fun u ↦ rankOrderMinorsRestriction_aux_enc (w u)) ∧ ∀ u, rankOrderMinorsRestriction_aux_sel (A u) (w u) := by
  obtain ⟨v,hv,cv⟩ := yes
  obtain ⟨w,hw,cw⟩ := no
  refine ⟨fun u ↦ if t : C u then v ⟨u,t⟩ else w ⟨u,t⟩,test.branch ?_ ?_,?_⟩
  · exact hv.congr fun i ↦ by simp only [dite_eq_left i.2]
  · exact hw.congr fun i ↦ by simp only [dite_eq_right i.2]
  intro u
  dsimp only
  split
  · exact cv ⟨u,by assumption⟩
  exact cw ⟨u,by assumption⟩

private theorem rankOrderMinorsRestriction_aux_magCode (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hr : SP E (fun u ↦ .indices fun j ↦ (r u j).val)) :
    SP E (fun u ↦ .rat (rankOrderMinorsRestriction_aux_mag (A u) (r u))) :=
  (ha.pickRows hr).determinant.absQ.congr fun u ↦ congrArg Value.rat
    (by rw [rankOrderMinorsRestriction_aux_mag,Int.cast_abs,Lattice.Inverse.detCast]; rfl)

private theorem rankOrderMinorsRestriction_aux_unitSel (hr : SP E (fun u ↦ .indices fun j ↦ (r u j).val))
    (h : ∀ u, rankOrderMinorsRestriction_aux_mag (A u) (r u) = 1) :
    ∃ w : ∀ u, (Fin (n u) → Fin (p u)) × ℤ × ℤ, SP E (fun u ↦ rankOrderMinorsRestriction_aux_enc (w u)) ∧ ∀ u, rankOrderMinorsRestriction_aux_sel (A u) (w u) :=
  ⟨fun u ↦ (r u,0,0),hr.both ((Run.literalInt E 0).both (Run.literalInt E 0)),fun u ↦ .inl (h u)⟩

private theorem rankOrderMinorsRestriction_aux_finalBasis {a : Ω → ℤ} (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hr : SP E (fun u ↦ .indices fun j ↦ (r u j).val))
    (hb : SP E (fun u ↦ .rat (a u))) (hf : ∀ u, rankOrderMinorsRestriction_aux_full (A u))
    (h : ∀ u, 3 ≤ a u ∧ (∀ K, InMinorSet (a u) ((A u).submatrix K id).det) ∧
      PreferredBasis (A u) (r u) (a u) ∧
      (rankOrderMinorsRestriction_aux_mag (A u) (r u) = a u ∨ rankOrderMinorsRestriction_aux_mag (A u) (r u) = 2*a u+1)) :
    ∃ w : ∀ u, (Fin (n u) → Fin (p u)) × ℤ × ℤ, SP E (fun u ↦ rankOrderMinorsRestriction_aux_enc (w u)) ∧ ∀ u, rankOrderMinorsRestriction_aux_sel (A u) (w u) := by
  let R := fun u i j ↦ rankOrderMinorsRestriction_aux_mag (A u) (Function.update (r u) i j) = 1
  let C := fun u ↦ ∃ i j, R u i j
  have test : SP E (fun u ↦ .bit (decide (C u))) :=
    hr.len.any (R := fun u i ↦ ∃ j, R u i j) fun _ l hi ↦
    (ha.len.pull l).any fun _ b hj ↦
      (rankOrderMinorsRestriction_aux_magCode (ha.pull (b.trans l))
        (MinorExchange.update (hr.pull (b.trans l)) (hi.pull b) hj)).eqZ (Run.literalInt _ 1)
  refine rankOrderMinorsRestriction_aux_split test ?_ ?_
  · let l := E.on_lift C
    obtain ⟨i,j,hi,hj,he⟩ := MinorExchange.find (E := E.on C) (R := fun u ↦ R u.1)
      (hr.len.pull l) (ha.len.pull l) (fun u ↦ u.2) fun _ _ _ b _ _ hi hj ↦
      (rankOrderMinorsRestriction_aux_magCode (ha.pull (b.trans l))
        (MinorExchange.update (hr.pull (b.trans l)) hi hj)).eqZ (Run.literalInt _ 1)
    exact rankOrderMinorsRestriction_aux_unitSel (MinorExchange.update (hr.pull l) hi hj) he
  let l := E.on_lift fun u ↦ ¬ C u
  have hd := (rankOrderMinorsRestriction_aux_magCode ha hr).eqZ hb
  have ν : SP E (fun u ↦ .rat (if rankOrderMinorsRestriction_aux_mag (A u) (r u) = a u then 1 else 2 : ℤ)) :=
    (hd.ite (Run.literalInt _ 1) (Run.literalInt _ 2)).congr fun u ↦ by split <;> rfl
  exact ⟨fun u ↦ (r u.1,a u.1,if rankOrderMinorsRestriction_aux_mag (A u.1) (r u.1) = a u.1 then 1 else 2),
    (hr.both (hb.both ν)).pull l,fun u ↦ .inr (rankOrderMinorsRestriction_aux_chosen (hf _) (h _).1 (h _).2.1
      (h _).2.2.1 (h _).2.2.2 u.2)⟩

private theorem rankOrderMinorsRestriction_aux_select (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hf : ∀ u, rankOrderMinorsRestriction_aux_full (A u)) :
    ∃ w : ∀ u, (Fin (n u) → Fin (p u)) × ℤ × ℤ, SP E (fun u ↦ rankOrderMinorsRestriction_aux_enc (w u)) ∧ ∀ u, rankOrderMinorsRestriction_aux_sel (A u) (w u) := by
  let r := fun u ↦ Greedy.order (overQ (A u)) ∅ (hf u).1
  have hr := ha.greedyOrder ha.len.empty fun u ↦ (hf u).1
  let x := fun u ↦ rankOrderMinorsRestriction_aux_mag (A u) (r u)
  have hx := rankOrderMinorsRestriction_aux_magCode ha hr
  refine rankOrderMinorsRestriction_aux_split (hx.eqZ (Run.literalInt E 1)) ?_ ?_
  · exact rankOrderMinorsRestriction_aux_unitSel (hr.pull (E.on_lift _)) fun u ↦ u.2
  let l := E.on_lift fun u ↦ x u ≠ 1
  have ht : SP E (fun u ↦ .mat (overQ (A u)ᵀ)) :=
    hr.len.vec fun _ b hj ↦ (ha.pull b).matrixColumn hj
  obtain ⟨i,j,hi,hj,he⟩ := MinorExchange.find (E := E.on fun u ↦ x u ≠ 1) (R := fun u ↦ MinorExchange.alt (A u.1)ᵀ (r u.1))
    (hr.len.pull l) (ha.len.pull l)
    (fun u ↦ rankOrderMinorsRestriction_aux_altExists (hf u.1) (rankOrderMinorsRestriction_aux_basis (hf u.1).1) u.2)
    (fun _ _ _ b _ _ hi hj ↦ MinorExchange.test (ht.pull (b.trans l)) (hr.pull (b.trans l)) hi hj)
  let R := fun u ↦ Function.update (r u.1) (i u) (j u)
  have hR := MinorExchange.update (hr.pull l) hi hj
  let y := fun u ↦ rankOrderMinorsRestriction_aux_mag (A u.val) (R u)
  have hy := rankOrderMinorsRestriction_aux_magCode (ha.pull l) hR
  let F := E.on fun u ↦ x u ≠ 1
  refine rankOrderMinorsRestriction_aux_split (hy.eqZ (Run.literalInt F 1)) ?_ ?_
  · exact rankOrderMinorsRestriction_aux_unitSel (hR.pull (F.on_lift _)) fun u ↦ u.2
  let b := F.on_lift fun u ↦ y u ≠ 1
  let a := fun u ↦ rankOrderMinorsRestriction_aux_guess (x u.1) (y u)
  have hh := (hx.pull l).minQ hy
  have hg := (hx.pull l).maxQ hy
  have hb : SP F (fun u ↦ .rat (a u)) := by
    have e := hg.eqQ (((Run.literalInt _ 2).mulQ hh).subQ (Run.oneQ _))
    refine (e.iteQ (hh.subQ (Run.oneQ _)) hh).congr fun u ↦ ?_
    change Value.rat (if max (x u.1 : ℚ) (y u : ℚ) = ((2 : ℤ) : ℚ) * min (x u.1 : ℚ) (y u : ℚ) - 1 then min (x u.1 : ℚ) (y u : ℚ) - 1 else min (x u.1 : ℚ) (y u : ℚ)) = _
    unfold a rankOrderMinorsRestriction_aux_guess
    norm_cast
  have hs : SP F (fun u ↦ .bit (decide (rankOrderMinorsRestriction_aux_swapBasis (x u.1) (y u)))) :=
    (((hx.pull l).eqQ (hb.addQ (Run.oneQ _))).disj (hy.eqZ hb)).iff fun u ↦ by
      change ((x u.1 : ℚ) = (a u : ℚ) + 1 ∨ y u = a u) ↔ _
      unfold rankOrderMinorsRestriction_aux_swapBasis; norm_cast
  let s := fun u ↦ if rankOrderMinorsRestriction_aux_swapBasis (x u.1) (y u) then R u else r u.1
  have hS : SP F (fun u ↦ .indices fun t ↦ (s u t).val) :=
    (hs.ite hR (hr.pull l)).congr fun u ↦ by unfold s; split <;> rfl
  exact rankOrderMinorsRestriction_aux_finalBasis (ha.pull (b.trans l)) (hS.pull b) (hb.pull b)
    (fun u ↦ hf _) (fun u ↦ rankOrderMinorsRestriction_aux_prefer (hf _) (rankOrderMinorsRestriction_aux_basis (hf _).1) u.1.2 (he u.1) u.2)

end

section
variable {p n : ℕ}
end

private def rankOrderMinorsRestriction_aux_empty (n : ℕ) : Vec (Option ℤ) n := fun _ ↦ none

private theorem rankOrderMinorsRestriction_aux_emptyCode {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
    (h : SP E (fun u ↦ .idx (n u))) : SP E (fun u ↦ .ends (rankOrderMinorsRestriction_aux_empty (n u))) :=
  h.vec fun D _ _ ↦ SignedRows.none D

private def rankOrderMinorsRestriction_aux_ordinary (I : StrictIP.Data) :=
  boxInput I.L I.c I.A (rankOrderMinorsRestriction_aux_empty I.n) (rankOrderMinorsRestriction_aux_empty I.n) (rankOrderMinorsRestriction_aux_empty I.p) (some ∘ I.b)

private theorem rankOrderMinorsRestriction_aux_ordinarySolver :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e, ∀ I : StrictIP.Data,
      0 < I.n → (I.L.G ≃+ G) → AllMinors I.A 2 → Near.RegularDeletion I.A 0 1 →
      Solves q d e I.size I.input I.problem.Correct := by
  let V := {I : StrictIP.Data // 0 < I.n}
  let F := make (fun u : V ↦ u.1.size) (fun u ↦ u.1.input) (Rows.words.pull Subtype.val)
  have arg : Act F (fun u ↦ u.1.input) := Act.arg _ rfl
  have prep : Act F (fun u ↦ rankOrderMinorsRestriction_aux_ordinary u.1) := by
    refine Act.begin (fun _ ↦ rfl) arg arg.snd.snd.snd (fun u ↦ u.2) ?_
    have h : SP F (fun u ↦ u.1.input) := Run.arg _
    have hn := h.fst.snd.fst.len
    have hp := h.snd.fst.len
    have rhs : SP F (fun u ↦ .ends (some ∘ u.1.b)) :=
      hp.vec fun D l i ↦ (Run.yes D).both ((h.snd.snd.fst.pull l).entry i)
    exact (h.fst.both (h.snd.fst.both ((rankOrderMinorsRestriction_aux_emptyCode hp).both
      (rhs.both h.snd.snd.snd)))).both ((rankOrderMinorsRestriction_aux_emptyCode hn).both (rankOrderMinorsRestriction_aux_emptyCode hn))
  obtain ⟨p,d,e,run⟩ := Act.finish (accept := fun u y ↦ y = rankOrderMinorsRestriction_aux_ordinary u.1) prep (fun _ ↦ rfl)
  obtain ⟨q,hq⟩ := regularityWithUnitRows 2 0 1 (by decide)
  refine ⟨.comp p q,fun G _ _ ↦ ?_⟩
  obtain ⟨f,g,solve⟩ := hq G
  obtain ⟨D,E,compose⟩ := composeRuns d e f g
  refine ⟨D,E,fun I hn iso hm hr ↦ compose (run ⟨I,hn⟩) ?_⟩
  rintro _ rfl
  obtain ⟨t,y,he,hc,ht,hb,a,rfl,ha⟩ := solve I.L I.c I.A (rankOrderMinorsRestriction_aux_empty I.n) (rankOrderMinorsRestriction_aux_empty I.n)
    (rankOrderMinorsRestriction_aux_empty I.p) (some ∘ I.b) iso hm hr
  refine ⟨t,_,he,hc,ht,hb,a,rfl,?_⟩
  cases a <;> simpa [StrictIP.Data.problem,Inequalities.plain,Inequalities.Correct,
    Inequalities.Feasible,Inequalities.Direction,BoxOptimum,Outcome,Within,Recedes,
    rankOrderMinorsRestriction_aux_empty,Pi.le_def] using ha

private theorem rankOrderMinorsRestriction_aux_columnSolver :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e, ∀ {p n : ℕ}
      (X : Column p n), 0 < n → (X.L.G ≃+ G) → X.D = 2 → AllMinors X.F 2 →
      Near.RegularDeletion X.F 0 1 →
      Solves q d e (p+n+X.L.m) X.input X.Correct := by
  obtain ⟨q,hq⟩ := rankOrderMinorsRestriction_aux_ordinarySolver
  obtain ⟨Q,hQ⟩ := Column.extendSolver q
  refine ⟨Q,fun G _ _ ↦ ?_⟩
  obtain ⟨d,e,solve⟩ := hq G
  obtain ⟨D,E,run⟩ := hQ G 1 d e
  refine ⟨D,E,?_⟩
  intro p n X hn iso h₂ hm hr
  apply run X iso
  · rw [Column.Bounded,h₂]
    exact ⟨by decide,fun r _ ↦ hm r⟩
  · rw [h₂,pow_one]; omega
  exact fun L f b c ↦ solve (ordinary L X.F b c) hn f hm hr

/-! ### Pulling the objective and labelling back along integral maps -/

section
variable {p n s : ℕ}
def basisCost (N : Mat ℤ n s) (v : Fractions n) : Fractions s :=
  ⟨clearVec v ᵥ* N, fun _ ↦ factor v, fun _ ↦ positive v⟩

private def rankOrderMinorsRestriction_aux_labels (L : Labelling.{0} n) (N : Mat ℤ n s) :
    Labelling.{0} s :=
  ⟨L.m, L.G, L.add, L.e, fun j ↦ evaluate L.γ (N.col j), L.r⟩

private def rankOrderMinorsRestriction_aux_restore (N : Mat ℤ n s) : Answer s → Answer n
  | .infeasible => .infeasible
  | .optimal z => .optimal (N *ᵥ z)
  | .unbounded z d => .unbounded (N *ᵥ z) (N *ᵥ d)

theorem evaluateInBasis {G : Type} [AddCommGroup G]
    (γ : Vec G n) (N : Mat ℤ n s) (y : Vec ℤ s) :
    evaluate (fun j ↦ evaluate γ (N.col j)) y = evaluate γ (N *ᵥ y) := by
  simp only [evaluate, mulVec, dotProduct, col_apply, Finset.smul_sum,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem basisCost_eq (v : Fractions n) (N : Mat ℤ n s) (y : Vec ℤ s) :
    evaluate (basisCost N v).val y = evaluate v.val (N *ᵥ y) := by
  rw [← evaluateInBasis]
  refine congrArg (fun c ↦ evaluate c y) (funext fun j ↦ ?_)
  rw [evaluate_eq_dot]
  change ((clearVec v ⬝ᵥ N.col j : ℤ) : ℚ) / factor v = v.val ⬝ᵥ intVec ℚ (N.col j)
  have he : ((clearVec v ⬝ᵥ N.col j : ℤ) : ℚ) =
      intVec ℚ (clearVec v) ⬝ᵥ intVec ℚ (N.col j) := (Int.castRingHom ℚ).map_dotProduct _ _
  rw [he, cleared, smul_dotProduct, smul_eq_mul, mul_div_cancel_left₀ _ (posQ v).ne']

end

section
variable {Ω : Type 1} {E : Env Ω} {n s : Ω → ℕ} {N : ∀ u, Mat ℤ (n u) (s u)}
private theorem rankOrderMinorsRestriction_aux_restoreCode {b : ∀ u, Answer (s u)}
    (hn : SP E (fun u ↦ .integerMatrix (N u)))
    (hb : SP E (fun u ↦ .ipAnswer (b u))) :
    SP E (fun u ↦ .ipAnswer (rankOrderMinorsRestriction_aux_restore (N u) (b u))) := by
  have shape (u) : ∃ (t c : Bool) (y z : Vec ℤ (s u)),
      b u = if t then (if c then .unbounded y z else .optimal y) else .infeasible := by
    cases b u with
    | infeasible => exact ⟨false,false,0,0,rfl⟩
    | optimal y => exact ⟨true,false,y,0,rfl⟩
    | unbounded y z => exact ⟨true,true,y,z,rfl⟩
  choose t c y z e using shape
  let payload := fun u ↦ if c u then (Value.integerVector (y u)).pair (.integerVector (z u))
    else Value.integerVector (y u)
  have reply : SP E (fun u ↦ .pair (.bit (t u))
      (if t u then .pair (.bit (c u)) (payload u) else .bit false)) :=
    hb.congr fun u ↦ by rw [e]; unfold payload; cases t u <;> cases c u <;> rfl
  apply reply.fst.holds.branchOn
  · intro D l
    have ok : SP D (fun i ↦ .pair (.bit (c i.val)) (payload i.val)) :=
      (reply.snd.pull l).congr fun i ↦ ite_eq_left i.2
    apply ok.fst.holds.branchOn
    · intro F f
      have pair : SP F (fun i ↦ .pair (.integerVector (y i.val.val)) (.integerVector (z i.val.val))) :=
        (ok.snd.pull f).congr fun i ↦ ite_eq_left i.2
      have mat := hn.pull (f.trans l)
      have v := (mat.matrixVecZ pair.fst).both
        (mat.matrixVecZ pair.snd)
      exact ((Run.yes F).both ((Run.yes F).both v)).congr fun i ↦ by
        rw [e, ite_eq_left i.1.2, ite_eq_left i.2]; rfl
    intro F f
    have point : SP F (fun i ↦ .integerVector (y i.val.val)) :=
      (ok.snd.pull f).congr fun i ↦ ite_eq_right i.2
    have v := (hn.pull (f.trans l)).matrixVecZ point
    exact ((Run.yes F).both ((Run.no F).both v)).congr fun i ↦ by
      rw [e, ite_eq_left i.1.2, ite_eq_right i.2]; rfl
  intro D l
  exact ((Run.no D).both (Run.no D)).congr fun i ↦ by rw [e, ite_eq_right i.2]; rfl

private theorem rankOrderMinorsRestriction_aux_costCode {c : ∀ u, Fractions (n u)}
    (hc : SP E (fun u ↦ .fractions (c u)))
    (hm : SP E (fun u ↦ .mat (overQ (N u)))) (ht : SP E (fun u ↦ .idx (s u))) :
    SP E (fun u ↦ .fractions (basisCost (N u) (c u))) := by
  refine Run.both (P := fun _ _ ↦ True) ?_ (ht.vector fun _ l _ ↦ (factors hc).pull l)
  refine ht.vector fun _ l hj ↦ ?_
  exact (((clearProgram hc).pull l).dot ((hm.pull l).matrixColumn hj)).congr fun i ↦
    congrArg Value.rat ((Int.castRingHom ℚ).map_dotProduct (clearVec (c i.1)) ((N i.1).col i.2)).symm

private theorem rankOrderMinorsRestriction_aux_labelCode {L : ∀ u, Labelling.{0} (n u)}
    (hs : ∀ u, E.oracle u = silent) (hl : SP E (fun u ↦ (L u).input))
    (hm : SP E (fun u ↦ .mat (overQ (N u)))) (ht : SP E (fun u ↦ .idx (s u))) :
    ISP E (fun u ↦ (rankOrderMinorsRestriction_aux_labels (L u) (N u)).input) := by
  have g : ISP E (fun u ↦ .labels (L u).e (rankOrderMinorsRestriction_aux_labels (L u) (N u)).γ) := by
    refine (ht.integer hs).vec fun D l hj ↦ ?_
    have h : SP D (fun i ↦ .heights ((N i.1).col i.2)) := (hm.pull l).matrixColumn hj
    exact (hl.pull l).evaluateZ h (l.silent hs)
  exact (hl.fst.integer hs).pair (g.pair (hl.snd.snd.integer hs))

private theorem rankOrderMinorsRestriction_aux_after {g : Ω → ℕ} {x : Ω → Value} {b : ∀ u, Answer (s u)}
    (hn : Prog g x (fun u ↦ .integerMatrix (N u))) (hb : Prog g x (fun u ↦ .ipAnswer (b u))) :
    Prog g x (fun u ↦ .ipAnswer (rankOrderMinorsRestriction_aux_restore (N u) (b u))) := by
  refine rankOrderMinorsRestriction_aux_comp (rankOrderMinorsRestriction_aux_pair hn hb) (rankOrderMinorsRestriction_aux_sp g ?_)
  have h : SP (envOf fun u ↦ .pair (.integerMatrix (N u)) (.ipAnswer (b u)))
      (fun u ↦ .pair (.integerMatrix (N u)) (.ipAnswer (b u))) := Run.arg _
  exact rankOrderMinorsRestriction_aux_restoreCode h.fst h.snd

end

private def rankOrderMinorsRestriction_aux_ok (I : RowIntervalProblem) := RowAnswer I.L I.c I.T I.lower I.upper

private def rankOrderMinorsRestriction_aux_solve {Ω : Type 1} (g : Ω → ℕ) (x : Ω → Value) (I : Ω → RowIntervalProblem) :=
  ∃ b : ∀ u, Answer (I u).n, Prog g x (fun u ↦ .ipAnswer (b u)) ∧ ∀ u, rankOrderMinorsRestriction_aux_ok (I u) (b u)

private theorem rankOrderMinorsRestriction_aux_transport {n s : ℕ} {F D : Vec ℤ n → Prop} {G H : Vec ℤ s → Prop}
    {c : Vec ℤ n → ℚ} {b : Vec ℤ s → ℚ} (N : Mat ℤ n s)
    (hf : ∀ y, G y → F (N *ᵥ y)) (hd : ∀ y, H y → D (N *ᵥ y))
    (ho : ∀ x, F x → ∃ y, G y ∧ N *ᵥ y = x) (hc : ∀ y, b y = c (N *ᵥ y))
    (a : Answer s) (ha : Outcome G H b a) : Outcome F D c (rankOrderMinorsRestriction_aux_restore N a) := by
  cases a with
  | infeasible =>
    intro x hx
    obtain ⟨y,hy,_⟩ := ho x hx
    exact ha y hy
  | optimal y =>
    refine ⟨hf y ha.1,fun x hx ↦ ?_⟩
    obtain ⟨z,hz,rfl⟩ := ho x hx
    rw [← hc,← hc]
    exact ha.2 z hz
  | unbounded y z => exact ⟨hf y ha.1,hd z ha.2.1,by rw [← hc]; exact ha.2.2⟩

/-! ### A unimodular row basis -/

private def rankOrderMinorsRestriction_aux_unitInput (I : RowIntervalProblem) (M : Mat ℤ I.n I.n) :=
  boxInput (rankOrderMinorsRestriction_aux_labels I.L M) (basisCost M I.c) (I.T * M)
    (rankOrderMinorsRestriction_aux_empty I.n) (rankOrderMinorsRestriction_aux_empty I.n) I.lower I.upper

private theorem rankOrderMinorsRestriction_aux_unitSolve {Ω : Type 1} {g : Ω → ℕ} {x : Ω → Value}
    {I : Ω → RowIntervalProblem} {r : ∀ u, Fin (I u).n → Fin (I u).p}
    (hi : Prog g x (fun u ↦ (I u).input))
    (hr : Prog g x (fun u ↦ .indices fun j ↦ (r u j).val))
    (le : ∀ u, (I u).L.m ≤ g u) (hf : ∀ u, rankOrderMinorsRestriction_aux_full (I u).T)
    (hu : ∀ u, rankOrderMinorsRestriction_aux_mag (I u).T (r u) = 1) : rankOrderMinorsRestriction_aux_solve g x I := by
  let B := fun u ↦ (I u).T.submatrix (r u) id
  let M := fun u ↦ Lattice.numerator (B u)
  have he (u) : M u * B u = 1 := by
    unfold M
    rw [Lattice.numerator_mul,
      Int.natCast_natAbs,show |(B u).det| = 1 from hu u,one_smul]
  let y := fun u ↦ Value.pair (I u).input (.indices fun j ↦ (r u j).val)
  have h : SP (envOf y) y := Run.arg _
  have hm : SP (envOf y) (fun u ↦ .mat (overQ (M u))) :=
    ((h.fst.snd.fst.pickRows h.snd).integerInverse fun u ↦
      Lattice.Inverse.ofDet (show (B u).det ≠ 0 from
        abs_ne_zero.mp ((show |(B u).det| = 1 from hu u).symm ▸ one_ne_zero))).snd
  have prep : ISP (envOf y) (fun u ↦ rankOrderMinorsRestriction_aux_unitInput (I u) (M u)) := by
    have hn := hm.len
    have c := rankOrderMinorsRestriction_aux_costCode h.fst.snd.snd.snd.snd hm hn
    have t := MinorExchange.product (A := fun u ↦ (I u).T) h.fst.snd.fst hm hn
    have empty := rankOrderMinorsRestriction_aux_emptyCode hn
    have z := t.both (h.fst.snd.snd.fst.both (h.fst.snd.snd.snd.fst.both c))
    have lab := rankOrderMinorsRestriction_aux_labelCode (L := fun u ↦ (I u).L) (fun _ ↦ rfl) h.fst.fst hm hn
    exact (lab.pair (z.integer fun _ ↦ rfl)).pair ((empty.both empty).integer fun _ ↦ rfl)
  have allowed (u) : AllInMinorSet ((I u).T * M u) := by
    obtain ⟨a,ha,hs⟩ := (hf u).2.2
    refine ⟨a,ha,fun k f j ↦ ?_⟩
    obtain ⟨z,hz,eq⟩ := Affine.numerator_scaled one_ne_zero (hu u) hs k f j
    rw [one_mul,one_pow,one_mul] at eq
    exact eq.symm ▸ hz
  obtain ⟨q,hq⟩ := allMinorsRestriction.1
  let ok := fun u ↦ BoxOptimum (rankOrderMinorsRestriction_aux_labels (I u).L (M u)) (basisCost (M u) (I u).c)
    ((I u).T * M u) (rankOrderMinorsRestriction_aux_empty (I u).n) (rankOrderMinorsRestriction_aux_empty (I u).n) (I u).lower (I u).upper
  obtain ⟨out,hout,hb⟩ := rankOrderMinorsRestriction_aux_group (q := q) (s := fun u ↦ (I u).size)
    (x := fun u ↦ rankOrderMinorsRestriction_aux_unitInput (I u) (M u))
    (accept := fun u z ↦ ∃ b, z = .ipAnswer b ∧ ok u b) (fun u ↦ (I u).L)
    (by
      intro u
      simp only [RowIntervalProblem.size,rankOrderMinorsRestriction_aux_unitInput,boxInput,rowInput,Labelling.input,
        Value.fixedTable,Value.labels,Value.integerMatrix,Value.words,rankOrderMinorsRestriction_aux_labels]
      omega)
    (fun G _ _ ↦ by
      obtain ⟨d,e,hq⟩ := hq G
      exact ⟨d,e,fun u iso ↦ hq _ _ _ _ _ _ _ iso (allowed u)⟩)
  choose b hout' hb using hb
  rw [funext hout'] at hout
  have stage := rankOrderMinorsRestriction_aux_pair hi hr
  refine ⟨_,rankOrderMinorsRestriction_aux_after (N := M) (b := b) (rankOrderMinorsRestriction_aux_comp stage (rankOrderMinorsRestriction_aux_sp _ hm))
    (rankOrderMinorsRestriction_aux_comp stage (rankOrderMinorsRestriction_aux_comp (rankOrderMinorsRestriction_aux_isp _ prep) (rankOrderMinorsRestriction_aux_weaken hout le))),?_⟩
  intro u
  apply rankOrderMinorsRestriction_aux_transport (M u) _ _ _ (basisCost_eq _ _) (b u) (hb u)
  · rintro z ⟨⟨hz,_⟩,hg⟩
    rw [mulVec_mulVec]
    exact ⟨hz,(evaluateInBasis _ _ _).symm.trans hg⟩
  · rintro z ⟨⟨hz,_⟩,hg⟩
    rw [mulVec_mulVec]
    exact ⟨hz,(evaluateInBasis _ _ _).symm.trans hg⟩
  intro z hz
  have eq : M u *ᵥ B u *ᵥ z = z := by rw [mulVec_mulVec,he,one_mulVec]
  refine ⟨B u *ᵥ z,⟨⟨?_,by simp [Within,rankOrderMinorsRestriction_aux_empty]⟩,?_⟩,eq⟩
  · rw [← mulVec_mulVec,eq]; exact hz.1
  change evaluate (fun j ↦ evaluate (I u).L.γ ((M u).col j)) _ = _
  rw [evaluateInBasis,eq]; exact hz.2

section
variable {p n : ℕ} {l h : Vec (Option ℤ) p} {T : Mat ℤ p n}

private theorem rankOrderMinorsRestriction_aux_isTu {ι κ : Type} {A : Matrix ι κ ℤ} (h : AllMinors A 1) :
    TotallyUnimodular A := by
  intro k f g _ _
  rw [sign_iff_abs_le, ← Int.natCast_natAbs]
  exact_mod_cast h k f g

private def rankOrderMinorsRestriction_aux_sides (l h : Vec (Option ℤ) p) (T : Mat ℤ p n) :=
  Matrix.of (SignedRows.signed l h (fun j ↦ T j))

private theorem rankOrderMinorsRestriction_aux_sidesTu (ht : TotallyUnimodular T) :
    TotallyUnimodular (rankOrderMinorsRestriction_aux_sides l h T) :=
  rankOrderMinorsRestriction_aux_isTu (SignedRows.copy (Affine.tu_all ht) (SignedRows.copies l h T))

private def rankOrderMinorsRestriction_aux_body (l h : Vec (Option ℤ) p) (T : Mat ℤ p n) (v : Vec ℤ n) :=
  stack (rankOrderMinorsRestriction_aux_sides l h T) (Matrix.of ![v,-v])

private theorem rankOrderMinorsRestriction_aux_bodyBounds {v : Vec ℤ n} (ht : TotallyUnimodular T)
    (hv : AllMinors (T.fromRows (Matrix.of fun _ : Fin 1 ↦ v)) 2) :
    AllMinors (rankOrderMinorsRestriction_aux_body l h T v) 2 ∧ Near.RegularDeletion (rankOrderMinorsRestriction_aux_body l h T v) 0 1 := by
  constructor
  · apply SignedRows.copy hv
    rw [Fin.forall_fin_add]
    constructor
    · intro i
      obtain ⟨j,z,hz,he⟩ := SignedRows.copies l h T i
      refine ⟨.inl j,z,hz,?_⟩
      ext k
      simp only [rankOrderMinorsRestriction_aux_body, stack_left]
      exact congrFun he k
    intro i
    fin_cases i
    · exact ⟨.inr 0,1,by decide,by ext k; simp [rankOrderMinorsRestriction_aux_body]⟩
    exact ⟨.inr 0,-1,by decide,by ext k; simp [rankOrderMinorsRestriction_aux_body]⟩
  let R := Finset.univ.image (Fin.natAdd (p+p) : Fin 2 → Fin (p+p+2))
  refine ⟨∅,R,(rank_le_card_width _).trans (by simp),?_,?_⟩
  · let J : Finset (Fin n) := ∅
    have ix (i : R) : ∃ j : Fin 2, Fin.natAdd (p+p) j = i.val := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp i.property
      exact ⟨j,hj⟩
    choose k hk using ix
    let c := fun i ↦ (![1,-1] : Fin 2 → ℚ) (k i)
    have eq : overQ (Near.restrict (rankOrderMinorsRestriction_aux_body l h T v) R Jᶜ) =
        vecMulVec c (fun j : ↥(Jᶜ) ↦ (v j.val : ℚ)) := by
      ext i j
      simp only [overQ,Matrix.map_apply,Near.restrict,submatrix_apply,← hk i,
        rankOrderMinorsRestriction_aux_body,stack_right,of_apply,vecMulVec_apply,c]
      generalize k i = a
      fin_cases a <;> simp
    rw [eq]
    exact rank_vecMulVec_le _ _
  have e (i : ↥(Rᶜ)) : ∃ j : Fin (p+p), i.val = Fin.castAdd 2 j := by
    have hi := Finset.mem_compl.mp i.property
    exact Fin.addCases (motive := fun k ↦ k ∉ R → ∃ j : Fin (p+p), k = Fin.castAdd 2 j)
      (fun j _ ↦ ⟨j,rfl⟩) (fun j hn ↦ (hn (Finset.mem_image.mpr
        ⟨j,Finset.mem_univ _,rfl⟩)).elim) i.val hi
  choose f hf using e
  let J : Finset (Fin n) := ∅
  have eq : Near.restrict (rankOrderMinorsRestriction_aux_body l h T v) Rᶜ Jᶜ =
      (rankOrderMinorsRestriction_aux_sides l h T).submatrix f (Subtype.val : ↥(Jᶜ) → Fin n) := by
    ext i j
    simp only [Near.restrict,submatrix_apply,hf,rankOrderMinorsRestriction_aux_body,stack_left]
  rw [eq]
  exact regularRowsOfTU ((rankOrderMinorsRestriction_aux_sidesTu ht).submatrix _ _).one_fromRows

private def rankOrderMinorsRestriction_aux_trial (I : RowIntervalProblem) : InequalityIP.Trial :=
  ⟨⟨I.p+I.p,I.n,I.L,⟨rankOrderMinorsRestriction_aux_sides I.lower I.upper I.T,SignedRows.rhs I.lower I.upper,
    rankOrderMinorsRestriction_aux_empty I.n,rankOrderMinorsRestriction_aux_empty I.n⟩,I.c⟩,fun _ ↦ false⟩

private theorem rankOrderMinorsRestriction_aux_trialOk (I : RowIntervalProblem) (b : Answer I.n)
    (hb : (rankOrderMinorsRestriction_aux_trial I).problem.Correct b) : rankOrderMinorsRestriction_aux_ok I b := by
  have e (z : Vec ℤ I.n) (d : Bool) :
      (rankOrderMinorsRestriction_aux_sides I.lower I.upper I.T *ᵥ z ≤ (if d then 0 else SignedRows.rhs I.lower I.upper)) ↔
      (if d then Recedes I.lower I.upper else Within I.lower I.upper) (I.T *ᵥ z) := by
    have k := SignedRows.ends I.lower I.upper I.T 0 z 0 d
    simp only [zero_mul,add_zero,zero_smul] at k
    cases d <;> exact k
  have hf (z) : (rankOrderMinorsRestriction_aux_trial I).problem.Feasible z ↔
      Within I.lower I.upper (I.T *ᵥ z) ∧ evaluate I.L.γ z = I.L.r := by
    rw [← show rankOrderMinorsRestriction_aux_sides I.lower I.upper I.T *ᵥ z ≤ SignedRows.rhs I.lower I.upper ↔
        Within I.lower I.upper (I.T *ᵥ z) from e z false]
    simp [rankOrderMinorsRestriction_aux_trial,InequalityIP.Trial.problem,Inequalities.Feasible,rankOrderMinorsRestriction_aux_empty,Within]
    rfl
  have hd (z) : (rankOrderMinorsRestriction_aux_trial I).problem.Direction z ↔
      Recedes I.lower I.upper (I.T *ᵥ z) ∧ evaluate I.L.γ z = 0 := by
    rw [← show rankOrderMinorsRestriction_aux_sides I.lower I.upper I.T *ᵥ z ≤ 0 ↔
        Recedes I.lower I.upper (I.T *ᵥ z) from e z true]
    simp [rankOrderMinorsRestriction_aux_trial,InequalityIP.Trial.problem,Inequalities.Direction,rankOrderMinorsRestriction_aux_empty,Recedes]
    rfl
  cases b with
  | infeasible => exact fun z hz ↦ hb z ((hf z).mpr hz)
  | optimal z => exact ⟨(hf _).mp hb.1,fun y hy ↦ hb.2 y ((hf _).mpr hy)⟩
  | unbounded z v => exact ⟨(hf _).mp hb.1,(hd _).mp hb.2.1,hb.2.2⟩

end

private theorem rankOrderMinorsRestriction_aux_trialSolve {Ω : Type 1} {I : Ω → RowIntervalProblem} {g : Ω → ℕ}
    {x : Ω → Value} (hi : Prog g x (fun u ↦ (I u).input))
    (le : ∀ u, (I u).L.m ≤ g u) (ht : ∀ u, TotallyUnimodular (I u).T) : rankOrderMinorsRestriction_aux_solve g x I := by
  let y := fun u ↦ (I u).input
  have h : SP (envOf y) y := Run.arg _
  have l := h.snd.snd.fst
  have r := h.snd.snd.snd.fst
  have n := h.fst.snd.fst.len
  have empty := rankOrderMinorsRestriction_aux_emptyCode n
  have mat := SignedRows.signedMat (A := fun u ↦ (I u).T) l r h.snd.fst n
  have rhs := SignedRows.rhsProgram l r
  have prep : SP (envOf y) (fun u ↦ (rankOrderMinorsRestriction_aux_trial (I u)).input) :=
    (h.fst.both (mat.both (rhs.both (empty.both
      (empty.both h.snd.snd.snd.snd))))).both (rhs.len.vec fun D _ _ ↦ Run.no D)
  obtain ⟨q,d,e,_,_,run⟩ := inequalitiesAndCoordinateBounds
  obtain ⟨out,hout,hb⟩ := rankOrderMinorsRestriction_aux_group (q := q) (s := fun u ↦ (rankOrderMinorsRestriction_aux_trial (I u)).size)
    (x := fun u ↦ (rankOrderMinorsRestriction_aux_trial (I u)).input)
    (accept := fun u z ↦ ∃ b, z = .ipAnswer b ∧ (rankOrderMinorsRestriction_aux_trial (I u)).problem.Correct b)
    (fun u ↦ (I u).L)
    (by
      intro u
      simp only [InequalityIP.Trial.size,InequalityIP.Trial.input,Center.Data.size,
        Center.Data.input,Labelling.input,Value.fixedTable,Value.labels,Value.integerMatrix,Value.words]
      omega)
    (fun G _ _ ↦ by
      obtain ⟨C,hC⟩ := run G
      let k := Fintype.card G
      refine ⟨C+d k,C+e k,fun u iso ↦ ?_⟩
      have card : (rankOrderMinorsRestriction_aux_trial (I u)).base.L.m = k :=
        (Fintype.card_fin _).symm.trans (Fintype.card_congr ((I u).L.e.trans iso.toEquiv))
      obtain ⟨t,z,he,hc,ha,hb,hz⟩ := hC (rankOrderMinorsRestriction_aux_trial (I u)) iso (rankOrderMinorsRestriction_aux_sidesTu (ht u))
      rw [card] at ha hb
      refine ⟨t,z,he,hc,ha.trans ?_,hb.trans ?_,hz⟩ <;>
        rw [one_mul,pow_add] <;> exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.trans_le
          (Nat.pow_le_pow_left (by omega) _)).le)
  choose b he hb using hb
  rw [funext he] at hout
  exact ⟨b,rankOrderMinorsRestriction_aux_comp (rankOrderMinorsRestriction_aux_comp hi (rankOrderMinorsRestriction_aux_sp _ prep)) (rankOrderMinorsRestriction_aux_weaken hout le),
    fun u ↦ rankOrderMinorsRestriction_aux_trialOk _ _ (hb u)⟩

/-! ### The lattice equation and the extra column -/

open GroupOptimization.GroupConstrainedIP.Localization (attach drop strips)

section
variable {n p : ℕ} {A T : Mat ℤ p n} {u : Vec ℤ p} {v : Vec ℤ n}
  {r : Fin n → Fin p} {a ν : ℤ}

private theorem rankOrderMinorsRestriction_aux_reading (hc : ChosenBasis A r a ν) (hf : FractionalPart A r a ν T u v)
    (x : Vec ℤ n) (t : ℤ) (he : v ⬝ᵥ (A.submatrix r id *ᵥ x) = MinorBasis.d a ν * t) :
    A *ᵥ x = T *ᵥ (A.submatrix r id *ᵥ x) + t • (MinorBasis.ζ a • u) := by
  let B := A.submatrix r id
  let d := MinorBasis.d a ν
  have hd : d ≠ 0 := hc.scaled.1.ne
  have hm : Affine.numerator A r = d • T + MinorBasis.ζ a • vecMulVec u v := by
    have hz := Affine.numerator_cast hd hc.2.2.2.2.2.1
    change overQ (Affine.numerator A r) = (d : ℚ) • MinorBasis.M A r at hz
    rw [hf.2.2.2.2.2.1,smul_add,smul_smul,mul_div_cancel₀ _ (show (d : ℚ) ≠ 0 by exact_mod_cast hd)] at hz
    ext i j
    have h := congrFun (congrFun hz i) j
    simp only [overQ,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Int.coe_castRingHom,smul_eq_mul] at h ⊢
    exact_mod_cast h
  have e : Affine.numerator A r * B = d • A := by
    change A * Lattice.numerator B * B = _
    rw [Matrix.mul_assoc,Lattice.numerator_mul,Int.natCast_natAbs,
      show |B.det| = d from hc.2.2.2.2.2.1,Matrix.mul_smul,Matrix.mul_one]
  apply smul_right_injective (Vec ℤ p) hd
  dsimp only
  rw [← smul_mulVec,← e,hm,← mulVec_mulVec,add_mulVec,smul_mulVec,smul_mulVec,
    vecMulVec_mulVec,smul_add]
  have op (b : ℤ) : MulOpposite.op b • u = b • u := by ext; exact mul_comm _ _
  rw [op]
  unfold B
  rw [he]
  simp only [smul_smul,d]
  ring_nf

private def rankOrderMinorsRestriction_aux_valid (A T : Mat ℤ p n) (u : Vec ℤ p) (v : Vec ℤ n) (d : ℤ)
    (N : Mat ℤ n n) (q : Vec ℤ n) :=
  (∀ z t, v ⬝ᵥ z = d*t → A *ᵥ (N *ᵥ z + t • q) = T *ᵥ z + t • u) ∧
  ∀ x, ∃ z t, v ⬝ᵥ z = d*t ∧ N *ᵥ z + t • q = x

private theorem rankOrderMinorsRestriction_aux_inverse (hc : ChosenBasis A r a ν) (hf : FractionalPart A r a ν T u v)
    (j : Fin n) (hj : |v j| = 1) :
    let B := A.submatrix r id
    let d := MinorBasis.d a ν
    let w := Pi.single j (v j)
    ∃ (N : Mat ℤ n n) (q : Vec ℤ n),
      (∀ i, B *ᵥ N.col i = Pi.single i 1 - v i • w) ∧ B *ᵥ q = d • w ∧
      rankOrderMinorsRestriction_aux_valid A T (MinorBasis.ζ a • u) v d N q := by
  intro B d w
  obtain ⟨bij,_,h⟩ := integralChangeOfVariables A r a ν T u v hc hf
  obtain ⟨f,hl,he⟩ := h j hj
  let f₀ : Vec ℤ n →ₗ[ℤ] Vec ℤ n := f.comp (LinearMap.inl ℤ _ _)
  let N := LinearMap.toMatrix' f₀
  let q := f (0,1)
  have ev (z : Vec ℤ n) (t : ℤ) : N *ᵥ z + t • q = f (z,t) := by
    rw [show N *ᵥ z = f (z,0) from LinearMap.toMatrix'_mulVec f₀ z]
    unfold q
    rw [← map_smul,← map_add]
    simp
  refine ⟨N,q,?_,?_,?_,?_⟩
  · intro i
    have ht := he (Pi.single i 1) 0
    rw [← ev,mulVec_single_one,zero_smul,add_zero,dotProduct_single_one,mul_zero,sub_zero] at ht
    exact ht
  · simpa [q,w,B,d] using he 0 1
  · intro z t ht
    have e : B *ᵥ (N *ᵥ z + t • q) = z := by
      rw [ev]
      simpa [ht,d] using he z t
    have h := rankOrderMinorsRestriction_aux_reading hc hf (N *ᵥ z + t • q) t (by rw [e]; exact ht)
    rwa [e] at h
  intro x
  exact ⟨B *ᵥ x,(v ⬝ᵥ (B *ᵥ x)) / d,bij.1 (Set.mem_univ x),(ev _ _).trans (hl x)⟩

private def rankOrderMinorsRestriction_aux_single (q : Vec ℤ n) : Mat ℤ n 1 := Matrix.of fun i _ ↦ q i

private def rankOrderMinorsRestriction_aux_column (I : RowIntervalProblem) (T : Mat ℤ I.p I.n) (u : Vec ℤ I.p)
    (v : Vec ℤ I.n) (d : ℤ) (N : Mat ℤ I.n I.n) (q : Vec ℤ I.n) :
    Column (I.p + I.p + 2) I.n where
  L := rankOrderMinorsRestriction_aux_labels I.L N
  F := rankOrderMinorsRestriction_aux_body I.lower I.upper T v
  b := Fin.append (SignedRows.rhs I.lower I.upper) ![0,0]
  c := basisCost N I.c
  Fₜ := Fin.append (SignedRows.signed I.lower I.upper u) ![-d,d]
  γₜ := evaluate I.L.γ q
  cₜ := basisCost (rankOrderMinorsRestriction_aux_single q) I.c
  ℓₜ := none
  uₜ := none
  D := 2

private theorem rankOrderMinorsRestriction_aux_limits (l h : Vec (Option ℤ) p) (T : Mat ℤ p n) (u : Vec ℤ p)
    (v : Vec ℤ n) (d : ℤ) (z : Vec ℤ n) (t : ℤ) (dir : Bool) :
    (∀ i, (rankOrderMinorsRestriction_aux_body l h T v *ᵥ z) i + t * Fin.append (SignedRows.signed l h u) ![-d,d] i ≤
      if dir then 0 else Fin.append (SignedRows.rhs l h) ![0,0] i) ↔
    (if dir then Recedes l h else Within l h) (T *ᵥ z + t • u) ∧ v ⬝ᵥ z = d*t := by
  rw [← SignedRows.ends,Fin.forall_fin_add]
  simp only [rankOrderMinorsRestriction_aux_body,rankOrderMinorsRestriction_aux_sides,mulVec,stack_left,stack_right,of_apply,Fin.append_left,Fin.append_right]
  apply and_congr_right
  intro _
  cases dir <;> simp [Fin.forall_fin_two, mul_comm t] <;>
    rw [show (fun j ↦ v j) = v from rfl,show (fun j ↦ -v j) = -v from rfl,neg_dotProduct] <;> omega

private theorem rankOrderMinorsRestriction_aux_splitEval {G : Type} [AddCommGroup G] (γ : Vec G n)
    (N : Mat ℤ n n) (q z : Vec ℤ n) (t : ℤ) :
    evaluate (fun j ↦ evaluate γ (N.col j)) z + t • evaluate γ q =
      evaluate γ (N *ᵥ z + t • q) := by
  rw [evaluateInBasis]
  simp [evaluate,Finset.smul_sum,smul_smul,add_smul,Finset.sum_add_distrib]

private theorem rankOrderMinorsRestriction_aux_strip (N : Mat ℤ n n) (q : Vec ℤ n) (y : Vec ℤ (n+1)) :
    strips N q *ᵥ y = N *ᵥ drop y + y (Fin.last n) • q := by
  ext i
  simp [strips,mulVec,dotProduct,Fin.sum_univ_castSucc,drop,mul_comm]

private theorem rankOrderMinorsRestriction_aux_correct (I : RowIntervalProblem) (T : Mat ℤ I.p I.n) (u : Vec ℤ I.p)
    (v : Vec ℤ I.n) (d : ℤ) (N : Mat ℤ I.n I.n) (q : Vec ℤ I.n)
    (hv : rankOrderMinorsRestriction_aux_valid I.T T u v d N q) (b : Answer (I.n+1))
    (hb : (rankOrderMinorsRestriction_aux_column I T u v d N q).Correct b) : rankOrderMinorsRestriction_aux_ok I (rankOrderMinorsRestriction_aux_restore (strips N q) b) := by
  refine rankOrderMinorsRestriction_aux_transport (strips N q) ?_ ?_ ?_ ?_ b hb
  · intro y h
    obtain ⟨hl,_,_,hg⟩ := h
    obtain ⟨hm,he⟩ := (rankOrderMinorsRestriction_aux_limits I.lower I.upper T u v d (drop y) (y (Fin.last I.n)) false).mp hl
    rw [rankOrderMinorsRestriction_aux_strip, hv.1 _ _ he]
    exact ⟨hm,(rankOrderMinorsRestriction_aux_splitEval I.L.γ N q _ _).symm.trans hg⟩
  · intro y h
    obtain ⟨hl,_,_,hg⟩ := h
    obtain ⟨hm,he⟩ := (rankOrderMinorsRestriction_aux_limits I.lower I.upper T u v d (drop y) (y (Fin.last I.n)) true).mp hl
    rw [rankOrderMinorsRestriction_aux_strip,hv.1 _ _ he]
    exact ⟨hm,(rankOrderMinorsRestriction_aux_splitEval I.L.γ N q _ _).symm.trans hg⟩
  · intro x hx
    obtain ⟨z,t,he,rfl⟩ := hv.2 x
    refine ⟨attach z t,?_,by rw [rankOrderMinorsRestriction_aux_strip,Localization.first_attach,Localization.last]⟩
    have hm := hx.1
    rw [hv.1 _ _ he] at hm
    refine ⟨?_,by simp [rankOrderMinorsRestriction_aux_column],by simp [rankOrderMinorsRestriction_aux_column],?_⟩
    · have ht := (rankOrderMinorsRestriction_aux_limits I.lower I.upper T u v d z t false).mpr ⟨hm,he⟩
      simp only [Localization.first,Localization.last]
      exact ht
    simp only [Localization.first,Localization.last]
    exact (rankOrderMinorsRestriction_aux_splitEval I.L.γ N q z t).trans hx.2
  intro y
  have cost : (basisCost (rankOrderMinorsRestriction_aux_single q) I.c).val 0 = evaluate I.c.val q := by
    have h := basisCost_eq I.c (rankOrderMinorsRestriction_aux_single q) (Pi.single 0 1)
    rw [mulVec_single_one] at h
    simpa [evaluate,rankOrderMinorsRestriction_aux_single] using h
  rw [rankOrderMinorsRestriction_aux_strip]
  change evaluate (basisCost N I.c).val (drop y) + y (Fin.last I.n) •
    (basisCost (rankOrderMinorsRestriction_aux_single q) I.c).val 0 = _
  rw [basisCost_eq,cost,← rankOrderMinorsRestriction_aux_splitEval,evaluateInBasis]

end

section
variable {Ω : Type 1} {E : Env Ω} {n : Ω → ℕ} {B : ∀ u, Mat ℤ (n u) (n u)}
    {x y : ∀ u, Vec ℤ (n u)}

private theorem rankOrderMinorsRestriction_aux_invert (hb : SP E (fun u ↦ .mat (overQ (B u))))
    (hx : SP E (fun u ↦ .heights (x u))) (hn : ∀ u, (B u).det ≠ 0)
    (he : ∀ u, B u *ᵥ y u = x u) : SP E (fun u ↦ .heights (y u)) := by
  have h := hb.invertQ fun u ↦ (Lattice.Inverse.ofDet (hn u)).rational_ne
  refine (h.mulVec hx).congr fun u ↦ congrArg Value.rats ?_
  change (overQ (B u))⁻¹ *ᵥ intVec ℚ (x u) = intVec ℚ (y u)
  rw [← he,castVec,mulVec_mulVec,nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (Lattice.Inverse.ofDet (hn u)).rational_ne),one_mulVec]

private theorem rankOrderMinorsRestriction_aux_inverseCode {p : Ω → ℕ} {A T : ∀ u, Mat ℤ (p u) (n u)}
    {b : ∀ u, Vec ℤ (p u)} {v : ∀ u, Vec ℤ (n u)} {a ν : Ω → ℤ}
    {r : ∀ u, Fin (n u) → Fin (p u)}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hr : SP E (fun u ↦ .indices fun j ↦ (r u j).val))
    (hd : SP E (fun u ↦ .rat (MinorBasis.d (a u) (ν u)))) (hv : SP E (fun u ↦ .heights (v u)))
    (hc : ∀ u, ChosenBasis (A u) (r u) (a u) (ν u))
    (hf : ∀ u, FractionalPart (A u) (r u) (a u) (ν u) (T u) (b u) (v u)) :
    ∃ (N : ∀ u, Mat ℤ (n u) (n u)) (q : ∀ u, Vec ℤ (n u)),
      SP E (fun u ↦ .integerMatrix (N u)) ∧ SP E (fun u ↦ .heights (q u)) ∧
      ∀ u, rankOrderMinorsRestriction_aux_valid (A u) (T u) (MinorBasis.ζ (a u) • b u) (v u)
        (MinorBasis.d (a u) (ν u)) (N u) (q u) := by
  have unit (u) : ∃ j, |v u j| = 1 :=
    (integralChangeOfVariables _ _ _ _ _ _ _ (hc u) (hf u)).2.1
  let j := fun u ↦ pick (unit u)
  have hj := hv.len.selectIndex (R := fun u i ↦ |v u i| = 1) unit fun _ l hi ↦
    MinorExchange.unitCode ((hv.pull l).entry hi)
  choose N q he hq valid using fun u ↦ rankOrderMinorsRestriction_aux_inverse (hc u) (hf u) (j u) (pick_spec (unit u))
  have hw : SP E (fun u ↦ .heights (Pi.single (j u) (v u (j u)))) :=
    ((hv.entry hj).timesHeights (hv.len.singleHeight hj)).congr fun u ↦ by
      apply congrArg Value.heights
      ext k
      by_cases h : k = j u <;> simp [j] at h ⊢ <;> simp [h]
  have hB := ha.pickRows hr
  have nz (u) : ((A u).submatrix (r u) id).det ≠ 0 :=
    abs_ne_zero.mp ((hc u).2.2.2.2.2.1.symm ▸ (hc u).scaled.1.ne)
  have trans : SP E (fun u ↦ .mat (overQ (N u)ᵀ)) := by
    refine hv.len.vec fun D l hi ↦ ?_
    have z := ((hv.len.pull l).singleHeight hi).subHeights
      (((hv.pull l).entry hi).timesHeights (hw.pull l))
    exact rankOrderMinorsRestriction_aux_invert (E := D) (y := fun i : Steps n ↦ (N i.1).col i.2) (hB.pull l) z
      (fun i ↦ nz _) (fun i ↦ he i.1 i.2)
  exact ⟨N,q,hv.len.vec fun _ l hi ↦ (trans.pull l).matrixColumn hi,
    rankOrderMinorsRestriction_aux_invert hB (hd.timesHeights hw) nz hq,valid⟩

private theorem rankOrderMinorsRestriction_aux_columnCode {I : Ω → RowIntervalProblem}
    {T : ∀ u, Mat ℤ (I u).p (I u).n} {b : ∀ u, Vec ℤ (I u).p}
    {v q : ∀ u, Vec ℤ (I u).n} {d : Ω → ℤ} {N : ∀ u, Mat ℤ (I u).n (I u).n}
    (hs : ∀ u, E.oracle u = silent)
    (hi : SP E (fun u ↦ (I u).input)) (ht : SP E (fun u ↦ .integerMatrix (T u)))
    (hb : SP E (fun u ↦ .heights (b u))) (hv : SP E (fun u ↦ .heights (v u)))
    (hd : SP E (fun u ↦ .rat (d u))) (hn : SP E (fun u ↦ .mat (overQ (N u))))
    (hq : SP E (fun u ↦ .heights (q u))) :
    ISP E (fun u ↦ (rankOrderMinorsRestriction_aux_column (I u) (T u) (b u) (v u) (d u) (N u) (q u)).input) := by
  have lab := rankOrderMinorsRestriction_aux_labelCode (L := fun u ↦ (I u).L) hs hi.fst hn hv.len
  have cost := rankOrderMinorsRestriction_aux_costCode hi.snd.snd.snd.snd hn hv.len
  have l := hi.snd.snd.fst
  have r := hi.snd.snd.snd.fst
  have eq : SP E (fun i ↦ .integerMatrix (Matrix.of ![v i,-v i])) :=
    SignedRows.double (a := v) (b := fun i ↦ -v i) (fun _ ↦ Value.integerVector) hv (negProgram hv)
  have mat := stackProgram (SignedRows.signedMat l r ht hv.len) eq
  have rhs := appendProgram (SignedRows.rhsProgram l r) (zeroProgram (Run.const E 2))
  have zero : (0 : Vec ℤ 2) = ![0,0] := by ext j; fin_cases j <;> rfl
  simp only [zero] at rhs
  have old := lab.pair ((mat.both (rhs.both cost)).integer hs)
  have t : SP E (fun i ↦ .integerVector ![-d i,d i]) :=
    SignedRows.double (a := fun i ↦ -d i) (b := d) (fun _ z ↦ .rat z)
      (hd.negQ.congr fun _ ↦ by simp) hd
  have col := appendProgram (SignedRows.signedVec l r hb) t
  have single : SP E (fun u ↦ .mat (overQ (rankOrderMinorsRestriction_aux_single (q u)))) :=
    hq.len.vec fun _ l i ↦ (Run.one _).vector fun _ k _ ↦ (((hq.pull l).entry i).pull k)
  have price := rankOrderMinorsRestriction_aux_costCode hi.snd.snd.snd.snd single (Run.one E)
  have label := hi.fst.evaluateZ hq hs
  have extra := (col.integer hs).pair
    (label.pair ((price.both ((SignedRows.none E).both (SignedRows.none E))).integer hs))
  exact (old.pair extra).pair ((Run.const E 2).integer hs)

end

private theorem rankOrderMinorsRestriction_aux_solveColumn {Ω : Type 1} {p n g : Ω → ℕ} {x : Ω → Value}
    (X : ∀ u, Column (p u) (n u))
    (hi : Prog g x (fun u ↦ (X u).input))
    (hn : ∀ u, 0 < n u) (le : ∀ u, (X u).L.m ≤ g u) (hd : ∀ u, (X u).D = 2)
    (hf : ∀ u, AllMinors (X u).F 2 ∧ Near.RegularDeletion (X u).F 0 1) :
    ∃ b : ∀ u, Answer (n u + 1), Prog g x (fun u ↦ .ipAnswer (b u)) ∧ ∀ u, (X u).Correct (b u) := by
  obtain ⟨q,run⟩ := rankOrderMinorsRestriction_aux_columnSolver
  obtain ⟨out,hout,hb⟩ := rankOrderMinorsRestriction_aux_group (q := q) (s := fun u ↦ p u + n u + (X u).L.m)
    (x := fun u ↦ (X u).input)
    (accept := fun u z ↦ ∃ b, z = .ipAnswer b ∧ (X u).Correct b)
    (fun u ↦ (X u).L)
    (by
      intro u
      simp only [Column.input,ordinary,StrictIP.Data.input,Labelling.input,
        Value.fixedTable,Value.labels,Value.integerMatrix,Value.words]
      omega)
    (fun G _ _ ↦ by
      obtain ⟨d,e,h⟩ := run G
      exact ⟨d,e,fun u iso ↦ h (X u) (hn u) iso (hd u) (hf u).1 (hf u).2⟩)
  choose b he hb using hb
  rw [funext he] at hout
  exact ⟨b,rankOrderMinorsRestriction_aux_comp hi (rankOrderMinorsRestriction_aux_weaken hout le),hb⟩

private theorem rankOrderMinorsRestriction_aux_nonunit {Ω : Type 1} {g : Ω → ℕ} {x : Ω → Value}
    {I : Ω → RowIntervalProblem} {r : ∀ u, Fin (I u).n → Fin (I u).p}
    {a ν : Ω → ℤ}
    (hi : Prog g x (fun u ↦ (I u).input))
    (hr : Prog g x (fun u ↦ rankOrderMinorsRestriction_aux_enc (r u,a u,ν u)))
    (le : ∀ u, (I u).L.m ≤ g u)
    (hc : ∀ u, ChosenBasis (I u).T (r u) (a u) (ν u)) : rankOrderMinorsRestriction_aux_solve g x I := by
  let y := fun u ↦ Value.pair (I u).input (rankOrderMinorsRestriction_aux_enc (r u,a u,ν u))
  have h : SP (envOf y) y := Run.arg _
  have prep : Prog g x (fun u ↦ selectedBasisInput (I u).T (r u) (a u) (ν u)) :=
    rankOrderMinorsRestriction_aux_comp (rankOrderMinorsRestriction_aux_pair hi hr) (rankOrderMinorsRestriction_aux_sp _ (h.fst.snd.fst.both h.snd))
  obtain ⟨q,d,e,run⟩ := rankOneFractionalPart
  obtain ⟨out,hout,hf⟩ := rankOrderMinorsRestriction_aux_invoke (g := g) (q := q)
    (s := fun u ↦ (I u).p+(I u).n)
    (x := fun u ↦ selectedBasisInput (I u).T (r u) (a u) (ν u))
    (accept := fun u y ↦ ∃ T b v, y = .pair (.integerMatrix T) (.pair (.integerVector b)
      (.integerVector v)) ∧ FractionalPart (I u).T (r u) (a u) (ν u) T b v ∧
        TwoUnitMinors T b v (ν u))
    (by intro u; simp only [selectedBasisInput,Value.integerMatrix,Value.words]; omega)
    (fun _ ↦ ⟨d,e,1,fun u _ ↦ run _ _ _ _ _ _ (hc u)⟩)
  choose T b v he hf _ using hf
  rw [funext he] at hout
  let z := fun u ↦ Value.pair (y u) (.pair (.integerMatrix (T u))
    (.pair (.integerVector (b u)) (.integerVector (v u))))
  have stage : Prog g x z := rankOrderMinorsRestriction_aux_pair (rankOrderMinorsRestriction_aux_pair hi hr) (rankOrderMinorsRestriction_aux_comp prep hout)
  have hz : SP (envOf z) z := Run.arg _
  let ζ := fun u ↦ MinorBasis.ζ (a u)
  let D := fun u ↦ MinorBasis.d (a u) (ν u)
  have hζ : SP (envOf z) (fun u ↦ .rat (ζ u)) :=
    (hz.fst.snd.snd.fst.addQ (Run.oneQ _)).congr fun _ ↦ by simp [ζ,MinorBasis.ζ]
  have hd : SP (envOf z) (fun u ↦ .rat (D u)) :=
    ((hz.fst.snd.snd.snd.mulQ hζ).subQ (Run.oneQ _)).congr fun _ ↦ by
      simp [D,MinorBasis.d,ζ]
  obtain ⟨N,w,hN,hw,valid⟩ := rankOrderMinorsRestriction_aux_inverseCode (A := fun u ↦ (I u).T)
    (r := r) hz.fst.fst.snd.fst hz.fst.snd.fst hd hz.snd.snd.snd hc hf
  let X := fun u ↦ rankOrderMinorsRestriction_aux_column (I u) (T u) (ζ u • b u) (v u) (D u) (N u) (w u)
  have hx : ISP (envOf z) (fun u ↦ (X u).input) :=
    rankOrderMinorsRestriction_aux_columnCode (I := I) (N := N) (T := T) (v := v) (fun _ ↦ rfl)
      hz.fst.fst hz.snd.fst (hζ.timesHeights hz.snd.snd.fst) hz.snd.snd.snd hd hN hw
  obtain ⟨ans,ha,ok⟩ := rankOrderMinorsRestriction_aux_solveColumn X (rankOrderMinorsRestriction_aux_comp stage (rankOrderMinorsRestriction_aux_isp _ hx))
    (fun u ↦ by
      obtain ⟨i,_,_⟩ := (hc u).2.2.2.2.1
      exact i.pos) le (fun _ ↦ rfl)
    (fun u ↦ rankOrderMinorsRestriction_aux_bodyBounds (hf u).1 (hf u).2.2.2.2.2.2)
  have hm := Localization.stripsProgram (M := N) (d := w) hN hw
  exact ⟨_,rankOrderMinorsRestriction_aux_after (rankOrderMinorsRestriction_aux_comp stage (rankOrderMinorsRestriction_aux_sp _ hm)) ha,
    fun u ↦ rankOrderMinorsRestriction_aux_correct _ _ _ _ _ _ _ (valid u) _ (ok u)⟩

private theorem rankOrderMinorsRestriction_aux_fullSolve {Ω : Type 1} {g : Ω → ℕ} {I : Ω → RowIntervalProblem}
    (le : ∀ u, (I u).L.m ≤ g u) (hf : ∀ u, rankOrderMinorsRestriction_aux_full (I u).T) :
    rankOrderMinorsRestriction_aux_solve g (fun u ↦ (I u).input) I := by
  let x := fun u ↦ (I u).input
  have h : SP (envOf x) x := Run.arg _
  obtain ⟨w,hw,sel⟩ := rankOrderMinorsRestriction_aux_select (A := fun u ↦ (I u).T) h.snd.fst hf
  let C := fun u ↦ rankOrderMinorsRestriction_aux_mag (I u).T (w u).1 = 1
  have test := (rankOrderMinorsRestriction_aux_magCode (A := fun u ↦ (I u).T) (r := fun u ↦ (w u).1)
    h.snd.fst hw.fst).eqZ (Run.literalInt _ 1)
  refine rankOrderMinorsRestriction_aux_branch (B := fun u ↦ Answer (I u).n) (R := fun u ↦ rankOrderMinorsRestriction_aux_ok (I u))
    (fun _ ↦ Value.ipAnswer) (rankOrderMinorsRestriction_aux_sp g test) ?_ ?_
  · let l := (envOf x).on_lift C
    exact rankOrderMinorsRestriction_aux_unitSolve (I := fun u : {u // C u} ↦ I u.1)
      (r := fun u ↦ (w u.1).1) (rankOrderMinorsRestriction_aux_id _ _) (rankOrderMinorsRestriction_aux_sp _ (hw.fst.pull l))
      (fun u ↦ le _) (fun u ↦ hf _) fun u ↦ u.2
  let l := (envOf x).on_lift fun u ↦ ¬ C u
  exact rankOrderMinorsRestriction_aux_nonunit (I := fun u : {u // ¬C u} ↦ I u.1) (r := fun u ↦ (w u.1).1)
    (a := fun u ↦ (w u.1).2.1) (ν := fun u ↦ (w u.1).2.2) (rankOrderMinorsRestriction_aux_id _ _)
    (rankOrderMinorsRestriction_aux_sp _ (hw.pull l)) (fun u ↦ le _) fun u ↦ (sel u.1).resolve_left u.2

/-! ### Quotient by kernel labels and recovery of the original answer -/

private theorem rankOrderMinorsRestriction_aux_runMono {q : ICode} {s d e f h : ℕ} {x : Value} {P Q : Value → Prop}
    (hd : d ≤ f) (he : e ≤ h) (le : ∀ z, P z → Q z) (run : Runs q d e s x P) :
    Runs q f h s x Q := by
  obtain ⟨t,y,hx,hc,ht,hb,hy⟩ := run
  exact ⟨t,y,hx,hc,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)),
    hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)),le _ hy⟩

private theorem rankOrderMinorsRestriction_aux_lineMono {p n s d e f h : ℕ} {A : Mat ℤ p n}
    {P : Mat ℤ n s} {Q : Mat ℤ s n} {L : Labelling.{0} n} {c : Fractions n}
    {l r : Vec (Option ℤ) p} {post : ICode} (hd : d ≤ f) (he : e ≤ h) (z : Value)
    (hz : LinealityReduction L c A l r P Q post d e z) :
    LinealityReduction L c A l r P Q post f h z := by
  obtain ⟨H,w,ray,saved,ha,hb,hc,eq,back⟩ := hz
  exact ⟨H,w,ray,saved,ha,hb,hc,eq,fun b ok ↦ rankOrderMinorsRestriction_aux_runMono hd he (fun _ ↦ id) (back b ok)⟩

section
variable {Ω : Type 1} {g : Ω → ℕ} {x : Ω → Value} {I : Ω → RowIntervalProblem}

private theorem rankOrderMinorsRestriction_aux_onImage {t : Ω → Bool} (hi : Prog g x (fun u ↦ (I u).input))
    (ht : Prog g x (fun u ↦ .bit (t u))) (le : ∀ u, (I u).L.m ≤ g u)
    (hp : ∀ u, if t u then TotallyUnimodular (I u).T else rankOrderMinorsRestriction_aux_full (I u).T) :
    rankOrderMinorsRestriction_aux_solve g x I := by
  let C := fun u ↦ t u = true
  have test : Prog g x (fun u ↦ .bit (decide (C u))) := by simpa [C] using ht
  refine rankOrderMinorsRestriction_aux_branch (B := fun u ↦ Answer (I u).n) (R := fun u ↦ rankOrderMinorsRestriction_aux_ok (I u))
    (fun _ ↦ Value.ipAnswer) test ?_ ?_
  obtain ⟨q,hq⟩ := hi
  · exact rankOrderMinorsRestriction_aux_trialSolve (I := fun u : {u // C u} ↦ I u.1)
      ⟨q,fun f a hf hx ↦ hq (Subtype.val ∘ f) a hf hx⟩ (fun u ↦ le _)
      fun u ↦ by simpa only [show t u.1 = true from u.2,ite_true] using hp u.val
  obtain ⟨q,hq⟩ := hi
  obtain ⟨b,hb,ok⟩ := rankOrderMinorsRestriction_aux_fullSolve (I := fun u : {u // ¬C u} ↦ I u.1)
    (g := g ∘ Subtype.val) (fun u ↦ le _)
    (fun u ↦ by simpa only [ite_eq_right (show t u.1 ≠ true from u.2)] using hp u.val)
  exact ⟨b,rankOrderMinorsRestriction_aux_comp (y := fun u : {u // ¬ C u} ↦ (I u.1).input) ⟨q,fun f a hf hx ↦ hq (Subtype.val ∘ f) a hf hx⟩ hb,ok⟩

private theorem rankOrderMinorsRestriction_aux_reduce {s : Ω → ℕ} {P : ∀ u, Mat ℤ (I u).n (s u)}
    {Q : ∀ u, Mat ℤ (s u) (I u).n} {t : Ω → Bool}
    (hP : Prog (fun u ↦ (I u).L.m) x (fun u ↦ factorInput (I u).L (I u).c
      (I u).T (I u).lower (I u).upper (P u) (Q u)))
    (ht : Prog (fun u ↦ (I u).L.m) x (fun u ↦ .bit (t u)))
    (hr : ∀ u, (overQ (I u).T).rank = s u)
    (hg : ∀ u, rankOrderMinorsRestriction_aux_good (I u).T (P u) (Q u) (t u)) :
    rankOrderMinorsRestriction_aux_solve (fun u ↦ (I u).L.m) x I := by
  obtain ⟨pre,post,solve⟩ := removingLineality.2
  let g := fun u ↦ (I u).L.m
  let y := fun u ↦ factorInput (I u).L (I u).c (I u).T (I u).lower (I u).upper (P u) (Q u)
  let m := fun u ↦ (I u).p+(I u).n+s u+(I u).L.m
  let R := fun d e u ↦ LinealityReduction (I u).L (I u).c (I u).T (I u).lower
    (I u).upper (P u) (Q u) post d e
  have bounds (k : ℕ) : ∃ d e, ∀ u, g u = k → Runs pre d e (m u) (y u) (R d e u) := by
    apply rankOrderMinorsRestriction_aux_tables (fun u ↦ (I u).L) (R := fun d e u ↦ Runs pre d e (m u) (y u) (R d e u))
    · exact fun hd he ↦ rankOrderMinorsRestriction_aux_runMono hd he (rankOrderMinorsRestriction_aux_lineMono hd he)
    intro G _ _
    obtain ⟨d,e,h⟩ := solve G
    exact ⟨d,e,fun u iso ↦ h _ _ _ _ _ _ _ _ _ _ iso (hr u) (hg u).1 (hg u).2.1⟩
  choose d e run using bounds
  obtain ⟨out,hout,h⟩ := rankOrderMinorsRestriction_aux_invoke (g := g) (q := pre) (s := m) (x := y)
    (accept := fun u ↦ R (d (g u)) (e (g u)) u)
    (by
      intro u
      simp only [m,y,factorInput,rowInput,Labelling.input,Value.fixedTable,Value.labels,
        Value.integerMatrix,Value.words]
      omega)
    (fun k ↦ ⟨d k,e k,1,fun u he ↦ by rw [he]; exact run k u he⟩)
  unfold R LinealityReduction at h
  choose H w ray saved hq _ _ eq back using h
  let mem := fun u ↦ Value.pair (saved u) (match ray u with
      | none => .bit false
      | some r => .pair (.bit true) (.integerVector r))
  let J := fun u ↦ RowIntervalProblem.mk (I u).p (s u) (H u) ((I u).T * P u)
    (I u).lower (I u).upper (w u)
  let z := fun u ↦ Value.pair (mem u) (J u).input
  have hz : Prog g x z := by
    have e : out = z := by
      funext u
      rw [eq]
      unfold z mem
      cases ray u <;> rfl
    rw [e] at hout
    exact rankOrderMinorsRestriction_aux_comp hP hout
  have size (u) : (J u).L.m ≤ g u := by
    obtain ⟨π,surj,_⟩ := hq u
    have h := Fintype.card_le_of_surjective π surj
    rw [← Fintype.card_congr (H u).e,← Fintype.card_congr (I u).L.e,
      Fintype.card_fin,Fintype.card_fin] at h
    exact h
  have arg : SP (envOf z) z := Run.arg _
  obtain ⟨b,hb,ok⟩ := rankOrderMinorsRestriction_aux_onImage (I := J) (rankOrderMinorsRestriction_aux_comp hz (rankOrderMinorsRestriction_aux_sp _ arg.snd)) ht size
    (fun u ↦ (hg u).2.2)
  let data := fun u ↦ recoveryInput (y u) (mem u) (b u)
  have hp : Prog g x data := rankOrderMinorsRestriction_aux_pair hP (rankOrderMinorsRestriction_aux_pair (rankOrderMinorsRestriction_aux_comp hz (rankOrderMinorsRestriction_aux_sp _ arg.fst)) hb)
  obtain ⟨ans,ha,ho⟩ := rankOrderMinorsRestriction_aux_invoke (g := g) (q := post) (x := data)
    (s := fun u ↦ (data u).words)
    (accept := fun u z ↦ ∃ a, z = .ipAnswer a ∧ rankOrderMinorsRestriction_aux_ok (I u) a)
    (fun _ ↦ le_rfl) (fun k ↦ by
      refine ⟨d k,e k,1,fun u he ↦ ?_⟩
      obtain ⟨t,y,hr,hc,ht,hw,a,rfl,hf,_⟩ := back u (b u) (ok u)
      rw [he] at ht hw
      unfold data mem
      cases hray : ray u <;> rw [hray] at hr ht hw <;> exact ⟨t,_,hr,hc,ht,hw,a,rfl,hf⟩)
  choose a ea ok using ho
  rw [funext ea] at ha
  exact ⟨a,rankOrderMinorsRestriction_aux_comp hp ha,ok⟩

private theorem rankOrderMinorsRestriction_aux_program (hp : ∀ u, Primitive (I u).T) (hm : ∀ u, RankOrderPromise (I u).T) :
    rankOrderMinorsRestriction_aux_solve (fun u ↦ (I u).L.m) (fun u ↦ (I u).input) I := by
  let x := fun u ↦ (I u).input
  have hi : SP (envOf x) x := Run.arg _
  obtain ⟨P,Q,t,h,ok⟩ := rankOrderMinorsRestriction_aux_factors (A := fun u ↦ (I u).T) hi.snd.fst hi.fst.snd.fst.len
    (fun _ ↦ rfl) hp hm
  exact rankOrderMinorsRestriction_aux_reduce (P := P) (Q := Q) (rankOrderMinorsRestriction_aux_sp _ (hi.both h.snd))
    (rankOrderMinorsRestriction_aux_sp _ h.fst) (fun _ ↦ rfl) ok

end

/-! ### Initialization and bounds in the original dimensions -/

private theorem rankOrderMinorsRestriction_aux_words : Time RowIntervalProblem.size (fun I ↦ I.input.words) := by
  let rows (I : RowIntervalProblem) : StrictIP.Data := ⟨I.p,I.n,I.L,I.T,0,I.c⟩
  have hr : Time RowIntervalProblem.size (fun I ↦ (rows I).input.words) :=
    Certificates.Rows.words.pull rows
  have hp : Time RowIntervalProblem.size RowIntervalProblem.p :=
    Small.base.mono fun I ↦ by unfold RowIntervalProblem.size; omega
  have ends := ((hp.mul (.const 3)).add hp).add (.const 1)
  refine ((hr.add (ends.add ends)).add (.const 2)).mono fun I ↦ ?_
  have eq (v : Fin I.p → Option ℤ) : (Value.ends v).words = I.p * 3 + I.p + 1 := by
    simp [Value.ends,Value.endpoint,Value.words]
  simp only [rows,RowIntervalProblem.input,rowInput,StrictIP.Data.input,Value.words,eq]
  omega

/-- With no variables the label array already encodes an empty vector of
bounds. The empty basis is unimodular and requires no arithmetic to prepare. -/
private theorem rankOrderMinorsRestriction_aux_zero :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e, ∀ I : RowIntervalProblem,
      I.n = 0 → (I.L.G ≃+ G) → Solves q d e I.size I.input (rankOrderMinorsRestriction_aux_ok I) := by
  let V := {I : RowIntervalProblem // I.n = 0}
  let F := make (fun u : V ↦ u.1.size) (fun u ↦ u.1.input) (rankOrderMinorsRestriction_aux_words.pull Subtype.val)
  have arg : Act F (fun u ↦ u.1.input) := Act.arg _ rfl
  have empty : Act F (fun u ↦ .ends (rankOrderMinorsRestriction_aux_empty u.val.n)) := by
    have e : (fun u : V ↦ Value.ends (rankOrderMinorsRestriction_aux_empty u.val.n)) =
        (fun u ↦ Value.labels u.val.L.e u.val.L.γ) := by
      funext u
      unfold Value.ends Value.labels
      congr 1
      ext i
      have := u.2
      have := i.isLt
      omega
    rw [e]
    exact arg.fst.snd.fst
  obtain ⟨p,d,e,run⟩ := Act.finish
    (accept := fun (u : V) z ↦ z = boxInput u.1.L u.1.c u.1.T (rankOrderMinorsRestriction_aux_empty u.1.n)
      (rankOrderMinorsRestriction_aux_empty u.1.n) u.1.lower u.1.upper) (arg.pair (empty.pair empty)) (fun _ ↦ rfl)
  obtain ⟨q,hq⟩ := allMinorsRestriction.1
  refine ⟨.comp p q,fun G _ _ ↦ ?_⟩
  obtain ⟨f,h,solve⟩ := hq G
  obtain ⟨D,E,compose⟩ := composeRuns d e f h
  refine ⟨D,E,fun I hn iso ↦ compose (run ⟨I,hn⟩) ?_⟩
  rintro _ rfl
  have hm : AllInMinorSet I.T := by
    refine ⟨0,by norm_num [PermittedParameter],?_⟩
    intro k f g
    cases k with
    | zero => simp [InMinorSet]
    | succ k => have := (g 0).isLt; omega
  obtain ⟨t,y,he,hc,ht,hb,a,rfl,ha⟩ := solve I.L I.c I.T (rankOrderMinorsRestriction_aux_empty I.n) (rankOrderMinorsRestriction_aux_empty I.n)
    I.lower I.upper iso hm
  refine ⟨t,_,he,hc,ht,hb,a,rfl,?_⟩
  cases a <;> simpa [rankOrderMinorsRestriction_aux_ok,RowAnswer,BoxOptimum,Outcome,Within,Recedes,rankOrderMinorsRestriction_aux_empty] using ha

private theorem rankOrderMinorsRestriction_aux_positive :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e, ∀ I : RowIntervalProblem,
      0 < I.n → (I.L.G ≃+ G) → Primitive I.T → RankOrderPromise I.T →
      Solves q d e I.size I.input (rankOrderMinorsRestriction_aux_ok I) := by
  let V := {I : RowIntervalProblem // 0 < I.n ∧ Primitive I.T ∧ RankOrderPromise I.T}
  let x := fun u : V ↦ u.1.input
  let F := make (fun u : V ↦ u.1.size) x (rankOrderMinorsRestriction_aux_words.pull Subtype.val)
  have a : Act F x := Act.arg _ rfl
  have init : Act F (fun u ↦ RowProgram.pad (x u)) := by
    refine Act.begin (fun _ ↦ rfl) a a.snd.snd.snd.snd (fun u ↦ u.2.1) ?_
    exact ((Run.one F).both (Run.oneQ F)).both (Run.arg F)
  obtain ⟨p,hp⟩ := init
  obtain ⟨b,⟨q,hq⟩,ok⟩ := rankOrderMinorsRestriction_aux_program (I := fun u : V ↦ u.1)
    (fun u ↦ u.2.2.1) (fun u ↦ u.2.2.2)
  refine ⟨.comp p q,fun G _ _ ↦ ?_⟩
  let W := {u : V // u.1.L.m ≤ Fintype.card G}
  let f : W → V := Subtype.val
  let N := F.N ∘ f
  let P := F.pre ∘ f
  have fit : Seed.Integral.Fits N P (x ∘ f) := ⟨F.words.pull f,F.width.pull f⟩
  obtain ⟨c,he,ht,hb⟩ := hp
  have start : Seed.Integral.Runs N P (x ∘ f) p (RowProgram.pad ∘ x ∘ f) :=
    ⟨c ∘ f,fun u ↦ he (f u),ht.pull f,hb.pull f⟩
  obtain ⟨t,exec,time,bits⟩ := start.comp (hq f _ (fun u ↦ u.2) fit)
  obtain ⟨d,hd⟩ := time.bound
  obtain ⟨e,hw⟩ := bits
  refine ⟨d,e,fun I hn iso hpr hm ↦ ?_⟩
  have card : I.L.m = Fintype.card G :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr (I.L.e.trans iso.toEquiv))
  let u : W := ⟨⟨I,hn,hpr,hm⟩,card.le⟩
  refine ⟨t u,_,exec u,(Seed.Integral.noCalls (exec u)).1,?_,?_,b (f u),rfl,ok (f u)⟩
  · rw [one_mul]; exact hd u
  rw [one_mul]; exact hw u I.input.width le_rfl

/-- Theorem 15.6 (A restriction on rank-order minors).
For fixed G, optimize over integral intervals on Ax in deterministic strongly polynomial time if
the rank-order minors have gcd one and lie in one allowed S(a). The promise includes rows with
vacuous bounds. No parameter is supplied. -/
theorem rankOrderMinorsRestriction :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (A : Matrix (Fin p) (Fin n) ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → Primitive A → RankOrderPromise A →
        Solves q d e (p + n + L.m) (rowInput L c A l' u')
          (RowAnswer L c A l' u') := by
  let F := make RowIntervalProblem.size RowIntervalProblem.input rankOrderMinorsRestriction_aux_words
  have arg : Act F RowIntervalProblem.input := Act.arg _ rfl
  obtain ⟨test,d,e,check⟩ := Act.finish
    (accept := fun (I : RowIntervalProblem) z ↦ z = .bit (decide (I.n = 0))) arg.fst.snd.fst.len.empty
    (fun _ ↦ rfl)
  obtain ⟨zero,hz⟩ := rankOrderMinorsRestriction_aux_zero
  obtain ⟨pos,hp⟩ := rankOrderMinorsRestriction_aux_positive
  refine ⟨.branch test zero pos,fun G _ _ ↦ ?_⟩
  obtain ⟨f,h,solveZero⟩ := hz G
  obtain ⟨j,k,solvePos⟩ := hp G
  obtain ⟨D,E,branch⟩ := branchRuns d e f h j k
  refine ⟨D,E,?_⟩
  intro p n L c A l u iso hg hm
  let I : RowIntervalProblem := ⟨p,n,L,A,l,u,c⟩
  exact branch (check I) (fun hn ↦ solveZero I hn iso)
    (fun hn ↦ solvePos I (Nat.pos_of_ne_zero hn) iso hg hm)

end GroupConstrainedIP
end GroupOptimization
