import GroupOptimization.DeltaModularIP.Shared.Laminar.Sample
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairProduct

/-! # Restoring removed rows and columns and rooting the final split system -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations PairRepair Block Function Module
open scoped Classical

namespace RestoreProof

variable {I J : Type} [Fintype I]

theorem rank_sum {U V W : Space I} {a b : ℕ} (sub : U ≤ V ⊔ W)
    (left : finrank (ZMod 2) V ≤ a) (right : finrank (ZMod 2) W ≤ b) :
    finrank (ZMod 2) U ≤ a + b :=
  ((Submodule.finrank_mono sub).trans
    (Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq V W))).trans
      (Nat.add_le_add left right)

theorem supported (A : Set I) :
    finrank (ZMod 2) (center (⊤ : Space I) Aᶜ) ≤ A.ncard := by
  have h := sectionRank (center (⊤ : Space I) Aᶜ) A
  rwa [← cut_union,Set.compl_union_self,cut_all,finrank_bot,zero_add] at h

end RestoreProof

theorem editTriangle :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g h : J → Bits I) (R : Set J)
      (a b : ℕ), edit f g R a → edit g h R b → edit f h R (a+b) := by
  intro I J _ _ f g h R a b left right
  apply RestoreProof.rank_sum (V := rows (f-g) R) (W := rows (g-h) R) _ left right
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨i,hi,rfl⟩,
    _,Submodule.subset_span ⟨i,hi,rfl⟩,sub_add_sub_cancel _ _ _⟩

theorem restore :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (S : Set J)
      (A B : Set I) (r : ℕ), B ⊆ A → Interpolation.laminar g S →
      (∀ i ∈ S, support (g i) ⊆ B) → edit (fun i ↦ B.indicator (f i)) g S r →
      ∃ h, (∀ i, ∀ x ∉ A, h i x = f i x) ∧ compatible h Set.univ A ∧
        edit f h Set.univ (Sᶜ.ncard + (A \ B).ncard + r) := by
  intro I J _ _ f g S A B r sub lam supp low
  let h (i : J) (x : I) := if x ∈ A then if i ∈ S then g i x else 0 else f i x
  have agree (i) (hi : i ∈ S) (x) (hx : x ∈ A) : h i x = g i x := by simp [h,hx,hi]
  refine ⟨h,fun i x hx ↦ by simp [h,hx],?_,?_⟩
  · intro i _ j _ full
    obtain ⟨x,hx,ix,jx⟩ := full 1 1
    have hi : i ∈ S := by_contra fun out ↦ by simp [h,hx,out] at ix
    have hj : j ∈ S := by_contra fun out ↦ by simp [h,hx,out] at jx
    have both : x ∈ support (g i) ∩ support (g j) := by
      rw [agree i hi x hx] at ix
      rw [agree j hj x hx] at jx
      simp [ix,jx]
    rcases lam i hi j hj with ij|ji|dis
    · obtain ⟨y,hy,iy,jy⟩ := full 1 0
      rw [agree i hi y hy] at iy
      rw [agree j hj y hy] at jy
      exact ij (show y ∈ support (g i) by simp [iy]) jy
    · obtain ⟨y,hy,iy,jy⟩ := full 0 1
      rw [agree i hi y hy] at iy
      rw [agree j hj y hy] at jy
      exact ji (show y ∈ support (g j) by simp [jy]) iy
    exact Set.disjoint_left.mp dis both.1 both.2
  -- Removed rows are unrestricted. On S the extra error lives only on A \ B.
  have bound := Interpolation.split_span (f-h) Set.univ Sᶜ
  rw [show Set.univ \ Sᶜ = S by ext; simp] at bound
  unfold edit
  rw [Nat.add_assoc]
  refine bound.trans (Nat.add_le_add_left ?_ _)
  let v (i : J) := B.indicator (f i)
  refine RestoreProof.rank_sum (W := rows (v-g) S) ?_ (RestoreProof.supported (A \ B)) low
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  refine Submodule.mem_sup.mpr ⟨(f-h) i - (v-g) i,mem_cut.mpr ⟨trivial,?_⟩,
    _,Submodule.subset_span ⟨i,hi,rfl⟩,sub_add_cancel _ _⟩
  intro x off
  by_cases xb : x ∈ B
  · simp [v,h,hi,sub xb,xb]
  have xa : x ∉ A := fun hit ↦ off ⟨hit,xb⟩
  have zero : g i x = 0 := by_contra fun ne ↦ xb (supp i hi ne)
  simp [v,h,xa,xb,zero]

theorem finishRoot :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
      compatible f Set.univ Set.univ → Interpolation.laminarCost f Set.univ 1 := by
  intro I J _ _ f good
  obtain ⟨g,flip,_,lam⟩ := rootCompatible f Set.univ Set.univ good
  refine ⟨g,lam,?_⟩
  have low := ColorsProof.cost (fun _ : I ↦ ()) (f-g) Set.univ
    (fun i hi x y _ ↦ flip i hi Set.univ rfl x trivial y trivial)
  simpa using low

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Merging any two compatible parts at a uniform cost -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem firstPartition :
    ∀ k : ℕ, 2 ≤ k → ∃ l : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
      ¬forbidden f k → ∃ P, parts P ∧ P.ncard ≤ l ∧ ⋃₀ P = Set.univ ∧ initial f Set.univ P := firstPartition_of_run run

theorem colorBound_mono : Monotone colorBound := by
  intro x y h
  unfold colorBound
  gcongr

theorem twoParts :
    ∀ k : ℕ, 2 ≤ k → ∃ b : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
      ¬forbidden f k → ∀ A B : Set I, Disjoint A B →
      compatible f Set.univ A → compatible f Set.univ B →
      ∃ h, (∀ i, ∀ x ∉ A ∪ B, h i x = f i x) ∧ compatible h Set.univ (A ∪ B) ∧
        edit f h Set.univ b := by
  intro k pos
  obtain ⟨t,thin⟩ := thinSamples 4 128 k pos
  refine ⟨4*t + 128*t + colorBound (2 * (2^4)^t),?_⟩
  intro I J _ _ f no A B apart ca cb
  let P : Set (Set I) := {A,B}
  have spl : parts P := by
    rintro X (rfl | xa) Y (rfl | yb) ne
    · exact (ne rfl).elim
    · change Y = B at yb
      exact yb.symm ▸ apart
    · change X = B at xa
      exact xa.symm ▸ apart.symm
    · exact (ne (Eq.trans (show X = B from xa) (show Y = B from yb).symm)).elim
  have start : restricted f Set.univ P := by
    constructor
    · rintro X (rfl|h)
      · exact ca
      change X = B at h
      exact h.symm ▸ cb
    intro i hi X hx Y hy Z hz _ _ _
    simp only [P,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
    grind
  have cover : ⋃₀ P = A ∪ B := by simp [P]
  have step : ∀ R Q, parts Q → restricted f R Q → ¬localFit f R Q →
      ∃ p : Sample f 4 128, taken p R Q ∧ restricted f (remove p R) (divide p Q) := by
    intro R Q h ok bad
    obtain ⟨p,mem⟩ := activeSample f R Q h ok.2 bad
    exact ⟨p,mem,preserve p R Q mem ok⟩
  rcases run f 4 128 (restricted f) (localFit f) step t _ P spl start with
    ⟨s,_,next⟩|⟨S,Q,stage,ok,fit⟩
  · exact (no (thin f s next)).elim
  have sub : ⋃₀ Q ⊆ A ∪ B := by
    rw [← cover]
    intro x hx
    obtain ⟨X,hX,h⟩ := Set.mem_sUnion.mp hx
    obtain ⟨Y,hY,inc⟩ := (stage.fine.2 X hX).1
    exact Set.mem_sUnion_of_mem (inc h) hY
  obtain ⟨g,lam,mem,cost⟩ := mergeParts f S Q stage.apart ok.1 ok.2 fit
  obtain ⟨h,off,good,rank⟩ := restore f g S _ _ _ sub lam mem cost
  refine ⟨h,off,good,le_trans rank ?_⟩
  have pp : P.ncard ≤ 2 := (Set.ncard_insert_le ..).trans (by simp)
  have small := stage.size.trans (Nat.mul_le_mul_right _ pp)
  have cs := stage.cols
  rw [cover] at cs
  have rs : Sᶜ.ncard ≤ 4*t := by rw [Set.compl_eq_univ_sdiff]; exact stage.rows
  exact Nat.add_le_add (Nat.add_le_add rs cs) (colorBound_mono small)

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # A finite rank budget for successive merges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

private theorem last_part [Fintype I] [Fintype J] [Nonempty I] (cover : ⋃₀ P = Set.univ)
    (last : ¬∃ A ∈ P, ∃ B ∈ P, A ≠ B) (start : initial g Set.univ P)
    (first : edit f g Set.univ r) (budget : r+1 ≤ k) :
    Interpolation.laminarCost f Set.univ k := by
  obtain ⟨x⟩ := ‹Nonempty I›
  obtain ⟨A,ha,_⟩ := Set.mem_sUnion.mp (show x ∈ ⋃₀ P by rw [cover]; trivial)
  have all : A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨B,hb,hy⟩ := Set.mem_sUnion.mp (show y ∈ ⋃₀ P by rw [cover]; trivial)
    have eq : A = B := by_contra fun ne ↦ last ⟨A,ha,B,hb,ne⟩
    exact eq.symm ▸ hy
  have co := start A ha
  rw [all] at co
  obtain ⟨h,lam,dist⟩ := finishRoot g co
  exact ⟨h,lam,le_trans (editTriangle _ _ _ _ _ _ first dist) budget⟩

theorem collapse_of_shrink (move : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I)
      (P : Set (Set I)) (A B : Set I), parts P → initial f Set.univ P →
      A ∈ P → B ∈ P → A ≠ B → (∀ i, ∀ x ∉ A ∪ B, g i x = f i x) →
      compatible g Set.univ (A ∪ B) →
      parts (shrink P A B) ∧ (shrink P A B).ncard < P.ncard ∧
      ⋃₀ shrink P A B = ⋃₀ P ∧ initial g Set.univ (shrink P A B))) :
    ∀ H : ℕ → ℕ, (∀ a, 2 ≤ H a) → ∀ n r : ℕ, ∃ k ≥ r,
      ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (f g : J → Bits I),
        avoids f H k → edit f g Set.univ r →
        ∀ P, parts P → P.ncard ≤ n → ⋃₀ P = Set.univ → initial g Set.univ P →
        Interpolation.laminarCost f Set.univ k := by
  intro H pos n
  induction n with
  | zero =>
    intro r
    refine ⟨r+1,by omega,?_⟩
    intro I J _ _ _ f g _ first P _ num cover start
    refine last_part cover ?_ start first le_rfl
    rintro ⟨A,ha,_⟩
    have bound := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ha)
    rw [Set.ncard_singleton] at bound
    omega
  | succ n ih =>
    intro r
    obtain ⟨b,merge⟩ := twoParts (H r) (pos r)
    obtain ⟨k,large,rest⟩ := ih (r+b)
    refine ⟨k+1,by omega,?_⟩
    intro I J _ _ _ f g avoid first P spl num cover start
    by_cases pair : ∃ A ∈ P, ∃ B ∈ P, A ≠ B
    · obtain ⟨A,ha,B,hb,diff⟩ := pair
      obtain ⟨h,off,good,cost⟩ := merge g (avoid r (by omega) g first)
        A B (spl ha hb diff) (start A ha) (start B hb)
      obtain ⟨part,lt,eq,ok⟩ := move g h P A B spl start ha hb diff off good
      obtain ⟨u,lam,rank⟩ := rest f h (fun a le ↦ avoid a (le.trans (by omega)))
        (editTriangle _ _ _ _ _ _ first cost) _ part (by omega) (eq.trans cover) ok
      exact ⟨u,lam,rank.trans (by omega)⟩
    exact last_part cover pair start first (by omega)

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # A laminar approximation by exclusion at bounded edit ranks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem collapse :
    ∀ H : ℕ → ℕ, (∀ a, 2 ≤ H a) → ∀ n r : ℕ, ∃ k ≥ r,
      ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (f g : J → Bits I),
        avoids f H k → edit f g Set.univ r →
        ∀ P, parts P → P.ncard ≤ n → ⋃₀ P = Set.univ → initial g Set.univ P →
        Interpolation.laminarCost f Set.univ k := collapse_of_shrink shrink_eq

theorem exclusion :
    ∀ H : ℕ → ℕ, (∀ r, 2 ≤ H r) → ∃ k : ℕ, 1 ≤ k ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (f : J → Bits I),
        avoids f H k → Interpolation.laminarCost f Set.univ k := by
  intro H pos
  obtain ⟨n,find⟩ := firstPartition (H 0) (pos 0)
  obtain ⟨k,_,reduce⟩ := collapse H pos n 0
  refine ⟨k+1,by omega,?_⟩
  intro I J _ _ _ f avoid
  have zero : edit f f Set.univ 0 := by
    rw [edit,sub_self,rows,Set.image_univ]
    have eq : Set.range (0 : J → Bits I) ⊆ (⊥ : Space I) := by
      rintro _ ⟨j,rfl⟩
      exact (⊥ : Space I).zero_mem
    exact (Submodule.finrank_mono (Submodule.span_le.mpr eq)).trans_eq (finrank_bot _ _)
  obtain ⟨P,spl,num,cover,ok⟩ := find f (avoid 0 (Nat.zero_le _) f zero)
  obtain ⟨g,lam,cost⟩ := reduce f f (fun a le ↦ avoid a (le.trans (by omega)))
    zero P spl num cover ok
  exact ⟨g,lam,cost.trans (by omega)⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Ordered triples obstruct repair of the output equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem addConstant [Fintype I] (U : Space I) :
    distance (dual U) (Interpolation.parity U) ≤ 1 := by
  rw [Interpolation.parity,distance_dual,distance_of_le le_sup_left]
  let V := Submodule.span (ZMod 2) {(1 : Bits I)}
  have one : finrank (ZMod 2) V ≤ 1 :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
  change finrank (ZMod 2) ↥(U ⊔ V) - finrank (ZMod 2) U ≤ 1
  omega

theorem stairBound_of_window (three : (
    ∀ {I : Type} [Fintype I] {n : ℕ} (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
      Injective (uncurry v) → stair q v → Three (window q v) Set.univ)) (rank : (
    ∀ {I : Type} [Fintype I] {n : ℕ} (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
      Injective (uncurry v) → n ≤ finrank (ZMod 2) (window q v))) (erase : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (n : ℕ), forbidden f n →
      ∃ (R : Set J) (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
        Injective (uncurry v) ∧ stair q v ∧ distance (equations q) (rows f R) ≤ 2)) :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (e r n : ℕ),
      nearPins f e → edit f g Set.univ r → forbidden g n → n ≤ 3*(e+r+3) := by
  intro I J _ _ f g e r n pins cost bad
  obtain ⟨R,q,v,inj,st,close⟩ := erase g n bad
  let L := equations q
  have dist : distance (rows g R) (rows f R) ≤ r := by
    rw [distance_comm]
    exact (spanDistance f g R (rows (f-g) Set.univ)
      (fun i _ ↦ Submodule.subset_span ⟨i,Set.mem_univ _,rfl⟩)).trans cost
  have eq : distance (dual L) (dual (rows f R)) ≤ 2 + r := by
    rw [distance_dual]
    exact (distance_triangle _ _ _).trans (Nat.add_le_add close dist)
  obtain ⟨W,gen,near⟩ := pins R
  have nearL : closePairs (dual L) (e+r+3) := by
    refine ⟨W,gen,?_⟩
    have a := (distance_triangle _ _ _).trans (Nat.add_le_add eq (addConstant (rows f R)))
    exact ((distance_triangle _ _ _).trans (Nat.add_le_add a near)).trans (by omega)
  exact (rank q v inj).trans (witnessBound _ _ (three q v inj st) (closePins _ _ nearL _))

theorem reverseLaminar_of_stair (step : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (e r n : ℕ),
      nearPins f e → edit f g Set.univ r → forbidden g n → n ≤ 3*(e+r+3))) :
    ∀ e : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
      (f : J → Bits I), nearPins f e → Interpolation.laminarCost f Set.univ k := by
  intro e
  obtain ⟨k,_,give⟩ := exclusion (fun r ↦ 3*(e+r+3)+1) (by intro r; omega)
  refine ⟨k,?_⟩
  intro I J _ _ _ f pins
  apply give
  intro r _ g cost bad
  exact Nat.not_succ_le_self _ (step f g e r _ pins cost bad)

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Recovering a triangular word from one position per triple -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations PairRepair Function Binary Module Matrix

namespace Stairs

variable {I : Type} [Fintype I] {n : ℕ} {q : Fin n → Bool → Bits I}
    {v : Fin n → Fin 3 → I} {x : Bits I}

theorem diagonal (inj : Injective (uncurry v)) (step : stair q v)
    (hx : x ∈ window q v) (i : Fin n) (prior : ∀ j < i, ∀ b, x (v j b) = 0)
    (a : Bool) : (∑ b, triple a b * x (v i b)) = 0 := by
  obtain ⟨orth, off⟩ := mem_cut.mp hx
  have row : q i a ∈ equations q := Submodule.subset_span ⟨(i,a), Set.mem_univ _, rfl⟩
  have eq : (∑ j : Fin n × Fin 3, q i a (uncurry v j) * x (uncurry v j)) =
      q i a ⬝ᵥ x := by
    refine Fintype.sum_of_injective (uncurry v) inj _ _ ?_ (fun _ ↦ rfl)
    intro l hl
    rw [off l hl, mul_zero]
  have zero := eq.trans (mem_dual.mp orth _ row)
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single i] at zero
  · simpa only [uncurry_apply_pair, step.1] using zero
  intro j ne
  apply Finset.sum_eq_zero
  intro b _
  change q i a (v j b) * x (v j b) = 0
  rcases ne.lt_or_gt with lt | lt
  · rw [prior j lt b, mul_zero]
  rw [step.2 i j lt a b, zero_mul]

theorem equal (inj : Injective (uncurry v)) (step : stair q v)
    (hx : x ∈ window q v) (i : Fin n) (prior : ∀ j < i, ∀ b, x (v j b) = 0)
    (b : Fin 3) : x (v i b) = x (v i 2) := by
  have left := diagonal inj step hx i prior false
  have right := diagonal inj step hx i prior true
  simp [Fin.sum_univ_three, triple] at left right
  have eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  fin_cases b
  · exact eq _ _ left
  · exact eq _ _ right
  rfl

end Stairs

theorem stairThree :
    open Finset Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {I : Type} [Fintype I] {n : ℕ} (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
      Injective (uncurry v) → stair q v → Three (window q v) Set.univ := by
  intro I _ n q v inj step
  let B (a : Fin 3) := Set.range (fun i ↦ v i a)
  refine ⟨B, ?_, fun a ↦ ⟨Set.subset_univ _, ?_⟩⟩
  · intro a b ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, same⟩
    exact ne (congrArg Prod.snd (inj (a₁ := (j,b)) (a₂ := (i,a)) same)).symm
  intro x hx pins
  have zero (i : Fin n) : ∀ b, x (v i b) = 0 := by
    induction i using WellFounded.induction (inferInstance : WellFoundedLT (Fin n)) with
    | h i ih =>
      intro b
      have same := Stairs.equal inj step hx i ih
      rw [same b, ← same a]
      exact pins _ ⟨i, rfl⟩
  funext l
  by_cases hit : l ∈ Set.range (uncurry v)
  · obtain ⟨⟨i,b⟩, rfl⟩ := hit
    exact zero i b
  exact (mem_cut.mp hx).2 l hit

theorem stairRank :
    open Finset Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {I : Type} [Fintype I] {n : ℕ} (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
      Injective (uncurry v) → n ≤ finrank (ZMod 2) (window q v) := by
  intro I _ n q v inj
  have bound : finrank (ZMod 2) (equations q) ≤ n * 2 := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  have rank := finrank_add_finrank_dual (equations q)
  have total := Set.ncard_add_ncard_compl (Set.range (uncurry v))
  rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card] at total
  have cost : finrank (ZMod 2) (dual (equations q)) ≤ finrank (ZMod 2) (window q v) +
      (Set.range (uncurry v))ᶜ.ncard := sectionRank _ _
  have combined := (total.trans rank.symm).trans_le (Nat.add_le_add bound cost)
  omega

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Removing the two upper patterns of an ordered obstruction -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations PairRepair Binary Module Function
open scoped Classical

/-- Subtract a common vector for each of the two row types. The diagonal
blocks become the prescribed triples and all blocks above them vanish. -/
theorem eraseUpper :
    open Finset Matrix Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (n : ℕ), forbidden f n →
      ∃ (R : Set J) (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
        Injective (uncurry v) ∧ stair q v ∧ distance (equations q) (rows f R) ≤ 2 := by
  rintro I J _ _ f n ⟨u,v,T,_,_,inj,diag,upper,_⟩
  let t (a : Bool) : Bits I := extend (uncurry v) (fun p ↦ T a p.2) 0
  have val (a i b) : t a (v i b) = T a b :=
    inj.extend_apply (fun p ↦ T a p.2) 0 (i,b)
  let q (i) (a) := f (u i a) - t a
  refine ⟨Set.range (uncurry u),q,v,inj,⟨?_,?_⟩,?_⟩
  · intro i a b
    simp only [q,Pi.sub_apply,val,diag,add_sub_cancel_left]
  · intro i j lt a b
    simp only [q,Pi.sub_apply,val,upper i j lt,sub_self]
  let F := rows t Set.univ
  have rank : finrank (ZMod 2) F ≤ 2 := by
    unfold F rows
    exact (finrank_span_le_ncard _ (Set.toFinite _)).trans
      (le_trans Set.ncard_image_le (by simp))
  have eq : rows (f ∘ uncurry u) Set.univ = rows f (Set.range (uncurry u)) := by
    rw [rows,rows,Set.image_univ,Set.range_comp]
  rw [equations,← eq]
  refine (spanDistance _ _ _ F ?_).trans rank
  rintro ⟨i,a⟩ _
  have mem : t a ∈ F := Submodule.subset_span ⟨a,Set.mem_univ _,rfl⟩
  change f (u i a) - t a - f (u i a) ∈ F
  rw [sub_right_comm,sub_self,zero_sub]
  exact F.neg_mem mem

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Bounded repair forces a laminar approximation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem stairBound :
    open Relations Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (e r n : ℕ),
      nearPins f e → edit f g Set.univ r → forbidden g n → n ≤ 3*(e+r+3) := stairBound_of_window stairThree stairRank eraseUpper

theorem reverseLaminar :
    open Relations Block PairRepair in
    ∀ e : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
      (f : J → Bits I), nearPins f e → Interpolation.laminarCost f Set.univ k := reverseLaminar_of_stair stairBound

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # The tables of a display as row restrictions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

open Interpolation

theorem onRows :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      laminarCost (fun i : D ↦ f i.val) Set.univ k ↔ laminarCost f D k := by
  intro I J _ _ f D k
  constructor
  · rintro ⟨g,lam,rk⟩
    let h := extend (Subtype.val : D → J) g 0
    have read (i : D) : h i.val = g i := Subtype.val_injective.extend_apply _ _ i
    refine ⟨h,?_,(Submodule.finrank_mono ?_).trans rk⟩
    · intro i hi j hj
      rw [read ⟨i,hi⟩,read ⟨j,hj⟩]
      exact lam _ (Set.mem_univ _) _ (Set.mem_univ _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [Pi.sub_apply,read ⟨i,hi⟩]
    exact Submodule.subset_span ⟨⟨i,hi⟩,Set.mem_univ _,rfl⟩
  rintro ⟨g,lam,rk⟩
  refine ⟨fun i ↦ g i.val,fun i _ j _ ↦ lam _ i.property _ j.property,
    (Submodule.finrank_mono ?_).trans rk⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact Submodule.subset_span ⟨i.val,i.property,rfl⟩

theorem basisPins :
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J)
      (H : Bits J →ₗ[ZMod 2] Bits I) (D : Set J) (v : J → Bits J) (e : ℕ),
      IdentityRows W D v → (∀ A, closePairs (parity ((center W A).map H)) e) →
      nearPins (fun i : D ↦ H (v i.val)) e := by
  intro I J _ _ W H D v e base close R
  let A := (Subtype.val : D → J) '' R
  have sub : A ⊆ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have small := close (D \ A)
  rw [← (rowsSection W D v base A sub).1,map_rows] at small
  have eq : rows (fun i : D ↦ H (v i.val)) R = rows (H ∘ v) A := by
    unfold A
    rw [rows,rows,Set.image_image]
    rfl
  rw [eq]
  exact small

end GroupOptimization.DeltaModularIP.Shared.Laminar

end
