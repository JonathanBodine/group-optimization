import GroupOptimization.DeltaModularIP.MarkedClusters
import Mathlib.Analysis.Convex.PathConnected

/-!
# Extraction and switching sites (Lemmas D.1 and D.2)
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.RegularPatches

open Function Matrix
open scoped Classical

variable {U E F I 𝕜 : Type} [Field 𝕜] {n r ν : ℕ}

omit [Field 𝕜] in
open Finset in
private theorem regularPatchExtraction_aux_triangle (ω : ℕ) (hω : 2 ≤ ω)
    (A : Finset 𝕜) (hA : A.card ≤ ω) (n : ℕ) (S : Finset (F → 𝕜)) (entries : ∀ y ∈ S, ∀ x, y x ∈ A) (large : ω ^ n < S.card) :
    ∃ (a : Fin n → F) (d : Fin n → F → 𝕜) (r : F → 𝕜),
      r ∈ S ∧ (∀ i, d i ∈ S) ∧ (∀ i, d i (a i) ≠ r (a i)) ∧
      ∀ i j, i < j → d i (a j) = r (a j) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨Fin.elim0,Fin.elim0,r,hr,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨p,hp,q,hq,diff⟩ := one_lt_card.mp
      (lt_of_le_of_lt (Nat.one_le_pow _ ω (by omega)) large)
    obtain ⟨x,hx⟩ := not_forall.mp (mt funext diff)
    rw [pow_succ'] at large
    obtain ⟨v,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun y : F → 𝕜 ↦ y x) (fun y hy ↦ entries y hy x)
      ((Nat.mul_le_mul_right (ω ^ n) hA).trans_lt large)
    obtain ⟨y,hy,ny⟩ : ∃ y ∈ S, y x ≠ v := by
      by_cases h : p x = v
      · exact ⟨q,hq,fun e ↦ hx (h.trans e.symm)⟩
      exact ⟨p,hp,h⟩
    let T := S.filter (fun y ↦ y x = v)
    have sub : T ⊆ S := filter_subset _ _
    obtain ⟨a,d,r,hr,hd,diag,off⟩ := ih T (fun t ht ↦ entries t (sub ht)) many
    refine ⟨Fin.snoc a x,Fin.snoc d y,r,sub hr,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using hy
      | cast i => simpa using sub (hd i)
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [(mem_filter.mp hr).2] using ny
      | cast i => simpa using diag i
    · intro i j hij
      cases i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (mem_filter.mp (hd i)).2.trans (mem_filter.mp hr).2.symm
        | cast j => simpa using off i j (Fin.castSucc_lt_castSucc_iff.mp hij)

private def regularPatchExtraction_aux_pos {s : ℕ} (p : Fin s × Bool) : Fin (2*s+1) :=
  ⟨2*p.1.val + (if p.2 then 1 else 0),by split <;> omega⟩

private theorem regularPatchExtraction_aux_posInj {s : ℕ} : Injective (regularPatchExtraction_aux_pos (s := s)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  cases u <;> cases v <;> simp [regularPatchExtraction_aux_pos,Fin.ext_iff] <;> omega

open Finset in
/-- Lemma D.1 (Extraction). From sufficiently many distinct rows over at most ω scalars,
extract s rows and disjoint column pairs whose differences give η times the identity.
The two Boolean values select the two columns of each pair. -/
theorem regularPatchExtraction (ω s : ℕ) (hω : 2 ≤ ω) (hs : 1 ≤ s) :
    ∃ r₁ : ℕ, ∀ (𝕜 I F : Type) [Field 𝕜] [Fintype I] [Fintype F] (M : Matrix I F 𝕜),
      (Set.range (fun ij : I × F ↦ M ij.1 ij.2)).ncard ≤ ω → r₁ ≤ (Set.range M.row).ncard →
      ∃ (ρ : Fin s ↪ I) (c : Fin s × Bool ↪ F) (η : 𝕜), η ≠ 0 ∧
        ∀ l j, M (ρ l) (c (j, false)) - M (ρ l) (c (j, true)) = if l = j then η else 0 := by
  obtain ⟨n,ramsey⟩ := DirectedPaths.pairRamsey (ω*(ω*ω)) (2*s+1)
    (by have : 0 < ω := by omega
        positivity)
  refine ⟨ω ^ n + 1, ?_⟩
  intro K I F _ _ _ M small large
  let A := univ.image (fun ij : I × F ↦ M ij.1 ij.2)
  let S := univ.image M.row
  have hA : A.card ≤ ω := by simpa [A, ← Set.ncard_coe_finset] using small
  have hS : ω ^ n < S.card := by
    change ω ^ n + 1 ≤ S.card
    simpa [S, ← Set.ncard_coe_finset] using large
  have entries : ∀ y ∈ S, ∀ x, y x ∈ A := by
    intro y hy x
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(i,x),mem_univ _,rfl⟩
  obtain ⟨a,d,z,hz,hd,diag,off⟩ := regularPatchExtraction_aux_triangle ω hω A hA n S entries hS
  choose b hb using fun i ↦ (show ∃ t, M.row t = d i by
    obtain ⟨t,_,ht⟩ := mem_image.mp (hd i)
    exact ⟨t,ht⟩)
  have val (i x) : M (b i) x = d i x := congrFun (hb i) x
  have ia : Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (diag i (by rw [eq]; exact off i j h)).elim
    · exact h
    exact (diag j (by rw [← eq]; exact off j i h)).elim
  have ib : Injective b := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (diag j (by rw [← val,← eq,val]; exact off i j h)).elim
    · exact h
    exact (diag i (by rw [← val,eq,val]; exact off j i h)).elim
  let code : (↥A × ↥A × ↥A) ↪ Fin (ω*(ω*ω)) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
      exact Nat.mul_le_mul hA (Nat.mul_le_mul hA hA)))
  let col (i j : Fin n) : ↥A × ↥A × ↥A :=
    (⟨z (a i), entries _ hz _⟩, ⟨d i (a i), entries _ (hd i) _⟩, ⟨d j (a i), entries _ (hd j) _⟩)
  obtain ⟨T,card,c,same⟩ := ramsey n le_rfl (fun i j _ ↦ code (col i j))
  let f := T.orderEmbOfFin card
  have mono (i j) (h : i < j) : code (col (f i) (f j)) = c :=
    same _ (T.orderEmbOfFin_mem card i) _ (T.orderEmbOfFin_mem card j) (f.strictMono h)
  let l (i : Fin s) := regularPatchExtraction_aux_pos (i,false)
  let u (i : Fin s) := regularPatchExtraction_aux_pos (i,true)
  have lt (i) : l i < u i := by simp [l,u,regularPatchExtraction_aux_pos,Fin.lt_def]
  have apart (i j) (ij : i < j) : u i < l j := by
    simp [l,u,regularPatchExtraction_aux_pos,Fin.lt_def]
    omega
  let t := Fin.last (2*s)
  have upper (i) : u i < t := by simp [u,t,regularPatchExtraction_aux_pos,Fin.lt_def]; omega
  let o : Fin s := ⟨0,hs⟩
  let k := f (l o)
  have const (i) (hi : i < t) : z (a (f i)) = z (a k) ∧ d (f i) (a (f i)) = d k (a k) := by
    have eq := code.injective ((mono _ _ hi).trans (mono _ _ ((lt o).trans (upper o))).symm)
    exact ⟨congrArg (fun p ↦ p.1.val) eq,congrArg (fun p ↦ p.2.1.val) eq⟩
  refine ⟨⟨b ∘ f ∘ l,fun i j e ↦ congrArg Prod.fst (regularPatchExtraction_aux_posInj
    (f.injective (ib e)))⟩, ⟨a ∘ f ∘ regularPatchExtraction_aux_pos,
    ia.comp (f.injective.comp regularPatchExtraction_aux_posInj)⟩,
    d k (a k) - z (a k),sub_ne_zero.mpr (diag k),?_⟩
  intro i j
  change M (b (f (l i))) (a (f (l j))) - M (b (f (l i))) (a (f (u j))) = _
  rw [val,val]
  rcases lt_trichotomy i j with ij|rfl|ji
  · have lo := (lt i).trans (apart i j ij)
    rw [ite_eq_right ij.ne,off _ _ (f.strictMono lo),off _ _ (f.strictMono (lo.trans (lt j))),
      (const _ ((lt j).trans (upper j))).1,(const _ (upper j)).1,sub_self]
  · rw [ite_eq_left rfl,off _ _ (f.strictMono (lt i)),(const _ (upper i)).1,
      (const _ ((lt i).trans (upper i))).2]
  have hi := apart j i ji
  have eq := code.injective ((mono _ _ ((lt j).trans hi)).trans (mono _ _ hi).symm)
  rw [ite_eq_right ji.ne.symm]
  exact sub_eq_zero.mpr (congrArg (fun p ↦ p.2.2.val) eq)

theorem contractionToGrid_aux_conn (G : SimpleGraph U) (S : Set U)
    (ne : S.Nonempty)
    (flat : ∀ w : U → Prop, (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → w u = w v) →
      ∀ u ∈ S, ∀ v ∈ S, w u = w v) : (G.induce S).Connected := by
  let : Nonempty S := ne.to_subtype
  refine ⟨?_⟩
  intro u v
  let w := fun y ↦ ∃ hy : y ∈ S, (G.induce S).Reachable u ⟨y,hy⟩
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : G.Adj x y) : w x = w y := by
    have edge : (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ := e
    exact propext ⟨fun ⟨_,h⟩ ↦ ⟨hy,h.trans edge.reachable⟩,
      fun ⟨_,h⟩ ↦ ⟨hx,h.trans edge.symm.reachable⟩⟩
  have hv : w v := by rw [← flat w step u u.property v v.property]; exact ⟨u.property,.rfl⟩
  exact hv.choose_spec

section

variable {J R : Type} {ℓ : ℕ}

private def switchingSites_aux_fan (θ : R → J) : Disk.Graph (Option J ⊕ R) (R × Bool) :=
  ⟨fun e ↦ .inl (if e.2 then some (θ e.1) else none),fun e ↦ .inr e.1⟩

private theorem switchingSites_aux_order [Fintype R] (θ : R → Fin ℓ) :
    ∃ x : R → ℝ, Injective x ∧ ∀ i j, θ i < θ j → x i < x j := by
  let u (i : R) := ((Fintype.equivFin R) i).val
  let N := Fintype.card R
  let y (i : R) := (θ i).val * N + u i
  have lt (i j) (h : θ i < θ j) : y i < y j := by
    have hi : u i < N := ((Fintype.equivFin R) i).isLt
    have e := Nat.mul_le_mul_right N (show (θ i).val + 1 ≤ (θ j).val from h)
    rw [Nat.succ_mul] at e
    unfold y
    omega
  refine ⟨fun i ↦ (y i : ℝ),?_,fun i j h ↦ by dsimp; exact_mod_cast lt i j h⟩
  intro i j h
  have e : y i = y j := by dsimp at h; exact_mod_cast h
  rcases lt_trichotomy (θ i) (θ j) with h|h|h
  · exact ((lt i j h).ne e).elim
  · unfold y at e
    rw [h] at e
    exact (Fintype.equivFin R).injective (Fin.ext (Nat.add_left_cancel e))
  exact ((lt j i h).ne e.symm).elim

open PlaneWall (Sphere) in
set_option maxHeartbeats 800000 in
private theorem switchingSites_aux_plane [Fintype R] (θ : R → Fin ℓ) :
    Disk.SimplePlane (switchingSites_aux_fan θ) := by
  obtain ⟨x,inj,ord⟩ := switchingSites_aux_order θ
  let G := switchingSites_aux_fan θ
  let pt : Option (Fin ℓ) ⊕ R → ℂ :=
    Sum.elim (fun j ↦ match j with | none => ⟨0,-1⟩ | some i => ⟨i.val,1⟩)
      (fun i ↦ ⟨x i,0⟩)
  have mono : Injective pt := by
    rintro ((_ | i)|k) ((_ | j)|l) h
    all_goals simp [pt,Complex.ext_iff,inj.eq_iff,Fin.ext_iff] at h ⊢
    all_goals first | assumption | norm_num at h
  let atV : Option (Fin ℓ) ⊕ R ↪ Sphere :=
    ⟨fun v ↦ (pt v : Sphere),OnePoint.coe_injective.comp mono⟩
  let path (e : R × Bool) := Path.segment (pt (G.tail e)) (pt (G.head e))
  let arc (e : R × Bool) (t : unitInterval) : Sphere := path e t
  have ends (e) : G.tail e ≠ G.head e := by simp [G,switchingSites_aux_fan]
  have arcInj (e) : Injective (arc e) :=
    OnePoint.coe_injective.comp (Path.segment_injective_of_ne (mono.ne (ends e)))
  have cont (e) : Continuous (arc e) := OnePoint.continuous_coe.comp (path e).continuous
  have coord (i b) (t : unitInterval) :
      (path (i,b) t).im = (1-t.val) * (if b then 1 else -1) ∧
      (path (i,b) t).re = (1-t.val) * (if b then ((θ i).val : ℝ) else 0) + t.val * x i := by
    have eq : path (i,b) t =
        (1-t.val) • pt (G.tail (i,b)) + t.val • pt (G.head (i,b)) := by
      change AffineMap.lineMap _ _ t.val = _
      rw [AffineMap.lineMap_apply_module]
    rw [eq]
    cases b <;> simp [G,
      switchingSites_aux_fan,pt]
  have interior (e : R × Bool) (t : unitInterval) (ht : 0 < t.val) (ut : t.val < 1)
      (v) (eq : path e t = pt v) : False := by
    have he := (coord e.1 e.2 t).1.symm.trans (congrArg Complex.im eq)
    rcases v with (_|j)|i <;> cases h : e.2 <;> simp [h,pt] at he <;> first | linarith | subst t; exact (lt_irrefl _ ht)
  have separate (i j) (b : Bool) (t : ℝ) (ht : 0 < t) (ut : t < 1)
      (h : x i < x j) :
      (1-t)*(if b then ((θ i).val : ℝ) else 0) + t*x i <
        (1-t)*(if b then ((θ j).val : ℝ) else 0) + t*x j := by
    have le : θ i ≤ θ j := le_of_not_gt fun bad ↦ (ord j i bad).not_ge h.le
    apply add_lt_add_of_le_of_lt _ (mul_lt_mul_of_pos_left h ht)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    split
    · exact_mod_cast Fin.le_def.mp le
    exact le_rfl
  have meets (i j : R) (b c : Bool) (t u : unitInterval) (he : path (i,b) t = path (j,c) u)
      (ht : 0 < t.val) (ut : t.val < 1) : (i,b) = (j,c) := by
    have im := (coord i b t).1.symm.trans ((congrArg Complex.im he).trans (coord j c u).1)
    have re := (coord i b t).2.symm.trans ((congrArg Complex.re he).trans (coord j c u).2)
    have eq : b = c ∧ t.val = u.val := by
      have := u.property.2
      cases b <;> cases c <;> simp at im ⊢ <;> linarith
    rw [← eq.1,← eq.2] at re
    refine Prod.ext ?_ eq.1
    rcases lt_trichotomy (x i) (x j) with lt|lt|lt
    · exact ((separate _ _ b _ ht ut lt).ne re).elim
    · exact inj lt
    exact ((separate _ _ b _ ht ut lt).ne re.symm).elim
  have endpoint (e) (t : unitInterval) :
      t.val = 0 → arc e t = atV (G.tail e) := by
    intro h
    rw [show t = 0 from Subtype.ext h]
    exact congrArg (fun z : ℂ ↦ (z : Sphere)) (path e).source
  have terminal (e) (t : unitInterval) :
      t.val = 1 → arc e t = atV (G.head e) := by
    intro h
    rw [show t = 1 from Subtype.ext h]
    exact congrArg (fun z : ℂ ↦ (z : Sphere)) (path e).target
  refine ⟨ends,?_,⟨atV,fun e ↦ Set.range (arc e),?_,?_,?_⟩,fun v ↦ ⟨pt v,rfl⟩,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩
    cases b <;> cases c <;> simp [Disk.Graph.joins,switchingSites_aux_fan] <;> grind
  · intro e
    rw [ite_eq_right (ends e)]
    exact ⟨((cont e).isClosedEmbedding (arcInj e)).toIsEmbedding.toHomeomorph,
      endpoint e 0 rfl,terminal e 1 rfl⟩
  · rintro e v ⟨t,h⟩
    rcases t.property.1.eq_or_lt with hz|hz
    · exact Or.inl (atV.injective (h.symm.trans (endpoint _ _ hz.symm)))
    rcases t.property.2.eq_or_lt with hu|hu
    · exact Or.inr (atV.injective (h.symm.trans (terminal _ _ hu)))
    exact (interior _ _ hz hu v (OnePoint.coe_injective h)).elim
  · rintro ⟨i,b⟩ ⟨j,c⟩ ne _ ⟨⟨t,rfl⟩,⟨u,h⟩⟩
    rcases t.property.1.eq_or_lt with hz|hz
    · exact ⟨_,(endpoint _ _ hz.symm).symm⟩
    rcases t.property.2.eq_or_lt with hu|hu
    · exact ⟨_,(terminal _ _ hu).symm⟩
    exact (ne (meets _ _ _ _ t u (OnePoint.coe_injective h.symm) hz hu)).elim
  intro e
  refine ⟨{(pt (G.tail e),pt (G.head e))},?_⟩
  simp only [Finset.mem_singleton,Set.iUnion_iUnion_eq_left]
  change Set.range ((fun z : ℂ ↦ (z : Sphere)) ∘ (path e)) = _
  rw [Set.range_comp]
  simp [path]

private theorem switchingSites_aux_group {gap : ℕ} {S : Set (Fin (n+1))} {x y : Fin (n+1)}
    (h : Disk.grouped gap S x y) : Nat.dist x.val y.val ≤ S.ncard * gap := by
  have bound {u v} (p : Disk.grouped gap S u v) : v.val - u.val ≤ S.ncard * gap := by
    let f := fun i : ↥S × Fin gap ↦ i.1.val.val + i.2.val
    have cov : Set.Ico u.val v.val ⊆ Set.range f := by
      induction p with
      | refl => simp
      | @tail y z _ h ih =>
        rintro k ⟨hu,hz⟩
        by_cases hk : k < y.val
        · exact ih ⟨hu,hk⟩
        obtain ⟨hy,_,hd⟩ := h
        unfold Nat.dist at hd
        exact ⟨(⟨y,hy⟩,⟨k-y.val,by omega⟩),by simp [f,Nat.add_sub_of_le (Nat.le_of_not_lt hk)]⟩
    have he := Set.ncard_image_le (s := Set.univ) (f := f)
    rw [Set.image_univ,Set.ncard_univ,Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin] at he
    simpa using (Set.ncard_le_ncard cov).trans he
  have rev : Disk.grouped gap S y x := by
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      exact Relation.ReflTransGen.head ⟨e.2.1,e.1,(Nat.dist_comm _ _).trans_le e.2.2⟩ ih
  have := bound h
  have := bound rev
  unfold Nat.dist
  omega

private theorem switchingSites_aux_mesh (n : ℕ) :
    Shared.Tracks.Mesh (Disk.grid n).tail (Disk.grid n).head n n
      (fun v ↦ v.1.val) (fun v ↦ v.2.val) := by
  refine ⟨fun v ↦ ⟨Nat.le_of_lt_succ v.1.isLt,Nat.le_of_lt_succ v.2.isLt⟩,
    fun i hi j hj ↦ ⟨(⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩),rfl,rfl⟩,?_,?_,?_⟩
  · intro i _ j _ w _ u hu v hv
    exact congrArg w (Prod.ext (Fin.ext (hu.1.trans hv.1.symm)) (Fin.ext (hu.2.trans hv.2.symm)))
  · intro i hi j hj
    exact ⟨.inl (⟨i,hi⟩,⟨j,Nat.lt_succ_of_le hj⟩),.inl ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩
  intro i hi j hj
  exact ⟨.inr (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,hj⟩),.inl ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem switchingSites_aux_all {α : Sort*} (w : Disk.GridPoint n → α)
    (step : ∀ e, w ((Disk.grid n).tail e) = w ((Disk.grid n).head e)) (u v) : w u = w v := by
  have zero (i j : Fin (n+1)) : w (0,0) = w (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact ih.trans (step (.inr (0,j)))
    | succ i ih => exact ih.trans (step (.inl (i,j)))
  exact (zero u.1 u.2).symm.trans (zero v.1 v.2)

open Shared.BoxGrid in
private theorem switchingSites_aux_fill [Finite J] [Nonempty J]
    (B : J → Set (Disk.GridPoint n)) (dis : Pairwise (Disjoint on B))
    (ne : ∀ j, (B j).Nonempty) (tie : ∀ j, Tied (Disk.grid n).tail (Disk.grid n).head (B j)) :
    ∃ C : J → Set (Disk.GridPoint n), Pairwise (Disjoint on C) ∧
      (∀ j, B j ⊆ C j) ∧ (∀ j, Tied (Disk.grid n).tail (Disk.grid n).head (C j)) ∧
      ∀ u, ∃ j, u ∈ C j := by
  let G := Disk.grid n
  let A := {C : J → Set (Disk.GridPoint n) | Pairwise (Disjoint on C) ∧
      (∀ j, B j ⊆ C j) ∧ (∀ j, Tied G.tail G.head (C j))}
  obtain ⟨C,⟨hd,hs,ht⟩,maxi⟩ := (Set.toFinite A).exists_maximal
    (show A.Nonempty from ⟨B,dis,fun _ ↦ Set.Subset.rfl,tie⟩)
  refine ⟨C,hd,hs,ht,?_⟩
  let covered := fun u ↦ ∃ j, u ∈ C j
  have add (x y) (edge : ∀ w : Disk.GridPoint n → ZMod 2, ∀ S : Set (Disk.GridPoint n),
      x ∈ S → y ∈ S → (∀ e, G.tail e ∈ S → G.head e ∈ S → w (G.tail e) = w (G.head e)) →
      w x = w y) (hx : covered x) : covered y := by
    obtain ⟨j,hj⟩ := hx
    by_contra hn
    let D := fun i ↦ {z | z ∈ C i ∨ (i = j ∧ z = y)}
    have cd : C ≤ D := fun _ _ h ↦ .inl h
    have ny (i) : y ∉ C i := fun h ↦ hn ⟨i,h⟩
    have dm : D ∈ A := by
      refine ⟨?_,fun i ↦ (hs i).trans (cd i),?_⟩
      · intro i l h
        apply Set.disjoint_left.mpr
        have h' := Set.disjoint_left.mp (hd h)
        rintro u (hi|⟨hi,hiy⟩) (hl|⟨hl,hly⟩)
        · exact h' hi hl
        · exact ny i (hly ▸ hi)
        · exact ny l (hiy ▸ hl)
        · exact h (hi.trans hl.symm)
      intro i w hw u hu v hv
      have eq := ht i w (fun e he hf ↦ hw e (cd _ he) (cd _ hf))
      by_cases h : i = j
      · subst i
        have all (z) (hz : z ∈ D j) : w x = w z := by
          rcases hz with h|⟨_,rfl⟩
          · exact eq x hj _ h
          exact edge w _ (cd _ hj) (.inr ⟨rfl,rfl⟩) hw
        exact (all _ hu).symm.trans (all _ hv)
      exact eq _ (hu.resolve_right fun a ↦ h a.1) _ (hv.resolve_right fun a ↦ h a.1)
    exact ny j (maxi dm cd j (show y ∈ D j from .inr ⟨rfl,rfl⟩))
  have step (e) : covered (G.tail e) = covered (G.head e) :=
    propext ⟨add _ _ (fun _ _ h k f ↦ f e h k),add _ _ (fun _ _ h k f ↦ (f e k h).symm)⟩
  intro u
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨v,hv⟩ := ne j
  exact (switchingSites_aux_all covered step v u).mp ⟨j,hs j hv⟩

open Shared.BoxGrid in
private theorem switchingSites_aux_merge [Finite R] [Finite J] (θ : R → J)
    (D : Option J ⊕ R → Set (Disk.GridPoint n))
    (hd : Disk.Model (Disk.grid n) (switchingSites_aux_fan θ) D) :
    ∃ C : Option J → Set (Disk.GridPoint n), Pairwise (Disjoint on C) ∧
      (∀ j, (C j).Nonempty) ∧ (∀ j, Tied (Disk.grid n).tail (Disk.grid n).head (C j)) ∧
      (∀ u, ∃ j, u ∈ C j) ∧ D (.inl none) ⊆ C none ∧
      ∀ i, D (.inr i) ⊆ C (some (θ i)) := by
  let G := Disk.grid n
  let tag : Option J ⊕ R → Option J := Sum.elim id (some ∘ θ)
  let B (j : Option J) := {u | ∃ i, tag i = j ∧ u ∈ D i}
  have sub (j) : D (.inl j) ⊆ B j := fun _ h ↦ ⟨_,rfl,h⟩
  have ne (j) := (hd.2.1 (.inl j)).1.mono (sub j)
  have dis : Pairwise (Disjoint on B) := by
    intro i j h
    apply Set.disjoint_left.mpr
    rintro x ⟨k,rfl,hk⟩ ⟨l,rfl,hl⟩
    exact Set.disjoint_left.mp (hd.1 (fun eq ↦ h (congrArg tag eq))) hk hl
  have tie (j) : Tied G.tail G.head (B j) := by
    intro w hw
    have fixed (i) (hi : tag i = j) (u) (hu : u ∈ D i) (v) (hv : v ∈ D i) : w u = w v := by
      have path := ((hd.2.1 i).2 u hu v hv).2.2
      clear hv
      induction path with
      | refl => rfl
      | tail _ h ih =>
        obtain ⟨a,b,e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
        · exact ih.trans (hw e ⟨_,hi,a⟩ ⟨_,hi,b⟩)
        exact ih.trans (hw e ⟨_,hi,b⟩ ⟨_,hi,a⟩).symm
    obtain ⟨o,ho⟩ := (hd.2.1 (.inl j)).1
    have toRoot (u) (hu : u ∈ B j) : w o = w u := by
      rcases hu with ⟨i,hi,hu⟩
      cases i with
      | inl l =>
        change l = j at hi
        subst l
        exact fixed _ rfl _ ho _ hu
      | inr i =>
        change some (θ i) = j at hi
        subst j
        obtain ⟨e,x,y,hx,hy,join⟩ := hd.2.2 (i,true)
        change x ∈ D (.inl (some (θ i))) at hx
        change y ∈ D (.inr i) at hy
        refine (fixed _ rfl _ ho _ hx).trans (Eq.trans ?_ (fixed _ rfl _ hy _ hu))
        rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hw e (sub _ hx) ⟨_,rfl,hy⟩
        exact (hw e ⟨_,rfl,hy⟩ (sub _ hx)).symm
    exact fun u hu v hv ↦ (toRoot _ hu).symm.trans (toRoot _ hv)
  obtain ⟨C,p,q,t,c⟩ := switchingSites_aux_fill B dis ne tie
  exact ⟨C,p,fun j ↦ (ne j).mono (q j),t,c,(sub _).trans (q _),
    fun i _ h ↦ q _ ⟨.inr i,rfl,h⟩⟩

open Shared.BoxGrid in
set_option maxHeartbeats 550000 in
private theorem switchingSites_aux_coarse (h : ℕ) :
    ∃ gap dep : ℕ, 4 ≤ gap ∧ 4 ≤ dep ∧
      ∀ {n : ℕ} {R : Type} [Fintype R] {ℓ : ℕ} (θ : R → Fin ℓ) (p : R → Bool → Disk.GridPoint n),
      Fintype.card R ≤ h → ℓ ≤ h → 2*dep ≤ n →
      (∀ i b, Disk.deep dep (p i b)) →
      (∀ i, (p i false).1.val + 1 = (p i true).1.val ∧ (p i false).2 = (p i true).2) →
      (∀ i j b c, Nat.dist (p i b).1.val (p j c).1.val ≤ (4*h+2)*gap →
        Nat.dist (p i b).2.val (p j c).2.val ≤ (4*h+2)*gap → i = j) →
      ∃ C : Option (Fin ℓ) → Set (Disk.GridPoint n), Pairwise (Disjoint on C) ∧
        (∀ j, (C j).Nonempty) ∧ (∀ j, Tied (Disk.grid n).tail (Disk.grid n).head (C j)) ∧
        (∀ u, ∃ j, u ∈ C j) ∧ ∀ i, p i true ∈ C none ∧ p i false ∈ C (some (θ i)) := by
  obtain ⟨gap,dep,hg,hd,aux⟩ := Disk.connectedSetsAtMarkedClusters (4*h+2) (by omega)
  refine ⟨gap,dep,hg,hd,?_⟩
  intro n R _ ℓ θ p size num room deep side sep
  let S := Set.range (uncurry p)
  have count : S.ncard ≤ 4*h+2 := by
    have e := Set.ncard_image_le (s := Set.univ) (f := uncurry p)
    rw [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool] at e
    exact e.trans (by omega)
  have inS (i b) : p i b ∈ S := ⟨(i,b),rfl⟩
  have near (i b j c) (hx : Disk.grouped gap (Prod.fst '' S) (p i b).1 (p j c).1)
      (hy : Disk.grouped gap (Prod.snd '' S) (p i b).2 (p j c).2) : i = j :=
    sep i j b c ((switchingSites_aux_group hx).trans
      (Nat.mul_le_mul_right _ ((Set.ncard_image_le (Set.toFinite S)).trans count)))
      ((switchingSites_aux_group hy).trans (Nat.mul_le_mul_right _ ((Set.ncard_image_le (Set.toFinite S)).trans count)))
  have cluster (i) : {p i true,p i false} ∈ Disk.clusters gap S := by
    refine ⟨p i true,inS _ _,?_⟩
    ext q
    constructor
    · rintro (rfl|h')
      · exact ⟨inS _ _,.refl,.refl⟩
      change q = p i false at h'
      subst q
      refine ⟨inS _ _,.single ⟨⟨_,inS _ _,rfl⟩,⟨_,inS _ _,rfl⟩,?_⟩,?_⟩
      · have := (side i).1
        unfold Nat.dist
        omega
      rw [(side i).2]
      exact .refl
    rintro ⟨⟨⟨j,b⟩,rfl⟩,hx,hy⟩
    obtain rfl := near i true j b hx hy
    cases b <;> simp
  let Γ := switchingSites_aux_fan θ
  let V := fun _ : Option (Fin ℓ) ⊕ R ↦ (none : Option (Set (Disk.GridPoint n)))
  let E := fun e : R × Bool ↦ if e.2 then none else some (p e.1 true,p e.1 false)
  have decode (i D) (hi : Disk.assignedCluster V E i = some D) :
      ∃ t, i = .inr (t,false) ∧ D = {p t true,p t false} := by
    rcases i with j|⟨t,_|_⟩ <;> simp [Disk.assignedCluster,V,E] at hi ⊢
    exact hi.symm
  have valid : ∀ i D, Disk.assignedCluster V E i = some D → D ∈ Disk.clusters gap S := by
    intro i D hi
    obtain ⟨t,_,rfl⟩ := decode _ _ hi
    exact cluster t
  have unique : ∀ i j D, Disk.assignedCluster V E i = some D →
      Disk.assignedCluster V E j = some D → i = j := by
    intro i j D hi hj
    obtain ⟨t,rfl,rfl⟩ := decode _ _ hi
    obtain ⟨u,rfl,eq⟩ := decode _ _ hj
    obtain ⟨b,hb⟩ : ∃ b, p t true = p u b := by
      have mem : p t true ∈ ({p u true,p u false} : Set _) := eq ▸ Set.mem_insert _ _
      exact mem.elim (fun h ↦ ⟨true,h⟩) (fun h ↦ ⟨false,h⟩)
    have htu : t = u := sep _ _ true b (by rw [hb]; simp) (by rw [hb]; simp)
    rw [htu]
  have two : ∀ e q, E e = some q → q.1 ≠ q.2 := by
    rintro ⟨i,_|_⟩ q h' <;> simp [E] at h'
    subst q
    intro eq
    have := (side i).1
    change p i true = p i false at eq
    rw [eq] at this
    omega
  let A : Disk.Assignment Γ gap S := ⟨V,E,valid,unique,two⟩
  obtain ⟨D,model,marks⟩ := aux S (by omega) count
    (by rintro _ ⟨⟨i,b⟩,rfl⟩; exact deep i b) Γ (switchingSites_aux_plane θ)
    (by simp; omega) (by simp; omega) A
  obtain ⟨C,dis,ne,t,c,g,j⟩ := switchingSites_aux_merge θ D model
  refine ⟨C,dis,ne,t,c,fun i ↦ ⟨g ?_,j i ?_⟩⟩
  · have : p i true ∈ A.points (.inl none) :=
      .inr ⟨(i,false),_,_,rfl,.inl ⟨rfl,rfl⟩⟩
    rw [← marks] at this
    exact this.1
  have : p i false ∈ A.points (.inr i) :=
    .inr ⟨(i,false),_,_,rfl,.inr ⟨rfl,rfl⟩⟩
  rw [← marks] at this
  exact this.1

theorem contractionToGrid_aux_bits (P Q : Prop)
    (h : (if P then (1 : ZMod 2) else 0) = (if Q then 1 else 0)) : P = Q := by
  split_ifs at h <;> simp_all

open Shared.Tracks in
private theorem switchingSites_aux_collapse {m : ℕ} {a z : E → U} {X Y : U → ℕ}
    (mesh : Mesh a z m m X Y) :
    Collapse a z (Disk.grid m).tail (Disk.grid m).head (fun u ↦
      (⟨X u,Nat.lt_succ_of_le (mesh.bound u).1⟩,⟨Y u,Nat.lt_succ_of_le (mesh.bound u).2⟩)) := by
  let f : U → Disk.GridPoint m := fun u ↦ (⟨X u,Nat.lt_succ_of_le (mesh.bound u).1⟩,
    ⟨Y u,Nat.lt_succ_of_le (mesh.bound u).2⟩)
  have eq (x : Disk.GridPoint m) : f ⁻¹' {x} = cell X Y x.1.val x.2.val := by
    ext u
    simp [f,cell,Prod.ext_iff,Fin.ext_iff]
  change Collapse a z _ _ f
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨u,hu⟩ := mesh.full _ (Nat.le_of_lt_succ x.1.isLt) _ (Nat.le_of_lt_succ x.2.isLt)
    exact ⟨u,show u ∈ f ⁻¹' {x} by rw [eq]; exact hu⟩
  · intro x
    rw [eq]
    exact mesh.tied _ (Nat.le_of_lt_succ x.1.isLt) _ (Nat.le_of_lt_succ x.2.isLt)
  intro e
  rw [eq,eq]
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · exact mesh.across _ i.isLt _ (Nat.le_of_lt_succ j.isLt)
  exact mesh.along _ (Nat.le_of_lt_succ i.isLt) _ j.isLt

theorem switchingSites_aux_adj (e : DeltaModularIP.GridEdge n) :
    (grid (n+1)).Adj ((Disk.grid n).tail e) ((Disk.grid n).head e) := by
  have h : ((Disk.grid n).tail e,(Disk.grid n).head e) ∈ gridSteps (n+1) (n+1) := by
    rcases e with i|i
    · exact Or.inl ⟨rfl,rfl⟩
    exact Or.inr ⟨rfl,rfl⟩
  refine ⟨?_,.inl ⟨⟨_,h⟩,rfl,rfl⟩⟩
  rcases e with i|i <;> simp [Disk.grid,Fin.ext_iff]

private theorem switchingSites_aux_connected (S : Set (Disk.GridPoint n)) (h : S.Nonempty)
    (tie : Shared.BoxGrid.Tied (Disk.grid n).tail (Disk.grid n).head S) :
    ((grid (n+1)).induce S).Connected := by
  refine contractionToGrid_aux_conn _ _ h ?_
  intro w hw u hu v hv
  apply contractionToGrid_aux_bits
  refine tie (fun x ↦ if w x then 1 else 0) ?_ u hu v hv
  intro e h1 h2
  rw [hw _ h1 _ h2 (switchingSites_aux_adj e)]

open Shared.Tracks in
private theorem switchingSites_aux_place {k d : ℕ} (sites : Set (Disk.GridPoint n))
    (non : sites.Nonempty) (dep : ∀ u ∈ sites, 8*(k+d+25) ≤ depth u)
    (dist : sites.Pairwise fun u v ↦ 8*(k+d+25) ≤ gridDist u v) :
    ∃ (m : ℕ) (p : sites → Bool → Disk.GridPoint m)
      (q : (sites → Bool) → Disk.GridPoint n → Disk.GridPoint m),
      2*d ≤ m ∧ (∀ i b, Disk.deep d (p i b)) ∧
      (∀ i, (p i false).1.val + 1 = (p i true).1.val ∧ (p i false).2 = (p i true).2) ∧
      (∀ i j b c, Nat.dist (p i b).1.val (p j c).1.val ≤ k →
        Nat.dist (p i b).2.val (p j c).2.val ≤ k → i = j) ∧
      (∀ b, Collapse (Disk.grid n).tail (Disk.grid n).head (Disk.grid m).tail (Disk.grid m).head (q b)) ∧
      (∀ b i, q b i.val = p i (b i)) ∧ ∀ b u, u ∉ sites → q b u = q (fun _ ↦ false) u := by
  let m := n / 8 - 10
  let x (i : sites) := i.val.1.val
  let y (i : sites) := i.val.2.val
  have bounds (i : sites) : 8*(k+d+25) ≤ x i ∧ x i + 8*(k+d+25) ≤ n ∧
      8*(k+d+25) ≤ y i ∧ y i + 8*(k+d+25) ≤ n := by
    have := dep _ i.property
    unfold depth at this
    unfold x y
    omega
  have size : 2*d ≤ m ∧ 8*(m+8)+4 ≤ n := by
    have := bounds ⟨_,non.choose_spec⟩
    unfold m
    omega
  have far (i j : sites) (ne : i ≠ j) : 8*(k+d+25) ≤ max (Nat.dist (x i) (x j)) (Nat.dist (y i) (y j)) := by
    have h := dist i.property j.property (fun e ↦ ne (Subtype.ext e))
    simp only [gridDist,boxDist,coords,Nat.dist] at h
    unfold x y Nat.dist
    omega
  let off (i) := 8 * (x i / 8 + 1) - x i
  have spread : Spread x y (8+2) := by
    intro i j h
    by_contra ne
    have f := far _ _ ne
    unfold within close at h
    unfold Nat.dist at f
    omega
  obtain ⟨f,sl,peak,_,stable⟩ := tents 8 x y off spread (by intro i; unfold off; omega)
  let X (b : sites → Bool) (u : Disk.GridPoint n) := band m 8 (f b) u.1.val u.2.val
  let Y (u : Disk.GridPoint n) := band m 8 (fun _ _ ↦ 0) u.2.val 0
  have mesh (b) : Mesh (Disk.grid n).tail (Disk.grid n).head m m (X b) Y := by
    have A := coarsen _ _ _ _ _ _ _ _ (switchingSites_aux_mesh n) (bandGrid _ _ m 8 _ size.2 (sl b))
    have B := reverse _ _ _ _ _ _ A
    have flat : slope 8 (fun _ _ ↦ 0) := ⟨fun _ _ ↦ Nat.zero_le _,fun _ _ _ _ _ ↦ by exact ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    exact reverse _ _ _ _ _ _ (coarsen _ _ _ _ _ _ _ _ B (bandGrid _ _ m 8 _ size.2 flat))
  let q (b : sites → Bool) (u : Disk.GridPoint n) : Disk.GridPoint m :=
    (⟨X b u,Nat.lt_succ_of_le ((mesh b).bound u).1⟩,⟨Y u,Nat.lt_succ_of_le ((mesh b).bound u).2⟩)
  let p (i : sites) (b : Bool) := q (fun _ ↦ b) i.val
  have px (b) (i : sites) : (q b i.val).1.val = x i / 8 - 8 + (if b i then 1 else 0) := by
    change min m ((x i + f b (x i) (y i))/8-8) = _
    rw [peak]
    have := bounds i
    unfold m off
    split <;> omega
  have py (i b) : (p i b).2.val = y i / 8 - 8 := by
    change min m ((y i + 0)/8-8) = _
    have := bounds i
    unfold m
    omega
  have px' (i b) : (p i b).1.val = x i / 8 - 8 + (if b then 1 else 0) := px _ _
  refine ⟨m,p,q,size.1,?_,?_,?_,fun b ↦ switchingSites_aux_collapse (mesh b),?_,?_⟩
  · intro i b
    have := bounds i
    unfold Disk.deep
    rw [px',py]
    unfold m
    split <;> omega
  · exact fun i ↦ ⟨by simp [px'],rfl⟩
  · intro i j b c h1 h2
    by_contra ne
    have e := far _ _ ne
    have := bounds i
    have := bounds j
    rw [px',px'] at h1
    rw [py,py] at h2
    unfold Nat.dist at h1 h2 e
    split_ifs at h1 <;> omega
  · intro b i
    exact Prod.ext (Fin.ext ((px b i).trans (px' i (b i)).symm)) rfl
  intro b u hu
  refine Prod.ext ?_ rfl
  apply Fin.ext
  change X b u = X (fun _ ↦ false) u
  unfold X band
  rw [stable b (fun _ ↦ false) _ _ (fun i hx hy ↦
    (hu ((show u = i.val from Prod.ext (Fin.ext hx) (Fin.ext hy)) ▸ i.property)).elim)]

end

/-- Lemma D.2 (Switching sites). Partition the complement of the sites into a ground
and branches. Any subset of the sites can go to the ground and the others to their
assigned branches, preserving connectivity and every branch's contact with the ground. -/
theorem switchingSites (h : ℕ) (hh : 1 ≤ h) :
    ∃ cSw : ℕ, 1 ≤ cSw ∧ ∀ n : ℕ, 1 ≤ n → ∀ (sites : Set (Grid n)),
      sites.ncard ≤ h → (∀ u ∈ sites, cSw ≤ depth u) →
      sites.Pairwise (fun u v ↦ cSw ≤ gridDist u v) →
      ∀ (ℓ : ℕ) (ϑ : sites → Fin ℓ), Surjective ϑ →
        ∃ (B₀ : Set (Grid n)) (B : Fin ℓ → Set (Grid n)),
          B₀ ∪ (⋃ j, B j) = sitesᶜ ∧ Disjoint B₀ (⋃ j, B j) ∧
          Pairwise (fun j k ↦ Disjoint (B j) (B k)) ∧
          ∀ S ⊆ sites,
            let ground := B₀ ∪ S
            let branch := fun j ↦ B j ∪ ((Subtype.val '' (ϑ ⁻¹' {j})) \ S)
            ((grid n).induce ground).Connected ∧
            ∀ j, ((grid n).induce (branch j)).Connected ∧ Joined (grid n) (branch j) ground := by
  obtain ⟨gap,dep,_,_,coarse⟩ := switchingSites_aux_coarse h
  let k := (4*h+2)*gap
  refine ⟨8*(k+dep+25), by omega, ?_⟩
  rintro (_|n) hn sites small deep sep ℓ θ surj
  · omega
  by_cases non : sites.Nonempty
  · obtain ⟨m,p,q,size,inside,side,far,collapse,hit,stable⟩ :=
      switchingSites_aux_place (k:=k) (d:=dep) (n:=n) sites non deep sep
    have card : Fintype.card sites ≤ h := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact small
    have num : ℓ ≤ h := by
      simpa using (Fintype.card_le_of_surjective θ surj).trans card
    obtain ⟨C,dis,ne,tie,cov,pin⟩ := coarse θ p card num size inside side far
    let B (j : Option (Fin ℓ)) := {u | u ∉ sites ∧ q (fun _ ↦ false) u ∈ C j}
    have mem {j l} {x} (hx : x ∈ C j) : x ∈ C l ↔ j = l := by
      refine ⟨fun hy ↦ ?_,fun eq ↦ eq ▸ hx⟩
      by_contra hne
      exact Set.disjoint_left.mp (dis hne) hx hy
    refine ⟨B none,fun j ↦ B (some j),?_,?_,?_,?_⟩
    · ext x
      constructor
      · rintro (hx|hx)
        · exact hx.1
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
        exact hj.1
      intro hx
      obtain ⟨_|j,hj⟩ := cov (q (fun _ ↦ false) x)
      · exact .inl ⟨hx,hj⟩
      exact .inr (Set.mem_iUnion.mpr ⟨j,hx,hj⟩)
    · refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      have he := (mem hx.2).mp hj.2
      contradiction
    · intro j l hne
      exact Set.disjoint_left.mpr fun _ hx hy ↦ hne (Option.some.inj ((mem hx.2).mp hy.2))
    intro S hs
    let b (i : sites) := decide (i.val ∈ S)
    let D (j) := q b ⁻¹' C j
    have ground : B none ∪ S = D none := by
      ext x
      by_cases hx : x ∈ sites
      · let i : sites := ⟨x,hx⟩
        change (x ∈ B none ∨ x ∈ S) ↔ q b i.val ∈ C none
        rw [hit]
        by_cases hS : x ∈ S
        · rw [show b i = true by simpa [b,i] using hS]
          exact iff_of_true (.inr hS) (pin i).1
        rw [show b i = false by simpa [b,i] using hS,mem (pin i).2]
        simp [B,hx,hS]
      have hS : x ∉ S := fun hx' ↦ hx (hs hx')
      simp [B,D,hx,hS,stable b x hx]
    have branch (j : Fin ℓ) : B (some j) ∪ ((Subtype.val '' (θ ⁻¹' {j})) \ S) = D (some j) := by
      ext x
      by_cases hx : x ∈ sites
      · let i : sites := ⟨x,hx⟩
        have im : x ∈ Subtype.val '' (θ ⁻¹' {j}) ↔ θ i = j := by
          refine ⟨?_,fun e ↦ ⟨i,e,rfl⟩⟩
          rintro ⟨l,hl,he⟩
          rwa [← show l = i from Subtype.ext he]
        change (x ∈ B (some j) ∨ x ∈ Subtype.val '' (θ ⁻¹' {j}) ∧ x ∉ S) ↔ q b i.val ∈ C (some j)
        rw [im,hit]
        by_cases hS : x ∈ S
        · rw [show b i = true by simpa [b,i] using hS,mem (pin i).1]
          simp [B,hx,hS]
        rw [show b i = false by simpa [b,i] using hS,mem (pin i).2]
        simp [B,hx,hS]
      have no : x ∉ Subtype.val '' (θ ⁻¹' {j}) := by
        rintro ⟨i,_,rfl⟩
        exact hx i.property
      simp [B,D,hx,no,stable b x hx]
    obtain ⟨t,bridge⟩ := Shared.Tracks.liftParts _ _ _ _ _ (collapse b)
    have conn (j) : ((grid (n+1)).induce (D j)).Connected := by
      obtain ⟨u,hu⟩ := ne j
      obtain ⟨v,rfl⟩ := (collapse b).1 u
      exact switchingSites_aux_connected _ ⟨v,hu⟩ (t _ (tie j))
    dsimp only
    rw [ground]
    refine ⟨conn _,fun j ↦ ?_⟩
    rw [branch]
    refine ⟨conn _,?_⟩
    obtain ⟨i,rfl⟩ := surj j
    have h1 := (side i).1
    have lt := (p i true).1.isLt
    let e : DeltaModularIP.GridEdge m := .inl (⟨(p i false).1.val,by omega⟩,(p i false).2)
    have e1 : (Disk.grid m).tail e = p i false := rfl
    have e2 : (Disk.grid m).head e = p i true := Prod.ext (Fin.ext h1) (side i).2
    obtain ⟨f,hf⟩ := bridge (C (some (θ i))) (C none)
      ⟨e,.inl ⟨e1.symm ▸ (pin i).2,e2.symm ▸ (pin i).1⟩⟩
    rcases hf with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨_,hx,_,hy,switchingSites_aux_adj f⟩
    exact ⟨_,hy,_,hx,(switchingSites_aux_adj f).symm⟩
  refine ⟨Set.univ,fun _ ↦ ∅,by simp [Set.not_nonempty_iff_eq_empty.mp non],
    by simp,fun _ _ _ ↦ by simp,?_⟩
  intro S _
  dsimp only
  rw [Set.univ_union]
  refine ⟨switchingSites_aux_connected (n:=n) _ Set.univ_nonempty ?_,fun j ↦ ?_⟩
  · exact fun w step u _ v _ ↦ switchingSites_aux_all w
      (fun e ↦ step e (Set.mem_univ _) (Set.mem_univ _)) u v
  obtain ⟨i,_⟩ := surj j
  exact (non ⟨_,i.property⟩).elim

end GroupOptimization.DeltaModularIP.RegularPatches
