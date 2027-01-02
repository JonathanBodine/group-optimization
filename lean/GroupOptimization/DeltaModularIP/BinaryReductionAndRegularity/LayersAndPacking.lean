import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.BasicProperties
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.Definitions
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.LayersAndPackingHelpers
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SharpLayerBoundHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

private theorem layersAndPacking_aux_sum (V : BinarySpace E) {m : ℕ}
    (h : NonregularSum V m) : m ≤ layers V := by
  rename_i g
  revert g
  induction h with
  | zero => intro; exact Nat.zero_le _
  | one hn =>
    intro
    exact Nat.pos_of_ne_zero ((Flag.vanishing _).not.mpr hn)
  | @cons I J U W s hn _ ih =>
    intro g
    let := Fintype.ofInjective (Sum.inl : I → I ⊕ J) Sum.inl_injective
    let := Fintype.ofInjective (Sum.inr : J → I ⊕ J) Sum.inr_injective
    have p : 1 ≤ layers U := Nat.pos_of_ne_zero ((Flag.vanishing _).not.mpr hn)
    have bound := (Nat.add_le_add p ih).trans (sharpLayerBound_aux_plus U W)
    rw [Nat.add_comm 1] at bound
    convert bound using 2
    rfl

section PackingSelection

open Finset

private theorem layersAndPacking_aux_ramsey {m t : ℕ} {C : Type} [Fintype C] [Nonempty C]
    (f : Fin m → Fin m → C) (card : Fintype.card C ≤ 2^12)
    (size : (2^12+1)^(2^12*(3*t)+1) ≤ m) :
    ∃ (g : Fin (3*t+1) → Fin m), StrictMono g ∧
      ∀ i j k l, i < j → k < l → f (g i) (g j) = f (g k) (g l) := by
  let n := 2^12*(3*t)+1
  obtain ⟨g,c,mono,_,col⟩ := layersAndPacking_aux_thin f n univ (by
    rw [card_univ,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ card) _).trans size)
  obtain ⟨b,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (f := c) (n := 3*t) (fun _ _ ↦ mem_univ _)
    (by
      rw [card_univ,card_univ,Fintype.card_fin]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right (3*t) card))
  obtain ⟨a,sub,card⟩ := exists_subset_card_eq big
  let h := a.orderEmbOfFin card
  have val (i) : c (h i) = b := (mem_filter.mp (sub (a.orderEmbOfFin_mem card i))).2
  exact ⟨g ∘ h,mono.comp h.strictMono,fun i j k l ij kl ↦
    (col _ _ (h.strictMono ij)).trans ((val i).trans
      ((val k).symm.trans (col _ _ (h.strictMono kl)).symm))⟩

end PackingSelection

section PackingBases

private def layersAndPacking_aux_free (V : BinarySpace E) (B : Set E) : Prop :=
  ∀ a : Bits E, ∃ x ∈ V, ∀ e ∈ B, x e = a e

private theorem layersAndPacking_aux_basis (V : BinarySpace E) (S : Set E)
    {P : Set E} (hp : P ⊆ S) (start : layersAndPacking_aux_free V P) :
    ∃ B, P ⊆ B ∧ B ⊆ S ∧ layersAndPacking_aux_free V B ∧
      ∀ x ∈ V, (∀ e ∈ B, x e = 0) → ∀ e ∈ S, x e = 0 := by
  obtain ⟨B,⟨incl,sub,free⟩,maxi⟩ := Set.Finite.exists_maximalFor (f := id)
    (s := {B | P ⊆ B ∧ B ⊆ S ∧ layersAndPacking_aux_free V B}) (Set.toFinite _) ⟨P,Set.Subset.rfl,hp,start⟩
  refine ⟨B,incl,sub,free,?_⟩
  intro x hx zero e he
  by_contra ne
  have more : layersAndPacking_aux_free V (insert e B) := by
    intro a
    obtain ⟨y,hy,eq⟩ := free a
    refine ⟨y + ((a e - y e) / x e) • x,V.add_mem hy (V.smul_mem _ hx),?_⟩
    rintro i (rfl|hi)
    · simp [div_mul_cancel₀ _ ne]
    · simp [zero i hi,eq i hi]
  have rev : insert e B ⊆ B := maxi
    (show insert e B ∈ {B | P ⊆ B ∧ B ⊆ S ∧ layersAndPacking_aux_free V B} from
      ⟨incl.trans (Set.subset_insert _ _),Set.insert_subset he sub,more⟩)
    (Set.subset_insert _ _)
  exact ne (zero _ (rev (Set.mem_insert _ _)))

omit [Fintype E] in
private theorem layersAndPacking_aux_start (V : BinarySpace E) : layersAndPacking_aux_free V ∅ :=
  fun _ ↦ ⟨0,V.zero_mem,by simp⟩

private theorem layersAndPacking_aux_info (V : BinarySpace E) :
    ∃ P, layersAndPacking_aux_free V P ∧ (∀ x ∈ V, (∀ e ∈ P, x e = 0) → x = 0) := by
  obtain ⟨P,_,_,free,h⟩ := layersAndPacking_aux_basis V Set.univ (Set.empty_subset _) (layersAndPacking_aux_start V)
  exact ⟨P,free,fun x hx zero ↦ funext fun i ↦ h x hx zero i (Set.mem_univ _)⟩

private def layersAndPacking_aux_minor (W : BinarySpace E) (U : BinarySpace (Fin 7)) : Prop :=
  ∃ (C : Set E) (z : Fin 7 → E), Injective z ∧ (∀ j, z j ∉ C) ∧
    ∀ u, u ∈ U ↔ ∃ x ∈ W, (∀ e ∈ C, x e = 0) ∧ x ∘ z = u

omit [Fintype E] in
private theorem layersAndPacking_aux_read {V : BinarySpace E} {U : BinarySpace (Fin 7)}
    (minor : CoordinateMinor V U) : layersAndPacking_aux_minor V U := by
  obtain ⟨C,f,rfl⟩ := minor
  refine ⟨C,fun j ↦ (f j).val,fun _ _ h ↦ f.injective (Subtype.ext h),
    fun j ↦ (f j).property,fun u ↦ ?_⟩
  constructor
  · rintro ⟨_,⟨x,⟨hx,h₀⟩,rfl⟩,rfl⟩
    exact ⟨x,hx,fun e he ↦ congrFun (LinearMap.mem_ker.mp h₀) ⟨e,fun a ↦ a he⟩,rfl⟩
  · rintro ⟨x,hx,h₀,rfl⟩
    exact ⟨_,⟨x,⟨hx,LinearMap.mem_ker.mpr (funext fun e ↦ h₀ _ (not_not.mp e.property))⟩,
      rfl⟩,rfl⟩

/-- Extend the contracted rows and the retained pivots to a basis of the layer. -/
private theorem layersAndPacking_aux_block {W : BinarySpace E} {U : BinarySpace (Fin 7)} {P : Set (Fin 7)}
    (minor : layersAndPacking_aux_minor W U) (free : layersAndPacking_aux_free U P)
    (det : ∀ u ∈ U, (∀ i ∈ P, u i = 0) → u = 0) :
    ∃ (B : Set E) (z : Fin 7 → E), Injective z ∧ (∀ i, z i ∈ B ↔ i ∈ P) ∧
      layersAndPacking_aux_free W B ∧ (∀ x ∈ W, (∀ e ∈ B, x e = 0) → x = 0) ∧
      ∀ x ∈ W, (∀ e ∈ B, e ∉ Set.range z → x e = 0) → x ∘ z ∈ U := by
  obtain ⟨C,z,inj,off,showU⟩ := minor
  obtain ⟨D,_,sub,dFree,cover⟩ := layersAndPacking_aux_basis W C (Set.empty_subset _) (layersAndPacking_aux_start W)
  have start : layersAndPacking_aux_free W (D ∪ z '' P) := by
    intro a
    obtain ⟨y,hy,eq⟩ := dFree a
    obtain ⟨u,hu,hu'⟩ := free (fun i ↦ a (z i) - y (z i))
    obtain ⟨x,hx,hc,rfl⟩ := (showU u).mp hu
    refine ⟨y+x,W.add_mem hy hx,?_⟩
    rintro e (he|⟨i,hi,rfl⟩)
    · simp [eq e he,hc e (sub he)]
    · have h : x (z i) = a (z i) - y (z i) := hu' i hi
      simp [h]
  obtain ⟨B,incl,_,bFree,bFull⟩ := layersAndPacking_aux_basis W Set.univ (Set.subset_univ _) start
  have read (x) (hx : x ∈ W) (hz : ∀ e ∈ B, e ∉ Set.range z → x e = 0) : x ∘ z ∈ U := by
    refine (showU _).mpr ⟨x,hx,cover x hx ?_,rfl⟩
    intro e he
    apply hz _ (incl (.inl he))
    rintro ⟨i,rfl⟩
    exact off i (sub he)
  refine ⟨B,z,inj,?_,bFree,fun x hx h ↦ funext fun e ↦ bFull x hx h e (Set.mem_univ _),read⟩
  intro i
  refine ⟨?_,fun h ↦ incl (.inr ⟨i,h,rfl⟩)⟩
  intro hi
  by_contra hn
  obtain ⟨x,hx,eq⟩ := bFree (fun e ↦ if e = z i then 1 else 0)
  have u := read x hx (fun e he ho ↦ (eq e he).trans (ite_eq_right
    (fun h ↦ ho ⟨i,h.symm⟩)))
  have zero := det _ u (fun j hj ↦ (eq (z j) (incl (.inr ⟨j,hj,rfl⟩))).trans
    (ite_eq_right (fun h : z j = z i ↦ hn ((inj h : j = i) ▸ hj))))
  have hz : x (z i) = 0 := congrFun zero i
  simpa [hz] using eq (z i) hi

end PackingBases

section PackingChart

variable {m : ℕ} {V : BinarySpace E} {U : BinarySpace (Fin 7)} {P : Set (Fin 7)}

private structure layersAndPacking_aux_layer (V : BinarySpace E) (U : BinarySpace (Fin 7))
    (P : Set (Fin 7)) (S T : Set E) (B : Set E) (z : Fin 7 → E) : Prop where
  sub : B ⊆ T \ S
  labels : ∀ i, z i ∈ T \ S
  inj : Injective z
  piv : ∀ i, z i ∈ B ↔ i ∈ P
  free : ∀ a : Bits E, ∃ x ∈ V, (∀ e ∈ S, x e = 0) ∧ ∀ e ∈ B, x e = a e
  det : ∀ x ∈ V, (∀ e ∈ S, x e = 0) → (∀ e ∈ B, x e = 0) → ∀ e ∈ T, x e = 0
  localWord : ∀ x ∈ V, (∀ e ∈ S, x e = 0) → (∀ e ∈ B, e ∉ Set.range z → x e = 0) →
    x ∘ z ∈ U

omit [Fintype E] in
private theorem layersAndPacking_aux_enlarge {S T R : Set E} (sub : T ⊆ R)
    (h : layersAndPacking_aux_minor (Flag.grade V S T) U) : layersAndPacking_aux_minor (Flag.grade V S R) U := by
  let f : ↥(T \ S) → ↥(R \ S) := fun e ↦ ⟨e.val,sub e.property.1,e.property.2⟩
  have inj : Injective f := fun _ _ eq ↦ Subtype.ext (congrArg (Subtype.val : ↥(R \ S) → E) eq)
  obtain ⟨C,z,hz,off,ok⟩ := h
  refine ⟨f '' C,f ∘ z,inj.comp hz,?_,?_⟩
  · rintro i ⟨j,hj,eq⟩
    exact off i ((inj eq : j = z i) ▸ hj)
  intro u
  rw [ok]
  constructor
  · rintro ⟨x,hx,zero,rfl⟩
    obtain ⟨v,hv,hs,eq⟩ := Flag.mem_grade.mp hx
    refine ⟨v ∘ Subtype.val,Flag.mem_grade.mpr ⟨v,hv,hs,fun _ ↦ rfl⟩,?_,funext fun i ↦ eq _⟩
    rintro _ ⟨e,he,rfl⟩
    exact (eq e).trans (zero e he)
  · rintro ⟨x,hx,zero,rfl⟩
    obtain ⟨v,hv,hs,eq⟩ := Flag.mem_grade.mp hx
    exact ⟨x ∘ f,Flag.mem_grade.mpr ⟨v,hv,hs,fun i ↦ eq (f i)⟩,
      fun i hi ↦ zero _ ⟨i,hi,rfl⟩,rfl⟩

private theorem layersAndPacking_aux_global {S T : Set E} (h : layersAndPacking_aux_minor (Flag.grade V S T) U)
    (free : layersAndPacking_aux_free U P) (det : ∀ u ∈ U, (∀ i ∈ P, u i = 0) → u = 0) :
    ∃ B z, layersAndPacking_aux_layer V U P S T B z := by
  obtain ⟨B,z,inj,piv,hf,hd,hw⟩ := layersAndPacking_aux_block h free det
  let f : ↥(T \ S) → E := Subtype.val
  refine ⟨f '' B,f ∘ z,⟨?_,fun i ↦ (z i).property,Subtype.val_injective.comp inj,
    ?_,?_,?_,?_⟩⟩
  · rintro _ ⟨e,_,rfl⟩
    exact e.property
  · intro i
    rw [← piv]
    exact ⟨by rintro ⟨e,he,eq⟩; exact (Subtype.ext eq : e = z i) ▸ he,fun hi ↦ ⟨_,hi,rfl⟩⟩
  · intro a
    obtain ⟨x,hx,eq⟩ := hf (a ∘ f)
    obtain ⟨v,hv,hs,hv'⟩ := Flag.mem_grade.mp hx
    refine ⟨v,hv,hs,?_⟩
    rintro _ ⟨e,he,rfl⟩
    exact (hv' e).trans (eq e he)
  · intro x hx hs hb i hi
    by_cases h : i ∈ S
    · exact hs i h
    have mem : x ∘ f ∈ Flag.grade V S T := Flag.mem_grade.mpr ⟨x,hx,hs,fun _ ↦ rfl⟩
    exact congrFun (hd _ mem (fun e he ↦ hb _ ⟨e,he,rfl⟩)) ⟨i,hi,h⟩
  · intro x hx hs hb
    apply hw (x ∘ f) (Flag.mem_grade.mpr ⟨x,hx,hs,fun _ ↦ rfl⟩)
    intro i hi ho
    apply hb _ ⟨i,hi,rfl⟩
    rintro ⟨j,eq⟩
    exact ho ⟨j,Subtype.ext eq⟩

variable {G : ℕ → Set E} {B : Fin m → Set E} {z : Fin m → Fin 7 → E}

omit [Fintype E] in
private theorem layersAndPacking_aux_cover
    (L : ∀ i : Fin m, layersAndPacking_aux_layer V U P (G i) (G (i.val+1)) (B i) (z i))
    {x : Bits E} (hx : x ∈ V) (zero : ∀ e ∈ G 0, x e = 0)
    (n : ℕ) (size : n ≤ m) (van : ∀ i : Fin m, i.val < n → ∀ e ∈ B i, x e = 0) :
    ∀ e ∈ G n, x e = 0 := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    exact (L ⟨n,size⟩).det x hx (ih (by omega) (fun i hi ↦ van i (by omega)))
      (van ⟨n,size⟩ (by simp))

omit [Fintype E] in
private theorem layersAndPacking_aux_assign (mono : Monotone G)
    (L : ∀ i : Fin m, layersAndPacking_aux_layer V U P (G i) (G (i.val+1)) (B i) (z i))
    (a : Bits E) (n : ℕ) (size : n ≤ m) :
    ∃ x ∈ V, (∀ e ∈ G 0, x e = 0) ∧ ∀ i : Fin m, i.val < n → ∀ e ∈ B i, x e = a e := by
  induction n with
  | zero => exact ⟨0,V.zero_mem,fun _ _ ↦ rfl,fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨x,hx,zero,val⟩ := ih (by omega)
    obtain ⟨y,hy,early,eq⟩ := (L ⟨n,size⟩).free (a-x)
    refine ⟨x+y,V.add_mem hx hy,fun e he ↦ by
      simp [zero e he,early e (mono (Nat.zero_le _) he)],?_⟩
    intro i hi e he
    by_cases low : i.val < n
    · have hz := early e (mono (show i.val + 1 ≤ n from low) ((L i).sub he).1)
      simp [val i low e he,hz]
    · have ei : i = ⟨n,size⟩ := Fin.ext (by simp; omega)
      subst i
      simp [eq e he]

end PackingChart

section PackingRows

variable {m : ℕ} {V : BinarySpace E} {U : BinarySpace (Fin 7)} {P : Set (Fin 7)}
  {G : ℕ → Set E} {B : Fin m → Set E} {z : Fin m → Fin 7 → E}

private structure layersAndPacking_aux_rows (V : BinarySpace E) (U : BinarySpace (Fin 7))
    (P : Set (Fin 7)) (G : ℕ → Set E) (B : Fin m → Set E) (z : Fin m → Fin 7 → E)
    (w : Fin m → Bits (Fin 7) → Bits E) : Prop where
  mem : ∀ i a, w i a ∈ V
  init : ∀ i a e, e ∈ G 0 → w i a e = 0
  off : ∀ i a j, i ≠ j → ∀ e ∈ B j, w i a e = 0
  pin : ∀ i a e, e ∈ B i → e ∉ Set.range (z i) → w i a e = 0
  piv : ∀ i a p, p ∈ P → w i a (z i p) = a p
  before : ∀ i a j, j < i → w i a ∘ z j = 0
  diag : ∀ i a, w i a ∘ z i ∈ U
  zero : ∀ i, w i 0 = 0

omit [Fintype E] in
private theorem layersAndPacking_aux_distinct (mono : Monotone G)
    {i j : Fin m} {e : E} (h : e ∈ G (i.val+1) \ G i) (k : e ∈ G (j.val+1) \ G j) :
    i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (k.2 (mono (show i.val + 1 ≤ j.val from lt) h.1)).elim
  · exact eq
  · exact (h.2 (mono (show j.val + 1 ≤ i.val from gt) k.1)).elim

omit [Fintype E] in
private theorem layersAndPacking_aux_chart (mono : Monotone G)
    (L : ∀ i : Fin m, layersAndPacking_aux_layer V U P (G i) (G (i.val+1)) (B i) (z i)) :
    ∃ w, layersAndPacking_aux_rows V U P G B z w ∧
      ∀ {i j k l : Fin m}, (∀ p : P, ∀ q : ↥(Pᶜ),
        w i (Pi.single p.val 1) (z j q) = w k (Pi.single p.val 1) (z l q)) →
        i < j → k < l → ∀ a, w i a ∘ z j = w k a ∘ z l := by
  choose v hv zero eq using fun i (p : P) ↦
    layersAndPacking_aux_assign mono L (fun e ↦ if e = z i p then 1 else 0) m le_rfl
  let w : Fin m → Bits (Fin 7) → Bits E := fun i a ↦ ∑ p : P, a p • v i p
  have mem (i a) : w i a ∈ V :=
    V.sum_mem fun p _ ↦ V.smul_mem _ (hv i p)
  have init (i a e) (he : e ∈ G 0) : w i a e = 0 := by
    simp [w,Finset.sum_apply,fun p ↦ zero i p e he]
  have val (i a j e) (he : e ∈ B j) :
      w i a e = ∑ p : P, if e = z i p then a p else (0 : ZMod 2) := by
    simp [w,Finset.sum_apply,fun p ↦ eq i p j j.isLt e he,mul_ite]
  have off (i a j) (ne : i ≠ j) (e) (he : e ∈ B j) : w i a e = 0 := by
    rw [val i a j e he]
    apply Finset.sum_eq_zero
    intro p _
    refine ite_eq_right ?_
    rintro rfl
    exact ne (layersAndPacking_aux_distinct mono ((L i).labels p) ((L j).sub he))
  have pin (i a e) (he : e ∈ B i) (no : e ∉ Set.range (z i)) : w i a e = 0 := by
    rw [val i a i e he]
    exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right (fun h ↦ no ⟨p,h.symm⟩)
  have early (i a) := layersAndPacking_aux_cover L (mem i a) (init i a) i.val i.isLt.le
    (fun j lt ↦ off i a j (ne_of_gt (show j < i from lt)))
  refine ⟨w,⟨mem,init,off,pin,?_,?_,fun i a ↦
    (L i).localWord _ (mem i a) (early i a) (pin i a),fun i ↦ by simp [w]⟩,?_⟩
  · intro i a p hp
    rw [val i a i _ ((L i).piv p |>.mpr hp),Finset.sum_eq_single (⟨p,hp⟩ : P)]
    · simp
    · intro q _ ne
      exact ite_eq_right (fun h ↦ ne (Subtype.ext ((L i).inj h).symm))
    · simp
  · intro i a j lt
    exact funext fun p ↦ early i a _ (mono (show j.val + 1 ≤ i.val from lt) ((L j).labels p).1)
  · intro i j k l same ij kl a
    funext q
    by_cases hq : q ∈ P
    · exact (off i a j ij.ne _ ((L j).piv q |>.mpr hq)).trans
        (off k a l kl.ne _ ((L l).piv q |>.mpr hq)).symm
    have base (r) (p : P) (e) : w r (Pi.single p.val 1) e = v r p e := by
      simp only [w,Finset.sum_apply]
      rw [Finset.sum_eq_single p]
      · simp
      · intro b _ ne
        have no : b.val ≠ p.val := fun h ↦ ne (Subtype.ext h)
        simp [no]
      · simp
    simp only [Function.comp_apply,w,Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h := same p ⟨q,hq⟩
    rw [base,base] at h
    exact congrArg (fun b ↦ a p • b) h

end PackingRows

section PackingRectangle

variable {m t : ℕ} {V : BinarySpace E} {U : BinarySpace (Fin 7)} {P : Set (Fin 7)}
  {G : ℕ → Set E} {B : Fin m → Set E} {z : Fin m → Fin 7 → E}

private structure layersAndPacking_aux_rect (V : BinarySpace E) (U : BinarySpace (Fin 7))
    (C : Set E) (Z : Fin m → Fin 7 → E) (w : Fin m → Bits (Fin 7) → Bits E) : Prop where
  inj : ∀ i j p q, Z i p = Z j q → i = j ∧ p = q
  off : ∀ i p, Z i p ∉ C
  mem : ∀ i a, w i a ∈ V
  pin : ∀ i a e, e ∈ C → w i a e = 0
  diag : ∀ i a, w i a ∘ Z i ∈ U
  id : ∀ i a, a ∈ U → w i a ∘ Z i = a
  zero : ∀ i, w i 0 = 0
  before : ∀ i a j, j < i → w i a ∘ Z j = 0
  same : ∀ i j k l, i < j → k < l → ∀ a, w i a ∘ Z j = w k a ∘ Z l
  expand : ∀ x ∈ V, (∀ e ∈ C, x e = 0) → ∀ i p,
    x (Z i p) = ∑ j, w j (x ∘ Z j) (Z i p)

private theorem layersAndPacking_aux_colors (P : Set (Fin 7)) :
    Fintype.card (P → ↥(Pᶜ) → ZMod 2) ≤ 2^12 := by
  rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have sum := Set.ncard_add_ncard_compl P
  rw [Nat.card_fin] at sum
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
    Nat.card_coe_set_eq]
  have le : P.ncard ≤ 7 := by omega
  rw [show Pᶜ.ncard = 7 - P.ncard by omega]
  generalize P.ncard = n at *
  interval_cases n <;> decide

omit [Fintype E] in
private theorem layersAndPacking_aux_uniform (mono : Monotone G)
    (L : ∀ i : Fin m, layersAndPacking_aux_layer V U P (G i) (G (i.val+1)) (B i) (z i))
    (det : ∀ u ∈ U, (∀ i ∈ P, u i = 0) → u = 0)
    (size : (2^12+1)^(2^12*(3*t)+1) ≤ m) :
    ∃ (C : Set E) (Z : Fin (3*t+1) → Fin 7 → E), ∃ w, layersAndPacking_aux_rect V U C Z w := by
  obtain ⟨w,R,agree⟩ := layersAndPacking_aux_chart mono L
  let color := fun i j (p : P) (q : ↥(Pᶜ)) ↦ w i (Pi.single p.val 1) (z j q)
  obtain ⟨g,hg,same⟩ := layersAndPacking_aux_ramsey color (layersAndPacking_aux_colors P) size
  let Z := z ∘ g
  let C := G 0 ∪ {e | (∃ i, e ∈ B i) ∧ ∀ j, e ∉ Set.range (Z j)}
  have index (i j) (p) (he : Z j p ∈ B i) : g j = i :=
    layersAndPacking_aux_distinct mono ((L _).labels p) ((L i).sub he)
  have row (i a e) (he : e ∈ C) : w (g i) a e = 0 := by
    rcases he with he|⟨⟨j,hj⟩,hn⟩
    · exact R.init _ _ _ he
    by_cases eq : g i = j
    · subst j
      exact R.pin _ _ _ hj (hn i)
    exact R.off _ _ _ eq _ hj
  refine ⟨C,Z,w ∘ g,⟨?_,?_,fun i ↦ R.mem _,row,fun i ↦ R.diag _,?_,
    fun i ↦ R.zero _,fun i a j lt ↦ R.before _ _ _ (hg lt),?_,?_⟩⟩
  · intro i j p q eq
    have h : g i = g j := layersAndPacking_aux_distinct mono ((L (g i)).labels p)
      (show Z i p ∈ G ((g j).val+1) \ G (g j) from eq.symm ▸ (L (g j)).labels q)
    have e := hg.injective h
    subst j
    exact ⟨rfl,(L _).inj eq⟩
  · intro i p he
    rcases he with h|⟨_,h⟩
    · exact ((L (g i)).labels p).2 (mono (Nat.zero_le _) h)
    · exact h i ⟨p,rfl⟩
  · intro i a ha
    apply sub_eq_zero.mp
    refine det _ (U.sub_mem (R.diag _ _) ha) ?_
    intro p hp
    exact sub_eq_zero.mpr (R.piv _ _ _ hp)
  · intro i j k l ij kl
    exact agree (fun p q ↦ congrFun (congrFun (same i j k l ij kl) p) q) (hg ij) (hg kl)
  · intro x hx pin i p
    let y := ∑ j, w (g j) (x ∘ Z j)
    have hy : y ∈ V := V.sum_mem fun _ _ ↦ R.mem _ _
    have zero (e) (he : e ∈ C) : (x-y) e = 0 := by
      rw [Pi.sub_apply,pin e he]
      simp [y,Finset.sum_apply,fun j ↦ row j (x ∘ Z j) e he]
    have val (a : Fin m) (e) (he : e ∈ B a) : (x-y) e = 0 := by
      by_cases out : ∀ j, e ∉ Set.range (Z j)
      · exact zero _ (.inr ⟨⟨a,he⟩,out⟩)
      push Not at out
      obtain ⟨j,q,rfl⟩ := out
      obtain rfl := index a j q he
      have hq := ((L (g j)).piv q).mp he
      rw [Pi.sub_apply,sub_eq_zero]
      unfold y
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · exact (R.piv (g j) (x ∘ Z j) q hq).symm
      · intro k _ ne
        exact R.off _ _ _ (hg.injective.ne ne) _ he
      · simp
    have all := layersAndPacking_aux_cover L (V.sub_mem hx hy) (fun e he ↦ zero e (.inl he)) m le_rfl
      (fun a _ ↦ val a)
    have hz := all (Z i p) (mono (g i).isLt ((L (g i)).labels p).1)
    rw [Pi.sub_apply,sub_eq_zero] at hz
    exact hz.trans (Finset.sum_apply ..)

end PackingRectangle

section PackingClear

variable {t : ℕ} {V : BinarySpace E} {U : BinarySpace (Fin 7)}
  {C : Set E} {Z : Fin (3*t+1) → Fin 7 → E} {w : Fin (3*t+1) → Bits (Fin 7) → Bits E}

private def layersAndPacking_aux_keep (i : Fin (t+1)) : Fin (3*t+1) := ⟨3*i.val,by omega⟩

private def layersAndPacking_aux_clear (Z : Fin (3*t+1) → Fin 7 → E) (C : Set E) :=
  C ∪ {e | ∃ (j : Fin (3*t+1)) (p : Fin 7), j.val % 3 = 2 ∧ Z j p = e}

omit [Fintype E] in
private theorem layersAndPacking_aux_forward (R : layersAndPacking_aux_rect V U C Z w)
    (x : Bits E) (hx : x ∈ V) (pin : ∀ e ∈ layersAndPacking_aux_clear Z C, x e = 0) (i : Fin (t+1)) :
    x ∘ Z (layersAndPacking_aux_keep i) ∈ U := by
  let j := layersAndPacking_aux_keep i
  have read := R.expand x hx (fun e he ↦ pin e (.inl he))
  suffices x ∘ Z j = w j (x ∘ Z j) ∘ Z j by rw [this]; exact R.diag _ _
  funext p
  change x (Z j p) = _
  rw [read j p]
  by_cases hz : i.val = 0
  · rw [Finset.sum_eq_single j]
    · rfl
    · intro k _ ne
      have lt : j < k := lt_of_le_of_ne (by simp [j,layersAndPacking_aux_keep,hz]) ne.symm
      exact congrFun (R.before k _ j lt) p
    · simp
  let b : Fin (3*t+1) := ⟨3*i.val - 1,by omega⟩
  have zero : x ∘ Z b = 0 :=
    funext fun q ↦ pin _ (.inr ⟨b,q,by simp [b]; omega,rfl⟩)
  have reset : (∑ k, w k (x ∘ Z k) (Z b p)) = 0 :=
    (read b p).symm.trans (congrFun zero p)
  have step (k) : w k (x ∘ Z k) (Z j p) =
      w k (x ∘ Z k) (Z b p) + if k = j then w j (x ∘ Z j) (Z j p) else 0 := by
    rcases lt_trichotomy k j with lt | eq | gt
    · rw [ite_eq_right lt.ne,add_zero]
      by_cases kb : k = b
      · subst k
        rw [zero,R.zero]
        rfl
      have low : k < b := by simp only [j,layersAndPacking_aux_keep,b,Fin.lt_def,Fin.ext_iff] at lt kb ⊢; omega
      exact congrFun (R.same k j k b lt low _) p
    · subst k
      have low : b < j := by simp only [b,j,layersAndPacking_aux_keep,Fin.lt_def]; omega
      have h : w j (x ∘ Z j) (Z b p) = 0 := congrFun (R.before j _ b low) p
      simp [h]
    · have low : b < k := by simp only [j,layersAndPacking_aux_keep,b,Fin.lt_def] at *; omega
      rw [ite_eq_right gt.ne',add_zero]
      exact (congrFun (R.before k _ j gt) p).trans (congrFun (R.before k _ b low) p).symm
  rw [Finset.sum_congr rfl (fun k _ ↦ step k),Finset.sum_add_distrib,reset,zero_add]
  simp

omit [Fintype E] in
private theorem layersAndPacking_aux_single (R : layersAndPacking_aux_rect V U C Z w) (i : Fin (t+1)) (a : Bits (Fin 7))
    (ha : a ∈ U) :
    ∃ x ∈ V, (∀ e ∈ layersAndPacking_aux_clear Z C, x e = 0) ∧
      ∀ j : Fin (t+1), x ∘ Z (layersAndPacking_aux_keep j) = if j = i then a else 0 := by
  let k := layersAndPacking_aux_keep i
  have pick (j : Fin (t+1)) : layersAndPacking_aux_keep j = k ↔ j = i := by
    simp only [k,layersAndPacking_aux_keep,Fin.ext_iff]
    omega
  by_cases last : i.val = t
  · refine ⟨w k a,R.mem _ _,?_,?_⟩
    · rintro e (h|⟨u,p,h,rfl⟩)
      · exact R.pin _ _ _ h
      have lt : u < k := by simp only [k,layersAndPacking_aux_keep,Fin.lt_def]; omega
      exact congrFun (R.before k a u lt) p
    · intro j
      split
      · rename_i eq
        rw [eq]
        exact R.id k a ha
      · rename_i ne
        exact R.before _ _ _ (by simp only [k,layersAndPacking_aux_keep,Fin.lt_def]; omega)
  let b : Fin (3*t+1) := ⟨k.val+1,by simp only [k,layersAndPacking_aux_keep]; omega⟩
  let x := w k a - w b a
  have before (j) (lt : j < k) : x ∘ Z j = 0 := by
    change w k a ∘ Z j - w b a ∘ Z j = 0
    rw [R.before k _ j lt,R.before b _ j (by simp only [b,Fin.lt_def]; omega), sub_zero]
  have after (j) (gt : b < j) : x ∘ Z j = 0 :=
    sub_eq_zero.mpr (R.same k j b j (by simp only [b,Fin.lt_def] at *; omega) gt a)
  refine ⟨x,V.sub_mem (R.mem _ _) (R.mem _ _),?_,?_⟩
  · rintro e (h|⟨u,p,h,rfl⟩)
    · simp [x,R.pin _ _ _ h]
    rcases lt_or_ge u k with lt|ge
    · exact congrFun (before _ lt) p
    · exact congrFun (after u (by simp only [b,k,layersAndPacking_aux_keep,Fin.lt_def,Fin.le_def] at *; omega)) p
  · intro j
    by_cases eq : layersAndPacking_aux_keep j = k
    · rw [ite_eq_left ((pick j).mp eq),eq]
      change w k a ∘ Z k - w b a ∘ Z k = a
      rw [R.id k _ ha,R.before b _ k (by simp [b,Fin.lt_def]),sub_zero]
    · rw [ite_eq_right (mt (pick j).mpr eq)]
      rcases lt_or_gt_of_ne eq with lt|gt
      · exact before _ lt
      · exact after _ (by simp only [b,k,layersAndPacking_aux_keep,Fin.lt_def] at *; omega)

end PackingClear

section PackingMinor

private theorem layersAndPacking_aux_product (U : BinarySpace (Fin 7)) (n : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (W : BinarySpace X) (f : Fin n × Fin 7 ≃ X),
      FanoSum (· = U) W n ∧
      ∀ x, x ∈ W ↔ ∀ i, (fun p ↦ x (f (i,p))) ∈ U := by
  induction n with
  | zero =>
    refine ⟨Empty,inferInstance,⊥,Equiv.equivOfIsEmpty _ _,.zero,?_⟩
    exact fun x ↦ ⟨fun _ i ↦ i.elim0,fun _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩
  | succ n ih =>
    obtain ⟨X,inst,W,f,hf,mem⟩ := ih
    let a : Fin (n+1) × Fin 7 → Fin 7 ⊕ X :=
      fun p ↦ Fin.cases (.inl p.2) (fun i ↦ .inr (f (i,p.2))) p.1
    have bij : Bijective a := by
      constructor
      · rintro ⟨i,p⟩ ⟨j,q⟩ h
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [a,f.injective.eq_iff] at h ⊢ <;> exact h
      · rintro (p|x)
        · exact ⟨(0,p),rfl⟩
        obtain ⟨⟨i,p⟩,rfl⟩ := f.surjective x
        exact ⟨(i.succ,p),rfl⟩
    refine ⟨Fin 7 ⊕ X,inferInstance,directSum U W,Equiv.ofBijective a bij,.cons rfl hf,fun x ↦ ?_⟩
    change (x ∘ Sum.inl ∈ U ∧ x ∘ Sum.inr ∈ W) ↔ _
    rw [mem]
    constructor
    · rintro ⟨u,v⟩ i
      cases i using Fin.cases with
      | zero => exact u
      | succ i => exact v i
    · exact fun h ↦ ⟨h 0,fun i ↦ h i.succ⟩

omit [Fintype E] in
private theorem layersAndPacking_aux_extract {t : ℕ} {V : BinarySpace E} {U : BinarySpace (Fin 7)}
    {C : Set E} {Z : Fin (3*t+1) → Fin 7 → E} {w : Fin (3*t+1) → Bits (Fin 7) → Bits E}
    (R : layersAndPacking_aux_rect V U C Z w) :
    HasFanoPacking V (t+1) (· = U) := by
  obtain ⟨X,inst,W,f,hf,mem⟩ := layersAndPacking_aux_product U (t+1)
  let D := layersAndPacking_aux_clear Z C
  let h := fun a : Fin (t+1) × Fin 7 ↦ Z (layersAndPacking_aux_keep a.1) a.2
  have inj : Injective h := by
    rintro ⟨i,p⟩ ⟨j,q⟩ eq
    obtain ⟨eq₁,eq₂⟩ := R.inj _ _ _ _ eq
    apply Prod.ext _ eq₂
    simp only [layersAndPacking_aux_keep,Fin.ext_iff] at eq₁ ⊢
    omega
  have off (a : Fin (t+1) × Fin 7) : h a ∉ D := by
    rintro (he|⟨j,q,hj,eq⟩)
    · exact R.off _ _ he
    · have e := (R.inj j (layersAndPacking_aux_keep a.1) q a.2 eq).1
      rw [e] at hj
      simp [layersAndPacking_aux_keep] at hj
  let g : X ↪ ↥(Dᶜ) := ⟨fun a ↦ ⟨h (f.symm a),off _⟩,fun _ _ eq ↦
    f.symm.injective (inj (congrArg (Subtype.val : ↥(Dᶜ) → E) eq))⟩
  have eval (x : Bits E) (i p) : x (g (f (i,p))).val = x (Z (layersAndPacking_aux_keep i) p) := by
    change x (h (f.symm (f (i,p)))) = _
    rw [f.symm_apply_apply]
  refine ⟨X,inst,W,⟨D,g,?_⟩,hf⟩
  ext y
  rw [mem]
  constructor
  · rintro ⟨_,⟨x,⟨hx,h₀⟩,rfl⟩,rfl⟩ i
    change (fun p ↦ x (g (f (i,p))).val) ∈ U
    simp only [eval]
    exact layersAndPacking_aux_forward R x hx (fun e he ↦ congrFun (LinearMap.mem_ker.mp h₀)
      ⟨e,fun hn ↦ hn he⟩) i
  · intro hy
    choose x hx pin val using fun i ↦ layersAndPacking_aux_single R i _ (hy i)
    refine ⟨_,⟨∑ i, x i,⟨V.sum_mem fun i _ ↦ hx i,LinearMap.mem_ker.mpr ?_⟩,rfl⟩,?_⟩
    · funext e
      change (∑ i, x i) e.val = 0
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ pin i _ (not_not.mp e.property)
    · funext a
      obtain ⟨⟨i,p⟩,rfl⟩ := f.surjective a
      change (∑ j, x j) (g (f (i,p))).val = _
      rw [eval (∑ j, x j) i p,Finset.sum_apply,Finset.sum_eq_single i]
      · exact congrFun ((val i i).trans (ite_eq_left rfl)) p
      · intro j _ ne
        exact congrFun ((val j i).trans (ite_eq_right ne.symm)) p
      · simp

end PackingMinor

private theorem layersAndPacking_aux_relax {X : Type} {W : BinarySpace X} {t : ℕ} {U : BinarySpace (Fin 7)}
    (kind : U = fano ∨ U = dual fano) (h : FanoSum (· = U) W t) :
    FanoSum (fun A ↦ A = fano ∨ A = dual fano) W t := by
  induction h with
  | zero => exact .zero
  | cons eq _ ih => exact .cons (eq.symm ▸ kind) ih

private theorem layersAndPacking_aux_many (V : BinarySpace E) (t : ℕ)
    (size : 2 * (2^12+1)^(2^12*(3*t)+1) ≤ layers V)
    (tutte : ∀ {X : Type} [Fintype X] (W : BinarySpace X), ¬ Regular W →
      CoordinateMinor W fano ∨ CoordinateMinor W (dual fano)) :
    ∃ U, (U = fano ∨ U = dual fano) ∧ HasFanoPacking V (t+1) (· = U) := by
  let m := (2^12+1)^(2^12*(3*t)+1)
  obtain ⟨k,F,_,hF,_,_,count⟩ := Flag.nonregularity_mem V
  obtain ⟨G,hG,bad⟩ := Flag.chain_of_bad V hF k
  let n := (Flag.bad V F k).card
  have many : 2*m ≤ n := size.trans_eq count.symm
  let blockType := fun b : Bool ↦ if b then fano else dual fano
  have pick (i : Fin n) : ∃ b, CoordinateMinor (Flag.grade V (G i) (G (i.val+1))) (blockType b) := by
    rcases tutte _ (bad i i.isLt) with f|f
    · exact ⟨true,f⟩
    · exact ⟨false,f⟩
  choose b hb using pick
  obtain ⟨c,g,same⟩ := layersAndPacking_aux_select (m := m) Finset.univ b (by simpa using many)
  let U := blockType c
  let a := fun i : ℕ ↦ if h : i < m then (g ⟨i,h⟩).val else n
  have index (i : Fin m) : a i = (g i).val := dite_eq_left i.isLt
  have mono : Monotone a := by
    intro i j le
    unfold a
    split <;> split
    · rename_i hi hj
      exact g.monotone (show (⟨i,hi⟩ : Fin m) ≤ ⟨j,hj⟩ from le)
    · rename_i hi _
      exact (g ⟨i,hi⟩).isLt.le
    · omega
    · exact le_rfl
  let H := G ∘ a
  have chosen (i : Fin m) : layersAndPacking_aux_minor (Flag.grade V (H i) (H (i.val+1))) U := by
    have sub : (g i).val + 1 ≤ a (i.val+1) := by
      unfold a
      split
      · rename_i hi
        exact g.strictMono (show i < (⟨i.val+1,hi⟩ : Fin m) from Nat.lt_succ_self _)
      · exact (g i).isLt
    have h := hb (g i)
    rw [(same i).2] at h
    rw [show H i = G (g i) by rw [show H i = G (a i) from rfl,index]]
    exact layersAndPacking_aux_enlarge (hG sub) (layersAndPacking_aux_read h)
  obtain ⟨P,free,det⟩ := layersAndPacking_aux_info U
  choose B z L using fun i ↦ layersAndPacking_aux_global (chosen i) free det
  obtain ⟨C,Z,w,R⟩ := layersAndPacking_aux_uniform (hG.comp mono) L det (t := t) le_rfl
  exact ⟨U,by cases c <;> simp [U,blockType],layersAndPacking_aux_extract R⟩

section ExcludedMinors

open Replication RankError

variable {m n k : ℕ}

private def layersAndPacking_aux_safe {X : Type} (V : BinarySpace X) :=
  ¬ HasMinor V fano ∧ ¬ HasMinor V (dual fano)

private theorem layersAndPacking_aux_down {X Y : Type} {V : BinarySpace X} {W : BinarySpace Y}
    (h : layersAndPacking_aux_safe V) (mm : HasMinor V W) : layersAndPacking_aux_safe W :=
  ⟨fun q ↦ h.1 (mm.trans q),fun q ↦ h.2 (mm.trans q)⟩

private theorem layersAndPacking_aux_opp {X : Type} [Fintype X] {V : BinarySpace X}
    (h : layersAndPacking_aux_safe V) : layersAndPacking_aux_safe (Binary.dual V) := by
  constructor
  · intro m
    have q := m.dual
    rw [Binary.dual_dual] at q
    exact h.2 q
  · intro m
    change HasMinor (Binary.dual V) (Binary.dual fano) at m
    have q := m.dual
    rw [Binary.dual_dual,Binary.dual_dual] at q
    exact h.1 q

private theorem layersAndPacking_aux_flip {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (safe : layersAndPacking_aux_safe (RankError.graph B)) : layersAndPacking_aux_safe (RankError.graph Bᵀ) := by
  let e := Equiv.sumComm (Fin n) (Fin m)
  have eq : copies (Binary.dual (RankError.graph B)) e = RankError.graph Bᵀ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,hx,rfl⟩
      apply RankError.mem_graph.mpr
      funext i
      have dot := Binary.mem_dual.mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
      change x (.inl i) = ((x ∘ Sum.inr) ᵥ* Bᵀ) i
      simp only [dotProduct,Fintype.sum_sum_type,row_apply,fromCols_apply_inl,
        fromCols_apply_inr,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true] at dot
      simpa [vecMul,dotProduct,mul_comm,CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left dot
    · rw [copies,← (Submodule.equivMapOfInjective _ (Replication.read_injective e.surjective) _).finrank_eq,
        Binary.finrank_dual,finrank_graph,finrank_graph,Fintype.card_sum,Fintype.card_fin,
        Fintype.card_fin]
      omega
  rw [← eq]
  exact layersAndPacking_aux_down (layersAndPacking_aux_opp safe) (Minor.refl.has.relabel e)

private theorem layersAndPacking_aux_cols {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (safe : layersAndPacking_aux_safe (RankError.graph B)) {g : Fin k → Fin n} (hg : Injective g) :
    layersAndPacking_aux_safe (RankError.graph (B.submatrix id g)) := by
  let f := Sum.map (id : Fin m → Fin m) g
  have inj : Injective f := by
    rintro (i|i) (j|j) h <;> simp [f,hg.eq_iff] at h ⊢ <;> exact h
  have eq : copies (RankError.graph B) f = RankError.graph (B.submatrix id g) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact RankError.mem_graph.mpr (funext fun j ↦ congrFun (RankError.mem_graph.mp hy) (g j))
    intro hx
    refine ⟨Sum.elim (x ∘ Sum.inl) ((x ∘ Sum.inl) ᵥ* B),RankError.mem_graph.mpr rfl,?_⟩
    funext j
    cases j with
    | inl => rfl
    | inr j => exact (congrFun (RankError.mem_graph.mp hx) j).symm
  rw [← eq]
  exact layersAndPacking_aux_down safe (Minor.refl.has.read_inj inj)

private abbrev layersAndPacking_aux_mod (A : Matrix (Fin m) (Fin n) ℤ) :=
  A.map (Int.castRingHom (ZMod 2))

private theorem layersAndPacking_aux_eval (A : Matrix (Fin m) (Fin n) ℤ) (r c i j) :
    Polyhedra.pivot A r c i j =
      if i = r then (if j = c then -A r c else A r c * A r j)
      else if j = c then A r c * A i c else A i j - A r c * A i c * A r j := rfl

private theorem layersAndPacking_aux_swap {A : Matrix (Fin m) (Fin n) ℤ}
    (safe : layersAndPacking_aux_safe (RankError.graph (layersAndPacking_aux_mod A))) {r c} (h : |A r c| = 1) :
    layersAndPacking_aux_safe (RankError.graph (layersAndPacking_aux_mod (Polyhedra.pivot A r c))) := by
  let e := Equiv.swap (Sum.inl r : Fin m ⊕ Fin n) (Sum.inr c)
  let B := layersAndPacking_aux_mod A
  let D := (1 : Matrix (Fin m) (Fin m) (ZMod 2)).fromCols B
  have he : (A r c : ZMod 2) = 1 := by
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp h with g|g <;> simp [g,CharTwo.neg_eq]
  have eq : RankError.graph (layersAndPacking_aux_mod (Polyhedra.pivot A r c)) = copies (RankError.graph B) e := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have row (a) : D.row a ∈ RankError.graph B := Submodule.subset_span ⟨a,rfl⟩
      by_cases ir : i = r
      · subst i
        refine ⟨D.row r,row _,?_⟩
        funext j
        change D r (e j) = _
        rcases j with j|j
        · by_cases hj : j = r <;> simp [D,B,e,Equiv.swap_apply_def,layersAndPacking_aux_mod,Matrix.one_apply,hj,he]
        · by_cases hj : j = c <;> simp [D,B,e,Equiv.swap_apply_def,layersAndPacking_aux_mod,layersAndPacking_aux_eval,hj,he,CharTwo.neg_eq]
      · refine ⟨D.row i + B i c • D.row r,(RankError.graph B).add_mem (row _) ((RankError.graph B).smul_mem _ (row _)),?_⟩
        funext j
        change D i (e j) + B i c * D r (e j) = _
        rcases j with j|j
        · by_cases hj : j = r <;>
            simp [D,B,e,Equiv.swap_apply_def,layersAndPacking_aux_mod,Matrix.one_apply,hj,ir,he,CharTwo.add_self_eq_zero]
          grind
        · by_cases hj : j = c <;>
            simp [D,B,e,Equiv.swap_apply_def,layersAndPacking_aux_mod,layersAndPacking_aux_eval,hj,ir,he,
              sub_eq_add_neg,CharTwo.neg_eq]
    · rw [copies,← (Submodule.equivMapOfInjective _ (Replication.read_injective e.surjective) _).finrank_eq,
        finrank_graph,finrank_graph]
  rw [eq]
  exact layersAndPacking_aux_down safe (Minor.refl.has.relabel e)

private def layersAndPacking_aux_pattern : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  !![1,0,1,1; 1,1,0,1; 0,1,1,1]

private theorem layersAndPacking_aux_fano : ¬ layersAndPacking_aux_safe (RankError.graph layersAndPacking_aux_pattern) := by
  let f : Fin 7 → Fin 3 ⊕ Fin 4 := ![.inl 0,.inl 1,.inl 2,.inr 0,.inr 1,.inr 2,.inr 3]
  have inj : Injective f := by
    unfold Function.Injective f
    decide
  intro bad
  apply bad.1
  have eq : copies (RankError.graph layersAndPacking_aux_pattern) f = fano := by
    rw [← range_graphMap]
    ext x
    have key (v : Fin 3 → ZMod 2) :
        graphMap layersAndPacking_aux_pattern v ∘ f =
        ![v 0,v 1,v 2,v 0 + v 1,v 1 + v 2,v 0 + v 2,v 0 + v 1 + v 2] := by
      rw [graphMap_apply]
      funext i
      fin_cases i <;> simp [f,layersAndPacking_aux_pattern,add_assoc] <;> rfl
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      refine ⟨v,Eq.trans ?_ (key v).symm⟩
      funext i; fin_cases i <;> rfl
    · rintro ⟨v,rfl⟩
      refine ⟨_,⟨v,rfl⟩,Eq.trans (key v) ?_⟩
      funext i; fin_cases i <;> rfl
  rw [← eq]
  exact Minor.refl.has.read_inj inj

private theorem layersAndPacking_aux_forbid {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (safe : layersAndPacking_aux_safe (RankError.graph B)) (f : Fin 3 → Fin m) (g : Fin 4 → Fin n)
    (eq : B.submatrix f g = layersAndPacking_aux_pattern) : False := by
  have fi : Injective f := by
    have h : Injective layersAndPacking_aux_pattern.row := by
      intro i j hij
      by_contra ne
      have : ∀ i j, i ≠ j → ∃ p, layersAndPacking_aux_pattern i p ≠ layersAndPacking_aux_pattern j p := by
        intro i j h
        fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩
      obtain ⟨p,hp⟩ := this i j ne
      exact hp (congrFun hij p)
    rw [← eq] at h
    exact fun i j e ↦ h (by ext; simp [e])
  have gi : Injective g := by
    have h : Injective layersAndPacking_aux_pattern.col := by
      intro i j hij
      by_contra ne
      have : ∀ i j, i ≠ j → ∃ p, layersAndPacking_aux_pattern p i ≠ layersAndPacking_aux_pattern p j := by
        intro i j h
        fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
      obtain ⟨p,hp⟩ := this i j ne
      exact hp (congrFun hij p)
    rw [← eq] at h
    exact fun i j e ↦ h (by ext; simp [e])
  apply layersAndPacking_aux_fano
  rw [← eq]
  exact layersAndPacking_aux_cols (layersAndPacking_aux_flip (layersAndPacking_aux_cols (layersAndPacking_aux_flip safe) fi)) gi

private def layersAndPacking_aux_delete (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n) :=
  ∀ {k : ℕ} (g : Fin k → Fin n), (∀ j, g j ≠ x) → TU (A.submatrix id g)

private def layersAndPacking_aux_together (B : Matrix (Fin m) (Fin n) (ZMod 2)) (x y : Fin n) :=
  ∀ P : Fin m → Prop, (∀ j, j ≠ x → j ≠ y → ∀ i k, B i j ≠ 0 → B k j ≠ 0 → (P i ↔ P k)) →
    ∀ i k, B i x ≠ 0 → B k x ≠ 0 → (P i ↔ P k)

private structure layersAndPacking_aux_joint (A : Matrix (Fin m) (Fin n) ℤ) (x y : Fin n) : Prop where
  safe : layersAndPacking_aux_safe (RankError.graph (layersAndPacking_aux_mod A))
  ne : x ≠ y
  left : layersAndPacking_aux_delete A x
  right : layersAndPacking_aux_delete A y
  linked : layersAndPacking_aux_together (layersAndPacking_aux_mod A) x y

variable {A : Matrix (Fin m) (Fin n) ℤ} {x y : Fin n}

private theorem layersAndPacking_aux_small (h : layersAndPacking_aux_joint A x y) (i j) : |A i j| ≤ 1 := by
  have small (a) (ha : layersAndPacking_aux_delete A a) (ne : j ≠ a) : |A i j| ≤ 1 :=
    (Polyhedra.sign_iff_abs_le _).mp ((ha (fun _ : Fin 1 ↦ j) (fun _ ↦ ne)).apply i 0)
  by_cases e : j = x
  · subst j; exact small _ h.right h.ne
  exact small _ h.left e

private theorem layersAndPacking_aux_unit (h : layersAndPacking_aux_joint A x y) {i j} (ne : A i j ≠ 0) :
    |A i j| = 1 := le_antisymm (layersAndPacking_aux_small h i j) (Int.add_one_le_of_lt (abs_pos.mpr ne))

private theorem layersAndPacking_aux_bit (h : layersAndPacking_aux_joint A x y) {i j} (ne : A i j ≠ 0) :
    layersAndPacking_aux_mod A i j = 1 := by
  change (A i j : ZMod 2) = 1
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (layersAndPacking_aux_unit h ne) with e|e <;>
    simp [e,CharTwo.neg_eq]

private theorem layersAndPacking_aux_zero (h : layersAndPacking_aux_joint A x y) (i j) : layersAndPacking_aux_mod A i j = 0 ↔ A i j = 0 := by
  by_cases z : A i j = 0
  · simp [layersAndPacking_aux_mod,z]
  rw [layersAndPacking_aux_bit h z];simp [z]

private theorem layersAndPacking_aux_pivDel (d : layersAndPacking_aux_delete A x) {r c} (p : |A r c| = 1) (cx : c ≠ x) :
    layersAndPacking_aux_delete (Polyhedra.pivot A r c) x := by
  intro k g hg
  let f : Fin (k+1) → Fin n := Fin.cons c g
  have tu := d f (by intro j; cases j using Fin.cases <;> simp [f,cx,hg])
  let k' := fun j ↦ if g j = c then (0 : Fin (k+1)) else Fin.succ j
  have eq : (Polyhedra.pivot A r c).submatrix id g =
      (Polyhedra.pivot (A.submatrix id f) r 0).submatrix id k' := by
    ext i j
    by_cases e : g j = c <;> simp [layersAndPacking_aux_eval,k',f,e]
  rw [eq]
  exact (Polyhedra.tu_pivot tu _ _ (by simpa [f] using p)).submatrix _ _

private theorem layersAndPacking_aux_piv (h : layersAndPacking_aux_joint A x y) {r c}
    (nz : A r c ≠ 0) (cx : c ≠ x) (cy : c ≠ y) : layersAndPacking_aux_joint (Polyhedra.pivot A r c) x y := by
  have p := layersAndPacking_aux_unit h nz
  let D := Polyhedra.pivot A r c
  refine ⟨layersAndPacking_aux_swap h.safe p,h.ne,layersAndPacking_aux_pivDel h.left p cx,layersAndPacking_aux_pivDel h.right p cy,?_⟩
  intro P hp
  have unit : (A r c : ZMod 2) = 1 := layersAndPacking_aux_bit h nz
  have col (i) : layersAndPacking_aux_mod D i c = layersAndPacking_aux_mod A i c := by
    by_cases e : i = r <;> simp [D,layersAndPacking_aux_eval,layersAndPacking_aux_mod,e,unit,CharTwo.neg_eq]
  have row (j) : layersAndPacking_aux_mod D r j = layersAndPacking_aux_mod A r j := by
    by_cases e : j = c <;> simp [D,layersAndPacking_aux_eval,layersAndPacking_aux_mod,e,unit,CharTwo.neg_eq]
  have off (i j) (e : layersAndPacking_aux_mod A i c = 0) : layersAndPacking_aux_mod D i j = layersAndPacking_aux_mod A i j := by
    have ne : i ≠ r := by rintro rfl; exact nz ((layersAndPacking_aux_zero h _ _).mp e)
    by_cases f : j = c <;> simp [D,layersAndPacking_aux_eval,layersAndPacking_aux_mod,ne,f,(layersAndPacking_aux_zero h _ _).mp e]
  have zero (i j) (e : layersAndPacking_aux_mod A r j = 0) : layersAndPacking_aux_mod D i j = layersAndPacking_aux_mod A i j := by
    have ne : j ≠ c := by rintro rfl; exact nz ((layersAndPacking_aux_zero h _ _).mp e)
    by_cases f : i = r <;> simp [D,layersAndPacking_aux_eval,layersAndPacking_aux_mod,ne,f,(layersAndPacking_aux_zero h _ _).mp e]
  have move (i j) (nz' : layersAndPacking_aux_mod A i j ≠ 0 ∨ layersAndPacking_aux_mod D i j ≠ 0) :
      ∃ a, (P i ↔ P a) ∧ layersAndPacking_aux_mod A a j ≠ 0 ∧ layersAndPacking_aux_mod D a j ≠ 0 := by
    by_cases b : layersAndPacking_aux_mod A i c = 0
    · rw [off _ _ b] at nz'
      exact ⟨i,Iff.rfl,nz'.elim id id,by rw [off _ _ b];exact nz'.elim id id⟩
    by_cases a : layersAndPacking_aux_mod A r j = 0
    · rw [zero _ _ a] at nz'
      exact ⟨i,Iff.rfl,nz'.elim id id,by rw [zero _ _ a];exact nz'.elim id id⟩
    exact ⟨r,hp c cx cy i r (by change layersAndPacking_aux_mod D _ _ ≠ _;rw [col];exact b)
      (by change layersAndPacking_aux_mod D _ _ ≠ _;rw [col,layersAndPacking_aux_bit h nz];decide),a,by rw [row];exact a⟩
  have compatible (j) (jx : j ≠ x) (jy : j ≠ y) (i k) (a : layersAndPacking_aux_mod A i j ≠ 0)
      (b : layersAndPacking_aux_mod A k j ≠ 0) : P i ↔ P k := by
    obtain ⟨u,e,_,f⟩ := move i j (.inl a)
    obtain ⟨v,g,_,l⟩ := move k j (.inl b)
    exact e.trans ((hp j jx jy u v f l).trans g.symm)
  intro i k a b
  obtain ⟨u,e,f,_⟩ := move i x (.inr a)
  obtain ⟨v,g,l,_⟩ := move k x (.inr b)
  exact e.trans ((h.linked P compatible u v f l).trans g.symm)

private inductive layersAndPacking_aux_walk (A : Matrix (Fin m) (Fin n) ℤ) (x y : Fin n) (s : Fin m) :
    ℕ → Fin m → Prop
  | nil (t) : layersAndPacking_aux_walk A x y s t s
  | step {t i j c} (cx : c ≠ x) (cy : c ≠ y) (a : A i c ≠ 0) (b : A j c ≠ 0)
      (tail : layersAndPacking_aux_walk A x y s t j) : layersAndPacking_aux_walk A x y s (t+1) i

private theorem layersAndPacking_aux_reach (h : layersAndPacking_aux_joint A x y) {r s} (a : A r x ≠ 0) (b : A s x ≠ 0) :
    ∃ t, layersAndPacking_aux_walk A x y s t r := by
  let P := fun i ↦ ∃ t, layersAndPacking_aux_walk A x y s t i
  have link (c) (cx : c ≠ x) (cy : c ≠ y) (i j) (hi : layersAndPacking_aux_mod A i c ≠ 0)
      (hj : layersAndPacking_aux_mod A j c ≠ 0) : P i ↔ P j := by
    rw [ne_eq,layersAndPacking_aux_zero h] at hi hj
    exact ⟨fun ⟨t,q⟩ ↦ ⟨t+1,.step cx cy hj hi q⟩,fun ⟨t,q⟩ ↦ ⟨t+1,.step cx cy hi hj q⟩⟩
  exact (h.linked P link r s (by rw [layersAndPacking_aux_bit h a];decide)
    (by rw [layersAndPacking_aux_bit h b];decide)).mpr ⟨0,.nil _⟩

private theorem layersAndPacking_aux_longer {r s t} (w : layersAndPacking_aux_walk A x y s t r) : layersAndPacking_aux_walk A x y s (t+1) r := by
  induction w with
  | nil => exact .nil _
  | step a b c d _ ih => exact .step a b c d ih

private theorem layersAndPacking_aux_remain {r s u c t} (nz : A u c ≠ 0)
    (q : layersAndPacking_aux_walk A x y s t r) : layersAndPacking_aux_walk A x y s t u ∨
      layersAndPacking_aux_walk (Polyhedra.pivot A u c) x y s t r := by
  induction q with
  | nil => exact .inr (.nil _)
  | @step t i j d dx dy a b tail ih =>
    by_cases e : A u d = 0
    · have keep (v) (p : A v d ≠ 0) : Polyhedra.pivot A u c v d ≠ 0 := by
        have ne : v ≠ u := by rintro rfl; contradiction
        have ne' : d ≠ c := by rintro rfl; contradiction
        simp [layersAndPacking_aux_eval,ne,ne',e,p]
      rcases ih with w|w
      · exact .inl (layersAndPacking_aux_longer w)
      · exact .inr (.step dx dy (keep _ a) (keep _ b) w)
    exact .inl (.step dx dy e b tail)

private theorem layersAndPacking_aux_cancel (h : layersAndPacking_aux_joint A x y) {r s c} (cx : c ≠ x) (cy : c ≠ y)
    (ac : A r c ≠ 0) (bc : A s c ≠ 0) (j) (a : A r j ≠ 0) (b : A s j ≠ 0) :
    A r c * A s j = A s c * A r j := by
  by_cases e : s = r
  · simp [e]
  by_cases f : j = c
  · simp [f,mul_comm]
  have w := layersAndPacking_aux_small (layersAndPacking_aux_piv h ac cx cy) s j
  simp only [layersAndPacking_aux_eval,e,f,ite_false] at w
  have u := layersAndPacking_aux_unit h ac
  have v := layersAndPacking_aux_unit h bc
  have z := layersAndPacking_aux_unit h a
  have l := layersAndPacking_aux_unit h b
  have pm (q : ℤ) (t : |q| = 1) : q = 1 ∨ q = -1 := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp t
  rcases pm _ u with k|k <;> rcases pm _ v with k'|k' <;>
    rcases pm _ z with k''|k'' <;> rcases pm _ l with k'''|k''' <;> norm_num [k,k',k'',k'''] at w <;> norm_num [k,k',k'',k''']

private structure layersAndPacking_aux_bad (A : Matrix (Fin m) (Fin n) ℤ) (x y : Fin n) (r s : Fin m) : Prop where
  a : A r x ≠ 0
  b : A s x ≠ 0
  c : A r y ≠ 0
  d : A s y ≠ 0
  diff : A r x * A s y ≠ A s x * A r y

variable {r s : Fin m}

private theorem layersAndPacking_aux_adj (h : layersAndPacking_aux_joint A x y) (bad : layersAndPacking_aux_bad A x y r s)
    {c} (cx : c ≠ x) (cy : c ≠ y) (a : A r c ≠ 0) (b : A s c ≠ 0) : False := by
  have ex := layersAndPacking_aux_cancel h cx cy a b _ bad.a bad.b
  have ey := layersAndPacking_aux_cancel h cx cy a b _ bad.c bad.d
  apply bad.diff
  apply mul_left_cancel₀ a
  linear_combination A r x * ey - A r y * ex

private theorem layersAndPacking_aux_still {u c} (bad : layersAndPacking_aux_bad A x y r s)
    (nz : A u c ≠ 0) (cx : c ≠ x) (cy : c ≠ y)
    (a : A r c = 0) (b : A s c = 0) : layersAndPacking_aux_bad (Polyhedra.pivot A u c) x y r s := by
  have ru : r ≠ u := by rintro rfl; contradiction
  have su : s ≠ u := by rintro rfl; contradiction
  constructor <;> simp [layersAndPacking_aux_eval,ru,su,Ne.symm cx,Ne.symm cy,a,b,
    bad.a,bad.b,bad.c,bad.d,bad.diff]

/-- A path of two columns between the offending rows either forces
the same sign ratio or displays all seven nonzero binary columns. -/
private theorem layersAndPacking_aux_two (h : layersAndPacking_aux_joint A x y) (bad : layersAndPacking_aux_bad A x y r s)
    {u a b} (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (ra : A r a ≠ 0) (ua : A u a ≠ 0) (ub : A u b ≠ 0) (sb : A s b ≠ 0) : False := by
  have sa : A s a = 0 := by by_contra z; exact layersAndPacking_aux_adj h bad ax ay ra z
  have rb : A r b = 0 := by by_contra z; exact layersAndPacking_aux_adj h bad bx by' z sb
  have ru : r ≠ u := by rintro rfl; contradiction
  have su : s ≠ u := by rintro rfl; contradiction
  have ab : a ≠ b := by rintro rfl; contradiction
  by_cases ux : A u x = 0
  · by_cases uy : A u y = 0
    · have d : layersAndPacking_aux_bad (Polyhedra.pivot A u a) x y r s := by
        constructor <;> simp [layersAndPacking_aux_eval,ru,su,Ne.symm ax,Ne.symm ay,ux,uy,
          bad.a,bad.b,bad.c,bad.d,bad.diff]
      exact layersAndPacking_aux_adj (layersAndPacking_aux_piv h ua ax ay) d bx by'
        (by simp [layersAndPacking_aux_eval,ru,Ne.symm ab,rb,ua,ra,ub])
        (by simp [layersAndPacking_aux_eval,su,Ne.symm ab,sa,sb])
    apply layersAndPacking_aux_forbid h.safe ![r,u,s] ![a,b,x,y]
    ext i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact layersAndPacking_aux_bit h ra | exact layersAndPacking_aux_bit h ua | exact layersAndPacking_aux_bit h ub | exact layersAndPacking_aux_bit h sb
      | exact layersAndPacking_aux_bit h bad.a | exact layersAndPacking_aux_bit h bad.b | exact layersAndPacking_aux_bit h bad.c
      | exact layersAndPacking_aux_bit h bad.d | exact layersAndPacking_aux_bit h uy
      | exact (layersAndPacking_aux_zero h _ _).mpr ux | exact (layersAndPacking_aux_zero h _ _).mpr sa | exact (layersAndPacking_aux_zero h _ _).mpr rb
  by_cases uy : A u y = 0
  · apply layersAndPacking_aux_forbid h.safe ![r,u,s] ![a,b,y,x]
    ext i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact layersAndPacking_aux_bit h ra | exact layersAndPacking_aux_bit h ua | exact layersAndPacking_aux_bit h ub | exact layersAndPacking_aux_bit h sb
      | exact layersAndPacking_aux_bit h bad.a | exact layersAndPacking_aux_bit h bad.b | exact layersAndPacking_aux_bit h bad.c
      | exact layersAndPacking_aux_bit h bad.d | exact layersAndPacking_aux_bit h ux
      | exact (layersAndPacking_aux_zero h _ _).mpr uy | exact (layersAndPacking_aux_zero h _ _).mpr sa | exact (layersAndPacking_aux_zero h _ _).mpr rb
  apply bad.diff
  have e₁ : A r x * A u y = A u x * A r y := by
    by_contra q
    exact layersAndPacking_aux_adj h (r := r) (s := u) ⟨bad.a,ux,bad.c,uy,q⟩ ax ay ra ua
  have e₂ : A u x * A s y = A s x * A u y := by
    by_contra q
    exact layersAndPacking_aux_adj h (r := u) (s := s) ⟨ux,bad.b,uy,bad.d,q⟩ bx by' ub sb
  apply mul_left_cancel₀ ux
  linear_combination A r x * e₂ + A s x * e₁

private theorem layersAndPacking_aux_shorten (t : ℕ) (h : layersAndPacking_aux_joint A x y)
    (bad : layersAndPacking_aux_bad A x y r s) (q : layersAndPacking_aux_walk A x y s t r) : False := by
  induction t using Nat.strong_induction_on generalizing A r s with
  | ind t ih =>
    cases q with
    | nil =>
      exact bad.diff rfl
    | @step t r u a ax ay ra ua tail =>
      cases tail with
      | nil => exact layersAndPacking_aux_adj h bad ax ay ra ua
      | @step t u v b bx by' ub vb more =>
        by_cases sb : A s b ≠ 0
        · exact layersAndPacking_aux_two h bad ax ay bx by' ra ua ub sb
        simp only [ne_eq,not_not] at sb
        by_cases rb : A r b ≠ 0
        · exact ih (t+1) (by omega) h bad (.step bx by' rb vb more)
        simp only [ne_eq,not_not] at rb
        by_cases va : A v a ≠ 0
        · exact ih (t+1) (by omega) h bad (.step ax ay ra va more)
        simp only [ne_eq,not_not] at va
        have ab : a ≠ b := by rintro rfl; contradiction
        rcases layersAndPacking_aux_remain ub more with shorter | keep
        · exact ih (t+1) (by omega) h bad (.step ax ay ra ua shorter)
        have ru : r ≠ u := by rintro rfl; contradiction
        have vu : v ≠ u := by rintro rfl; contradiction
        exact ih (t+1) (by omega) (layersAndPacking_aux_piv h ub bx by') (layersAndPacking_aux_still bad ub bx by' rb sb)
          (.step ax ay (by simp [layersAndPacking_aux_eval,ru,ab,rb,ra])
            (by simp [layersAndPacking_aux_eval,vu,ab,va,ub,vb,ua]) keep)

private theorem layersAndPacking_aux_clean (h : layersAndPacking_aux_joint A x y) (i j) :
    |A i x * A j y - A i y * A j x| ≤ 1 := by
  have small (r s p q) : |A r p * A s q| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (layersAndPacking_aux_small h _ _) (layersAndPacking_aux_small h _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  by_cases a : A i x = 0
  · simpa [a] using small i j y x
  by_cases b : A j x = 0
  · simpa [b] using small i j x y
  by_cases c : A i y = 0
  · simpa [c] using small i j x y
  by_cases d : A j y = 0
  · simpa [d] using small i j y x
  obtain ⟨t,q⟩ := layersAndPacking_aux_reach h a b
  have e : A i x * A j y = A j x * A i y := by
    by_contra ne
    exact layersAndPacking_aux_shorten t h ⟨a,b,c,d,ne⟩ q
  rw [e,mul_comm (A i y),sub_self,abs_zero]
  decide

private theorem layersAndPacking_aux_eliminate (f : Fin (k+1) → Fin m) (g : Fin (k+1) → Fin n)
    (hf : Injective f) (hg : Injective g) (i j : Fin (k+1)) (p : |A (f i) (g j)| = 1) :
    ∃ (a : Fin k → Fin m) (b : Fin k → Fin n), Injective a ∧ Injective b ∧
      |(A.submatrix f g).det| =
      |((Polyhedra.pivot A (f i) (g j)).submatrix a b).det| := by
  let e (u : Fin (k+1)) : Fin 1 ⊕ Fin k ≃ Fin (k+1) :=
    (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (Equiv.swap (Fin.last k) u))
  have first (u) (v : Fin 1) : e u (.inl v) = u := by
    rw [Subsingleton.elim v 0]
    change Equiv.swap (Fin.last k) u (Fin.last k) = u
    simp
  let a := f ∘ e i ∘ Sum.inr
  let b := g ∘ e j ∘ Sum.inr
  refine ⟨a,b,hf.comp ((e i).injective.comp Sum.inr_injective),
    hg.comp ((e j).injective.comp Sum.inr_injective),?_⟩
  let H : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ ↦ A (f i) (g j)
  let B : Matrix (Fin 1) (Fin k) ℤ := fun _ v ↦ A (f i) (b v)
  let C : Matrix (Fin k) (Fin 1) ℤ := fun u _ ↦ A (a u) (g j)
  let D := A.submatrix a b
  have block : (A.submatrix f g).submatrix (e i) (e j) = fromBlocks H B C D := by
    ext (u|u) (v|v) <;> simp [first,H,B,C,D,a,b] <;> rfl
  have pm := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp p
  have hu : IsUnit H.det := by rw [det_fin_one,Int.isUnit_iff];exact pm
  let := H.invertibleOfIsUnitDet hu
  have inv : H⁻¹ = H := by
    apply inv_eq_left_inv
    ext u v
    rw [Matrix.mul_apply,Matrix.one_apply]
    rcases pm with l|l <;> simp [H,l,Subsingleton.elim u v]
  have schur : D - C * H * B = (Polyhedra.pivot A (f i) (g j)).submatrix a b := by
    ext u v
    have ne : a u ≠ f i := fun q ↦ Sum.inr_ne_inl
      ((e i).injective ((hf q).trans (first i 0).symm))
    have ne' : b v ≠ g j := fun q ↦ Sum.inr_ne_inl
      ((e j).injective ((hg q).trans (first j 0).symm))
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_one,submatrix_apply,
      layersAndPacking_aux_eval,ne,ne',ite_false]
    dsimp only [D,H,B,C,submatrix_apply]
    ring
  have hd : |H.det| = 1 := by rw [det_fin_one];exact p
  rw [← abs_det_submatrix_equiv_equiv (e i) (e j),block,det_fromBlocks₁₁,
    invOf_eq_nonsing_inv,inv,schur,abs_mul,hd,one_mul]

private theorem layersAndPacking_aux_det (h : layersAndPacking_aux_joint A x y) (k)
    (f : Fin k → Fin m) (g : Fin k → Fin n) (hf : Injective f) (hg : Injective g) :
    |(A.submatrix f g).det| ≤ 1 := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    by_cases c : ∃ j, g j ≠ x ∧ g j ≠ y
    · obtain ⟨j,jx,jy⟩ := c
      by_cases z : ∀ i, A (f i) (g j) = 0
      · rw [det_eq_zero_of_column_eq_zero j z,abs_zero];decide
      push Not at z
      obtain ⟨i,ne⟩ := z
      obtain ⟨a,b,ha,hb,e⟩ := layersAndPacking_aux_eliminate f g hf hg i j (layersAndPacking_aux_unit h ne)
      rw [e]
      exact ih (layersAndPacking_aux_piv h ne jx jy) a b ha hb
    have all (j) : g j = x ∨ g j = y := or_iff_not_imp_left.mpr
      fun a ↦ Classical.byContradiction fun b ↦ c ⟨j,a,b⟩
    cases k with
    | zero => rw [det_fin_one]; exact layersAndPacking_aux_small h _ _
    | succ k =>
      have order : (g 0 = x ∧ g 1 = y) ∨ (g 0 = y ∧ g 1 = x) := by
        have ne : g 0 ≠ g 1 := hg.ne (by simp)
        rcases all 0 with e|e <;> rcases all 1 with w|w <;> grind
      cases k with
      | zero =>
        rw [det_fin_two]
        simp only [submatrix_apply]
        rcases order with ⟨a,b⟩|⟨a,b⟩
        · rw [a,b];exact layersAndPacking_aux_clean h _ _
        rw [a,b,abs_sub_comm];exact layersAndPacking_aux_clean h _ _
      | succ k =>
        let z : Fin (k+1+1+1) := ⟨2,by omega⟩
        have u : g z ≠ g 0 := hg.ne (by intro e; have := congrArg Fin.val e; simp [z] at this)
        have v : g z ≠ g 1 := hg.ne (by intro e; have := congrArg Fin.val e; simp [z] at this)
        have := all z
        grind

private def layersAndPacking_aux_liftable (B : Matrix (Fin m) (Fin n) (ZMod 2)) :=
  ∃ A : Matrix (Fin m) (Fin n) ℤ, TU A ∧ layersAndPacking_aux_mod A = B

private def layersAndPacking_aux_partial (B : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n) :=
  ∃ A : Matrix (Fin m) (Fin n) ℤ, layersAndPacking_aux_delete A x ∧ ∀ i j, j ≠ x → layersAndPacking_aux_mod A i j = B i j

private theorem layersAndPacking_aux_partialOf {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (safe : layersAndPacking_aux_safe (RankError.graph B))
    (ind : ∀ {k} (M : Matrix (Fin m) (Fin k) (ZMod 2)), k < n →
      layersAndPacking_aux_safe (RankError.graph M) → layersAndPacking_aux_liftable M) (a : Fin n) : layersAndPacking_aux_partial B a := by
  let E := {j : Fin n // j ≠ a}
  let e := (Fintype.equivFin E).symm
  let g := Subtype.val ∘ e
  have lt : Fintype.card E < n := by
    have q := Fintype.card_subtype_lt (p := fun j ↦ j ≠ a) (x := a) (by simp)
    rw [Fintype.card_fin] at q
    exact q
  obtain ⟨A,tu,eq⟩ := ind _ lt (layersAndPacking_aux_cols safe (g := g) (Subtype.val_injective.comp e.injective))
  let M : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j ↦
    if h : j ≠ a then A i (e.symm ⟨j,h⟩) else 0
  refine ⟨M,?_,?_⟩
  · intro k f hf
    have sub : M.submatrix id f = A.submatrix id (fun j ↦ e.symm ⟨f j,hf j⟩) := by
      ext i j
      simp [M,hf]
    rw [sub]
    exact tu.submatrix _ _
  · intro i j hj
    have v := congrArg (fun D ↦ D i (e.symm ⟨j,hj⟩)) eq
    simpa [M,layersAndPacking_aux_mod,hj,g] using v

private theorem layersAndPacking_aux_partialZero {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (d : layersAndPacking_aux_delete A x) (eq : ∀ i j, j ≠ x → layersAndPacking_aux_mod A i j = B i j)
    (i j) (hj : j ≠ x) : A i j = 0 ↔ B i j = 0 := by
  rw [← eq i j hj]
  have t := (d (fun _ : Fin 1 ↦ j) fun _ ↦ hj).apply i 0
  change A i j ∈ Set.range SignType.cast at t
  obtain ⟨a,h⟩ := t
  change A i j = 0 ↔ (A i j : ZMod 2) = 0
  rw [← h]
  cases a <;> decide

/-- Align the two signings on their common columns by uniqueness of TU
signing. A bad minor must use both distinguished columns. -/
private theorem layersAndPacking_aux_combine {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (safe : layersAndPacking_aux_safe (RankError.graph B)) (ne : x ≠ y) (link : layersAndPacking_aux_together B x y)
    (px : layersAndPacking_aux_partial B x) (py : layersAndPacking_aux_partial B y) : layersAndPacking_aux_liftable B := by
  obtain ⟨L,dl,el⟩ := px
  obtain ⟨R,dr,er⟩ := py
  let E := {j : Fin n // j ≠ x ∧ j ≠ y}
  let e := (Fintype.equivFin E).symm
  let g := Subtype.val ∘ e
  obtain ⟨s,t,sign⟩ := Polyhedra.uniqueSigning _ _ _ _
    (dr g (fun i ↦ (e i).property.2)) (dl g (fun i ↦ (e i).property.1))
    (fun i j ↦ (layersAndPacking_aux_partialZero dr er i _ (e j).property.2).trans
      (layersAndPacking_aux_partialZero dl el i _ (e j).property.1).symm)
  let u (j : Fin n) := if h : j ≠ x ∧ j ≠ y then t (e.symm ⟨j,h⟩) else 1
  let A : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j ↦
    if j = x then (s i : ℤ) * R i j * (u j : ℤ) else L i j
  have reduce : layersAndPacking_aux_mod A = B := by
    ext i j
    by_cases h : j = x
    · subst j
      have v : (R i x : ZMod 2) = B i x := er i _ ne
      rcases Int.isUnit_iff.mp (s i).isUnit with z|z <;>
        simp [layersAndPacking_aux_mod,A,u,z,v,CharTwo.neg_eq]
    · simpa [layersAndPacking_aux_mod,A,h] using el i _ h
  have l : layersAndPacking_aux_delete A x := by
    intro k f hf
    have h : A.submatrix id f = L.submatrix id f := by ext; simp [A,hf]
    rw [h]
    exact dl f hf
  have r : layersAndPacking_aux_delete A y := by
    intro k f hf
    have h : A.submatrix id f = Matrix.of fun i j ↦
        (s i : ℤ) * (R.submatrix id f) i j * (u (f j) : ℤ) := by
      ext i j
      by_cases w : f j = x
      · simp [A,w]
      · have v := sign i (e.symm ⟨f j,w,hf j⟩)
        simpa [A,w,u,hf,g] using v
    rw [h]
    exact Polyhedra.tu_signs (dr _ hf) s (u ∘ f)
  have joint : layersAndPacking_aux_joint A x y := ⟨by rwa [reduce],ne,l,r,by rwa [reduce]⟩
  exact ⟨A,fun k f g hf hg ↦ (Polyhedra.sign_iff_abs_le _).mpr (layersAndPacking_aux_det joint k f g hf hg),reduce⟩

private def layersAndPacking_aux_pair {X : Type} (R : X → X → Prop) (a b : X) :=
  ∀ P : X → Prop, (∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → R i j → (P i ↔ P j)) →
    ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → R i a → R j a → (P i ↔ P j)

/-- Grow a connected set with three distinct neighbours. At maximality
every neighbour of a selected vertex is in the set or on its boundary. -/
private theorem layersAndPacking_aux_leaves {X : Type} [Fintype X] (R : X → X → Prop)
    (sym : ∀ i j, R i j → R j i) (o : X) (v : Fin 3 → X)
    (inj : Injective v) (adj : ∀ i, R o (v i)) (out : ∀ i, v i ≠ o) :
    ∃ u : Fin 3 → X, Injective u ∧ ∀ i j, layersAndPacking_aux_pair R (u i) (u j) := by
  let connected := fun S : Set X ↦ ∀ P : X → Prop,
    (∀ i ∈ S, ∀ j ∈ S, R i j → (P i ↔ P j)) → ∀ i ∈ S, ∀ j ∈ S, P i ↔ P j
  let edge := fun (S : Set X) (w : X) ↦ w ∉ S ∧ ∃ z ∈ S, R z w
  let good := {S | connected S ∧ ∃ w : Fin 3 → X, Injective w ∧ ∀ i, edge S (w i)}
  have init : ({o} : Set X) ∈ good := by
    refine ⟨?_,v,inj,fun i ↦ ⟨out i,o,rfl,adj i⟩⟩
    rintro P _ i rfl j rfl
    exact Iff.rfl
  obtain ⟨S,⟨conn,u,hu,side⟩,maxi⟩ := Set.Finite.exists_maximalFor (f := id)
    (s := good) (Set.toFinite _) ⟨_,init⟩
  have cover (i) (w : X) (hw : R w (u i)) (ne : w ≠ u i) : w ∈ S ∨ ∃ z ∈ S, R z w := by
    by_cases a : w ∈ S
    · exact .inl a
    by_cases b : w ∈ Set.range u
    · obtain ⟨k,rfl⟩ := b
      exact .inr (side k).2
    exfalso
    have join : connected (insert (u i) S) := by
      intro P hp
      obtain ⟨z,hz,he⟩ := (side i).2
      have same (t) (ht : t ∈ insert (u i) S) : P z ↔ P t := by
        rcases ht with rfl|ht
        · exact hp _ (.inr hz) _ (.inl rfl) he
        · exact conn P (fun _ ha _ hb ↦ hp _ (.inr ha) _ (.inr hb)) _ hz _ ht
      exact fun p hp q hq ↦ (same p hp).symm.trans (same q hq)
    have more : insert (u i) S ∈ good := by
      refine ⟨join,Function.update u i w,?_,?_⟩
      · intro p q eq
        by_cases p' : p = i <;> by_cases q' : q = i
        · exact p'.trans q'.symm
        · simp [p',q'] at eq
          exact (b ⟨q,eq.symm⟩).elim
        · simp [p',q'] at eq
          exact (b ⟨p,eq⟩).elim
        exact hu (by simpa [p',q'] using eq)
      intro k
      by_cases h : k = i
      · subst k
        rw [Function.update_self]
        exact ⟨by simp [a,ne],_,.inl rfl,sym _ _ hw⟩
      rw [Function.update_of_ne h]
      obtain ⟨off,z,hz,e⟩ := side k
      exact ⟨by simp [off,hu.ne h],z,.inr hz,e⟩
    exact (side i).1 (maxi more (Set.subset_insert _ _) (Set.mem_insert _ _))
  refine ⟨u,hu,?_⟩
  intro i j P hp a b ai aj bi bj ra rb
  have diff (w) (hw : w ∈ S) (k) : w ≠ u k := fun eq ↦ (side k).1 (eq ▸ hw)
  have core := conn P (fun c hc d hd ↦ hp c d (diff _ hc _) (diff _ hc _)
    (diff _ hd _) (diff _ hd _))
  have touch (w) (wi : w ≠ u i) (wj : w ≠ u j) (rw' : R w (u i)) :
      ∃ z ∈ S, P z ↔ P w := by
    rcases cover i w rw' wi with h|⟨z,hz,e⟩
    · exact ⟨w,h,Iff.rfl⟩
    exact ⟨z,hz,hp _ _ (diff _ hz _) (diff _ hz _) wi wj e⟩
  obtain ⟨p,hp',ep⟩ := touch _ ai aj ra
  obtain ⟨q,hq,eq⟩ := touch _ bi bj rb
  exact ep.symm.trans ((core p hp' q hq).trans eq)

private def layersAndPacking_aux_inc (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Fin m ⊕ Fin n → Fin m ⊕ Fin n → Prop
  | .inl i,.inr j | .inr j,.inl i => B i j ≠ 0
  | _,_ => False

private theorem layersAndPacking_aux_link {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : layersAndPacking_aux_pair (layersAndPacking_aux_inc B) (.inr x) (.inr y)) : layersAndPacking_aux_together B x y := by
  intro P hp a b ha hb
  let Q := Sum.elim P (fun j ↦ ∃ i, B i j ≠ 0 ∧ P i)
  have across (i j) (jx : j ≠ x) (jy : j ≠ y) (q : B i j ≠ 0) :
      Q (.inl i) ↔ Q (.inr j) :=
    ⟨fun e ↦ ⟨i,q,e⟩,fun ⟨k,hk,pk⟩ ↦ (hp j jx jy i k q hk).mpr pk⟩
  have ok : ∀ i j, i ≠ Sum.inr x → i ≠ Sum.inr y → j ≠ Sum.inr x → j ≠ Sum.inr y →
      layersAndPacking_aux_inc B i j → (Q i ↔ Q j) := by
    rintro (i|i) (j|j) ix iy jx jy e
    · exact False.elim e
    · exact across _ _ (fun w ↦ jx (congrArg Sum.inr w)) (fun w ↦ jy (congrArg Sum.inr w)) e
    · exact (across _ _ (fun w ↦ ix (congrArg Sum.inr w)) (fun w ↦ iy (congrArg Sum.inr w)) e).symm
    · exact False.elim e
  exact h Q ok (.inl a) (.inl b) (by simp) (by simp) (by simp) (by simp) ha hb

private theorem layersAndPacking_aux_left {B : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : layersAndPacking_aux_pair (layersAndPacking_aux_inc B) (.inl r) (.inl s)) : layersAndPacking_aux_together Bᵀ r s := by
  apply layersAndPacking_aux_link
  intro P hp i j ir is' jr js a b
  have eq (u v) : layersAndPacking_aux_inc B u v ↔ layersAndPacking_aux_inc Bᵀ u.swap v.swap := by
    cases u <;> cases v <;> rfl
  have ok : ∀ u v, u ≠ Sum.inl r → u ≠ Sum.inl s → v ≠ Sum.inl r → v ≠ Sum.inl s →
      layersAndPacking_aux_inc B u v → (P u.swap ↔ P v.swap) := by
    intro u v ur us vr vs e
    apply hp _ _ _ _ _ _ ((eq _ _).mp e) <;> intro w <;>
      have := congrArg Sum.swap w <;> simp at this <;> contradiction
  have w := h (P ∘ Sum.swap) ok i.swap j.swap (fun q ↦ ir (by simpa using congrArg Sum.swap q)) (fun q ↦ is' (by simpa using congrArg Sum.swap q))
    (fun q ↦ jr (by simpa using congrArg Sum.swap q)) (fun q ↦ js (by simpa using congrArg Sum.swap q)) ((eq _ _).mpr (by simpa using a))
    ((eq _ _).mpr (by simpa using b))
  simpa using w

private def layersAndPacking_aux_dense (B : Matrix (Fin m) (Fin n) (ZMod 2)) :=
  ∃ j a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ B a j ≠ 0 ∧ B b j ≠ 0 ∧ B c j ≠ 0

private theorem layersAndPacking_aux_find {B : Matrix (Fin m) (Fin n) (ZMod 2)} (dense : layersAndPacking_aux_dense B) :
    (∃ x y, x ≠ y ∧ layersAndPacking_aux_together B x y) ∨ ∃ r s, r ≠ s ∧ layersAndPacking_aux_together Bᵀ r s := by
  obtain ⟨j,a,b,c,ab,ac,bc,ha,hb,hc⟩ := dense
  let v : Fin 3 → Fin m ⊕ Fin n := ![.inl a,.inl b,.inl c]
  have iv : Injective v := by
    intro p q eq
    fin_cases p <;> fin_cases q <;> simp [v,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc] at eq ⊢
  obtain ⟨u,hu,pair⟩ := layersAndPacking_aux_leaves (layersAndPacking_aux_inc B)
    (by rintro (i|i) (k|k) e <;> exact e) (.inr j) v iv
    (by intro i; fin_cases i <;> first | exact ha | exact hb | exact hc)
    (by intro i;fin_cases i <;> simp [v])
  obtain ⟨p,q,ne,eq⟩ : ∃ p q, p ≠ q ∧ (u p).isLeft = (u q).isLeft := by
    by_contra! neq
    have inj : Injective (fun i ↦ (u i).isLeft) := fun i k h ↦
      Classical.byContradiction fun w ↦ neq i k w h
    have := Fintype.card_le_of_injective _ inj
    simp at this
  have h := pair p q
  have diff := hu.ne ne
  cases e : u p <;> cases f : u q <;> rw [e,f] at eq h diff <;> simp at eq diff
  · exact .inr ⟨_,_,diff,layersAndPacking_aux_left h⟩
  · exact .inl ⟨_,_,diff,layersAndPacking_aux_link h⟩

private theorem layersAndPacking_aux_sparse {B : Matrix (Fin m) (Fin n) (ZMod 2)} (sparse : ¬ layersAndPacking_aux_dense B) :
    layersAndPacking_aux_liftable B := by
  have one (z : ZMod 2) (h : z ≠ 0) : z = 1 := by fin_cases z <;> first | rfl | exact (h rfl).elim
  have col (j) : ∃ v : Fin m → ℤ, (∀ i, (v i : ZMod 2) = B i j) ∧
      ∀ S : Finset (Fin m), Polyhedra.Ternary (∑ i ∈ S, v i) := by
    by_cases z : ∀ i, B i j = 0
    · exact ⟨0,by simp [z],by simp [Polyhedra.Ternary]⟩
    push Not at z
    obtain ⟨a,ha⟩ := z
    by_cases f : ∀ i, i ≠ a → B i j = 0
    · refine ⟨fun i ↦ if i = a then 1 else 0,?_,?_⟩
      · intro i; by_cases h : i = a
        · subst i; simp [one _ ha]
        simp [h,f i h]
      intro S
      simp [Polyhedra.Ternary]
      tauto
    push Not at f
    obtain ⟨b,ba,hb⟩ := f
    refine ⟨fun i ↦ (if i = a then 1 else 0) - (if i = b then 1 else 0),?_,?_⟩
    · intro i
      by_cases e : i = a
      · subst i; simp [Ne.symm ba,one _ ha]
      by_cases d : i = b
      · subst i; simp [ba,one _ hb,CharTwo.neg_eq]
      have zero : B i j = 0 := by
        by_contra h
        exact sparse ⟨j,i,b,a,d,e,ba,h,hb,ha⟩
      simp [zero,e,d]
    intro S
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Polyhedra.Ternary]
    split <;> split <;> simp
  choose v hv small using col
  refine ⟨Matrix.of fun i j ↦ v j i,(Polyhedra.ghouilaHouri _ _ _).2.mpr ?_,?_⟩
  · intro S
    exact ⟨S,Finset.Subset.refl _,fun j ↦ by simpa using small j S⟩
  · ext i j;exact hv j i

/-- Induct on the number of elements of the displayed binary matroid.
With no column of weight three or more we have an incidence signing.
Otherwise use two leaves on one side of the incidence graph. -/
private theorem layersAndPacking_aux_sign (N : ℕ) {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) (size : m + n = N)
    (safe : layersAndPacking_aux_safe (RankError.graph B)) : layersAndPacking_aux_liftable B := by
  induction N using Nat.strong_induction_on generalizing m n with
  | ind N ih =>
    by_cases dense : layersAndPacking_aux_dense B
    · have make {r s : ℕ} {M : Matrix (Fin r) (Fin s) (ZMod 2)} (sz : r+s = N)
          (good : layersAndPacking_aux_safe (RankError.graph M)) (pair : ∃ x y, x ≠ y ∧ layersAndPacking_aux_together M x y) :
          layersAndPacking_aux_liftable M := by
        obtain ⟨x,y,ne,h⟩ := pair
        have part := layersAndPacking_aux_partialOf good (fun {k} D hk ↦ ih (r+k) (by omega) D rfl)
        exact layersAndPacking_aux_combine good ne h (part x) (part y)
      rcases layersAndPacking_aux_find dense with p|p
      · exact make size safe p
      obtain ⟨A,tu,e⟩ := make (by omega) (layersAndPacking_aux_flip safe) p
      exact ⟨Aᵀ,tu.transpose,congrArg Matrix.transpose e⟩
    exact layersAndPacking_aux_sparse dense

private theorem layersAndPacking_aux_tutte {X : Type} [Fintype X] (W : BinarySpace X) (bad : ¬ Regular W) :
    CoordinateMinor W fano ∨ CoordinateMinor W (dual fano) := by
  by_contra! h
  have safe : layersAndPacking_aux_safe W := ⟨mt (coordinateMinor_iff_hasMinor _ _).mpr h.1,mt (coordinateMinor_iff_hasMinor _ _).mpr h.2⟩
  obtain ⟨m,n,e,B,eq⟩ := RankError.reindex W
  have sg := layersAndPacking_aux_down safe (Minor.refl.has.relabel e)
  rw [eq] at sg
  obtain ⟨A,tu,rfl⟩ := layersAndPacking_aux_sign _ B rfl sg
  have reg := Replication.regular e.symm (RankError.regular_graph tu)
  rw [show RankError.graph (layersAndPacking_aux_mod A) = copies W e from eq.symm,
    copies_leftInverse W e.apply_symm_apply] at reg
  exact bad reg

end ExcludedMinors

/-- Theorem 5.11 (Layers and packing). Packing is at most the layer number.
At or above the given threshold, one can require t identical Fano or dual Fano blocks. -/
theorem layersAndPacking (V : BinarySpace E) :
    pack V ≤ layers V ∧ ∀ t : ℕ, 1 ≤ t →
      2 * (2 ^ 12 + 1) ^ (2 ^ 12 * (3 * t - 3) + 1) ≤ layers V →
        t ≤ pack V ∧ ∃ U, (U = fano ∨ U = dual fano) ∧ HasFanoPacking V t (· = U) := by
  have bound (m : ℕ) (hm : HasFanoPacking V m (fun U ↦ U = fano ∨ U = dual fano)) :
      m ≤ layers V := by
    obtain ⟨X, _, W, minor, blocks⟩ := hm
    have bad := fano_sum_nonregular blocks (by
      rintro _ (rfl | rfl)
      · exact fano_not_regular
      · exact fun reg ↦ fano_not_regular (Binary.regular_dual_iff.mp reg))
    exact (layersAndPacking_aux_sum W bad).trans
      ((basicProperties V V V ∅).2.2.2.2.2.1 W minor)
  refine ⟨csSup_le' (fun m hm ↦ bound m hm),?_⟩
  rintro (_|t) pos size
  · omega
  rw [show 3*(t+1)-3 = 3*t by omega] at size
  obtain ⟨U,kind,X,inst,W,minor,sum⟩ := layersAndPacking_aux_many V t size layersAndPacking_aux_tutte
  refine ⟨?_,U,kind,X,inst,W,minor,sum⟩
  apply le_csSup (s := {m | HasFanoPacking V m (fun U ↦ U = fano ∨ U = dual fano)})
    ⟨layers V,fun m hm ↦ bound m hm⟩
  exact ⟨X,inst,W,minor,layersAndPacking_aux_relax kind sum⟩

end GroupOptimization.DeltaModularIP
end
