import GroupOptimization.DeltaModularIP.Shared.Interior.Color
import GroupOptimization.DeltaModularIP.Shared.Mosaic.Independent

/-! # Incident edges and the values of vertex potentials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d b : ℕ}
    {v w : Vertex n} {a z : Edge n → V} {i j : Fin n} {e : Edge n}

theorem ends_ne (e : Edge n) : left e ≠ right e := by
  cases e <;> simp [left,right,Fin.castSucc_lt_succ.ne]

theorem value (u : Bits (Vertex n)) (e : Edge n) :
    difference n u e = u (left e) + u (right e) := by
  have eq : ∀ x y : ZMod 2, x - y = x + y := by decide
  cases e <;> exact eq _ _

theorem single_value (v : Vertex n) (e : Edge n) :
    difference n (Pi.single v 1) e ≠ 0 ↔ hits v e := by
  rw [value,hits]
  have ne := ends_ne e
  by_cases l : left e = v
  · subst v
    simp [ne.symm]
  by_cases r : right e = v <;> simp [l,r]

theorem touch (h : deep v) : ∃ e, hits v e := by
  obtain ⟨_,b,_,_⟩ := h
  exact ⟨.inl (⟨v.1.val,by omega⟩,v.2),.inl rfl⟩

theorem miss (h : deep v) : ∃ e, ¬ hits v e := by
  obtain ⟨a,b,_,_⟩ := h
  refine ⟨.inl (⟨0,by omega⟩,0),?_⟩
  rintro (l|r)
  · have : 0 = v.1.val := congrArg (fun u : Vertex n ↦ u.1.val) l
    omega
  have : 1 = v.1.val := congrArg (fun u : Vertex n ↦ u.1.val) r
  omega

theorem ends_unique (h : deep v) (same : ∀ e, hits v e → hits w e) : v = w := by
  obtain ⟨_,b,_,d⟩ := h
  have fst : v.1 = w.1 := by
    rcases same (.inr (v.1,⟨v.2.val,by omega⟩)) (.inl rfl) with h|h <;> (have hh := congrArg Prod.fst h; exact hh)
  have snd : v.2 = w.2 := by
    rcases same (.inl (⟨v.1.val,by omega⟩,v.2)) (.inl rfl) with h|h <;> (have hh := congrArg Prod.snd h; exact hh)
  exact Prod.ext fst snd

theorem no_loops (eq : LinearMap.range (Clique.cuts a z) = gradient n) (e : Edge n) :
    a e ≠ z e := by
  intro loop
  have live := Mosaic.live_gradient n
  rw [← eq] at live
  obtain ⟨_,⟨u,rfl⟩,nz⟩ := live e
  apply nz
  change u (a e) + u (z e) = 0
  rw [loop,CharTwo.add_self_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # Carrying a thin subgraph through a grid drawing -/

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Grid Binary Function Relations Replication

theorem thinInside :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E I V : Type} [Fintype I] (a z : E → V) (m : ℕ) (X : Space I),
      Draws a z m → Flexible X m → Embedded a z X := by
  rintro E I V _ a z m X ⟨l,t,il,it,edges⟩ ⟨f,hf,thin,rfl⟩
  let r : V → Vertex m := extend t id (fun _ ↦ (0,0))
  have back (u : Vertex m) : r (t u) = u := it.extend_apply id _ u
  refine ⟨l ∘ f,il.comp hf,⟨?_,?_⟩,?_⟩
  · intro i
    change a (l (f i)) ≠ z (l (f i))
    have ne := it.ne (ends_ne (f i))
    rcases edges (f i) with ⟨ha,hz⟩ | ⟨ha,hz⟩
    · rw [ha,hz]
      exact ne
    rw [ha,hz]
    exact ne.symm
  · intro v
    apply le_trans _ (thin.2 (r v))
    refine Set.ncard_le_ncard ?_
    intro i
    change a (l (f i)) = v ∨ z (l (f i)) = v →
      left (f i) = r v ∨ right (f i) = r v
    rcases edges (f i) with ⟨ha,hz⟩ | ⟨ha,hz⟩ <;> rw [ha,hz]
    · exact Or.imp (fun h ↦ (back _).symm.trans (congrArg r h))
        (fun h ↦ (back _).symm.trans (congrArg r h))
    exact fun h ↦ h.symm.imp (fun h ↦ (back _).symm.trans (congrArg r h))
      (fun h ↦ (back _).symm.trans (congrArg r h))
  have read_eq (u : Bits V) :
      Clique.cuts (a ∘ (l ∘ f)) (z ∘ (l ∘ f)) u =
        read (ZMod 2) f (difference m (u ∘ t)) := by
    funext i
    change u (a (l (f i))) + u (z (l (f i))) = difference m (u ∘ t) (f i)
    rw [value]
    rcases edges (f i) with ⟨ha,hz⟩ | ⟨ha,hz⟩
    · rw [ha,hz]
      rfl
    rw [ha,hz,add_comm]
    rfl
  ext x
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    have eq : (u ∘ r) ∘ t = u := funext fun v ↦ congrArg u (back v)
    exact ⟨u ∘ r,by rw [read_eq,eq]⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,⟨u ∘ t,rfl⟩,(read_eq u).symm⟩

end GroupOptimization.DeltaModularIP.Shared.Interior

/-! # A potential with differences supported on one interior star

Every other vertex reaches the origin along a row and column missing
the center. Hence all edges at the center have the same binary difference.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Grid Relations

variable {n : ℕ} {v : Vertex n} {u : Bits (Vertex n)}

private theorem away (hv : deep v) (zero : ∀ e, ¬ hits v e → difference n u e = 0)
    (w : Vertex n) (ne : w ≠ v) : u w = u (0,0) := by
  have row (i j : Fin (n+1)) (hi : i ≠ v.1) : u (i,j) = u (i,0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have off : ¬ hits v (.inr (i,k)) := by
        rintro (eq|eq) <;> exact hi (congrArg Prod.fst eq)
      exact (sub_eq_zero.mp (zero _ off)).symm.trans ih
  have col (i j : Fin (n+1)) (hj : j ≠ v.2) : u (i,j) = u (0,j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have off : ¬ hits v (.inl (k,j)) := by
        rintro (eq|eq) <;> exact hj (congrArg Prod.snd eq)
      exact (sub_eq_zero.mp (zero _ off)).symm.trans ih
  obtain ⟨a,_,b,_⟩ := hv
  have nz (t : Fin (n+1)) (ht : 2 ≤ t.val) : 0 ≠ t := by
    rintro rfl
    simp at ht
  by_cases h : w.1 = v.1
  · exact (col _ _ (fun e ↦ ne (Prod.ext h e))).trans (row _ _ (nz _ a))
  exact (row _ _ h).trans (col _ _ (nz _ b))

private theorem distinct (e : Edge n) : left e ≠ right e := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · intro eq
    have : i.val = i.val + 1 := congrArg (fun w : Vertex n ↦ w.1.val) eq
    omega
  intro eq
  have : j.val = j.val + 1 := congrArg (fun w : Vertex n ↦ w.2.val) eq
  omega

theorem starSmall :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {n : ℕ} (v : Vertex n), deep v →
      ∀ x ∈ gradient n, (∀ e, ¬ hits v e → x e = 0) →
      ∀ e e', hits v e → hits v e' → x e = x e' := by
  rintro n v hv _ ⟨u,rfl⟩ zero e f he hf
  have read (i : Edge n) (hi : hits v i) : difference n u i = u v - u (0,0) := by
    have eq : difference n u i = u (left i) - u (right i) := by cases i <;> rfl
    rw [eq]
    rcases hi with h|h
    · rw [h,away hv zero _ (fun r ↦ distinct i (h.trans r.symm))]
    rw [h,away hv zero _ (fun l ↦ distinct i (l.trans h.symm))]
    simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  exact (read e he).trans (read f hf).symm

end GroupOptimization.DeltaModularIP.Shared.Interior

/-! # An edge colouring induced by a potential is uniform on every remote square -/

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Binary Relations Grid
open scoped Classical

theorem uniform :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {n : ℕ} {V : Type} (a z : Edge n → V), LinearMap.range (Clique.cuts a z) = gradient n →
      ∀ (v : Vertex n) (u : Bits V), (∀ e, ¬ hits v e → u (a e) = u (z e)) →
      ∀ i j, Mixed (color a u) i j → near i v.1 ∧ near j v.2 := by
  intro n V a z range v u same i j mixed
  by_contra away
  have off (e : Edge n) (he : e ∈ sides i j) : ¬ hits v e := by
    intro hit
    apply away
    simp only [sides,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl|rfl|rfl <;> rcases hit with rfl|rfl <;>
      simp [near,left,right]
  obtain ⟨w,_,hw⟩ := witness mixed
  have mem : difference n (Pi.single w 1) ∈ LinearMap.range (Clique.cuts a z) := by
    rw [range]
    exact ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := mem
  have mul : Clique.cuts a z (u * y) ∈ gradient n := by
    rw [← range]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := mul
  have read (e : Edge n) (he : e ∈ sides i j) :
      weight (color a u) e * difference n (Pi.single w 1) e = difference n p e := by
    have wt : weight (color a u) e = u (a e) := by
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (u (a e)) with h | h <;>
        simp [weight,color,h]
    rw [wt,← hy,hp]
    simp [Clique.cuts,same e (off e he),mul_add]
  simp only [boundary,LinearMap.add_apply,LinearMap.sub_apply,read_coordinate] at hw
  rw [read _ (by simp [sides]),read _ (by simp [sides]),
      read _ (by simp [sides]),read _ (by simp [sides])] at hw
  simp [difference] at hw
  abel_nf at hw
  exact zero_ne_one hw

end GroupOptimization.DeltaModularIP.Shared.Interior

/-! # Recovering every deep star from the labelled potential space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d b : ℕ}
    {v w : Vertex n} {a z : Edge n → V} {i j : Fin n} {e : Edge n}

theorem off_colors (eq : LinearMap.range (Clique.cuts a z) = gradient n)
    (h : deep v) (u : Bits V) (off : ∀ e, ¬ hits v e → u (a e) = u (z e)) :
    ∃ c, ∀ e, ¬ hits v e → u (a e) = c ∧ u (z e) = c := by
  obtain ⟨e,he⟩ := miss h
  refine ⟨u (a e),?_⟩
  intro i hi
  have same : u (a i) = 1 ↔ u (a e) = 1 :=
    noSplit v _ h (uniform a z eq v u off) i e hi he
  have equal := (by decide : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y) _ _ same
  exact ⟨equal,(off i hi).symm.trans equal⟩

theorem singleton_star (eq : LinearMap.range (Clique.cuts a z) = gradient n)
    (h : deep v) (e : Edge n) (he : hits v e) {t : V} (touches : a e = t ∨ z e = t)
    (absent : ∀ i, ¬ hits v i → a i ≠ t ∧ z i ≠ t) :
    ∀ i, hits v i ↔ a i = t ∨ z i = t := by
  let y : Bits V := Pi.single t 1
  let x := Clique.cuts a z y
  have mem : x ∈ gradient n := by rw [← eq]; exact ⟨_,rfl⟩
  have active (i : Edge n) : x i ≠ 0 ↔ a i = t ∨ z i = t := by
    change y (a i) + y (z i) ≠ 0 ↔ _
    have ne := no_loops eq i
    by_cases ha : a i = t
    · subst t
      simp [y,ne.symm]
    by_cases hz : z i = t <;> simp [y,ha,hz]
  have zero (i) (hi : ¬ hits v i) : x i = 0 := by
    exact by_contra fun ne ↦ not_or.mpr (absent _ hi) ((active i).mp ne)
  intro i
  rw [← active]
  constructor
  · intro hi
    rw [starSmall v h x mem zero i e hi he]
    exact (active e).mpr touches
  exact fun nz ↦ by_contra fun miss ↦ nz (zero i miss)

theorem realStar :
    ∀ {n : ℕ} {V : Type} (a z : Edge n → V), LinearMap.range (Clique.cuts a z) = gradient n →
      ∀ v : Vertex n, deep v → ∃ t : V, ∀ e, hits v e ↔ a e = t ∨ z e = t := by
  intro n V a z eq v h
  have mem : difference n (Pi.single v 1) ∈ LinearMap.range (Clique.cuts a z) := by
    rw [eq]
    exact ⟨_,rfl⟩
  obtain ⟨u,hu⟩ := mem
  have changes (i) : u (a i) ≠ u (z i) ↔ hits v i := by
    rw [← single_value,← hu]
    change u (a i) ≠ u (z i) ↔ u (a i) + u (z i) ≠ 0
    exact (by decide : ∀ x y : ZMod 2, x ≠ y ↔ x + y ≠ 0) _ _
  obtain ⟨c,away⟩ := off_colors eq h u (fun i hi ↦ by_contra fun ne ↦ hi ((changes i).mp ne))
  obtain ⟨e,he⟩ := touch h
  have other : ∃ t, (a e = t ∨ z e = t) ∧ u t ≠ c := by
    by_cases h : u (a e) = c
    · exact ⟨z e,.inr rfl,fun r ↦ (changes _).mpr he (h.trans r.symm)⟩
    exact ⟨a e,.inl rfl,h⟩
  obtain ⟨t,touching,ne⟩ := other
  refine ⟨t,singleton_star eq h e he touching ?_⟩
  intro i hi
  exact ⟨fun eq ↦ ne (eq ▸ (away i hi).1),fun eq ↦ ne (eq ▸ (away i hi).2)⟩

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # An inner grid with its labelled endpoints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d b : ℕ}
    {v w : Vertex n} {a z : Edge n → V} {i j : Fin n} {e : Edge n}

def shift {t : ℕ} (i : Fin t) : Fin (t+4) := ⟨i.val + 2,by omega⟩

theorem shift_injective {t : ℕ} : Injective (shift (t := t)) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h : i.val + 2 = j.val + 2))

def inner (v : Vertex m) : Vertex (m+4) := (shift v.1,shift v.2)

def mark : Edge m → Edge (m+4) :=
  Sum.map (Prod.map shift shift) (Prod.map shift shift)

theorem inner_deep (v : Vertex m) : deep (inner v) := by
  simp only [deep,inner,shift]
  omega

theorem inner_injective : Injective (inner (m := m)) :=
  shift_injective.prodMap shift_injective

theorem mark_injective : Injective (mark (m := m)) :=
  (shift_injective.prodMap shift_injective).sumMap (shift_injective.prodMap shift_injective)

theorem inner_left (e : Edge m) : left (mark e) = inner (left e) := by cases e <;> rfl
theorem inner_right (e : Edge m) : right (mark e) = inner (right e) := by cases e <;> rfl

theorem draw :
    open Replication in
    ∀ {m : ℕ} {V : Type} (a z : Edge (m+4) → V),
      LinearMap.range (Clique.cuts a z) = Grid.gradient (m+4) → Draws a z m := by
  intro m V a z eq
  choose t stars using fun v : Vertex m ↦ realStar a z eq (inner v) (inner_deep v)
  have inj : Injective t := by
    intro v w h
    apply inner_injective
    apply ends_unique (inner_deep v)
    intro e he
    rw [stars w,← h,← stars v]
    exact he
  refine ⟨mark,t,mark_injective,inj,?_⟩
  intro e
  have l := (stars (left e) (mark e)).mp (.inl (inner_left e))
  have r := (stars (right e) (mark e)).mp (.inr (inner_right e))
  have ne := inj.ne (ends_ne e)
  unfold join
  rcases l with l|l <;> rcases r with r|r
  · exact (ne (l.symm.trans r)).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨r,l⟩
  exact (ne (l.symm.trans r)).elim

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # Keeping pins whose lifts duplicate a marked coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Binary Relations Function Grid Matrix Replication
open scoped Classical

variable {E I : Type} [Fintype E] [Fintype I] {U : Space E} {P S : Set E}

private theorem of_lifts {x : P → Bits E} {w : Bits S}
    (mem : ∀ j, x j ∈ U) (pin : ∀ j : P, Set.EqOn (x j) (Pi.single j.val 1) P)
    (lifts : ∀ j, restrictCoords _ S (x j) ⬝ᵥ w = 0)
    (base : ∀ y ∈ U, (∀ i ∈ P, y i = 0) → restrictCoords _ S y ⬝ᵥ w = 0) :
    w ∈ dual (project U S) := by
  refine mem_dual.mpr fun z hz ↦ ?_
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hz
  let v := ∑ j : P, y j.val • x j
  have hv : v ∈ U := U.sum_mem fun j _ ↦ U.smul_mem _ (mem j)
  have eq (i : P) : v i = y i := by
    unfold v
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp [pin i i.property]
    · intro j _ ne
      simp [pin j i.property,Pi.single_eq_of_ne (mt Subtype.ext ne.symm)]
    · simp
  have zero := base (y - v) (U.sub_mem hy hv) (fun i hi ↦ sub_eq_zero.mpr (eq ⟨i,hi⟩).symm)
  rw [map_sub,sub_dotProduct,sub_eq_zero] at zero
  rw [zero]
  simp [v,map_sum,sum_dotProduct,smul_dotProduct,lifts]

theorem seriesOfUnits :
    open Finset Module Cap Saturation in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (P : Set E) (f : I → E),
      Injective f → (∀ i, f i ∉ P) → Units U P f → Series U (pinRead U P f) := by
  intro E I _ _ U P f inj off units
  choose x mem pin shape using fun j : P ↦ units j.val j.property
  let L : Set P := {j | x j ∘ f ≠ 0}
  have exists_label (j : L) : ∃ i, x j.val ∘ f = Pi.single i 1 :=
    (shape j.val).resolve_left j.property
  choose label marked using exists_label
  let h : I ⊕ L → E := Sum.elim f (fun j ↦ j.val.val)
  have hi : Injective h := by
    rintro (i|j) (k|l) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (off i ((show f i = l.val.val from eq).symm ▸ l.val.property)).elim
    · exact (off k ((show j.val.val = f k from eq) ▸ j.val.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext eq))
  let S := Set.range h
  let _ : Fintype S := (fun s : Set E ↦ (inferInstance : Fintype s)) S
  let e : I ⊕ L ≃ S := Equiv.ofInjective h hi
  let g (i : I) := e (.inl i)
  let q (j : L) := e (.inr j)
  let r : S → I := Sum.elim id label ∘ e.symm
  have left (i) : r (g i) = i := by simp [r,g]
  have right (j) : r (q j) = label j := by simp [r,q]
  refine ⟨S,r,fun i ↦ ⟨g i,left i⟩,?_⟩
  have dot (y : Bits E) (w : Bits S) :
      restrictCoords _ S y ⬝ᵥ w =
        (y ∘ f) ⬝ᵥ (w ∘ g) + (fun j : L ↦ y j.val.val) ⬝ᵥ (w ∘ q) := by
    rw [dotProduct,← e.sum_comp,Fintype.sum_sum_type]
    rfl
  have base (y : Bits E) (zero : ∀ i ∈ P, y i = 0) (w : Bits S) :
      restrictCoords _ S y ⬝ᵥ w = (y ∘ f) ⬝ᵥ (w ∘ g) := by
    rw [dot,show (fun j : L ↦ y j.val.val) = 0 from funext fun j ↦ zero _ j.val.property,
        zero_dotProduct,add_zero]
  have lift (j : L) (w : Bits S) :
      restrictCoords _ S (x j.val) ⬝ᵥ w = w (g (label j)) + w (q j) := by
    have unit : (fun l : L ↦ x j.val l.val.val) = Pi.single j 1 := by
      funext l
      rw [pin j.val l.val.property]
      by_cases eq : l = j
      · subst l; simp
      simp [eq,Pi.single_eq_of_ne (show l.val.val ≠ j.val.val from
        fun h ↦ eq (Subtype.ext (Subtype.ext h)))]
    rw [dot,marked,unit,single_dotProduct,single_dotProduct,one_mul,one_mul]
    rfl
  apply le_antisymm
  · intro w hw
    refine mem_copies.mpr ⟨w ∘ g,mem_dual.mpr ?_,?_⟩
    · intro z hz
      obtain ⟨y,hy,zero,rfl⟩ := mem_pinRead.mp hz
      rw [← base y zero w]
      exact mem_dual.mp hw _ (mem_project.mpr ⟨y,hy,rfl⟩)
    funext s
    obtain ⟨i|j,rfl⟩ := e.surjective s
    · exact congrArg (w ∘ g) (left i)
    have orth := mem_dual.mp hw _ (mem_project.mpr ⟨_,mem j.val,rfl⟩)
    rw [lift] at orth
    change w (g (r (q j))) = w (q j)
    rw [right]
    exact add_right_cancel (orth.trans (CharTwo.add_self_eq_zero _).symm)
  intro w hw
  obtain ⟨t,ht,rfl⟩ := mem_copies.mp hw
  apply of_lifts mem pin
  · intro j
    by_cases hj : j ∈ L
    · rw [lift ⟨j,hj⟩,read_apply,read_apply,left,right,CharTwo.add_self_eq_zero]
    have zero : x j ∘ f = 0 := by_contra hj
    have gone : (fun l : L ↦ x j l.val.val) = 0 := by
      funext l
      rw [pin j l.val.property,Pi.single_eq_of_ne]
      · rfl
      · intro eq
        exact hj ((show l.val = j from Subtype.ext eq) ▸ l.property)
    rw [dot,zero,gone,zero_dotProduct,zero_dotProduct,add_zero]
  intro y hy zero
  rw [base y zero,show read (ZMod 2) r t ∘ g = t by funext i; simp [left]]
  exact mem_dual.mp ht _ (mem_pinRead.mpr ⟨_,hy,zero,rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.Interior

/-! # Flattening two projections in a series or spanning-grid witness -/

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Binary Relations Function Replication
open scoped Classical

private theorem flatten {E : Type} [Fintype E] (U : Space E) (S : Set E) (T : Set S) :
    ∃ (D : Set E) (e : D ≃ T),
      dual (project U D) = copies (dual (project (project U S) T)) e := by
  let f : T → E := fun j ↦ j.val.val
  have inj : Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let D := Set.range f
  let _ : Fintype D := (fun s : Set E ↦ (inferInstance : Fintype s)) D
  let e : T ≃ D := Equiv.ofInjective f inj
  have proj : copies (project U D) e = project (project U S) T := by
    rw [copies,project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  have pair (x y : Bits D) :
      read (ZMod 2) e x ⬝ᵥ read (ZMod 2) e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  refine ⟨D,e.symm,?_⟩
  rw [← proj]
  ext w
  constructor
  · intro hw
    refine mem_copies.mpr ⟨read (ZMod 2) e w,mem_dual.mpr ?_,by ext; simp⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (pair x w).trans (mem_dual.mp hw _ hx)
  rintro ⟨y,hy,rfl⟩
  refine mem_dual.mpr fun x hx ↦ ?_
  rw [← pair,show read (ZMod 2) e (read (ZMod 2) e.symm y) = y by ext; simp]
  exact mem_dual.mp hy _ ⟨_,hx,rfl⟩

theorem seriesInside :
    open Finset Matrix Module Cap Saturation in
    open Grid in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (S : Set E) (X : Space I),
      Series (project U S) X → Series U X := by
  rintro E I _ _ U S X ⟨T,r,onto,eq⟩
  obtain ⟨D,e,flat⟩ := flatten U S T
  exact ⟨D,r ∘ e,onto.comp e.surjective,by rw [flat,eq,copies_comp]⟩

theorem chordsInside :
    open Finset Matrix Module Cap Saturation in
    open Grid in
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E) (m : ℕ),
      Chords (project U S) m → Chords U m := by
  rintro E _ U S m ⟨T,a,z,eq,l,inj,hit⟩
  obtain ⟨D,e,flat⟩ := flatten U S T
  refine ⟨D,a ∘ e,z ∘ e,?_,e.symm ∘ l,e.symm.injective.comp inj,?_⟩
  · rw [flat,eq,copies,← LinearMap.range_comp]
    rfl
  intro i
  simpa only [join,comp_apply,Equiv.apply_symm_apply] using hit i

end GroupOptimization.DeltaModularIP.Shared.Interior

/-! # Explicit contraction on equivalence classes of vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

theorem contract :
    ∀ {E I V : Type} (a z : E → V) (P : Set E) (f : I → E),
      let q := signatures a z P
      pinRead (LinearMap.range (Clique.cuts a z)) P f =
        LinearMap.range (Clique.cuts (q ∘ a ∘ f) (q ∘ z ∘ f)) ∧
      ∀ e ∈ P, q (a e) = q (z e) := by
  intro E I V a z P f
  let q := signatures a z P
  have same (i) (hi : i ∈ P) : q (a i) = q (z i) := by
    funext u
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ (u.property i hi)
  refine ⟨?_,same⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨fun v ↦ v (⟨u,zero⟩ : {u : Bits V // ∀ e ∈ P, Clique.cuts a z u e = 0}),rfl⟩
  rintro ⟨g,rfl⟩
  refine ⟨_,⟨g ∘ q,rfl⟩,?_,rfl⟩
  intro i hi
  change g (q (a i)) + g (q (z i)) = 0
  rw [same i hi,CharTwo.add_self_eq_zero]

theorem independent_pins [Fintype E] (minor : HasMinor U X) :
    ∃ (P : Set E) (f : I → E), Injective f ∧ (∀ i, f i ∉ P) ∧
      project U P = ⊤ ∧ pinRead U P f = X := by
  obtain ⟨D,f,inj,off,eq⟩ := (readMinor _ _).mp minor
  obtain ⟨P,sub,_,span,ind⟩ := rank_extend U ∅ D
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  refine ⟨P,f,inj,fun i hi ↦ off i (sub hi),?_,?_⟩
  · apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  change copies (Block.center U P) f = X
  rw [center_eq_of_rank sub span]
  exact eq

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # Contracting a spanning forest rooted in the inner grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

theorem drawing :
    ∀ {E : Type} [Fintype E] (U : Space E) (m : ℕ), Clique.Graphical U →
      HasMinor U (Grid.gradient (m+4)) →
      ∃ (S : Set E) (V : Type) (_ : Fintype V) (a z : S → V),
        sectionSpace U S = LinearMap.range (Clique.cuts a z) ∧ Draws a z m := by
  rintro E _ _ m ⟨V,_,a,z,rfl⟩ minor
  obtain ⟨P,f,inj,off,read⟩ := (readMinor _ _).mp minor
  let q := signatures a z P
  let W := Bits {u : Bits V // ∀ e ∈ P, Clique.cuts a z u e = 0}
  let r : Edge (m+4) → ↥(Pᶜ : Set E) := fun i ↦ ⟨f i,off i⟩
  refine ⟨Pᶜ,W,inferInstance,q ∘ a ∘ Subtype.val,q ∘ z ∘ Subtype.val,?_,?_⟩
  · rw [sectionSpace,compl_compl]
    exact (contract a z P (Subtype.val : ↥(Pᶜ : Set E) → E)).1
  obtain ⟨l,t,il,it,links⟩ := draw _ _ ((contract a z P f).1.symm.trans read)
  have ir : Injective r := fun _ _ e ↦ inj (congrArg Subtype.val e)
  exact ⟨r ∘ l,t,ir.comp il,it,links⟩

theorem spanDrawing :
    ∀ {E V : Type} [Fintype E] (a z : E → V) (m : ℕ),
      Draws a z m → ∃ S : Set E, Spanning (sectionSpace (LinearMap.range (Clique.cuts a z)) S) m := by
  rintro E V _ a z m ⟨l,t,il,it,links⟩
  obtain ⟨P,r,back,same,eq⟩ := rooted a z t it
  have see (e) : join (r ∘ a) (r ∘ z) (l e) (left e) (right e) := by
    rcases links e with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨(congrArg r x).trans (back _),(congrArg r y).trans (back _)⟩
    exact .inr ⟨(congrArg r x).trans (back _),(congrArg r y).trans (back _)⟩
  have off (e) : l e ∉ P := by
    intro hit
    have h : (r ∘ a) (l e) = (r ∘ z) (l e) := same _ hit
    rcases see e with ⟨x,y⟩|⟨x,y⟩
    · exact ends_ne e (x.symm.trans (h.trans y))
    exact ends_ne e (y.symm.trans (h.symm.trans x))
  exact ⟨Pᶜ,_,_,eq,(fun e ↦ ⟨l e,off e⟩),
    fun _ _ h ↦ il (congrArg Subtype.val h),see⟩

theorem opposite :
    ∀ {E : Type} [Fintype E] (U : Space E) (m : ℕ), Clique.Graphical (dual U) →
      HasMinor U (Grid.gradient (m+5)) → Chords U m := by
  intro E _ U m graph minor
  obtain ⟨S,V,_,a,z,drawn,inside⟩ := drawing _ _ graph (minor.dual.trans (dualGrid (m+4)))
  obtain ⟨T,span⟩ := spanDrawing a z m inside
  refine chordsInside U S m ⟨T,?_⟩
  rwa [dual_project,dual_project,drawn]

end GroupOptimization.DeltaModularIP.Shared.Interior

end

/-! # Lifting any chosen subcubic part of the inner grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

theorem lift :
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (m : ℕ) (X : Space I),
      Clique.Graphical U → HasMinor U (Grid.gradient (m+4)) → Flexible X m → Series U X := by
  rintro E I _ _ _ m X ⟨V,_,a,z,rfl⟩ minor take
  obtain ⟨P,f,inj,off,free,read⟩ := independent_pins minor
  obtain ⟨eq,pin⟩ := contract a z P f
  let q := signatures a z P
  obtain ⟨l,mono,thin,range⟩ := thinInside _ _ m X (draw _ _ (eq.symm.trans read)) take
  have same : pinRead (LinearMap.range (Clique.cuts a z)) P (f ∘ l) = X :=
    (contract a z P (f ∘ l)).1.trans range.symm
  rw [← same]
  exact seriesOfUnits _ _ _ (inj.comp mono) (fun i ↦ off _) (liftUnit a z P (f ∘ l) q pin thin free)

end GroupOptimization.DeltaModularIP.Shared.Interior

end
