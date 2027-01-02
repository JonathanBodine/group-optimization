import GroupOptimization.DeltaModularIP.Shared.Rural.Exit
import GroupOptimization.DeltaModularIP.Shared.Surface.Delete

/-! # A finite dual witness on a disk with one ordered boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

def rim (p : Fin n → V) (x : Bits V) (s : Bits (Fin n)) : ZMod 2 :=
  ∑ i, (x (p i) + x (p (finRotate n i))) * s i

def cycle [Fintype E] (a b : E → V) (H : Set E) (p : Fin n → V)
    (z : Bits E) (s : Bits (Fin n)) :=
  ∀ x : Bits V, Surface.word a b H x ⬝ᵥ z + rim p x s = 0

def sides (c d : E → F) (H : Set E) (q : Fin n → F)
    (z : Bits E) (s : Bits (Fin n)) :=
  ∃ f : Bits F, (∀ e ∈ H, f (c e) + f (d e) = z e) ∧ f ∘ q = s

def adjacent (a b : E → V) (H : Set E) (p : Fin n → V)
    (c d : E → F) (q : Fin n → F) :=
  ∀ (v : V) (f : Bits F), (∀ e ∈ H, incident a b v e → f (c e) = f (d e)) →
    ∃ z, (∀ e ∈ H, incident a b v e → f (c e) = z ∧ f (d e) = z) ∧
      ∀ i, p i = v ∨ p (finRotate n i) = v → f (q i) = z

structure Witness [Fintype E] (a b : E → V) (H : Set E) (p : Fin n → V)
    (c d : E → F) (q : Fin n → F) : Prop where
  law : ∀ z s, cycle a b H p z s ↔ sides c d H q z s
  around : adjacent a b H p c d q

def Disk [Fintype E] (a b : E → V) (H : Set E) (p : Fin n → V) :=
  ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (c d : E → F) (q : Fin n → F),
    Witness a b H p c d q

end GroupOptimization.DeltaModularIP.Shared.Faces

end

/-! # Following the gaps when a path replaces one rim edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

def first (n : ℕ) (i : Fin (m+1)) : Fin (m+2+n) := i.castSucc.castAdd n

def rest (m : ℕ) (j : Fin (n+1)) : Fin (m+2+n) :=
  Fin.cons (α := fun _ : Fin (n+1) ↦ Fin (m+2+n)) ((Fin.last (m+1)).castAdd n) (Fin.natAdd (m+2)) j

def concat (s : Fin (m+1) → F) (t : Fin (n+1) → F) : Fin (m+2+n) → F :=
  Fin.append (Fin.snoc s (t 0)) (Fin.tail t)

def insertBits (e : Fin (m+1) → E) (z : Bits E) (s : Bits (Fin (n+2))) :=
  concat (fun i ↦ z (e i) + s 0) (Fin.tail s)

end GroupOptimization.DeltaModularIP.Shared.Faces

end

/-! # The two portions of the enlarged cyclic order -/

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Rural

theorem positions :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular in
    ∀ (m n : ℕ),
      (∀ {F : Type} (s : Fin (m+1) → F) (t : Fin (n+1) → F),
        (∀ i, concat s t (first n i) = s i) ∧ (∀ j, concat s t (rest m j) = t j)) ∧
      (∀ x : Fin (m+2+n), (∃ i : Fin (m+1), first n i = x) ∨
        ∃ j : Fin (n+1), rest m j = x) ∧
      ∀ f : Bits (Fin (m+2+n)), ∑ i, f i =
        (∑ i : Fin (m+1), f (first n i)) + ∑ j : Fin (n+1), f (rest m j) := by
  intro m n
  refine ⟨?_,?_,?_⟩
  · intro F s t
    constructor
    · intro i
      simp [concat,first]
    intro j
    cases j using Fin.cases <;> simp [concat,rest,Fin.tail]
  · intro x
    cases x using Fin.addCases with
    | left i =>
      cases i using Fin.lastCases with
      | last => exact Or.inr ⟨0,rfl⟩
      | cast i => exact Or.inl ⟨i,rfl⟩
    | right i => exact Or.inr ⟨i.succ,by simp [rest]⟩
  intro f
  rw [Fin.sum_univ_add,Fin.sum_univ_castSucc (fun i : Fin (m+2) ↦ f (i.castAdd n)),
    Fin.sum_univ_succ (fun j : Fin (n+1) ↦ f (rest m j))]
  simp only [first,rest,Fin.cons_succ,Fin.cons_zero,add_assoc]

private theorem step {n : ℕ} (x y : Fin n) (eq : x.val + 1 = y.val) :
    finRotate n x = y := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    let i : Fin n := ⟨x.val,by omega⟩
    rw [show x = i.castSucc from Fin.ext rfl,show y = i.succ from Fin.ext eq.symm]
    simp

private theorem wrap {n : ℕ} (x y : Fin n) (last : x.val + 1 = n) (zero : y.val = 0) :
    finRotate n x = y := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    rw [show x = Fin.last n from Fin.ext (Nat.succ.inj last),show y = 0 from Fin.ext zero]
    simp

private theorem rest_val (m : ℕ) {n : ℕ} (j : Fin (n+1)) : (rest m j).val = m+1+j.val := by
  cases j using Fin.cases <;> simp [rest]
  omega

theorem ends :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular in
    ∀ {V : Type} {m n : ℕ} (p : Fin (m+2) → V) (w : Fin n → V),
      let u := Fin.append p w
      let r := ring (p 0) (p (Fin.last (m+1))) w
      (∀ i : Fin (m+1), u (first n i) = p i.castSucc ∧
        u (finRotate _ (first n i)) = p i.succ) ∧
      (∀ j : Fin (n+1), u (rest m j) = r j.succ ∧
        u (finRotate _ (rest m j)) = r (finRotate _ j.succ)) := by
  intro V m n p w u r
  constructor
  · intro i
    rw [step (first n i) (i.succ.castAdd n) rfl]
    exact ⟨Fin.append_left ..,Fin.append_left ..⟩
  intro j
  constructor
  · cases j using Fin.cases <;> simp [rest,u,r,ring]
  cases j using Fin.lastCases with
  | last =>
    rw [wrap (rest m (Fin.last n)) ((0 : Fin (m+2)).castAdd n)
          (by rw [rest_val,Fin.val_last]; omega) rfl,
        wrap (Fin.last n).succ (0 : Fin (n+2)) rfl rfl]
    exact Fin.append_left ..
  | cast j =>
    rw [step (rest m j.castSucc) (j.natAdd (m+2))
          (by rw [rest_val,Fin.val_castSucc,Fin.val_natAdd]; omega),
        step j.castSucc.succ j.succ.succ rfl]
    simp [u,r,ring]

end GroupOptimization.DeltaModularIP.Shared.Faces

/-! # Telescoping the rim sum along a path -/

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Rural

theorem rimSum :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular in
    ∀ {E V : Type} {m n : ℕ} (p : Fin (m+2) → V) (w : Fin n → V)
      (e : Fin (m+1) → E) (x : Bits V) (z : Bits E) (s : Bits (Fin (n+2))),
      rim (Fin.append p w) x (insertBits e z s) =
        rim (ring (p 0) (p (Fin.last (m+1))) w) x s +
          ∑ i, (x (p i.castSucc) + x (p i.succ)) * z (e i) := by
  intro E V m n p w e x z s
  obtain ⟨early,late⟩ := (positions m n).1 (fun i ↦ z (e i) + s 0) (Fin.tail s)
  obtain ⟨start,finish⟩ := ends p w
  let r := ring (p 0) (p (Fin.last (m+1))) w
  have head : x (r 0) + x (r (finRotate (n+2) 0)) =
      x (p 0) + x (p (Fin.last (m+1))) := by
    rw [show finRotate (n+2) 0 = (0 : Fin (n+1)).succ by simp]
    rfl
  have tel := Clique.Translates.telescope (fun i ↦ x (p i))
  unfold rim insertBits
  rw [(positions m n).2.2,Fin.sum_univ_succ (fun i : Fin (n+2) ↦
    (x (r i) + x (r (finRotate _ i))) * s i)]
  simp only [early,late,(start _).1,(start _).2,(finish _).1,(finish _).2,Fin.tail]
  rw [head]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← tel]
  ac_rfl

end GroupOptimization.DeltaModularIP.Shared.Faces

/-! # The new face and the dual endpoints of the restored edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

structure Return (a b : E → V) (H : Set E) (p : Fin (m+2) → V) (e : Fin (m+1) → E)
    (c d : E → F) (q : Fin (m+2+n) → F) (l r : E → Option F) : Prop where
  old : ∀ i ∈ shed a b H p, l i = some (c i) ∧ r i = some (d i)
  fresh : ∀ i, l (e i) = none ∧ r (e i) = some (q (first n i))

def frame (m : ℕ) (q : Fin (m+2+n) → F) : Fin (n+2) → Option F :=
  Fin.cons none (some ∘ q ∘ rest m)

end GroupOptimization.DeltaModularIP.Shared.Faces

end

/-! # Restoring a row of physical edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

variable {e : Fin (m+1) → E} {v : Fin (m+2) → V}

theorem removed (row : Rural.Strip a b H v e) :
    Disjoint (shed a b H v) (Set.range e) := by
  apply Set.disjoint_left.mpr
  rintro _ hs ⟨i,rfl⟩
  rcases row.across i with ⟨l,r⟩ | ⟨l,r⟩
  · exact hs.2.elim (fun h ↦ h ⟨_,l.symm⟩) (fun h ↦ h ⟨_,r.symm⟩)
  exact hs.2.elim (fun h ↦ h ⟨_,l.symm⟩) (fun h ↦ h ⟨_,r.symm⟩)

theorem build :
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+2) → V}
      {e : Fin (m+1) → E}, Rural.Strip a b H p e →
      ∀ (c d : E → F) (q : Fin (m+2+n) → F), ∃ l r, Return a b H p e c d q l r := by
  intro E V F m n a b H p e row c d q
  let f := fun i : Fin (m+1) ↦ some (q (first n i))
  let l (x : E) := if x ∈ Set.range e then none else some (c x)
  let r (x : E) := if x ∈ Set.range e then Function.extend e f (fun _ ↦ none) x else some (d x)
  refine ⟨l,r,fun x hx ↦ ?_,fun i ↦ ?_⟩
  · have := Set.disjoint_left.mp (removed row) hx
    simp only [l,r,ite_eq_right this,and_self]
  simp [l,r,row.inj.extend_apply,f]

theorem reattachOf (positions : (
    ∀ (m n : ℕ),
      (∀ {F : Type} (s : Fin (m+1) → F) (t : Fin (n+1) → F),
        (∀ i, concat s t (first n i) = s i) ∧ (∀ j, concat s t (rest m j) = t j)) ∧
      (∀ x : Fin (m+2+n), (∃ i : Fin (m+1), first n i = x) ∨
        ∃ j : Fin (n+1), rest m j = x) ∧
      ∀ f : Bits (Fin (m+2+n)), ∑ i, f i =
        (∑ i : Fin (m+1), f (first n i)) + ∑ j : Fin (n+1), f (rest m j))) :
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+2) → V}
      {e : Fin (m+1) → E} {c d : E → F} {q : Fin (m+2+n) → F} {l r : E → Option F},
      Rural.Strip a b H p e → Return a b H p e c d q l r →
      ∀ z s, sides l r H (frame (n := n) m q) z s ↔
        sides c d (shed a b H p) q z (insertBits e z s) := by
  intro E V F m n a b H p e c d q l r row data z s
  obtain ⟨inserted,cover,_⟩ := positions m n
  obtain ⟨old,last⟩ := inserted (fun i ↦ z (e i) + s 0) (Fin.tail s)
  constructor
  · rintro ⟨f,edge,eq⟩
    refine ⟨f ∘ some,?_,?_⟩
    · intro i hi
      have := edge i hi.1
      rwa [(data.old i hi).1,(data.old i hi).2] at this
    funext j
    rcases cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · have root : f none = s 0 := by
        simpa [frame] using congrFun eq 0
      have h := edge _ (row.edges i)
      rw [(data.fresh i).1,(data.fresh i).2,root] at h
      unfold insertBits
      rw [old,← h,add_comm (s 0),add_assoc _ (s 0) (s 0),CharTwo.add_self_eq_zero,add_zero]
      rfl
    unfold insertBits
    rw [last]
    simpa [frame,Fin.tail] using congrFun eq i.succ
  rintro ⟨f,edge,eq⟩
  let g (u : Option F) := Option.elim u (s 0) f
  refine ⟨g,?_,?_⟩
  · intro i hi
    rw [row.cover] at hi
    rcases hi with hi | ⟨i,rfl⟩
    · rw [(data.old _ hi).1,(data.old _ hi).2]
      exact edge _ hi
    rw [(data.fresh i).1,(data.fresh i).2]
    have same := (congrFun eq (first n i)).trans (old i)
    change s 0 + (f ∘ q) (first n i) = _
    rw [same,add_comm,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  funext j
  cases j using Fin.cases with
  | zero => simp [frame,g]
  | succ i =>
    simpa [frame,g,Fin.tail] using (congrFun eq (rest m i)).trans (last i)

end GroupOptimization.DeltaModularIP.Shared.Faces

end

/-! # The physical parity equation for one exposed path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

theorem sum_word [Fintype E] (a b : E → V) (H : Set E) (x : Bits V) (z : Bits E) :
    Surface.word a b H x ⬝ᵥ z = ∑ i ∈ H.toFinset, (x (a i) + x (b i)) * z i := by
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ H.toFinset)]
  · apply Finset.sum_congr rfl
    intro i hi
    change H.indicator (Clique.cuts a b x) i * _ = _
    rw [Set.indicator_of_mem (Set.mem_toFinset.mp hi)]
    rfl
  intro i _ hi
  change H.indicator (Clique.cuts a b x) i * _ = _
  rw [Set.indicator_of_notMem (mt Set.mem_toFinset.mpr hi),zero_mul]

theorem word_split [Fintype E] {v : Fin (m+2) → V} {e : Fin (m+1) → E}
    (row : Rural.Strip a b H v e) (x : Bits V) (z : Bits E) :
    Surface.word a b H x ⬝ᵥ z = Surface.word a b (shed a b H v) x ⬝ᵥ z +
      ∑ i, (x (v i.castSucc) + x (v i.succ)) * z (e i) := by
  let L := shed a b H v
  have eq : H.toFinset = L.toFinset ∪ univ.image e := by
    ext i
    simp only [Set.mem_toFinset,mem_union,mem_image,mem_univ,true_and]
    exact Set.ext_iff.mp row.cover i
  have dis : Disjoint L.toFinset (univ.image e) := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact Set.disjoint_left.mp (removed row) (Set.mem_toFinset.mp hi) (Set.mem_range_self j)
  rw [sum_word,sum_word,eq,Finset.sum_union dis,Finset.sum_image (row.inj.injOn)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases row.across i with ⟨l,r⟩ | ⟨l,r⟩
  · rw [l,r]
  rw [l,r,add_comm]

end GroupOptimization.DeltaModularIP.Shared.Faces

end

/-! # Choosing a face for a loop or a parallel edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Faces.Addition

open Relations WallGraph Angular
open scoped Classical

variable {E V F : Type} {n : ℕ} {a b : E → V} {H : Set E} {p : Fin n → V}
    {c d : E → F} {q : Fin n → F} {e : E}

def Anchor (a b : E → V) (H : Set E) (p : Fin n → V)
    (c d : E → F) (q : Fin n → F) (v : V) (u : F) :=
  ∀ f : Bits F, (∀ i ∈ H, incident a b v i → f (c i) = f (d i)) →
    (∀ i ∈ H, incident a b v i → f (c i) = f u ∧ f (d i) = f u) ∧
      ∀ k, p k = v ∨ p (finRotate n k) = v → f (q k) = f u

theorem anchor [Nonempty F] (around : adjacent a b H p c d q) (v : V) :
    ∃ u, Anchor a b H p c d q v u := by
  by_cases hit : ∃ i ∈ H, incident a b v i
  · obtain ⟨i,hi,touch⟩ := hit
    refine ⟨c i,?_⟩
    intro f eq
    obtain ⟨z,edges,gaps⟩ := around v f eq
    rw [(edges i hi touch).1]
    exact ⟨edges,gaps⟩
  by_cases gap : ∃ k, p k = v ∨ p (finRotate n k) = v
  · obtain ⟨k,hk⟩ := gap
    refine ⟨q k,?_⟩
    intro f eq
    obtain ⟨z,edges,gaps⟩ := around v f eq
    rw [gaps k hk]
    exact ⟨edges,gaps⟩
  exact ⟨Classical.arbitrary F,fun _ _ ↦
    ⟨fun i hi h ↦ (hit ⟨i,hi,h⟩).elim,fun k hk ↦ (gap ⟨k,hk⟩).elim⟩⟩

structure Site (a b : E → V) (H : Set E) (p : Fin n → V)
    (c d : E → F) (q : Fin n → F) (e j : E) (u : F) : Prop where
  value : ∀ x : Bits V, Surface.word a b H x j = Clique.cuts a b x e
  split : j ∈ H → c j = u ∧ ∀ v, incident a b v j → incident a b v e
  base : ∀ v, incident a b v e → Anchor a b H p c d q v u

theorem site [Nonempty F] (around : adjacent a b H p c d q) (out : e ∉ H)
    (extra : a e = b e ∨ Adj a b H (a e) (b e)) :
    ∃ j u, Site a b H p c d q e j u := by
  rcases extra with loop|⟨j,hj,ends⟩
  · obtain ⟨u,ok⟩ := anchor around (a e)
    refine ⟨e,u,?_,fun h ↦ (out h).elim,?_⟩
    · intro x
      change H.indicator (Clique.cuts a b x) e = x (a e) + x (b e)
      rw [Set.indicator_of_notMem out,loop,CharTwo.add_self_eq_zero]
    intro v hv
    have eq := hv.elim id (loop.trans ·)
    exact eq ▸ ok
  have same (v) : incident a b v j ↔ incident a b v e := by
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> simp only [incident,l,r,or_comm]
  refine ⟨j,c j,?_,fun _ ↦ ⟨rfl,fun v ↦ (same v).mp⟩,?_⟩
  · intro x
    change H.indicator (Clique.cuts a b x) j = x (a e) + x (b e)
    rw [Set.indicator_of_mem hj]
    change x (a j) + x (b j) = _
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> simp only [l,r,add_comm]
  intro v hv f eq
  obtain ⟨z,edges,gaps⟩ := around v f eq
  rw [(edges j hj ((same v).mpr hv)).1]
  exact ⟨edges,gaps⟩

theorem cycle_iff [Fintype E] {j : E} {u : F} (site : Site a b H p c d q e j u)
    (out : e ∉ H) (z : Bits E) (s : Bits (Fin n)) :
    cycle a b (insert e H) p z s ↔ cycle a b H p (z + Pi.single j (z e)) s := by
  unfold cycle
  apply forall_congr'
  intro x
  have eq : Surface.word a b (insert e H) x =
      Surface.word a b H x + Pi.single e (Clique.cuts a b x e) := by
    funext i
    change (insert e H).indicator (Clique.cuts a b x) i =
      H.indicator (Clique.cuts a b x) i + (Pi.single e (Clique.cuts a b x e) : Bits E) i
    by_cases h : i = e
    · subst i
      simp [out]
    by_cases hi : i ∈ H <;> simp [h,hi]
  rw [eq,add_dotProduct,single_dotProduct,dotProduct_add,dotProduct_single,site.value]

end GroupOptimization.DeltaModularIP.Shared.Faces.Addition

/-! # Extending a disk witness over a loop or a parallel edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Relations Angular Addition
open scoped Classical

theorem extra :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Rural in
    ∀ {E V : Type} [Fintype E] {n : ℕ} (a b : E → V)
      (p : Fin n → V) (H : Set E) (e : E), e ∉ H →
      (a e = b e ∨ Adj a b H (a e) (b e)) → Disk a b H p → Disk a b (insert e H) p := by
  rintro E V _ n a b p H e out more ⟨F,fin,live,c,d,q,old⟩
  obtain ⟨j,u,pos⟩ := site old.around out more
  let l (i : E) := if i = e ∨ i = j then none else some (c i)
  let r (i : E) := if i = e then some u else some (d i)
  have le : l e = none := by simp [l]
  have re : r e = some u := by simp [r]
  have right (i) (hi : i ∈ H) : r i = some (d i) := by
    have ne : i ≠ e := fun h ↦ out (h ▸ hi)
    simp [r,ne]
  have left (i) (hi : i ∈ H) (ne : i ≠ j) : l i = some (c i) := by
    have diff : i ≠ e := fun h ↦ out (h ▸ hi)
    simp [l,diff,ne]
  have lj : l j = none := by simp [l]
  refine ⟨Option F,inferInstance,inferInstance,l,r,some ∘ q,⟨?_,?_⟩⟩
  · intro z s
    rw [cycle_iff pos out,old.law]
    constructor
    · rintro ⟨f,edge,gap⟩
      let g : Bits (Option F) := fun w ↦ w.elim (z e + f u) f
      refine ⟨g,?_,gap⟩
      rintro i (rfl|hi)
      · rw [le,re]
        change z i + f u + f u = z i
        rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      rw [right i hi]
      have h := edge i hi
      by_cases eq : i = j
      · subst i
        rw [lj]
        rw [Pi.add_apply,Pi.single_eq_same,(pos.split hi).1] at h
        change z e + f u + f (d j) = _
        rw [add_assoc,h,add_comm (z j),← add_assoc,CharTwo.add_self_eq_zero,zero_add]
      rw [left i hi eq]
      rw [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero] at h
      exact h
    rintro ⟨g,edge,gap⟩
    refine ⟨g ∘ some,?_,gap⟩
    intro i hi
    have h := edge i (.inr hi)
    rw [right i hi] at h
    by_cases eq : i = j
    · subst i
      have h' := edge e (.inl rfl)
      rw [le,re] at h'
      rw [lj] at h
      rw [Pi.add_apply,Pi.single_eq_same,(pos.split hi).1,← h,← h',
        add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm]
      rfl
    rw [left i hi eq] at h
    rw [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero]
    exact h
  intro v f flat
  let g : Bits F := f ∘ some
  have equal (touch : incident a b v e) : f none = g u := by
    have h := flat e (.inl rfl) touch
    rw [le,re] at h
    exact h
  have back (i) (hi : i ∈ H) (touch : incident a b v i) : f (l i) = g (c i) := by
    by_cases eq : i = j
    · subst i
      rw [lj,(pos.split hi).1]
      exact equal ((pos.split hi).2 v touch)
    rw [left i hi eq]
    rfl
  have orig (i) (hi : i ∈ H) (touch : incident a b v i) : g (c i) = g (d i) := by
    have h := flat i (.inr hi) touch
    rw [back i hi touch,right i hi] at h
    exact h
  have root : ∃ z, (incident a b v e → g u = z) ∧
      (∀ i ∈ H, incident a b v i → g (c i) = z ∧ g (d i) = z) ∧
      ∀ k, p k = v ∨ p (finRotate n k) = v → g (q k) = z := by
    by_cases touch : incident a b v e
    · exact ⟨g u,fun _ ↦ rfl,pos.base v touch g orig⟩
    obtain ⟨z,h⟩ := old.around v g orig
    exact ⟨z,fun h ↦ (touch h).elim,h⟩
  obtain ⟨z,base,edges,gaps⟩ := root
  refine ⟨z,?_,gaps⟩
  rintro i (rfl|hi) touch
  · rw [le,re]
    exact ⟨(equal touch).trans (base touch),base touch⟩
  rw [back i hi touch,right i hi]
  exact edges i hi touch

end GroupOptimization.DeltaModularIP.Shared.Faces

/-! # Inserting an isolated vertex splits a rim gap into two copies -/

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Relations WallGraph Angular
open scoped Classical

variable {E V F : Type} {n : ℕ} {a b : E → V} {H : Set E} {s : V}
    {c d : E → F} {p : Fin (n+1) → V} {q : Fin (n+1) → F}

private theorem start (x : V) (p : Fin (n+1) → V) :
    (Fin.cons x p : Fin (n+2) → V) (finRotate _ 0) = p 0 := by
  have turn : finRotate (n+2) 0 = (0 : Fin (n+1)).succ := by
    change finRotate _ (Fin.castSucc 0) = _
    simp
  rw [turn,Fin.cons_succ]

private theorem next (x : V) (p : Fin (n+1) → V) (i : Fin n) :
    (Fin.cons x p : Fin (n+2) → V) (finRotate _ i.castSucc.succ) = p i.succ := by
  have turn (j : Fin (n+1)) : finRotate _ j.castSucc = j.succ := by simp
  rw [show i.castSucc.succ = i.succ.castSucc from rfl,turn i.succ,Fin.cons_succ]

private theorem back (x : V) (p : Fin (n+1) → V) :
    (Fin.cons x p : Fin (n+2) → V) (finRotate _ (Fin.last n).succ) = x := by
  rw [show (Fin.last n).succ = Fin.last (n+1) from rfl]
  simp

private theorem rim_add (s : V) (p : Fin (n+1) → V) (x : Bits V)
    (u : Bits (Fin (n+2))) :
    rim (Fin.cons s p) x u = rim p x (fun i ↦ u i.succ) +
      (x s + x (p 0)) * (u 0 + u (Fin.last n).succ) := by
  unfold rim
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero,Fin.cons_succ,start,next,back]
  have turn (i : Fin n) : finRotate _ i.castSucc = i.succ := by simp
  have last : finRotate _ (Fin.last n) = 0 := by simp
  simp only [turn,last]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

private theorem no_edge (off : s ∉ vertices a b H) (e : E) (he : e ∈ H) :
    ¬ incident a b s e := by
  rintro (h|h)
  · exact off (.inl ⟨e,he,h⟩)
  exact off (.inr ⟨e,he,h⟩)

private theorem gap_eq [Fintype E] (off : s ∉ vertices a b H) (fresh : s ∉ Set.range p)
    {z : Bits E} {u : Bits (Fin (n+2))} (bal : cycle a b H (Fin.cons s p) z u) :
    u 0 = u (Fin.last n).succ := by
  let x : Bits V := Pi.single s 1
  have edges : Surface.word a b H x = 0 := by
    funext e
    change H.indicator (Clique.cuts a b x) e = 0
    by_cases h : e ∈ H
    · rw [Set.indicator_of_mem h]
      change x (a e) + x (b e) = 0
      have left : a e ≠ s := fun eq ↦ no_edge off e h (.inl eq)
      have right : b e ≠ s := fun eq ↦ no_edge off e h (.inr eq)
      simp [x,left,right]
    exact Set.indicator_of_notMem h _
  have zero (i) : x (p i) = 0 := Pi.single_eq_of_ne (fun eq ↦ fresh ⟨i,eq⟩) _
  have eq := bal x
  rw [edges,zero_dotProduct,zero_add,rim_add] at eq
  have one : x s = 1 := Pi.single_eq_same _ _
  simp only [rim,zero,one,add_zero,zero_mul,Finset.sum_const_zero,zero_add,one_mul] at eq
  exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)

private theorem around_cons (off : s ∉ vertices a b H) (fresh : s ∉ Set.range p)
    (old : adjacent a b H p c d q) :
    adjacent a b H (Fin.cons s p) c d (Fin.cons (q (Fin.last n)) q) := by
  intro v f flat
  by_cases eq : s = v
  · subst v
    refine ⟨f (q (Fin.last n)),fun e he h ↦ (no_edge off e he h).elim,?_⟩
    intro i hit
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.lastCases with
      | last => simp
      | cast i =>
        rw [Fin.cons_succ,next] at hit
        exact (hit.elim (fun h ↦ fresh ⟨_,h⟩) (fun h ↦ fresh ⟨_,h⟩)).elim
  obtain ⟨z,edges,faces⟩ := old v f flat
  refine ⟨z,edges,?_⟩
  intro i hit
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,start] at hit
    rw [Fin.cons_zero]
    exact faces _ (Or.inr (by simpa using hit.resolve_left eq))
  | succ i =>
    rw [Fin.cons_succ] at hit ⊢
    cases i using Fin.lastCases with
    | last =>
      rw [back] at hit
      exact faces _ (Or.inl (hit.resolve_right eq))
    | cast i =>
      rw [next] at hit
      apply faces
      simpa using hit

private theorem add_first [Fintype E] {p : Fin 0 → V} {q : Fin 0 → F}
    (off : s ∉ vertices a b H) (old : Witness a b H p c d q) (o : F) :
    Witness a b H (Fin.cons s p) c d (fun _ ↦ o) := by
  constructor
  · intro z u
    have eq : cycle a b H (Fin.cons s p) z u ↔ cycle a b H p z 0 := by
      simp [cycle,rim,CharTwo.add_self_eq_zero]
    rw [eq,old.law]
    constructor
    · rintro ⟨f,edges,_⟩
      refine ⟨fun v ↦ f v + (f o + u 0),?_,?_⟩
      · intro e he
        rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,edges e he]
      funext i
      have eq : i = 0 := by omega
      rw [eq]
      change f o + (f o + u 0) = _
      rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rintro ⟨f,edges,_⟩
    exact ⟨f,edges,funext fun i ↦ Fin.elim0 i⟩
  intro v f flat
  by_cases eq : s = v
  · subst v
    exact ⟨f o,fun e he h ↦ (no_edge off e he h).elim,fun _ _ ↦ rfl⟩
  obtain ⟨z,edges,_⟩ := old.around v f flat
  refine ⟨z,edges,?_⟩
  intro i hit
  have all (j : Fin (0+1)) : (Fin.cons s p : Fin (0+1) → V) j = s := by
    rw [show j = 0 by omega,Fin.cons_zero]
  simp [all,eq] at hit

theorem isolated :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Rural in
    ∀ {E V : Type} [Fintype E] {n : ℕ} (a b : E → V)
      (p : Fin n → V) (H : Set E) (s : V),
      s ∉ vertices a b H → s ∉ Set.range p → Disk a b H p → Disk a b H (Fin.cons s p) := by
  rintro E V _ n a b p H s off fresh ⟨F,inst,live,c,d,q,old⟩
  cases n with
  | zero =>
    exact ⟨F,inst,live,c,d,_,add_first off old (Classical.choice live)⟩
  | succ n =>
    refine ⟨F,inst,live,c,d,_,?_,around_cons off fresh old.around⟩
    intro z u
    have balance (eq : u 0 = u (Fin.last n).succ) :
        cycle a b H (Fin.cons s p) z u ↔ cycle a b H p z (fun i ↦ u i.succ) := by
      simp only [cycle,rim_add,eq,CharTwo.add_self_eq_zero,mul_zero,add_zero]
    constructor
    · intro bal
      have eq := gap_eq off fresh bal
      obtain ⟨f,edges,read⟩ := (old.law _ _).mp ((balance eq).mp bal)
      refine ⟨f,edges,?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact (congrFun read (Fin.last n)).trans eq.symm
      | succ i => exact congrFun read i
    rintro ⟨f,edges,read⟩
    have eq : u 0 = u (Fin.last n).succ := by
      rw [← read]
      simp
    apply (balance eq).mpr
    exact (old.law _ _).mpr ⟨f,edges,funext fun i ↦ congrFun read i.succ⟩

end GroupOptimization.DeltaModularIP.Shared.Faces

/-! # The empty disk and changes of the starting rim vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Relations Rural

variable {V : Type} {n : ℕ}

private theorem rim_reindex (p : Fin n → V) (x : Bits V) (s : Bits (Fin n)) :
    rim p x s = (∑ i, x (p i) * s i) + ∑ i, x (p i) * s ((finRotate n).symm i) := by
  simp only [rim,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (finRotate n) (fun i ↦ x (p i) * s ((finRotate n).symm i))]
  simp only [Equiv.symm_apply_apply]

private theorem all_equal (p : Fin n → V) (inj : Function.Injective p) (s : Bits (Fin n))
    (vanish : ∀ x : Bits V, rim p x s = 0) : ∃ z, ∀ i, s i = z := by
  classical
  have prev (i : Fin n) : s i = s ((finRotate n).symm i) := by
    have eq := vanish (Pi.single (p i) 1)
    rw [rim_reindex] at eq
    simp [Pi.single_apply,inj.eq_iff,ite_mul] at eq ⊢
    exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)
  cases n with
  | zero => exact ⟨0,fun i ↦ Fin.elim0 i⟩
  | succ n =>
    refine ⟨s 0,?_⟩
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have eq : (finRotate (n+1)).symm i.succ = i.castSucc := by
        apply (finRotate (n+1)).symm_apply_eq.mpr
        simp
      rw [prev i.succ,eq,ih]

theorem blank :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Angular in
    ∀ {E V : Type} [Fintype E] {n : ℕ} (a b : E → V)
      (p : Fin n → V), Injective p → Disk a b ∅ p := by
  intro E V _ n a b p inj
  refine ⟨Unit,inferInstance,inferInstance,fun _ ↦ (),fun _ ↦ (),fun _ ↦ (),?_,?_⟩
  · intro z s
    have zero (x : Bits V) : Surface.word a b ∅ x = 0 := by
      change (∅ : Set E).indicator (Clique.cuts a b x) = 0
      ext
      simp
    simp only [cycle,zero,zero_dotProduct,zero_add]
    constructor
    · intro vanish
      obtain ⟨t,eq⟩ := all_equal p inj s vanish
      exact ⟨fun _ ↦ t,by simp,funext fun i ↦ (eq i).symm⟩
    rintro ⟨f,_,rfl⟩ x
    rw [rim_reindex]
    exact CharTwo.add_self_eq_zero _
  exact fun _ f _ ↦ ⟨f (),by simp,fun _ _ ↦ rfl⟩

theorem turn :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Angular in
    ∀ {E V : Type} [Fintype E] {n : ℕ} (a b : E → V)
      (p : Fin (n+1) → V) (H : Set E) (i : Fin (n+1)), Disk a b H (rot p i) → Disk a b H p := by
  rintro E V _ n a b p H i ⟨F,fin,live,c,d,q,map⟩
  let r := Equiv.addRight i
  have comm (j) : r (finRotate (n+1) j) = finRotate (n+1) (r j) := by
    simp [r,add_right_comm]
  refine ⟨F,fin,live,c,d,q ∘ r.symm,?_,?_⟩
  · intro z s
    have eq (x : Bits V) : rim (rot p i) x (s ∘ r) = rim p x s := by
      rw [rim,rim,← Equiv.sum_comp r (fun j ↦ (x (p j) + x (p (finRotate (n+1) j))) * s j)]
      apply Finset.sum_congr rfl
      intro j _
      change (x (p (r j)) + x (p (r (finRotate (n+1) j)))) * s (r j) = _
      rw [comm]
    have law := map.law z (s ∘ r)
    simp only [cycle,eq] at law
    rw [cycle,law]
    constructor
    · rintro ⟨f,edges,slots⟩
      refine ⟨f,edges,?_⟩
      funext j
      simpa using congrFun slots (r.symm j)
    rintro ⟨f,edges,slots⟩
    refine ⟨f,edges,?_⟩
    funext j
    simpa using congrFun slots (r j)
  intro v f flat
  obtain ⟨z,edges,slots⟩ := map.around v f flat
  refine ⟨z,edges,?_⟩
  intro j hit
  apply slots (r.symm j)
  change p (r (r.symm j)) = v ∨ p (r (finRotate (n+1) (r.symm j))) = v
  rwa [comm,r.apply_symm_apply]

end GroupOptimization.DeltaModularIP.Shared.Faces

/-! # Incident faces remain connected when the strip is restored -/

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Rural Angular

theorem aroundOf (ends : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph in
    ∀ {V : Type} {m n : ℕ} (p : Fin (m+2) → V) (w : Fin n → V),
      let u := Fin.append p w
      let r := ring (p 0) (p (Fin.last (m+1))) w
      (∀ i : Fin (m+1), u (first n i) = p i.castSucc ∧
        u (finRotate _ (first n i)) = p i.succ) ∧
      (∀ j : Fin (n+1), u (rest m j) = r j.succ ∧
        u (finRotate _ (rest m j)) = r (finRotate _ j.succ)))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph in
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+2) → V}
      {e : Fin (m+1) → E} {c d : E → F} {q : Fin (m+2+n) → F} {l r : E → Option F},
      Rural.Strip a b H p e → Return a b H p e c d q l r →
      ∀ w : Fin n → V, adjacent a b (shed a b H p) (Fin.append p w) c d q →
        adjacent a b H (ring (p 0) (p (Fin.last (m+1))) w) l r (frame m q) := by
  intro E V F m n a b H p e c d q l r strip ret w around v f flat
  obtain ⟨path,tail⟩ := ends p w
  have old (i) (hi : i ∈ shed a b H p) (touch : incident a b v i) :
      (f ∘ some) (c i) = (f ∘ some) (d i) := by
    have h := flat i hi.1 touch
    rw [(ret.old i hi).1,(ret.old i hi).2] at h
    exact h
  obtain ⟨z,edges,gaps⟩ := around v (f ∘ some) old
  have touch_iff (i) : incident a b v (e i) ↔ p i.castSucc = v ∨ p i.succ = v := by
    rcases strip.across i with ⟨x,y⟩|⟨x,y⟩ <;> simp only [incident,x,y,or_comm]
  have fresh (i) (touch : incident a b v (e i)) : f none = z ∧ f (r (e i)) = z := by
    have hit := (touch_iff i).mp touch
    have gap : f (some (q (first n i))) = z := by
      apply gaps
      rwa [(path i).1,(path i).2]
    have eq := flat (e i) (strip.edges i) touch
    rw [(ret.fresh i).1,(ret.fresh i).2] at eq
    rw [(ret.fresh i).2]
    exact ⟨eq.trans gap,gap⟩
  refine ⟨z,?_,?_⟩
  · intro i hi touch
    rw [strip.cover] at hi
    rcases hi with h|⟨j,rfl⟩
    · rw [(ret.old i h).1,(ret.old i h).2]
      exact edges i h touch
    rw [(ret.fresh j).1]
    exact fresh j touch
  intro i hit
  cases i using Fin.cases with
  | zero =>
    have turn : finRotate (n+2) 0 = (0 : Fin (n+1)).succ := by
      change finRotate _ (Fin.castSucc 0) = _
      simp
    simp only [turn,ring,Fin.cons_zero,Fin.cons_succ] at hit
    rw [frame,Fin.cons_zero]
    rcases hit with left|right
    · exact (fresh 0 ((touch_iff _).mpr (.inl left))).1
    exact (fresh (Fin.last m) ((touch_iff _).mpr (.inr right))).1
  | succ j =>
    rw [frame,Fin.cons_succ]
    apply gaps (rest m j)
    rwa [(tail j).1,(tail j).2]

end GroupOptimization.DeltaModularIP.Shared.Faces

/-! # Dual incidence from the absence of a cross -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

theorem reattach :
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+2) → V}
      {e : Fin (m+1) → E} {c d : E → F} {q : Fin (m+2+n) → F} {l r : E → Option F},
      Rural.Strip a b H p e → Return a b H p e c d q l r →
      ∀ z s, sides l r H (frame (n := n) m q) z s ↔
        sides c d (shed a b H p) q z (insertBits e z s) := reattachOf positions

theorem around :
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+2) → V}
      {e : Fin (m+1) → E} {c d : E → F} {q : Fin (m+2+n) → F} {l r : E → Option F},
      Rural.Strip a b H p e → Return a b H p e c d q l r →
      ∀ w : Fin n → V, adjacent a b (shed a b H p) (Fin.append p w) c d q →
        adjacent a b H (ring (p 0) (p (Fin.last (m+1))) w) l r (frame m q) := aroundOf ends

theorem stitch :
    ∀ {E V : Type} [Fintype E] {m n : ℕ} (a b : E → V)
      (p : Fin (m+2) → V) (w : Fin n → V) (H : Set E) (e : Fin (m+1) → E),
      Rural.Strip a b H p e → Disk a b (shed a b H p) (Fin.append p w) →
      Disk a b H (ring (p 0) (p (Fin.last (m+1))) w) := by
  rintro E V _ m n a b p w H e row ⟨F,fin,ne,c,d,q,old⟩
  obtain ⟨l,r,edges⟩ := build row c d q
  refine ⟨Option F,inferInstance,inferInstance,l,r,frame m q,?_,around row edges w old.around⟩
  intro z s
  rw [reattach row edges,← old.law]
  unfold cycle
  apply forall_congr'
  intro x
  rw [word_split row,rimSum]
  rw [add_assoc _ (∑ i, (x (p i.castSucc) + x (p i.succ)) * z (e i)),add_comm (∑ i, (x (p i.castSucc) + x (p i.succ)) * z (e i))]

theorem plane :
    ∀ {E V : Type} [Fintype E] [Fintype V] {n : ℕ} (a b : E → V) (H : Set E)
      (A : Set V) (p : Fin n → V), Fit a b H A p → Disk a b H p := by
  intro E V _ _ n a b H A p fit
  let rules : Rules a b (fun {_} H p ↦ Disk a b H p) :=
    ⟨blank a b,extra a b,turn a b,isolated a b,fun p w H e row _ ↦ stitch a b p w H e row⟩
  exact inductionRule a b (fun {_} H p ↦ Disk a b H p) rules H A p fit

end GroupOptimization.DeltaModularIP.Shared.Faces

end

/-! # The ordered dual on the graph after omitting the small regions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

open Torso

theorem copy :
    open Scenery in
    ∀ {E V I : Type} {n : ℕ} (a b : E → V) (H : Set E) (l r : I → V) (L : Set I)
      (Z : Set V) (p : Fin n → V),
      Fit a b H Z p → vertices l r L ⊆ Z → Agrees l r L Z a b H → Fit l r L Z p := by
  intro E V I n a b H l r L Z p fit inside agree
  have change (S : Set V) (sub : S ⊆ Z) (t : Tied l r L S) : Tied a b H S := by
    intro x h
    apply t x
    intro u hu v hv edge
    by_cases eq : u = v
    · rw [eq]
    exact h u hu v hv ((agree u (sub hu) v eq).mp edge)
  refine ⟨inside,fit.inj,fit.rim,?_,?_⟩
  · intro S sub live
    have le : fringe a b H (Z \ S) S ⊆ fringe l r L (Z \ S) S := by
      rintro y ⟨hy,x,hx,edge⟩
      have ne : x ≠ y := fun eq ↦ hy.2 (eq ▸ hx)
      exact ⟨hy,x,hx,(agree x (sub hx).1 y ne).mpr edge⟩
    have ge : fringe l r L (Z \ S) S ⊆ fringe a b H (Z \ S) S := by
      rintro y ⟨hy,x,hx,edge⟩
      have ne : x ≠ y := fun eq ↦ hy.2 (eq ▸ hx)
      exact ⟨hy,x,hx,(agree x (sub hx).1 y ne).mp edge⟩
    rw [Set.Subset.antisymm ge le]
    exact fit.four S sub live
  intro S hs T ht left right
  exact fit.flat S hs T ht (change S hs left) (change T ht right)

theorem realize :
    open Scenery in
    ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ}
      {W : Drawing G.a G.b (ordinary G o) h} {p : Fin 4 → V} {Z : Set V},
      CompassData G o h W p → Core G o p Z →
      let H := roads G.a G.b (ordinary G o) {o}ᶜ Z
      Disk Prod.fst Prod.snd H p ∧
        ∀ {I : Type} [Fintype I] (l r : I → V) (L : Set I),
          vertices l r L ⊆ Z → Agrees l r L Z Prod.fst Prod.snd H → Disk l r L p := by
  intro E V _ G o h W p Z data core H
  have hit : vertices Prod.fst Prod.snd H ⊆ Z := by
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.1
    exact he.2.1
  have fit : Fit Prod.fst Prod.snd H Z p :=
    ⟨hit,data.distinct,core.corners,core.four,core.flat⟩
  exact ⟨plane _ _ _ _ _ fit,fun l r L inside agree ↦
    plane l r L Z p (copy _ _ H l r L Z p fit inside agree)⟩

end GroupOptimization.DeltaModularIP.Shared.Faces

end
