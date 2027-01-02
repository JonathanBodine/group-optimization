import GroupOptimization.DeltaModularIP.Shared.BoxGrid.BoxModels
import GroupOptimization.DeltaModularIP.Shared.Interior.Stars

/-! # Reading the differences between connected branch sets -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Relations Function Grid
open scoped Classical

theorem branchMinor :
    open Finset Matrix Module Binary Cap Saturation in
    open Replication Interior in
    ∀ {E V I J : Type} (a z : E → V) (s t : I → J) (A : J → Set V),
      Distinct s t → Separate A → (∀ j, (A j).Nonempty) → (∀ j, Tied a z (A j)) →
      (∀ i, Bridge a z (A (s i)) (A (t i))) →
        HasMinor (LinearMap.range (Clique.cuts a z)) (LinearMap.range (Clique.cuts s t)) := by
  intro E V I J a z s t A distinct separate inhabited tied bridge
  unfold Bridge at bridge
  choose l ends using bridge
  choose v inside using inhabited
  let P : Set E := {e | ∃ j, a e ∈ A j ∧ z e ∈ A j}
  have inj : Injective l := by
    intro i j eq
    apply distinct.2
    have h := ends i
    rw [eq] at h
    rcases h with ⟨u,w⟩|⟨u,w⟩ <;> rcases ends j with ⟨b,c⟩|⟨b,c⟩
    · exact .inl ⟨separate _ _ _ u b,separate _ _ _ w c⟩
    · exact .inr ⟨separate _ _ _ u b,separate _ _ _ w c⟩
    · exact .inr ⟨separate _ _ _ w c,separate _ _ _ u b⟩
    · exact .inl ⟨separate _ _ _ w c,separate _ _ _ u b⟩
  have off (i) : l i ∉ P := by
    rintro ⟨j,b,c⟩
    apply distinct.1
    rcases ends i with ⟨u,w⟩|⟨u,w⟩
    · exact (separate _ _ _ u b).trans (separate _ _ _ c w)
    · exact (separate _ _ _ w c).trans (separate _ _ _ b u)
  have evaluate (x : Bits V) (y : Bits J) (eq : ∀ j, ∀ u ∈ A j, x u = y j) :
      Clique.cuts a z x ∘ l = Clique.cuts s t y := by
    funext i
    change x (a (l i)) + x (z (l i)) = y (s i) + y (t i)
    rcases ends i with ⟨u,w⟩|⟨u,w⟩
    · rw [eq _ _ u,eq _ _ w]
    · rw [eq _ _ u,eq _ _ w,add_comm]
  refine (readMinor _ _).mpr ⟨P,l,inj,off,?_⟩
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,zero,rfl⟩
    refine ⟨x ∘ v,(evaluate x (x ∘ v) ?_).symm⟩
    intro j u hu
    refine tied j x ?_ _ hu _ (inside j)
    intro e b c
    have h : x (a e) + x (z e) = 0 := zero e ⟨j,b,c⟩
    exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)
  rintro ⟨y,rfl⟩
  let x : Bits V := fun u ↦ if h : ∃ j, u ∈ A j then y h.choose else 0
  have eq (j) (u) (hu : u ∈ A j) : x u = y j := by
    have h : ∃ k, u ∈ A k := ⟨j,hu⟩
    exact (dite_eq_left h).trans (congrArg y (separate _ _ _ h.choose_spec hu))
  refine ⟨_,⟨x,rfl⟩,?_,evaluate x y eq⟩
  rintro e ⟨j,b,c⟩
  change x (a e) + x (z e) = 0
  rw [eq _ _ b,eq _ _ c,CharTwo.add_self_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # The exterior of a square as one connected apex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

theorem cliqueMinor :
    ∀ {E V : Type} {m : ℕ} (a z : E → V) (A : Fin m → Set V),
      Separate A → (∀ i, (A i).Nonempty) → (∀ i, Tied a z (A i)) →
      (∀ i j, i ≠ j → Bridge a z (A i) (A j)) →
      HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient m) := cliqueMinor_of_branch branchMinor

theorem coneMinor :
    ∀ {E V : Type} {m : ℕ} (a z : E → V) (A : Vertex m → Set V) (D : Set V),
      Separate A → (∀ i, (A i).Nonempty) → (∀ i, Tied a z (A i)) →
      D.Nonempty → Tied a z D → (∀ i, Disjoint (A i) D) →
      (∀ e, Bridge a z (A (left e)) (A (right e))) → (∀ i, Bridge a z (A i) D) →
      HasMinor (LinearMap.range (Clique.cuts a z)) (Prune.cone m) := coneMinor_of_branch branchMinor

theorem Box.mem_closed {B : Box n d} (h : B.between v) : B.closed v :=
  ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩

theorem tiles :
    ∀ {E : Type} {n d m : ℕ} (a z : E → Vertex n) (B : Box n (size d m)),
      Ordinary a z → Safe a z B →
      (∃ i, Local a z (tile B i)) ∨ HasMinor (LinearMap.range (Clique.cuts a z)) (Prune.cone m) := by
  intro E n d m a z B ord safe
  by_cases some : ∃ i, Local a z (tile B i)
  · exact .inl some
  right
  let A : Vertex m → Set (Vertex n) := fun i ↦ {v | (tile B i).closed v}
  let D : Set (Vertex n) := {v | ¬ B.between v}
  obtain ⟨separate,nonempty,inside,step⟩ := tilePartition B
  refine coneMinor a z A D separate nonempty (fun i ↦ (rectangles a z _ ord).1)
    ⟨(0,0),fun h ↦ (Nat.not_lt_zero _) h.1⟩ (rectangles a z _ ord).2
    (fun i ↦ Set.disjoint_left.mpr (fun v h out ↦ out (inside i v h))) ?_ ?_
  · intro e
    obtain ⟨x,hx,y,hy,adj⟩ := step e
    obtain ⟨l,⟨u,v⟩|⟨u,v⟩⟩ := adjacentBridge a z ord x y adj
    · exact ⟨l,.inl ⟨u.symm ▸ hx,v.symm ▸ hy⟩⟩
    exact ⟨l,.inr ⟨u.symm ▸ hy,v.symm ▸ hx⟩⟩
  intro i
  have fail : ¬ Local a z (tile B i) := fun h ↦ some ⟨i,h⟩
  unfold Local at fail
  push Not at fail
  obtain ⟨e,ha|hz,jump⟩ := fail
  · have mem : a e ∈ A i := Box.mem_closed ha
    exact ⟨e,.inl ⟨mem,fun h ↦ jump (safe e (Box.mem_closed (inside _ _ mem))
      (Box.mem_closed h))⟩⟩
  have mem : z e ∈ A i := Box.mem_closed hz
  exact ⟨e,.inr ⟨fun h ↦ jump (safe e (Box.mem_closed h)
    (Box.mem_closed (inside _ _ mem))),mem⟩⟩

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # Dense jumps force a clique

Choose in each offending tile an orientation and a relative row that
is jumped over. A monochromatic subarray has a single orientation
and row offset. Each selected column band connects through its jumps
while avoiding all selected horizontal rows.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

theorem railConnected :
    ∀ {E : Type} {n p : ℕ} (a z : E → Vertex n) (R C : Bands n p)
      (h : Fin p → Fin (n+1)), Ordinary a z → Stops R h → Jumps a z R C h →
      ∀ j, Tied a z (rail C h j) := railConnected_of_skip skip

theorem crossing :
    ∀ {E : Type} {n p : ℕ} (a z : E → Vertex n) (R C : Bands n p)
      (h : Fin p → Fin (n+1)), Ordinary a z → Stops R h → Jumps a z R C h →
      HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p) := crossing_of_rails railConnected cliqueMinor

theorem avoid_jumps {p k : ℕ} {a z : E → Vertex (size d k)} (ord : Ordinary a z)
    (omitH : ¬ HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p))
    (b : Bool) (t : Fin (d+1)) (r c : Fin (p+1) ↪o Fin (k+1))
    (many : ∀ i j, JumpAt (turn b ∘ a) (turn b ∘ z) d (r i) (c j) t) : False := by
  obtain ⟨R,C,h,stop,edges⟩ := bandsOfJumps _ _ t r c many
  obtain ⟨ordinary,same⟩ := rotation a z b ord
  have sub := crossing _ _ _ _ _ ordinary stop edges
  rw [same] at sub
  exact omitH sub

theorem safeSquare :
    ∀ p d, ∃ n : ℕ, ∀ {E : Type} (a z : E → Vertex n), Ordinary a z →
      ¬ HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p) →
      ∃ B : Box n d, Safe a z B := by
  intro p d
  obtain ⟨k,collect⟩ := Prune.sample (Bool × Fin (d+1)) p
  refine ⟨size d k,?_⟩
  intro E a z ord ex
  by_contra! none
  choose b t step using fun i j ↦ identify a z i j (none _)
  obtain ⟨r,c,⟨o,l⟩,same⟩ := collect (fun v ↦ (b v.1 v.2,t v.1 v.2))
  have at_pair (i j) := step (r i) (c j)
  have aligned (i j) :
      JumpAt (turn o ∘ a) (turn o ∘ z) d (turn o (r i,c j)).1 (turn o (r i,c j)).2 l := by
    obtain ⟨hb,ht⟩ := Prod.mk.inj (same i j)
    rw [← hb,← ht]
    exact at_pair i j
  cases o
  · exact avoid_jumps ord ex false l r c aligned
  exact avoid_jumps ord ex true l c r (fun i j ↦ aligned j i)

theorem localSquare :
    ∀ p d m, ∃ n : ℕ, ∀ {E : Type} (a z : E → Vertex n), Ordinary a z →
      ¬ HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p) →
      (∃ B : Box n d, Local a z B) ∨ HasMinor (LinearMap.range (Clique.cuts a z)) (Prune.cone m) := by
  intro p d m
  obtain ⟨n,find⟩ := safeSquare p (size d m)
  refine ⟨n,?_⟩
  intro E a z ord ex
  obtain ⟨B,safe⟩ := find a z ord ex
  rcases tiles a z B ord safe with ⟨i,clean⟩|cone
  · exact .inl ⟨_,clean⟩
  exact .inr cone

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # Extra edges that cost at most one grid coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Binary Function Relations Grid Replication Interior Block Wing Mark.PanelDuality
open scoped Classical

private theorem cheap_units {E I : Type} [Fintype E] {U : Space E} {P : Set E} {g : I → E}
    (inj : Injective g) (off : ∀ i, g i ∉ P)
    (cheap : ∀ e ∈ P, (∀ y ∈ center U (P ∪ Set.range g)ᶜ, y e = 0) ∨
      ∃ i, ∀ y ∈ center U (P ∪ Set.range g)ᶜ, y e = y (g i)) :
    Units (dual U) P g := by
  intro e he
  have candidate : ∃ w ∈ dual (center U (P ∪ Set.range g)ᶜ),
      Set.EqOn w (Pi.single e 1) P ∧ (w ∘ g = 0 ∨ ∃ i, w ∘ g = Pi.single i 1) := by
    have ne (i) : g i ≠ e := fun h ↦ off i (h.symm ▸ he)
    rcases cheap e he with zero|⟨i,eq⟩
    · refine ⟨Pi.single e 1,mem_dual.mpr ?_,fun _ _ ↦ rfl,.inl ?_⟩
      · intro y hy
        rw [dotProduct_single,mul_one,zero y hy]
      exact funext fun j ↦ Pi.single_eq_of_ne (ne j) _
    refine ⟨Pi.single e 1 + Pi.single (g i) 1,mem_dual.mpr ?_,?_,.inr ⟨i,?_⟩⟩
    · intro y hy
      rw [dotProduct_add,dotProduct_single,dotProduct_single,eq y hy,
        CharTwo.add_self_eq_zero]
    · intro d hd
      have h : d ≠ g i := fun eq ↦ off i (eq ▸ hd)
      simp [h]
    funext j
    simp [Pi.single_apply,ne,inj.eq_iff]
  obtain ⟨w,hw,pin,marked⟩ := candidate
  obtain ⟨x,hx,agree⟩ := dual_center.mp hw
  refine ⟨x,hx,fun d hd ↦ (agree d (fun h ↦ h (.inl hd))).trans (pin hd),?_⟩
  have same : x ∘ g = w ∘ g := funext fun j ↦
    agree _ (fun h ↦ h (.inr (Set.mem_range_self j)))
  rwa [same]

theorem cheapSeries :
    open Finset Matrix Module Cap Saturation in
    ∀ {E I : Type} [Fintype E] [Fintype I] {n : ℕ} (a z : E → Vertex n)
      (l : Edge n → E) (f : I → Edge n),
      Injective l → (∀ e, join a z (l e) (left e) (right e)) → Injective f →
      (∀ e, Cheap f (a e) (z e)) →
      Series (dual (LinearMap.range (Clique.cuts a z))) (copies (dual (gradient n)) f) := by
  intro E I _ _ n a z l f il ends inj cheap
  let U := LinearMap.range (Clique.cuts a z)
  let P := (Set.range l)ᶜ
  let g := l ∘ f
  have val (x : Bits (Vertex n)) (e) : Clique.cuts a z x (l e) = difference n x e := by
    rw [value]
    rcases ends e with ⟨h,k⟩|⟨h,k⟩ <;> simp [Clique.cuts,h,k,add_comm]
  have grid : copies U l = gradient n := by
    unfold Replication.copies U Grid.gradient
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun x ↦ funext (val x))
  have target : pinRead (dual U) P g = copies (dual (gradient n)) f := by
    have eq : center U ∅ = U := by ext; simp [mem_center_iff]
    have d := dual_copies (V := U) (H := ∅) il (fun i ↦ Set.notMem_empty _)
    rw [eq,Set.empty_union,grid] at d
    rw [d,copies_comp]
    rfl
  have off (i) : g i ∉ P := fun h ↦ h (Set.mem_range_self (f i))
  rw [← target]
  apply seriesOfUnits _ _ _ (il.comp inj) off
  apply cheap_units (il.comp inj) off
  have quiet (y) (hy : y ∈ center U (P ∪ Set.range g)ᶜ) :
      ∃ x, Quiet f x ∧ Clique.cuts a z x = y := by
    obtain ⟨⟨x,rfl⟩,zero⟩ := mem_center_iff.mp hy
    refine ⟨x,?_,rfl⟩
    intro e miss
    rw [← val]
    apply zero
    rintro (h|⟨i,hi⟩)
    · exact h (Set.mem_range_self e)
    exact miss ⟨i,il hi⟩
  intro e _
  rcases cheap e with zero|⟨i,eq⟩
  · left
    intro y hy
    obtain ⟨x,hx,rfl⟩ := quiet y hy
    change x (a e) + x (z e) = 0
    rw [zero x hx,CharTwo.add_self_eq_zero]
  refine .inr ⟨i,fun y hy ↦ ?_⟩
  obtain ⟨x,hx,rfl⟩ := quiet y hy
  exact (eq x hx).trans (val x (f i)).symm

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Reading short edges on sparse sets of grid labels -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Grid Interior Relations

variable {I : Type} {n : ℕ} {f : I → Edge n} {v w : Vertex n}

private theorem reverseCheap (h : Cheap f v w) : Cheap f w v := by
  rcases h with eq | ⟨i,read⟩
  · exact .inl fun x hx ↦ (eq x hx).symm
  exact .inr ⟨i,fun x hx ↦ (add_comm _ _).trans (read x hx)⟩

private theorem edgeCheap (e : Edge n)
    (read : ∀ x, Quiet f x → x v + x w = x (left e) + x (right e)) :
    Cheap f v w := by
  by_cases hit : e ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hit
    exact .inr ⟨i,fun x hx ↦ (read x hx).trans (value x _).symm⟩
  exact .inl fun x hx ↦ (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _
    ((read x hx).trans ((value x _).symm.trans (hx e hit)))

private theorem sideCheap (e : Edge n) : Cheap f (left e) (right e) :=
  edgeCheap e fun _ _ ↦ rfl

/-- A missing side identifies two corners. Both diagonals therefore
have the same readings as sides of the square. -/
private theorem diagonals (sparse : Sparse f) (i j : Fin n) :
    Cheap f (i.castSucc,j.castSucc) (i.succ,j.succ) ∧
    Cheap f (i.castSucc,j.succ) (i.succ,j.castSucc) := by
  obtain ⟨e,he,miss⟩ := Set.not_subset.mp (sparse i j)
  have eq (x) (hx : Quiet f x) : x (left e) = x (right e) :=
    (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ ((value x e).symm.trans (hx _ miss))
  simp only [sides,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl|rfl|rfl|rfl
  · simp only [left,right,Sum.elim_inl] at eq
    constructor
    · exact edgeCheap (.inr (i.succ,j)) fun x hx ↦ by rw [eq x hx]; rfl
    exact edgeCheap (.inr (i.castSucc,j)) fun x hx ↦ by rw [← eq x hx,add_comm]; rfl
  · simp only [left,right,Sum.elim_inl] at eq
    constructor
    · exact edgeCheap (.inr (i.castSucc,j)) fun x hx ↦ by rw [← eq x hx]; rfl
    exact edgeCheap (.inr (i.succ,j)) fun x hx ↦ by rw [eq x hx,add_comm]; rfl
  · simp only [left,right,Sum.elim_inr] at eq
    constructor
    · exact edgeCheap (.inl (i,j.succ)) fun x hx ↦ by rw [eq x hx]; rfl
    exact edgeCheap (.inl (i,j.castSucc)) fun x hx ↦ by rw [← eq x hx]; rfl
  simp only [left,right,Sum.elim_inr] at eq
  constructor
  · exact edgeCheap (.inl (i,j.castSucc)) fun x hx ↦ by rw [← eq x hx]; rfl
  exact edgeCheap (.inl (i,j.succ)) fun x hx ↦ by rw [eq x hx]; rfl

private theorem axis {i j : Fin (n+1)} (a : i.val ≤ j.val+1) (b : j.val ≤ i.val+1) :
    i = j ∨ (∃ k : Fin n, i = k.castSucc ∧ j = k.succ) ∨
      (∃ k : Fin n, j = k.castSucc ∧ i = k.succ) := by
  rcases lt_trichotomy i.val j.val with lt | eq | lt
  · exact .inr (.inl ⟨⟨i.val,by omega⟩,rfl,Fin.ext (show j.val = i.val+1 by omega)⟩)
  · exact .inl (Fin.ext eq)
  exact .inr (.inr ⟨⟨j.val,by omega⟩,rfl,Fin.ext (show i.val = j.val+1 by omega)⟩)

theorem short :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {I : Type} {n : ℕ} (f : I → Edge n), Sparse f →
      ∀ v w, near v w → Cheap f v w := by
  rintro I n f sparse ⟨a,b⟩ ⟨c,d⟩ ⟨ac,ca,bd,db⟩
  rcases axis ac ca with rfl | ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;>
    rcases axis bd db with rfl | ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · exact .inl fun _ _ ↦ rfl
  · exact sideCheap (.inr (a,j))
  · exact reverseCheap (sideCheap (.inr (a,j)))
  · exact sideCheap (.inl (i,b))
  · exact (diagonals sparse i j).1
  · exact (diagonals sparse i j).2
  · exact reverseCheap (sideCheap (.inl (i,b)))
  · exact reverseCheap (diagonals sparse i j).2
  exact reverseCheap (diagonals sparse i j).1

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Reading a translated face grid from the dual grid space -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Binary Grid Relations Function

variable {m n : ℕ}

private theorem place_injective (B : Box n (m+1)) : Injective B.place := by
  intro v w eq
  obtain ⟨h,k⟩ := Prod.mk.inj eq
  have r : B.row + v.1.val = B.row + w.1.val := congrArg (@Fin.val n) h
  have c : B.col + v.2.val = B.col + w.2.val := congrArg (@Fin.val n) k
  exact Prod.ext (Fin.ext (Nat.add_left_cancel r)) (Fin.ext (Nat.add_left_cancel c))

private theorem cross_value (B : Box (n+1) (m+1)) (x : Bits (Faces.Face (n+1))) (e : Edge m) :
    Faces.cycle (n+1) x (B.cross e) = difference m (x ∘ B.place) e := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · let k : Fin n := ⟨B.row + i.val,by have := B.fitRow; omega⟩
    exact Faces.value x (.inl (k,B.colMap j))
  let k : Fin n := ⟨B.col + j.val,by have := B.fitCol; omega⟩
  exact Faces.value x (.inr (B.rowMap i,k))

theorem faceGrid :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open Replication Interior in
    ∀ {n m : ℕ} (B : Box n (m+1)),
      copies (dual (gradient n)) B.cross = gradient m := by
  intro n m B
  cases n with
  | zero => have := B.fitRow; omega
  | succ n =>
    rw [← Faces.basis]
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x ∘ B.place,funext fun e ↦ (cross_value B x e).symm⟩
    rintro ⟨x,rfl⟩
    let z := extend B.place x 0
    have eq : z ∘ B.place = x := funext fun v ↦ (place_injective B).extend_apply x 0 v
    refine ⟨_,⟨z,rfl⟩,funext fun e ↦ ?_⟩
    change Faces.cycle (n+1) z (B.cross e) = difference m x e
    rw [cross_value,eq]

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Reading a subcubic graph in a grid of faces

Both diagonals may occur in a cell. After imposing zero on the
unselected ordinary labels, a diagonal has the same reading as
some selected edge or is identically zero.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

theorem allCheap :
    ∀ {E I : Type} {n m : ℕ} (a z : E → Vertex n) (B : Box n m) (f : I → Edge n),
      Local a z B → InteriorLines B f → Sparse f → ∀ e, Cheap f (a e) (z e) := by
  intro E I n m a z B f good lines sparse e
  by_cases h : B.between (a e) ∨ B.between (z e)
  · exact short f sparse _ _ (good e h)
  have quiet := exterior B f lines
  exact .inl fun x hx ↦ (quiet x hx _ (not_or.mp h).1).trans (quiet x hx _ (not_or.mp h).2).symm

theorem drawLocal :
    ∀ {E I : Type} [Fintype E] [Fintype I] {n m : ℕ} (a z : E → Vertex n)
      (B : Box n (m+1)) (X : Space I), contains a z (id : Vertex n → Vertex n) →
      Local a z B → Flexible X m → Series (dual (LinearMap.range (Clique.cuts a z))) X := by
  rintro E I _ _ n m a z B X ⟨l,inj,links⟩ good ⟨g,mono,thin,rfl⟩
  obtain ⟨ic,_,lines,_⟩ := crossings B
  have sub : Set.range (B.cross ∘ g) ⊆ Set.range B.cross := by
    rintro _ ⟨i,rfl⟩
    exact Set.mem_range_self _
  have ins : InteriorLines B (B.cross ∘ g) :=
    ⟨fun i j h ↦ lines.1 i j (sub h),fun i j h ↦ lines.2 i j (sub h)⟩
  have cheap := allCheap _ _ B _ good ins (sparsity B g thin)
  rw [← faceGrid B,copies_comp]
  exact cheapSeries a z l _ inj links (ic.comp mono) cheap

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end
