import GroupOptimization.DeltaModularIP.Shared.Rooms.Raw

/-! # A cycle through four connected sectors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sectors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

structure Frame (a b : E → V) (H : Set E) (Q : Fin 4 → Set V) : Prop where
  sep : Pairwise fun i j ↦ Disjoint (Q i) (Q j)
  tied : ∀ i, Tied a b H (Q i)
  link : ∀ i, touch a b H (Q i) (Q (finRotate 4 i))

structure Circuit (a b : E → V) (H : Set E) (Q : Fin 4 → Set V)
    (z : Fin (n+1) → V) (e : Fin (n+1) → E) : Prop where
  loop : Loop a b H z e
  sub : Set.range z ⊆ ⋃ i, Q i
  path : ∀ i, Tied a b (Set.range e) (Q i ∩ Set.range z)
  order : ∃ j : Fin 4 → Fin (n+1), StrictMono j ∧ ∀ i, z (j i) ∈ Q i

structure Row (a b : E → V) (H : Set E) (s t : V) (l : Fin n → V) : Prop where
  pos : 0 < n
  inj : Injective l
  steps : ∀ i j, i.val+1 = j.val → Adj a b H (l i) (l j)
  start : ∀ i, i.val = 0 → l i = s
  last : ∀ i, i.val+1 = n → l i = t

end GroupOptimization.DeltaModularIP.Shared.Sectors

end

/-! # Opposite contacts force different sides -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sectors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def half (c d : E → F) (H : Set E) (t : Bits F) (e : Fin (n+1) → E) (u : ZMod 2) :=
  side c d H t u ∪ Set.range e

structure Opposite (a b : E → V) (H : Set E) (Q : Fin 4 → Set V) (I O : Set V) : Prop where
  inner : Tied a b H I
  outer : Tied a b H O
  apart : Disjoint I O
  outI : Disjoint I (⋃ i, Q i)
  outO : Disjoint O (⋃ i, Q i)
  north : touch a b H I (Q 0)
  east : touch a b H O (Q 1)
  south : touch a b H I (Q 2)
  west : touch a b H O (Q 3)

end GroupOptimization.DeltaModularIP.Shared.Sectors

end

/-! # The two sets of opposite contacts lie on different sides -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sectors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem inverse (reg : Region a b H z c d t 1 A) :
    Region a b H z c d t 0 (closed z A)ᶜ := by
  refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ hx (Or.inr hy),?_⟩
  intro v hv i hi hit
  obtain ⟨eq,same⟩ := reg.inc v hv i hi hit
  refine ⟨?_,same⟩
  simp only [Set.mem_compl_iff,closed,Set.mem_union,hv,or_false,eq]
  exact (by decide : ∀ x : ZMod 2, ¬ x = 1 ↔ x = 0) _

theorem dichotomy (pg : Page a b H p c d q z e t A)
    (tied : Tied a b H S) (dis : Disjoint S (Set.range z)) :
    S ⊆ A ∨ Disjoint S (closed z A) := by
  by_cases h : (S ∩ A).Nonempty
  · exact Or.inl ((attach pg.row pg.col pg.reg).2.2.1 S tied dis h)
  exact Or.inr (Set.disjoint_left.mpr fun i hi v ↦ v.elim
    (fun a ↦ h ⟨i,hi,a⟩) (Set.disjoint_left.mp dis hi))

theorem split_of (deny : (
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
      {c d : E → F} {q : Fin (m+1) → F} {z : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A : Set V} {Q : Fin 4 → Set V} {I O : Set V},
      ∀ u, Color c d H q e t → Region a b H z c d t u A →
      PairRepair.DiskOrder a b (half c d H t e u) z → Frame a b H Q →
      Circuit a b H Q z e → Opposite a b H Q I O → I ⊆ A → O ⊆ A → False)) :
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {z : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A : Set V} {Q : Fin 4 → Set V} {I O : Set V},
      Faces.Witness a b H p c d q → Page a b H p c d q z e t A →
      Frame a b H Q → Circuit a b H Q z e → Opposite a b H Q I O →
      (I ⊆ A ∧ Disjoint O (closed z A)) ∨ (O ⊆ A ∧ Disjoint I (closed z A)) := by
  intro E V F _ m n a b H p c d q z e t A Q I O wit pg fr circ opp
  have ord := order wit pg.row pg.col pg.sep
  rcases dichotomy pg opp.inner (opp.outI.mono_right circ.sub) with hi|hi <;>
    rcases dichotomy pg opp.outer (opp.outO.mono_right circ.sub) with ho|ho
  · exact (deny 1 pg.col pg.reg (ord 1) fr circ opp hi ho).elim
  · exact Or.inl ⟨hi,ho⟩
  · exact Or.inr ⟨ho,hi⟩
  exact (deny 0 pg.col (inverse pg.reg) (ord 0) fr circ opp
    (fun _ h ↦ Set.disjoint_left.mp hi h) (fun _ h ↦ Set.disjoint_left.mp ho h)).elim

end GroupOptimization.DeltaModularIP.Shared.Sectors

end

/-! # Contiguous rows of a circuit -/

namespace GroupOptimization.DeltaModularIP.Shared.Sectors.DrawingProof

open WallGraph Carve

variable {E V : Type} {a b : E → V} {H : Set E} {Q : Fin 4 → Set V}
    {m n : ℕ} {z : Fin (n+1) → V} {e : Fin (n+1) → E}

theorem fromWalk {s t : V} (path : Walk a b H z) (start : z 0 = s)
    (last : z (Fin.last n) = t) : Row a b H s t z := by
  refine ⟨Nat.succ_pos _,path.1,?_,?_,?_⟩
  · intro i j eq
    let k : Fin n := ⟨i.val,by omega⟩
    rw [show i = k.castSucc from Fin.ext rfl,show j = k.succ from Fin.ext eq.symm]
    exact path.2 k
  · intro i eq
    rw [show i = 0 from Fin.ext eq,start]
  intro i eq
  rw [show i = Fin.last n from Fin.ext (Nat.succ.inj eq),last]

theorem close {s t : V} (row : Row a b H s t z) (back : Adj a b H t s) :
    ∀ i, Adj a b H (z i) (z (finRotate (n+1) i)) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [show finRotate _ (Fin.last n) = 0 by simp,row.last _ rfl,row.start _ rfl]
    exact back
  | cast i =>
    rw [show finRotate _ i.castSucc = i.succ by simp]
    exact row.steps _ _ rfl

theorem appendRange (x : Fin m → V) (y : Fin n → V) :
    Set.range (Fin.append x y) = Set.range x ∪ Set.range y := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i,(Fin.append_left ..).symm⟩
    | right i => exact Or.inr ⟨i,(Fin.append_right ..).symm⟩
  rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact ⟨i.castAdd n,Fin.append_left ..⟩
  exact ⟨i.natAdd m,Fin.append_right ..⟩

private theorem rotateNext (x y : Fin (n+1)) (eq : x.val+1 = y.val) :
    finRotate _ x = y := by
  let i : Fin n := ⟨x.val,by omega⟩
  rw [show x = i.castSucc from Fin.ext rfl,show y = i.succ from Fin.ext eq.symm]
  simp

theorem segment (loop : Loop a b H z e) (p : Fin (m+1) → V)
    (f : Fin (m+1) → Fin (n+1)) (d : ℕ) (index : ∀ i, (f i).val = d + i.val)
    (value : ∀ i, z (f i) = p i) : Tied a b (Set.range e) (Set.range p) := by
  intro w flat
  have same (i) : w (p 0) = w (p i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      apply ih.trans
      apply flat _ (Set.mem_range_self _) _ (Set.mem_range_self _)
      have eq : finRotate _ (f i.castSucc) = f i.succ := by
        apply rotateNext
        rw [index,index,Fin.val_castSucc,Fin.val_succ,add_assoc]
      refine ⟨_,Set.mem_range_self (f i.castSucc),?_⟩
      simpa only [eq,value] using loop.join (f i.castSucc)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (same i).symm.trans (same j)

theorem build {k : Fin 4 → ℕ} {p : ∀ i, Fin (k i + 1) → V}
    (frame : Frame a b H Q) (sub : ∀ i, Set.range (p i) ⊆ Q i)
    (loop : Loop a b H z e) (all : Set.range z ⊆ ⋃ i, Set.range (p i))
    (d : Fin 4 → ℕ) (mono : StrictMono d)
    (places : ∀ i, ∃ f : Fin (k i + 1) → Fin (n+1),
      (∀ j, (f j).val = d i + j.val) ∧ (∀ j, z (f j) = p i j)) :
    Circuit a b H Q z e := by
  choose f index value using places
  refine ⟨loop,all.trans (Set.iUnion_mono sub),?_,fun i ↦ f i 0,?_,?_⟩
  · intro i
    have eq : Q i ∩ Set.range z = Set.range (p i) := by
      apply Set.Subset.antisymm
      · rintro v ⟨hi,hv⟩
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (all hv)
        have same : i = j := by
          by_contra ne
          exact Set.disjoint_left.mp (frame.sep ne) hi (sub j hj)
        exact same.symm ▸ hj
      rintro v ⟨j,rfl⟩
      exact ⟨sub i (Set.mem_range_self j),_,value i j⟩
    rw [eq]
    exact segment loop (p i) (f i) (d i) (index i) (value i)
  · intro i j lt
    exact Fin.lt_def.mpr (by simpa only [index,Fin.val_zero,add_zero] using mono lt)
  intro i
  rw [value]
  exact sub i (Set.mem_range_self _)

end GroupOptimization.DeltaModularIP.Shared.Sectors.DrawingProof

/-! # A circuit following all four sectors in order -/

namespace GroupOptimization.DeltaModularIP.Shared.Sectors

open WallGraph Rooms DrawingProof

theorem draw_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular Carve in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E}
      (z : Fin (n+1) → V), 2 ≤ n → Injective z → (∀ i, Adj a b H (z i) (z (finRotate _ i))) →
      ∃ e, Loop a b H z e) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular Carve in
    ∀ {E V : Type} {n m : ℕ} {a b : E → V} {H : Set E}
      {s t w v : V} {l : Fin n → V} {r : Fin m → V},
      Row a b H s t l → Row a b H w v r → Disjoint (Set.range l) (Set.range r) →
      Adj a b H t w → Row a b H s v (Fin.append l r)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular Carve in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {Q : Fin 4 → Set V},
      Frame a b H Q → ∃ (n : ℕ) (z : Fin (n+1) → V) (e : Fin (n+1) → E), Circuit a b H Q z e) := by
  intro label glue E V a b H Q frame
  obtain ⟨b₀,hb₀,a₁,ha₁,link₀⟩ := frame.link 0
  obtain ⟨b₁,hb₁,a₂,ha₂,link₁⟩ := frame.link 1
  obtain ⟨b₂,hb₂,a₃,ha₃,link₂⟩ := frame.link 2
  obtain ⟨b₃,hb₃,a₀,ha₀,link₃⟩ := frame.link 3
  obtain ⟨k₀,p₀,w₀,s₀,t₀,h₀⟩ := travel a b H (Q 0) (frame.tied 0) a₀ ha₀ b₀ hb₀
  obtain ⟨k₁,p₁,w₁,s₁,t₁,h₁⟩ := travel a b H (Q 1) (frame.tied 1) a₁ ha₁ b₁ hb₁
  obtain ⟨k₂,p₂,w₂,s₂,t₂,h₂⟩ := travel a b H (Q 2) (frame.tied 2) a₂ ha₂ b₂ hb₂
  obtain ⟨k₃,p₃,w₃,s₃,t₃,h₃⟩ := travel a b H (Q 3) (frame.tied 3) a₃ ha₃ b₃ hb₃
  have first := glue (fromWalk w₀ s₀ t₀) (fromWalk w₁ s₁ t₁)
    ((frame.sep (show (0 : Fin 4) ≠ 1 by decide)).mono h₀ h₁) link₀
  have second := glue (fromWalk w₂ s₂ t₂) (fromWalk w₃ s₃ t₃)
    ((frame.sep (show (2 : Fin 4) ≠ 3 by decide)).mono h₂ h₃) link₂
  have dis : Disjoint (Set.range (Fin.append p₀ p₁)) (Set.range (Fin.append p₂ p₃)) := by
    rw [appendRange,appendRange,Set.disjoint_union_left,Set.disjoint_union_right,
      Set.disjoint_union_right]
    exact ⟨⟨(frame.sep (by decide : (0 : Fin 4) ≠ 2)).mono h₀ h₂,
      (frame.sep (by decide : (0 : Fin 4) ≠ 3)).mono h₀ h₃⟩,
      (frame.sep (by decide : (1 : Fin 4) ≠ 2)).mono h₁ h₂,
      (frame.sep (by decide : (1 : Fin 4) ≠ 3)).mono h₁ h₃⟩
  have row := glue first second dis link₁
  let N := (k₀+1+(k₁+1)) + (k₂+1+k₃)
  let z := Fin.append (Fin.append p₀ p₁) (Fin.append p₂ p₃)
  obtain ⟨e,loop⟩ := label (n := N) z (by unfold N; omega) row.inj (close (n := N) row link₃)
  let k : Fin 4 → ℕ := ![k₀,k₁,k₂,k₃]
  let p : ∀ i : Fin 4, Fin (k i + 1) → V :=
    Fin.cons p₀ (Fin.cons p₁ (Fin.cons p₂ (Fin.cons p₃ (fun i ↦ Fin.elim0 i))))
  let d : Fin 4 → ℕ := ![0,k₀+1,k₀+1+(k₁+1),k₀+1+(k₁+1)+(k₂+1)]
  refine ⟨N,z,e,build (p := p) frame ?_ loop ?_ d ?_ ?_⟩
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    exact h₃
  · unfold z
    rw [appendRange,appendRange,appendRange]
    rintro v ((h|h)|(h|h))
    · exact Set.mem_iUnion.mpr ⟨0,h⟩
    · exact Set.mem_iUnion.mpr ⟨1,h⟩
    · exact Set.mem_iUnion.mpr ⟨2,h⟩
    exact Set.mem_iUnion.mpr ⟨3,h⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [d]
  intro i
  fin_cases i
  · refine ⟨fun j ↦ (j.castAdd (k₁+1)).castAdd (k₂+1+(k₃+1)),?_,?_⟩
    · exact fun j ↦ (zero_add j.val).symm
    intro j
    exact (Fin.append_left ..).trans (Fin.append_left ..)
  · refine ⟨fun j ↦ (j.natAdd (k₀+1)).castAdd (k₂+1+(k₃+1)),fun _ ↦ rfl,?_⟩
    intro j
    exact (Fin.append_left ..).trans (Fin.append_right ..)
  · refine ⟨fun j ↦ (j.castAdd (k₃+1)).natAdd (k₀+1+(k₁+1)),fun _ ↦ rfl,?_⟩
    intro j
    exact (Fin.append_right ..).trans (Fin.append_left ..)
  refine ⟨fun j ↦ (j.natAdd (k₂+1)).natAdd (k₀+1+(k₁+1)),?_,?_⟩
  · exact fun j ↦ (add_assoc (k₀+1+(k₁+1)) (k₂+1) j.val).symm
  intro j
  exact (Fin.append_right ..).trans (Fin.append_right ..)

end GroupOptimization.DeltaModularIP.Shared.Sectors

/-! # Two disjoint pairs of opposite contacts cannot both lie on one side -/

namespace GroupOptimization.DeltaModularIP.Shared.Sectors

open Relations WallGraph Carve Rooms
open scoped Classical

theorem trim :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Angular in
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
      {c d : E → F} {q : Fin m → F} {z : Fin (n+1) → V} {e : Fin (n+1) → E}
      {t : Bits F} {u : ZMod 2} {A S : Set V},
      Loop a b H z e → Color c d H q e t → Region a b H z c d t u A →
      Tied a b H S → Tied a b (Set.range e) (S ∩ Set.range z) →
      (S ∩ Set.range z).Nonempty → Tied a b (half c d H t e u) (S ∩ closed z A) := by
  rintro E V F m n a b H c d q z e t u A S loop color reg tied rim ⟨r,hr,hz⟩ w flat
  obtain ⟨near,ends,_⟩ := attach loop color reg
  let f : Bits V := fun x ↦ if x ∈ A then w x else w r
  have agrees (x) (hx : x ∈ S ∩ closed z A) : f x = w x := by
    by_cases ha : x ∈ A
    · exact ite_eq_left ha
    refine (ite_eq_right ha).trans (rim w ?_ _ ⟨hr,hz⟩ _ ⟨hx.1,hx.2.resolve_left ha⟩)
    rintro i hi j hj ⟨l,hl,edge⟩
    exact flat _ ⟨hi.1,Or.inr hi.2⟩ _ ⟨hj.1,Or.inr hj.2⟩ ⟨l,Or.inr hl,edge⟩
  have step (i) (hi : i ∈ H) (l : a i ∈ S) (r : b i ∈ S) : f (a i) = f (b i) := by
    by_cases touch : a i ∈ A ∨ b i ∈ A
    · have hit := near (show i ∈ fringe a b H A from ⟨hi,touch⟩)
      have left : a i ∈ S ∩ closed z A := ⟨l,(ends hit).2.1⟩
      have right : b i ∈ S ∩ closed z A := ⟨r,(ends hit).2.2⟩
      rw [agrees _ left,agrees _ right]
      exact flat _ left _ right ⟨i,Or.inl hit,Or.inl ⟨rfl,rfl⟩⟩
    rw [not_or] at touch
    exact (ite_eq_right touch.1).trans (ite_eq_right touch.2).symm
  intro x hx y hy
  rw [← agrees _ hx,← agrees _ hy]
  apply tied f _ _ hx.1 _ hy.1
  rintro _ h _ g ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact step i hi h g
  exact (step i hi g h).symm

private theorem linked {E V : Type} {a b : E → V} {H : Set E} {S T : Set V}
    (s : Tied a b H S) (t : Tied a b H T) (edge : touch a b H S T) :
    Tied a b H (S ∪ T) := by
  obtain ⟨x,hx,y,hy,hit⟩ := edge
  have tied := (s.adjoin hx hit).merge t ⟨y,Set.mem_insert _ _,hy⟩
  rwa [Set.insert_union,Set.insert_eq_of_mem (Set.mem_union_right S hy)] at tied

theorem same :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Angular in
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
      {c d : E → F} {q : Fin (m+1) → F} {z : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A : Set V} {Q : Fin 4 → Set V} {I O : Set V},
      ∀ u, Color c d H q e t → Region a b H z c d t u A →
      PairRepair.DiskOrder a b (half c d H t e u) z → Frame a b H Q →
      Circuit a b H Q z e → Opposite a b H Q I O → I ⊆ A → O ⊆ A → False := by
  intro E V F m n a b H c d q z e t A Q I O u col reg disk frame circ opp si so
  obtain ⟨j,mono,atQ⟩ := circ.order
  let D (B : Set V) (i : Fin 4) := (B ∪ Q i) ∩ closed z A
  have atD (B) (i) : z (j i) ∈ D B i :=
    ⟨Or.inr (atQ i),Or.inr (Set.mem_range_self _)⟩
  have part (B : Set V) (sub : B ⊆ A) (bt : Tied a b H B) (i)
      (edge : touch a b H B (Q i)) : Tied a b (half c d H t e u) (D B i) := by
    apply trim circ.loop col reg (linked bt (frame.tied i) edge)
    · have eq : (B ∪ Q i) ∩ Set.range z = Q i ∩ Set.range z := by
        rw [Set.union_inter_distrib_right,(reg.dis.mono_left sub).inter_eq,Set.empty_union]
      rw [eq]
      exact circ.path i
    exact ⟨z (j i),Or.inr (atQ i),Set.mem_range_self _⟩
  have pair (B : Set V) (sub : B ⊆ A) (bt : Tied a b H B) (i k)
      (edge : touch a b H B (Q i)) (edge' : touch a b H B (Q k)) :
      Tied a b (half c d H t e u) (D B i ∪ D B k) := by
    apply (part B sub bt i edge).merge (part B sub bt k edge')
    obtain ⟨x,hx,_⟩ := edge
    exact ⟨x,⟨Or.inl hx,Or.inl (sub hx)⟩,Or.inl hx,Or.inl (sub hx)⟩
  have sep (i k : Fin 4) (ne : i ≠ k) : Disjoint (D I i) (D O k) := by
    apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
    rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
    exact ⟨⟨opp.apart,opp.outI.mono_right (Set.subset_iUnion Q k)⟩,
      (opp.outO.mono_right (Set.subset_iUnion Q i)).symm,frame.sep ne⟩
  have dis : Disjoint (D I 0 ∪ D I 2) (D O 1 ∪ D O 3) := by
    simp only [Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨sep _ _ (by decide),sep _ _ (by decide)⟩,sep _ _ (by decide),sep _ _ (by decide)⟩
  exact disk.avoid _ _ (pair I si opp.inner 0 2 opp.north opp.south)
    (pair O so opp.outer 1 3 opp.east opp.west) dis (j 0) (j 1) (j 2) (j 3)
    (mono (by decide)) (mono (by decide)) (mono (by decide))
    (Or.inl (atD I 0)) (Or.inl (atD O 1)) (Or.inr (atD I 2)) (Or.inr (atD O 3))

end GroupOptimization.DeltaModularIP.Shared.Sectors

/-! # Labelling cyclic walks and concatenating disjoint rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Sectors

theorem label :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Rooms in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E}
      (z : Fin (n+1) → V), 2 ≤ n → Injective z → (∀ i, Adj a b H (z i) (z (finRotate _ i))) →
      ∃ e, Loop a b H z e := by
  intro E V n a b H z large inj step
  choose e sub join using step
  have turn (i : Fin (n+1)) :
      (finRotate _ i).val = i.val+1 ∨ (i.val = n ∧ (finRotate _ i).val = 0) := by
    cases i using Fin.lastCases <;> simp
  have noReverse (i j : Fin (n+1)) (x : z i = z (finRotate _ j))
      (y : z (finRotate _ i) = z j) : False := by
    have u := turn i
    have v := turn j
    rw [inj y] at u
    rw [← inj x] at v
    omega
  refine ⟨e,inj,?_,Set.range_subset_iff.mpr sub,join⟩
  intro i j eq
  have left := join i
  rw [eq] at left
  rcases left with ⟨l,r⟩|⟨l,r⟩ <;> rcases join j with ⟨x,y⟩|⟨x,y⟩
  · exact inj (l.symm.trans x)
  · exact (noReverse i j (l.symm.trans x) (r.symm.trans y)).elim
  · exact (noReverse i j (r.symm.trans y) (l.symm.trans x)).elim
  exact inj (r.symm.trans y)

theorem glue :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Rooms in
    ∀ {E V : Type} {n m : ℕ} {a b : E → V} {H : Set E}
      {s t w v : V} {l : Fin n → V} {r : Fin m → V},
      Row a b H s t l → Row a b H w v r → Disjoint (Set.range l) (Set.range r) →
      Adj a b H t w → Row a b H s v (Fin.append l r) := by
  intro E V n m a b H s t w v l r left right dis edge
  have apart (i j) : l i ≠ r j := fun eq ↦
    Set.disjoint_left.mp dis (Set.mem_range_self i) ⟨j,eq.symm⟩
  have ln := left.pos
  have rm := right.pos
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro eq
    · rw [left.inj eq]
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    rw [right.inj eq]
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd] <;> intro eq
    · exact left.steps _ _ eq
    · rw [left.last _ (by omega),right.start _ (by omega)]
      exact edge
    · omega
    exact right.steps _ _ (by omega)
  · intro i
    cases i using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd] <;> intro eq
    · exact left.start _ eq
    omega
  intro i
  cases i using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd] <;> intro eq
  · omega
  exact right.last _ (by omega)

end GroupOptimization.DeltaModularIP.Shared.Sectors

/-! # The cyclic order of the four contacts separates the two connected sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Sectors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem draw :
    ∀ {E V : Type} {a b : E → V} {H : Set E} {Q : Fin 4 → Set V},
      Frame a b H Q → ∃ (n : ℕ) (z : Fin (n+1) → V) (e : Fin (n+1) → E), Circuit a b H Q z e := draw_of label glue

theorem separate :
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {z : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A : Set V} {Q : Fin 4 → Set V} {I O : Set V},
      Faces.Witness a b H p c d q → Page a b H p c d q z e t A →
      Frame a b H Q → Circuit a b H Q z e → Opposite a b H Q I O →
      (I ⊆ A ∧ Disjoint O (closed z A)) ∨ (O ⊆ A ∧ Disjoint I (closed z A)) := split_of same

end GroupOptimization.DeltaModularIP.Shared.Sectors

end
