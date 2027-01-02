import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots

/-! # Nonregularity of parametrized binary readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def presents (U : Space E) (f : X → Bits E) :=
  ∀ z, z ∈ U ↔ ∃ x, f x = z

def limited [Fintype E] (f : X → Bits E) (k : ℕ) :=
  ∃ U : Space E, presents U f ∧ nonregularity U ≤ k

def zeroAt (f : X → Bits E) (A : Set E) (x : X) := ∀ e ∈ A, f x e = 0

def extracts (f : X → Bits E) (g : Y → Bits M) :=
  ∃ (A : Set E) (i : M → E),
    (∀ x, zeroAt f A x → ∃ y, f x ∘ i = g y) ∧
    ∀ y, ∃ x, zeroAt f A x ∧ f x ∘ i = g y

def obstructs [Fintype E] (f : X → Bits E) := ¬ limited f 0

def layer (f : X → Bits E) (p : Fin n → M → E) (i : Fin n) :=
  fun x : {x : X // ∀ j, i < j → ∀ a, f x (p j a) = 0} ↦ f x.val ∘ p i

end GroupOptimization.DeltaModularIP.Shared.Readout

end

/-! # The seven readings in the cycle and ladder tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def seven (x : Bits (Fin 3)) : Bits (Fin 7) :=
  ![x 0,x 1,x 2,x 0 + x 1,x 1 + x 2,x 0 + x 2,x 0 + x 1 + x 2]

abbrev CycleLabel := Fin 2 ⊕ Fin 4 ⊕ Fin 4
abbrev CycleInput := Bits (Fin 2) × Bits (Fin 4)

def cycle (w : CycleInput) : Bits CycleLabel :=
  let m := w.1
  let x := w.2
  Sum.elim m (Sum.elim
    ![x 0+x 1,x 1+x 2,x 2+x 3,x 3+x 0]
    ![x 0+m 0+m 1,x 1+m 1,x 2+m 0,x 3])

abbrev LadderLabel := Fin 3 ⊕ (Bool × Fin 2) ⊕ Fin 3 ⊕ (Bool × Fin 3)
abbrev LadderInput := Bits (Fin 3) × Bits (Bool × Fin 3)

def top (m : Bits (Fin 3)) : Bits (Fin 3) := ![m 0,m 1,m 0+m 1]
def bottom (m : Bits (Fin 3)) : Bits (Fin 3) := ![m 2,0,m 2]

def ladder (p : Equiv.Perm (Fin 3)) (w : LadderInput) : Bits LadderLabel :=
  let m := w.1
  let x := w.2
  Sum.elim m (Sum.elim
    (fun e ↦ x (e.1,e.2.castSucc) + x (e.1,e.2.succ))
    (Sum.elim (fun j ↦ x (false,j) + x (true,j))
      (fun v ↦ x v + if v.1 then bottom m v.2 else top m (p v.2))))

end GroupOptimization.DeltaModularIP.Shared.Readout

end

/-! # Counting independent obstructions in reverse order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def triangular [Zero X] (f : (Fin n → X) → Bits (Fin n × E)) (g : Fin n → X → Bits E) :=
  ∀ i, g i 0 = 0 ∧ (∀ y, g i y = 0 → y = 0) ∧
    ∀ x : Fin n → X, (∀ j, i < j → x j = 0) → (fun e ↦ f x (i,e)) = g i (x i)

def repeatsLadder (f : (Fin n → LadderInput) → Bits (Fin n × LadderLabel))
    (p : Fin n → Equiv.Perm (Fin 3)) :=
  ∀ (x : Fin n → LadderInput) i, (∀ j, i < j → (x j).1 = 0) →
    ∀ e, f x (i,e) = ladder (p i) (x i) e

end GroupOptimization.DeltaModularIP.Shared.Readout

end

/-! # Seven readings from a ladder with an outer sum attachment -/

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Relations

private theorem rail (a b : Fin 3) (ne : a ≠ b) (mid : a = 1 ∨ b = 1) :
    ∃ j : Fin 2, (j.castSucc = a ∧ j.succ = b) ∨ (j.castSucc = b ∧ j.succ = a) := by
  fin_cases a <;> fin_cases b <;> first | decide | contradiction

private def pins (a b e : Fin 3) : Set LadderLabel :=
  {.inl 2, .inr (.inl (true,0)), .inr (.inl (true,1)), .inr (.inr (.inl e)),
    .inr (.inr (.inr (false,a))), .inr (.inr (.inr (false,b)))}

private def labels (a b e : Fin 3) (j : Fin 2) : Fin 7 → LadderLabel :=
  ![.inr (.inr (.inr (true,1))), .inl 0, .inl 1, .inr (.inr (.inl a)),
    .inr (.inl (false,j)), .inr (.inr (.inl b)), .inr (.inr (.inr (false,e)))]

private theorem outerRead (p : Equiv.Perm (Fin 3)) (a b e : Fin 3)
    (ha : p a = 0) (hb : p b = 1) (he : p e = 2) (j : Fin 2)
    (edge : (j.castSucc = a ∧ j.succ = b) ∨ (j.castSucc = b ∧ j.succ = a))
    (w : LadderInput) (h : zeroAt (ladder p) (pins a b e) w) :
    ladder p w ∘ labels a b e j = seven ![w.2 (true,1),w.1 0,w.1 1] := by
  have cancel : ∀ x y : ZMod 2, x+y = 0 → x = y := by decide
  have l : w.2 (true,0) = w.2 (true,1) :=
    cancel _ _ (h (.inr (.inl (true,0))) (by simp [pins]))
  have r : w.2 (true,1) = w.2 (true,2) :=
    cancel _ _ (h (.inr (.inl (true,1))) (by simp [pins]))
  have flat (i : Fin 3) : w.2 (true,i) = w.2 (true,1) := by
    fin_cases i
    · exact l
    · rfl
    · exact r.symm
  have x : w.2 (false,e) = w.2 (true,1) :=
    (cancel _ _ (h (.inr (.inr (.inl e))) (by simp [pins]))).trans (flat e)
  have y : w.2 (false,a) = w.1 0 := by
    have val : w.2 (false,a) + top w.1 (p a) = 0 :=
      h (.inr (.inr (.inr (false,a)))) (by simp [pins])
    rw [ha] at val
    exact cancel _ _ val
  have z : w.2 (false,b) = w.1 1 := by
    have val : w.2 (false,b) + top w.1 (p b) = 0 :=
      h (.inr (.inr (.inr (false,b)))) (by simp [pins])
    rw [hb] at val
    exact cancel _ _ val
  funext i
  fin_cases i
  · exact add_zero _
  · rfl
  · rfl
  · change w.2 (false,a) + w.2 (true,a) = w.2 (true,1) + w.1 0
    rw [y, flat, add_comm]
  · change w.2 (false,j.castSucc) + w.2 (false,j.succ) = w.1 0 + w.1 1
    rcases edge with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v,y,z]
    · rw [u,v,y,z,add_comm]
  · change w.2 (false,b) + w.2 (true,b) = w.2 (true,1) + w.1 1
    rw [z, flat, add_comm]
  · change w.2 (false,e) + top w.1 (p e) = w.2 (true,1) + w.1 0 + w.1 1
    rw [x, he, add_assoc]
    rfl

theorem outer :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ p : Equiv.Perm (Fin 3), p 1 ≠ 2 → extracts (ladder p) seven := by
  intro p notMid
  let a := p.symm 0
  let b := p.symm 1
  let e := p.symm 2
  have ha : p a = 0 := p.apply_symm_apply _
  have hb : p b = 1 := p.apply_symm_apply _
  have he : p e = 2 := p.apply_symm_apply _
  have mid : a = 1 ∨ b = 1 := by
    have which : p 1 = 0 ∨ p 1 = 1 := by omega
    exact which.imp (fun h ↦ p.injective (ha.trans h.symm))
      (fun h ↦ p.injective (hb.trans h.symm))
  obtain ⟨j, edge⟩ := rail a b (fun h ↦ by rw [h, hb] at ha; contradiction) mid
  have read := outerRead p a b e ha hb he j edge
  refine ⟨pins a b e, labels a b e j, fun w h ↦ ⟨_, read w h⟩, ?_⟩
  intro v
  let m : Bits (Fin 3) := ![v 1,v 2,0]
  let u : LadderInput := (m, fun t ↦ if t.1 ∨ t.2 = e then v 0 else top m (p t.2))
  have ae : a ≠ e := by intro eq; rw [eq, he] at ha; contradiction
  have be : b ≠ e := by intro eq; rw [eq, he] at hb; contradiction
  have fits : zeroAt (ladder p) (pins a b e) u := by
    intro i hi
    simp only [pins, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ladder,u,m,ae,be,CharTwo.add_self_eq_zero]
  refine ⟨u, fits, (read u fits).trans (congrArg seven ?_)⟩
  funext i
  fin_cases i <;> rfl

end GroupOptimization.DeltaModularIP.Shared.Readout

/-! # Counting repeated cycles and ladders by their diagonal readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Readout

private theorem attachment (v : Bool × Fin 3) (p : Equiv.Perm (Fin 3)) :
    (if v.1 then bottom 0 v.2 else top 0 (p v.2)) = 0 := by
  split
  · generalize v.2 = i
    fin_cases i <;> simp [bottom]
  · generalize p v.2 = i
    fin_cases i <;> simp [top]

private theorem ladderZero (p : Equiv.Perm (Fin 3)) : ladder p 0 = 0 := by
  funext e
  rcases e with i | j | k | v
  · rfl
  · simp [ladder]
  · simp [ladder]
  · simp [ladder, attachment]

private theorem ladderKernel (p : Equiv.Perm (Fin 3)) (w : LadderInput)
    (zero : ladder p w = 0) : w = 0 := by
  have marks : w.1 = 0 := funext fun i ↦ congrFun zero (.inl i)
  refine Prod.ext marks ?_
  change w.2 = 0
  funext v
  simpa [ladder, marks, attachment] using congrFun zero (.inr (.inr (.inr v)))

theorem manyLaddersOf (diag : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {X E : Type} [Zero X] [Fintype E] {n k : ℕ}
      (f : (Fin n → X) → Bits (Fin n × E)) (g : Fin n → X → Bits E),
      triangular f g → (∀ i, obstructs (g i)) → limited f k → n ≤ k)) (bad : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ p : Equiv.Perm (Fin 3), obstructs (ladder p))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {n k : ℕ} (f : (Fin n → LadderInput) → Bits (Fin n × LadderLabel)),
      ∀ p, repeatsLadder f p → limited f k → n ≤ k := by
  intro n k f p repeated
  apply diag f (fun i ↦ ladder (p i)) _ (fun i ↦ bad (p i))
  intro i
  refine ⟨ladderZero _, ladderKernel _, ?_⟩
  intro x later
  exact funext (repeated x i (fun j hj ↦ congrArg Prod.fst (later j hj)))

end GroupOptimization.DeltaModularIP.Shared.Readout

/-! # Counting obstructed readings along a reverse flag -/

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Relations Block Replication
open GroupOptimization.DeltaModularIP.Shared.Flag

theorem count :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {X E M : Type} [Fintype E] [Fintype M] {n k : ℕ} (f : X → Bits E)
      (p : Fin n → M → E), limited f k → (∀ i, obstructs (layer f p i)) → n ≤ k := by
  rintro X E M _ _ n k f p ⟨U,showU,bound⟩ badLayer
  let F (t : ℕ) : Set E := {e | ∃ j : Fin n, n ≤ j.val + t ∧ e ∈ Set.range (p j)}
  have mono : Monotone F := by
    rintro s t le e ⟨j,hj,mem⟩
    exact ⟨j,by omega,mem⟩
  refine le_trans (chain_le U F n mono ?_) bound
  intro t lt reg
  let i : Fin n := ⟨n - (t+1),by omega⟩
  have index (j : Fin n) : i < j ↔ n ≤ j.val + t := by
    simp only [Fin.lt_def,i]
    omega
  have keep (y : Bits E) :
      read (ZMod 2) (p i) (Device.keep (F (t+1)) y) = y ∘ p i := by
    funext a
    have mem : p i a ∈ F (t+1) := ⟨i,by dsimp [i]; omega,a,rfl⟩
    exact Set.indicator_of_mem mem y
  have regular := Replication.regular (p i) ((Device.paddedGrade U _ _).mpr reg)
  apply badLayer i
  refine ⟨_,?_,((vanishing _).mpr regular).le⟩
  intro z
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
    obtain ⟨x,rfl⟩ := (showU y).mp mem
    exact ⟨⟨x,fun j hj a ↦ zero _ ⟨j,(index j).mp hj,a,rfl⟩⟩,(keep _).symm⟩
  · rintro ⟨⟨x,zero⟩,rfl⟩
    have pin : f x ∈ center U (F t) := by
      refine Wing.mem_center_iff.mpr ⟨(showU _).mpr ⟨x,rfl⟩,?_⟩
      rintro _ ⟨j,hj,a,rfl⟩
      exact zero j ((index j).mpr hj) a
    exact ⟨_,⟨f x,pin,rfl⟩,keep _⟩

end GroupOptimization.DeltaModularIP.Shared.Readout

/-! # Restricting flag counts along arbitrary coordinate readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Relations Binary Block Replication
open GroupOptimization.DeltaModularIP.Shared.Flag
open scoped Classical

private theorem copyGrade {E M : Type} [Fintype E] [Fintype M] (U : Space E)
    (P : Set E) (i : M → E) (A B : Set M)
    (reg : Regular (grade U (P ∪ i '' A) (P ∪ i '' B))) :
    Regular (grade (copies (center U P) i) A B) := by
  let f := (Device.keep B).comp (read (ZMod 2) i)
  have keep (x : Bits E) :
      f (Device.keep (P ∪ i '' B) x) = Device.keep B (read (ZMod 2) i x) := by
    funext j
    change B.indicator ((P ∪ i '' B).indicator x ∘ i) j = B.indicator (x ∘ i) j
    by_cases hj : j ∈ B
    · have mem : i j ∈ P ∪ i '' B := .inr ⟨j,hj,rfl⟩
      simp [hj, mem]
    · simp [hj]
  have eq : Device.padded (copies (center U P) i) A B =
      (Device.padded U (P ∪ i '' A) (P ∪ i '' B)).map f := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨⟨x,hx,rfl⟩,zero⟩ := Wing.mem_center_iff.mp hz
      obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hx
      refine ⟨_,⟨x,Wing.mem_center_iff.mpr ⟨mem,?_⟩,rfl⟩,keep x⟩
      rintro e (he | ⟨j,hj,rfl⟩)
      · exact pin e he
      · exact zero j hj
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hx
      refine ⟨_,Wing.mem_center_iff.mpr ⟨⟨x,?_,rfl⟩,?_⟩,(keep x).symm⟩
      · exact Wing.mem_center_iff.mpr ⟨mem,fun e he ↦ pin e (.inl he)⟩
      · exact fun j hj ↦ pin _ (.inr ⟨j,hj,rfl⟩)
  rw [← Device.paddedGrade, eq]
  apply Device.copyBits _ _ ((Device.paddedGrade _ _ _).mpr reg)
  intro j
  by_cases hj : j ∈ B
  · exact .inr ⟨i j,fun x _ ↦ Set.indicator_of_mem hj (x ∘ i)⟩
  · exact .inl fun x _ ↦ Set.indicator_of_notMem hj (x ∘ i)

theorem copyFlags :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (P : Set E) (i : M → E),
      nonregularity (copies (center U P) i) ≤ nonregularity U := by
  intro E M _ _ U P i
  obtain ⟨k,F,_,mono,_,_,count⟩ := nonregularity_mem (copies (center U P) i)
  obtain ⟨G,mg,bad⟩ := chain_of_bad _ mono k
  rw [← count]
  refine chain_le U (fun j ↦ P ∪ i '' G j) _ ?_ ?_
  · exact fun _ _ le ↦ Set.union_subset_union Set.Subset.rfl (Set.image_mono (mg le))
  · exact fun j hj reg ↦ bad j hj (copyGrade U P i _ _ reg)

end GroupOptimization.DeltaModularIP.Shared.Readout

/-! # A triangular family contributes one obstruction per diagonal block -/

namespace GroupOptimization.DeltaModularIP.Shared.Readout

theorem diagonal :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {X E : Type} [Zero X] [Fintype E] {n k : ℕ}
      (f : (Fin n → X) → Bits (Fin n × E)) (g : Fin n → X → Bits E),
      triangular f g → (∀ i, obstructs (g i)) → limited f k → n ≤ k := by
  intro X E _ _ n k f g tri bad limit
  let p := fun (i : Fin n) (e : E) ↦ (i,e)
  apply count f p limit
  rintro i ⟨U,showU,bound⟩
  apply bad i
  refine ⟨U,?_,bound⟩
  intro z
  rw [showU]
  constructor
  · rintro ⟨⟨x,off⟩,rfl⟩
    have zero : ∀ j, i < j → x j = 0 := by
      intro j ij
      by_contra hj
      let S := {t : Fin n | i < t ∧ x t ≠ 0}
      obtain ⟨t,⟨it,ne⟩,last⟩ := Set.exists_max_image S id S.toFinite ⟨j,ij,hj⟩
      apply ne
      apply (tri t).2.1
      have tailZero : ∀ u, t < u → x u = 0 := by
        intro u tu
        exact by_contra fun hu ↦ tu.not_ge (last u ⟨it.trans tu,hu⟩)
      rw [← (tri t).2.2 x tailZero]
      exact funext (off t it)
    exact ⟨x i,((tri i).2.2 x zero).symm⟩
  · rintro ⟨y,rfl⟩
    let x := fun j ↦ if j = i then y else 0
    have zero : ∀ j, i < j → x j = 0 := fun _ h ↦ ite_eq_right h.ne'
    have off : ∀ j, i < j → ∀ a, f x (p j a) = 0 := by
      intro j ij
      have eq := (tri j).2.2 x (fun u ju ↦ zero u (ij.trans ju))
      rw [zero j ij,(tri j).1] at eq
      exact congrFun eq
    refine ⟨⟨x,off⟩,?_⟩
    have eq := (tri i).2.2 x zero
    rw [show x i = y from ite_eq_left rfl] at eq
    exact eq

end GroupOptimization.DeltaModularIP.Shared.Readout

/-! # Passing to readings after pins, including repeated labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

theorem inheritOf (bound : (
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (P : Set E) (i : M → E),
      nonregularity (copies (center U P) i) ≤ nonregularity U)) :
    ∀ {X Y E M : Type} [Fintype E] [Fintype M] (f : X → Bits E) (g : Y → Bits M),
      extracts f g → ∀ k, limited f k → limited g k := by
  rintro X Y E M _ _ f g ⟨P,i,fwd,rev⟩ k ⟨U,present,small⟩
  refine ⟨copies (center U P) i,?_,(bound U P i).trans small⟩
  intro z
  rw [mem_copies]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hv,zero⟩ := Wing.mem_center_iff.mp hv
    obtain ⟨x,rfl⟩ := (present v).mp hv
    obtain ⟨y,eq⟩ := fwd x zero
    exact ⟨y,eq.symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,zero,eq⟩ := rev y
    exact ⟨f x,Wing.mem_center_iff.mpr ⟨(present _).mpr ⟨x,rfl⟩,zero⟩,eq⟩

theorem sevenBad :
    obstructs seven := by
  rintro ⟨U,hU,small⟩
  refine Clique.fano U 0 1 2 3 4 5 6 ?_ ?_ ((vanishing U).mp (Nat.eq_zero_of_le_zero small))
  · intro a b c
    exact ⟨_,(hU _).mpr ⟨![a,b,c],rfl⟩,rfl,rfl,rfl⟩
  intro z hz
  obtain ⟨x,rfl⟩ := (hU z).mp hz
  exact ⟨rfl,rfl,rfl,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Readout

end

/-! # Extracting seven readings from the four-cycle -/

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Relations

theorem cycleExtract :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    extracts cycle seven := by
  let edge : Fin 4 → CycleLabel := fun i ↦ .inr (.inl i)
  let attach : Fin 4 → CycleLabel := fun i ↦ .inr (.inr i)
  let pins : Set CycleLabel := {edge 3,attach 1,attach 2}
  let labels : Fin 7 → CycleLabel :=
    ![.inl 0,.inl 1,attach 3,edge 1,edge 0,edge 2,attach 0]
  have read (m : Bits (Fin 2)) (x : Bits (Fin 4)) (first : x 0 = x 3)
      (left : x 1 = m 1) (right : x 2 = m 0) :
      cycle (m,x) ∘ labels = seven ![m 0,m 1,x 3] := by
    funext i
    fin_cases i <;> simp [cycle,labels,edge,attach,seven,first,left,right] <;> ac_rfl
  refine ⟨pins,labels,?_,?_⟩
  · rintro ⟨m,x⟩ zero
    have eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    have first : x 3 = x 0 := eq _ _ (zero (edge 3) (by simp [pins]))
    have left : x 1 = m 1 := eq _ _ (zero (attach 1) (by simp [pins]))
    have right : x 2 = m 0 := eq _ _ (zero (attach 2) (by simp [pins]))
    exact ⟨_,read m x first.symm left right⟩
  · intro y
    let m := ![y 0,y 1]
    let x := ![y 2,y 1,y 0,y 2]
    refine ⟨(m,x),?_,?_⟩
    · simp [zeroAt,pins,edge,attach,cycle,m,x,show ∀ a : ZMod 2, a+a = 0 by decide]
    · rw [read m x rfl rfl rfl]
      congr 1
      funext i
      fin_cases i <;> rfl

end GroupOptimization.DeltaModularIP.Shared.Readout
