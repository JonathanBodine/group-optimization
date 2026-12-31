import GeneralDeltaChallenges.Sectors
import GeneralDeltaIP.WallGraphTravel.Results

/-! # Contiguous rows of a circuit -/

namespace GroupOptimization.GeneralDeltaIP.Sectors.DrawingProof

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

end GroupOptimization.GeneralDeltaIP.Sectors.DrawingProof
