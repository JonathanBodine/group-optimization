import GeneralDeltaIP.AstraRegular.Ramsey

/-! # Selecting a triangular array of identical blocks -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pack

open Binary Relations Function Replication PairRepair GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {W : Space Point}
  {D : Set E} {B : Set Point} {F : ℕ → Set E} {k m : ℕ}

/-- Every diagonal block represents W in the same chart. Every upper
block is the same, including its zero entries on basis columns. -/
structure Array (U : Space E) (W : Space Point) (m : ℕ) where
  D : Set E
  B : Set Point
  r : E → Bits E
  p : Fin m → Point → E
  rows : IdentityRows U D r
  charted : chart W B
  inj : Injective (fun ij : Fin m × Point ↦ p ij.1 ij.2)
  slot : ∀ i b, p i b ∈ D ↔ b ∈ B
  diagonal : ∀ i b, b ∈ B → r (p i b) ∘ p i ∈ W
  earlier : ∀ i j b, b ∈ B → i < j → r (p j b) ∘ p i = 0
  constant : ∀ i j i' j' b, b ∈ B → i < j → i' < j' →
    r (p i b) ∘ p j = r (p i' b) ∘ p j'

theorem makeArray (mono : Monotone F) (start : F 0 = ∅) (stop : F k = Set.univ)
    (A : Finset ℕ) (big : (2^12+1)^(2^12*m+1) ≤ A.card)
    (inside : ∀ i ∈ A, i < k ∧ HasMinor (gradeAt U F i) W) :
    Nonempty (Array U W (m+1)) := by
  obtain ⟨B,_,basis,_⟩ := chartOn W _ (detect _)
  have chooseD (j : ℕ) : ∃ D, chart (gradeAt U F j) D ∧
      (j ∈ A → Marked (gradeAt U F j) W B D) := by
    by_cases hit : j ∈ A
    · obtain ⟨D,chartD,mark⟩ := adapt (inside _ hit).2 basis
      exact ⟨D,chartD,fun _ ↦ mark⟩
    obtain ⟨D,_,c,_⟩ := chartOn (gradeAt U F j) _ (detect _)
    exact ⟨D,c,fun h ↦ (hit h).elim⟩
  choose L ch marked using chooseD
  let D := slots F L k
  have allC := globalChart mono start stop ch
  choose r0 mem read using (onUnits _ _).mp allC.2
  let r := fun i ↦ if h : i ∈ D then r0 i h else 0
  have rows : IdentityRows U D r := by
    refine ⟨allC,fun i hi ↦ ?_⟩
    rw [show r i = r0 i hi from dite_eq_left hi]
    exact ⟨mem i hi,read i hi⟩
  choose f inj useB lift using fun j hj ↦ marked j hj
  let edge := fun j (hj : j ∈ A) b ↦ (f j hj b).val
  have inD (i) (hi : i ∈ A) (b) : edge i hi b ∈ D ↔ b ∈ B :=
    (slot_iff mono (inside i hi).1 (f i hi b)).trans (useB i hi b)
  let col := fun i j ↦ if hi : i ∈ A then if hj : j ∈ A then
      (fun b c ↦ r (edge i hi b.val) (edge j hj c.val) : Color B) else 0 else 0
  obtain ⟨s,hit,color,uniform⟩ := ramsey (colorBound B) col A big
  let p := fun i ↦ edge (s i) (hit i)
  have pi : Injective (fun ij : Fin (m+1) × Point ↦ p ij.1 ij.2) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    obtain rfl := s.injective (same mono (f _ (hit i) b) (f _ (hit j) c) eq)
    exact Prod.ext rfl (inj _ _ (Subtype.ext eq))
  have slot (i b) : p i b ∈ D ↔ b ∈ B := inD _ (hit i) b
  have zero (i b) (hb : b ∈ B) : zeroOn (F (s i)) (r (p i b)) := by
    obtain ⟨hr,vals⟩ := rows.2 _ ((slot i b).mpr hb)
    apply prior start ch _ _ hr
    rintro _ ⟨j,low,a,ha,rfl⟩
    rw [vals _ ⟨j,low.trans (inside _ (hit i)).1,a,ha,rfl⟩,
      ite_eq_right (order mono a (f _ (hit i) b) low)]
  refine ⟨⟨D,B,r,p,rows,basis,pi,slot,?_,?_,?_⟩⟩
  · intro i b hb
    obtain ⟨hr,vals⟩ := rows.2 _ ((slot i b).mpr hb)
    refine lift _ (hit i) (r (p i b) ∘ Subtype.val)
      (mem_grade.mpr ⟨_,hr,zero i b hb,fun _ ↦ rfl⟩) ?_
    rintro a ⟨ha,away⟩
    have ne : a.val ≠ p i b := fun eq ↦ away ⟨b,hb,Subtype.ext eq.symm⟩
    exact (vals _ ⟨_,(inside _ (hit i)).1,a,ha,rfl⟩).trans (ite_eq_right ne)
  · intro i j b hb lt
    exact funext fun c ↦ zero j b hb _ (mono (s.strictMono lt) (f _ (hit i) c).property.1)
  have above (i j b) (hb : b ∈ B) (lt : i < j) (c : Point) :
      r (p i b) (p j c) = if hc : c ∈ B then 0 else color ⟨b,hb⟩ ⟨c,hc⟩ := by
    split
    next hc =>
      have ne : p j c ≠ p i b := fun eq ↦ lt.ne (congrArg Prod.fst
        (pi (a₁ := (i,b)) (a₂ := (j,c)) eq.symm))
      exact ((rows.2 _ ((slot i b).mpr hb)).2 _ ((slot j c).mpr hc)).trans (ite_eq_right ne)
    next hc =>
      have eq := uniform i j lt
      simp only [col,dite_eq_left (hit i),dite_eq_left (hit j)] at eq
      exact congrFun (congrFun eq ⟨b,hb⟩) ⟨c,hc⟩
  intro i j x y b hb lt less
  exact funext fun c ↦ (above i j b hb lt c).trans (above x y b hb less c).symm

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pack
