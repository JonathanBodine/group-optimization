import GeneralDeltaChallenges.MarkSites
import GeneralDeltaIP.MarkPaint.Results
import GeneralDeltaIP.MarkDualPanel.Results

/-! # Distinct unpinned labels from independent group potentials -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Replication Wing Block Finset

namespace Paint

variable {ι : Type} {n : ℕ} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {H : Set ι} {r f : Fin n → Fin 3 → ι} {cog : Bool} {b : Fin n → Bool}

theorem nonzero (s : Bool) (j : Fin 3) : ∃ a : Triple, voltage s a 0 j ≠ 0 := by
  have h : ∀ (t : Bool) (k : Fin 3), ∃ x y z : ZMod 2,
      voltage t ![x,y,z] 0 k ≠ 0 := by decide
  obtain ⟨x,y,z,hz⟩ := h s j
  exact ⟨_,hz⟩

theorem separate (s : Bool) (j l : Fin 3)
    (h : ∀ a : Triple, voltage s a 0 j = voltage s a 0 l) : j = l := by
  have test : ∀ (t : Bool) (j l : Fin 3),
      (∀ x y z : ZMod 2, voltage t ![x,y,z] 0 j = voltage t ![x,y,z] 0 l) →
        j = l := by decide
  exact test s j l fun _ _ _ ↦ h _

theorem distinct (s : Fin n → Bool) (g : Fin n → Fin 3 → ι)
    (h : ∀ a : Fin n → Triple, ∃ y ∈ center U H,
      ∀ i j, y (g i j) = voltage (s i) (a i) 0 j) :
    (∀ i j, g i j ∉ H) ∧ (∀ i j k l, g i j = g k l → i = k ∧ j = l) := by
  constructor
  · intro i j hi
    obtain ⟨v,hv⟩ := nonzero (s i) j
    obtain ⟨y,hy,eq⟩ := h fun _ ↦ v
    exact hv ((eq i j).symm.trans ((mem_center_iff.mp hy).2 _ hi))
  intro i j k l he
  have test (a : Fin n → Triple) :
      voltage (s i) (a i) 0 j = voltage (s k) (a k) 0 l := by
    obtain ⟨y,_,eq⟩ := h a
    rw [← eq,← eq,he]
  have same : i = k := by
    by_contra ne
    obtain ⟨v,hv⟩ := nonzero (s i) j
    have eq := test fun t ↦ if t = i then v else 0
    apply hv
    cases hk : s k <;> simpa [Ne.symm ne,hk,voltage] using eq
  subst k
  exact ⟨rfl,separate (s i) j l fun v ↦ test fun _ ↦ v⟩

theorem surviving (h : Paints cog b (panel U H r f))
    (cross : ∀ i j k l, r i j ≠ f k l) :
    Function.Injective (labels r f) ∧ ∀ x, labels r f x ∉ H := by
  have lift (a : Fin n → Triple) : ∃ y ∈ center U H,
      (∀ i j, y (r i j) = voltage cog (a i) 0 j) ∧
      (∀ i j, y (f i j) = voltage (b i) (a i) 0 j) := by
    let x : Panel n → ZMod 2 := fun z ↦ Sum.elim (voltage cog (a z.1) 0)
      (voltage (b z.1) (a z.1) 0) z.2
    have hx := (h x).mpr fun i ↦ ⟨a i,0,0,fun _ ↦ rfl,fun _ ↦ rfl⟩
    obtain ⟨y,hy,eq⟩ := mem_copies.mp hx
    exact ⟨y,hy,fun i j ↦ congrFun eq (i,.inl j),fun i j ↦ congrFun eq (i,.inr j)⟩
  obtain ⟨offL,injL⟩ := distinct (U := U) (H := H) (fun _ ↦ cog) r (by
    intro a
    obtain ⟨y,hy,eq,_⟩ := lift a
    exact ⟨y,hy,eq⟩)
  obtain ⟨offR,injR⟩ := distinct (U := U) (H := H) b f (by
    intro a
    obtain ⟨y,hy,_,eq⟩ := lift a
    exact ⟨y,hy,eq⟩)
  constructor
  · rintro ⟨i,j|j⟩ ⟨k,l|l⟩ eq
    · obtain ⟨rfl,rfl⟩ := injL i j k l eq
      rfl
    · exact (cross i j k l eq).elim
    · exact (cross k l i j eq.symm).elim
    obtain ⟨rfl,rfl⟩ := injR i j k l eq
    rfl
  rintro ⟨i,j|j⟩
  · exact offL i j
  exact offR i j

end Paint

theorem exhibitPaint : ExhibitPaint := by
  intro ι C V _ _ n G e τ f cog b H inj cross h
  obtain ⟨unique,off⟩ := Paint.surviving h cross
  have eq := readPaint cog b _ h
  cases cog
  · exact ⟨τ,f,H,_,inj,fun _ ↦ mem_univ _,unique,off,eq⟩
  let Z := (H ∪ Set.range (labels (e ∘ τ) f))ᶜ
  refine ⟨τ,f,Z,fun i ↦ xor true (b i),inj,fun _ ↦ mem_univ _,unique,
    fun x hx ↦ hx (.inr ⟨x,rfl⟩),?_⟩
  exact (dualPanel (tension G) H _ _ unique off).symm.trans eq

end GroupOptimization.GeneralDeltaIP.Mark
