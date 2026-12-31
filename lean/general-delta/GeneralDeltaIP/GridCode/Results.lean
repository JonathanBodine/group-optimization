import GeneralDeltaIP.GridCode.Basic
import GeneralDeltaIP.GridTransfer.Minor

/-! # Reading the star space or its dual from the edge equations -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Block Function Replication
open scoped Classical

namespace Code

variable {E : Type} [Fintype E] {U : Space E} {n k : ℕ}

private theorem twice (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) a

private theorem equal (a b : ZMod 2) (eq : a + b = 0) : a = b :=
  (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) a b eq

theorem read_omit (exc : OmitBoth n U) (J : Set E) (f : Board k → E)
    (free : ∀ u : Bits (Board k), ∃ x ∈ U, ∀ z, x (f z) = u z) :
    OmitBoth n (Replication.copies (center U J) f) := by
  have inj : Injective f := by
    intro z w eq
    obtain ⟨x,_,hx⟩ := free (Pi.single w 1)
    by_contra ne
    have bad := hx z
    rw [eq,hx w] at bad
    simp [ne] at bad
  have pin := (paddedExclusion n U J exc).1
  exact pin.hasMinor ((Minor.refl (U := center U J)).has.read_inj inj)

/-- In the common case the free bit is pinned to the left endpoint,
so the remaining label reads the sum of the two endpoint bits. -/
theorem common (exc : OmitBoth n U) (code : HasCode U k true) : OmitBoth n (stars k) := by
  obtain ⟨r,p,q,readout,lift⟩ := code
  have omitQ := read_omit exc (Set.range p) q (by
    intro u
    obtain ⟨x,hx,eq⟩ := lift 0 0 u (by simp [Fits,Mode])
    exact ⟨x,hx,fun z ↦ by simpa using (eq z).2.2⟩)
  have image : Replication.copies (center U (Set.range p)) q = stars k := by
    ext u
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := mem_copies.mp mem
      obtain ⟨a,b,fit,eq⟩ := readout x hx.1
      simp only [Fits,Mode,↓reduceIte] at fit
      have pin (z : Board k) : a z = x (r z) := by
        apply equal
        rw [← (eq z).1]
        exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨p z,Set.mem_range_self _⟩
      refine ⟨(fun i ↦ a (i,i),fun j ↦ b (j,j)),?_⟩
      funext z
      obtain ⟨i,j⟩ := z
      rw [eval,read_apply,(eq _).2,← pin]
      change a (i,i) + b (j,j) = b (i,j) + a (i,j)
      rw [fit.1 i i j,fit.2 j j i,add_comm]
    rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨x,hx,eq⟩ := lift (fun z ↦ a z.1) (fun z ↦ b z.2) (fun z ↦ a z.1)
      (by simp [Fits,Mode])
    refine mem_copies.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · funext i
      obtain ⟨i,⟨z,rfl⟩⟩ := i
      exact (eq z).2.1.trans (twice _)
    funext z
    exact (eq z).2.2.trans (add_comm _ _)
  exact image ▸ omitQ

/-- In the distinct case both endpoint readings are pinned to the
same free bit. The surviving bits have even sum on every row and column. -/
theorem distinct (exc : OmitBoth n U) (code : HasCode U k false) : OmitBoth n (stars k) := by
  obtain ⟨r,p,q,readout,lift⟩ := code
  let J := Set.range p ∪ Set.range q
  have omitR := read_omit exc J r (by
    intro u
    obtain ⟨x,hx,eq⟩ := lift 0 0 u (by simp [Fits,Mode])
    exact ⟨x,hx,fun z ↦ (eq z).1⟩)
  have image : Replication.copies (center U J) r = dual (stars k) := by
    ext u
    rw [mem_dual_stars]
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := mem_copies.mp mem
      obtain ⟨a,b,fit,eq⟩ := readout x hx.1
      have pin (i : E) (h : i ∈ J) : x i = 0 :=
        congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,h⟩
      have left : a = read (ZMod 2) r x := funext fun z ↦ equal _ _
        ((eq z).1.symm.trans (pin _ (.inl (Set.mem_range_self z))))
      have right : b = read (ZMod 2) r x := funext fun z ↦ equal _ _
        ((eq z).2.symm.trans (pin _ (.inr (Set.mem_range_self z))))
      rwa [left,right] at fit
    intro fit
    obtain ⟨x,hx,eq⟩ := lift u u u fit
    refine mem_copies.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,funext fun z ↦ (eq z).1⟩
    funext i
    obtain ⟨i,⟨z,rfl⟩|⟨z,rfl⟩⟩ := i
    · exact (eq z).2.1.trans (twice _)
    exact (eq z).2.2.trans (twice _)
  rw [image] at omitR
  simpa only [dual_dual] using omitR.dual

end Code

theorem codeDensity : CodeDensity := by
  intro n a k sparse E _ U mode exc code
  apply Code.bound sparse
  cases mode with
  | false => exact Code.distinct exc code
  | true => exact Code.common exc code

end GroupOptimization.GeneralDeltaIP.Grid
