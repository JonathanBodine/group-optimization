import GeneralDeltaIP.AstraRegular.Array

/-! # Erasing the constant off-diagonal blocks -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pack.Array

open Binary Relations Function Replication PairRepair GroupOptimization.GeneralDeltaIP.Flag Grid
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {W : Space Point} {m t : ℕ}
  (A : Array U W m)

def live := {e | ∃ i b, i.val % 3 ≠ 2 ∧ b ∈ A.B ∧ A.p i b = e}

def pins := (A.D \ A.live) ∪ {e | ∃ i c, i.val % 3 = 2 ∧ A.p i c = e}

theorem forward {z : Bits E} (hz : z ∈ U) (off : zeroOn A.pins z)
    (i : Fin m) (hi : i.val % 3 = 0) : z ∘ A.p i ∈ W := by
  have sub : A.live ⊆ A.D := by
    rintro _ ⟨l,b,_,hb,rfl⟩
    exact (A.slot l b).mpr hb
  have h : z ∈ PairRepair.rows A.r A.live := by
    rw [(rowsSection _ _ _ A.rows _ sub).1]
    exact Wing.mem_center_iff.mpr ⟨hz,fun e he ↦ off _ (.inl he)⟩
  have atOrAfter (l b) (hb : b ∈ A.B) (le : i ≤ l) : A.r (A.p l b) ∘ A.p i ∈ W := by
    rcases le.eq_or_lt with rfl|lt
    · exact A.diagonal _ _ hb
    rw [A.earlier _ _ _ hb lt]
    exact W.zero_mem
  by_cases h0 : i.val = 0
  · have incl : PairRepair.rows A.r A.live ≤ W.comap (read (ZMod 2) (A.p i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨l,b,_,hb,rfl⟩,rfl⟩
      exact atOrAfter l b hb (by omega)
    exact incl h
  let j : Fin m := ⟨i.val-1,by omega⟩
  have prev : j.val = i.val - 1 := rfl
  have hj : j.val % 3 = 2 := by dsimp [j]; omega
  have incl : PairRepair.rows A.r A.live ≤
      W.comap (read (ZMod 2) (A.p i) - read (ZMod 2) (A.p j)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨l,b,hl,hb,rfl⟩,rfl⟩
    change (A.r (A.p l b) ∘ A.p i) - (A.r (A.p l b) ∘ A.p j) ∈ W
    rcases lt_or_ge l j with lt|le
    · rw [A.constant _ _ _ _ _ hb (lt.trans (show j < i by omega)) lt,sub_self]
      exact W.zero_mem
    rw [A.earlier j l b hb (by omega),sub_zero]
    exact atOrAfter l b hb (by omega)
  have hz' : (z ∘ A.p i) - (z ∘ A.p j) ∈ W := incl h
  rwa [show z ∘ A.p j = 0 from funext fun c ↦ off _ (.inr ⟨j,c,hj,rfl⟩),sub_zero] at hz'

omit [Fintype E] in
theorem duplicate (i : Fin m) (hi : i.val % 3 = 0) (b : Point) (hb : b ∈ A.B) :
    ∃ z ∈ U, zeroOn A.pins z ∧
      ∀ j : Fin m, j.val % 3 = 0 → ∀ c ∈ A.B, z (A.p j c) = if (j,c) = (i,b) then 1 else 0 := by
  obtain ⟨hx,vx⟩ := A.rows.2 _ ((A.slot i b).mpr hb)
  have base (e) (he : e ∈ A.D \ A.live) : A.r (A.p i b) e = 0 := by
    rw [vx _ he.1,ite_eq_right]
    exact fun eq ↦ he.2 ⟨i,b,by omega,hb,eq.symm⟩
  have vals (j) (c) (hc : c ∈ A.B) :
      A.r (A.p i b) (A.p j c) = if (j,c) = (i,b) then 1 else 0 := by
    rw [vx _ ((A.slot j c).mpr hc),show (A.p j c = A.p i b) ↔ (j,c) = (i,b) from
      A.inj.eq_iff (a := (j,c)) (b := (i,b))]
    split <;> simp_all only
  by_cases spare : i.val + 1 < m
  · let k : Fin m := ⟨i.val+1,spare⟩
    have nextVal : k.val = i.val + 1 := rfl
    have hk : k.val % 3 = 1 := by omega
    obtain ⟨hy,vy⟩ := A.rows.2 _ ((A.slot k b).mpr hb)
    refine ⟨_,U.add_mem hx hy,?_,?_⟩
    · rintro e (he|⟨j,c,hj,rfl⟩)
      · rw [Pi.add_apply,base _ he,vy _ he.1,ite_eq_right,zero_add]
        exact fun eq ↦ he.2 ⟨k,b,by omega,hb,eq.symm⟩
      rw [Pi.add_apply]
      rcases lt_or_ge j i with lt|le
      · have lt' : j < k := by omega
        exact (congrArg₂ (· + ·) (congrFun (A.earlier j i b hb lt) c)
          (congrFun (A.earlier j k b hb lt') c)).trans (zero_add _)
      have gt : k < j := by omega
      have eq : A.r (A.p i b) (A.p j c) = A.r (A.p k b) (A.p j c) :=
        congrFun (A.constant i j k j b hb (by omega) gt) c
      rw [eq]
      exact (by decide : ∀ a : ZMod 2, a+a=0) _
    intro j hj c hc
    have ne : A.p j c ≠ A.p k b := by
      intro eq
      have same : j = k := congrArg Prod.fst (A.inj (a₁ := (j,c)) (a₂ := (k,b)) eq)
      omega
    rw [Pi.add_apply,vy _ ((A.slot j c).mpr hc),ite_eq_right ne,add_zero,vals j c hc]
  refine ⟨_,hx,?_,fun j _ ↦ vals j⟩
  rintro e (he|⟨j,c,hj,rfl⟩)
  · exact base _ he
  exact congrFun (A.earlier j i b hb (by omega)) c

theorem clear (A : Array U W (3*t-3+1)) : HasMinor U (power W t) := by
  let keep : Fin t → Fin (3*t-3+1) := fun i ↦ ⟨3*i.val,by omega⟩
  have rem (i) : (keep i).val % 3 = 0 := by simp [keep]
  have inj : Injective keep := fun i j eq ↦ by
    have h : 3*i.val = 3*j.val := congrArg Fin.val eq
    omega
  let f : Fin t × Point → E := fun p ↦ A.p (keep p.1) p.2
  have fi : Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have same : (keep i,b) = (keep j,c) := A.inj eq
    exact Prod.ext (inj (congrArg Prod.fst same)) (Prod.mk.inj same).2
  refine (Grid.readMinor _ _).mpr ⟨A.pins,f,fi,?_,?_⟩
  · rintro ⟨i,b⟩ (⟨hd,hl⟩|⟨j,c,hj,eq⟩)
    · exact hl ⟨keep i,b,by rw [rem]; decide,(A.slot _ _).mp hd,rfl⟩
    have same : (j,c) = (keep i,b) := A.inj eq
    rw [show j = keep i from congrArg Prod.fst same,rem] at hj
    contradiction
  let H := pinRead U A.pins f
  let K : Set (Fin t × Point) := {p | p.2 ∈ A.B}
  have incl : H ≤ power W t := by
    intro x hx
    obtain ⟨z,hz,off,rfl⟩ := mem_pinRead.mp hx
    exact mem_power.mpr fun i ↦ A.forward hz off _ (rem i)
  have full : onto H K := by
    apply (onUnits _ _).mpr
    rintro ⟨i,b⟩ hb
    obtain ⟨z,hz,zero,vals⟩ := A.duplicate _ (rem i) b hb
    refine ⟨_,mem_pinRead.mpr ⟨_,hz,zero,rfl⟩,?_⟩
    rintro ⟨j,c⟩ hc
    change z (A.p (keep j) c) = _
    rw [vals _ (rem j) c hc]
    simp only [Prod.mk.injEq,inj.eq_iff]
  apply le_antisymm incl
  intro y hy
  obtain ⟨z,hz,eq⟩ := full y
  have zero := mem_power.mp ((power W t).sub_mem (incl hz) hy)
  have equal (i) := A.charted.1 _ (zero i) (fun c hc ↦ sub_eq_zero.mpr (eq (i,c) hc))
  exact (show z = y from funext fun ⟨i,c⟩ ↦ sub_eq_zero.mp (congrFun (equal i) c)) ▸ hz

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pack.Array

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Function Replication Pack GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

theorem layerPacking : LayerPacking := by
  refine ⟨packingBelow,fanoObstruction,?_⟩
  intro E _ U t _ big
  obtain ⟨k,F,_,mono,start,stop,card⟩ := nonregularity_mem U
  let A := (bad U F k).filter fun i ↦ HasMinor (gradeAt U F i) fano
  by_cases h : (2^12+1)^(2^12*(3*t-3)+1) ≤ A.card
  · left
    have inside : ∀ i ∈ A, i < k ∧ HasMinor (gradeAt U F i) fano := by
      intro i hi
      obtain ⟨hb,m⟩ := Finset.mem_filter.mp hi
      exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hb).1,m⟩
    exact (makeArray mono start stop A h inside).some.clear
  right
  have more : (2^12+1)^(2^12*(3*t-3)+1) ≤ (bad U F k \ A).card := by
    rw [Finset.card_sdiff_of_subset (show A ⊆ bad U F k from Finset.filter_subset _ _)]
    unfold threshold at big
    omega
  have inside : ∀ i ∈ bad U F k \ A, i < k ∧ HasMinor (gradeAt U F i) (dual fano) := by
    intro i hi
    obtain ⟨hb,miss⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨lt,hn⟩ := Finset.mem_filter.mp hb
    exact ⟨Finset.mem_range.mp lt,(fanoObstruction.2.2 _ hn).resolve_left
      fun m ↦ miss (Finset.mem_filter.mpr ⟨hb,m⟩)⟩
  exact (makeArray mono start stop _ more inside).some.clear

end GroupOptimization.GeneralDeltaIP.Astra.Regular
