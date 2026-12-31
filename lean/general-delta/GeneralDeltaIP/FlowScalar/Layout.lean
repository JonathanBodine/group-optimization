import GeneralDeltaChallenges.FlowScalar
import GeneralDeltaIP.FlowPrivate.Splitting
import GroupOptimization.GroupConstrainedIP.Lemmas.TraceInterpolation

/-! # Projecting a priced menu to its scalar box and minimum costs -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset ResiduePatterns FlowPrivate

structure Layout where
  l : Triple
  d : Fin 3 → ℕ
  p : ℕ
  m : ℕ
  C : Triple → ℤ

namespace Layout

variable {G : Type} [AddCommGroup G] (L : Layout) (T : Menu G)

def upper (i : Fin 3) := L.l i + L.d i

def inside (q : Triple) := q ∈ W ∧ ∀ i, L.l i ≤ q i ∧ q i ≤ L.upper i

structure Fits : Prop where
  balanced : L.l 0 + L.l 1 + L.l 2 + L.p = 0
  size : L.p + L.m = L.d 0 + L.d 1 + L.d 2
  small : ∀ i, L.d i ≤ T.size
  lows : ∀ i, ∃ j, T.q j i = L.l i
  highs : ∀ i, ∃ j, T.q j i = L.upper i
  covers : ∀ j, L.inside (T.q j)
  attains : ∀ q, L.inside q → ∃ j, T.q j = q ∧ T.c j = L.C q
  minimum : ∀ j, L.C (T.q j) ≤ T.c j

omit [AddCommGroup G] in
private theorem project :
    ∃ C : Triple → ℤ, (∀ j, C (T.q j) ≤ T.c j) ∧
      ∀ q, (∃ j, T.q j = q) → ∃ j, T.q j = q ∧ T.c j = C q := by
  classical
  have ex (q : Triple) : ∃ c, (∀ j, T.q j = q → c ≤ T.c j) ∧
      ((∃ j, T.q j = q) → ∃ j, T.q j = q ∧ T.c j = c) := by
    by_cases h : ∃ j, T.q j = q
    · obtain ⟨j,hj⟩ := h
      obtain ⟨a,ha,best⟩ := (univ.filter fun k ↦ T.q k = q).exists_min_image T.c
        ⟨j,by simp [hj]⟩
      exact ⟨T.c a,fun _ g ↦ best _ (by simp [g]),fun _ ↦ ⟨a,(mem_filter.mp ha).2,rfl⟩⟩
    exact ⟨0,fun j g ↦ False.elim (h ⟨j,g⟩),fun g ↦ False.elim (h g)⟩
  choose C h g using ex
  exact ⟨C,fun j ↦ h _ j rfl,g⟩

theorem exists_fits (pos : 0 < T.size) (h : T.Exchange) : ∃ L : Layout, L.Fits T := by
  let j : Fin T.size := ⟨0,pos⟩
  have ne : (univ : Finset (Fin T.size)).Nonempty := ⟨j,mem_univ _⟩
  choose a _ low using fun i ↦ univ.exists_min_image (fun k ↦ T.q k i) ne
  choose b _ high using fun i ↦ univ.exists_max_image (fun k ↦ T.q k i) ne
  let l := fun i ↦ T.q (a i) i
  let d := fun i ↦ (T.q (b i) i - l i).toNat
  have de (i) : l i + d i = T.q (b i) i := by
    have := low i (b i) (mem_univ _)
    unfold d l
    omega
  have lo (i) : l i ≤ T.q j i := low i j (mem_univ _)
  have hi (i) : T.q j i ≤ l i + d i := by rw [de]; exact high i j (mem_univ _)
  let p := (-(l 0 + l 1 + l 2)).toNat
  let m := d 0 + d 1 + d 2 - p
  have sum : T.q j 0 + T.q j 1 + T.q j 2 = 0 := T.valid j
  have balance : l 0 + l 1 + l 2 + p = 0 := by
    have := lo 0
    have := lo 1
    have := lo 2
    unfold p
    omega
  have size : p + m = d 0 + d 1 + d 2 := by
    have := hi 0
    have := hi 1
    have := hi 2
    unfold m
    omega
  obtain ⟨C,mn,ach⟩ := project T
  let L : Layout := ⟨l,d,p,m,C⟩
  have split := h.splitting pos
  have mem (i) : T.q i ∈ (T.table pos).domain := (T.table pos).row_mem i
  refine ⟨L,balance,size,?_,fun i ↦ ⟨a i,rfl⟩,fun i ↦ ⟨b i,(de i).symm⟩,?_,?_,mn⟩
  · intro i
    have card : (T.table pos).domain.card ≤ T.size :=
      card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact le_rfl)
    have w := split.width (mem (a i)) (mem (b i)) i
    change (T.q (b i) i - T.q (a i) i).toNat ≤ T.size
    omega
  · intro u
    refine ⟨T.valid u,fun i ↦ ⟨low i u (mem_univ _),?_⟩⟩
    change _ ≤ l i + d i
    rw [de]
    exact high i u (mem_univ _)
  intro q hq
  apply ach
  have hmem : q ∈ ((T.table pos).domain : Set Triple) := by
    rw [← split.hull]
    refine ⟨hq.1,fun i ↦ ⟨⟨_,mem (a i),(hq.2 i).1⟩,_,mem (b i),?_⟩⟩
    rw [← de]
    exact (hq.2 i).2
  obtain ⟨i,_,e⟩ := mem_image.mp (show q ∈ (T.table pos).domain from hmem)
  exact ⟨i,e⟩

variable {L T}

theorem Fits.interpolate (f : L.Fits T) (h : T.Exchange) {x y z : Triple}
    (hx : L.inside x) (hy : L.inside y) (hz : z ∈ W) (b : Ports.Between x y z) :
    L.C z + L.C (x+y-z) ≤ L.C x + L.C y := by
  obtain ⟨i,ei,ci⟩ := f.attains _ hx
  obtain ⟨j,ej,cj⟩ := f.attains _ hy
  have pos : 0 < T.size := Nat.zero_lt_of_lt i.isLt
  have offers (i) : (T.table pos).offers (T.q i) (T.h i) (T.c i) := ⟨i,rfl⟩
  have o := offers i
  have u := offers j
  rw [ei,ci] at o
  rw [ej,cj] at u
  obtain ⟨_,_,c,d,⟨s,es⟩,⟨t,et⟩,_,w⟩ := (h.splitting pos).interpolate o u hz b
  obtain ⟨es,_,cs⟩ := Ports.Entry.mk.inj (show T.entry s = _ from es)
  obtain ⟨et,_,ct⟩ := Ports.Entry.mk.inj (show T.entry t = _ from et)
  rw [← cs,← ct] at w
  rw [← et,← es]
  exact (add_le_add (f.minimum s) (f.minimum t)).trans (by exact_mod_cast w)

end Layout
end GroupOptimization.GeneralDeltaIP.FlowScalar
