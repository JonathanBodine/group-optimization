import GeneralDeltaIP.AstraSystems.Catalogue

/-! # Lemma 18.1. A balanced set switches every two-ended catalogue row. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open PortSign PortMinor Paper.S6 Gain.Reading
open Stable.Clause


variable {n h t s r q : ℕ} {F : Frame n}
    {M : Matrix (Fin h) (Fin n) ℤ} {P : Matrix (Fin t) (Fin n) ℤ}

namespace Catalogue

variable {B : Finset (Fin n)} {f : Fin s → Fin F.t} {i : Fin n} {u v : Fin s → ℤ}


theorem law (a : End F f i u) (b : End F f i v) (x y : Fin s) (hne : x ≠ y)
    (hx : (u - v) x ≠ 0) (hy : (u - v) y ≠ 0) :
    f x ∈ F.sites i ∧ f y ∈ F.sites i ∧
    (((u - v) x = F.signs i (f x) ∧ (u - v) y = -F.signs i (f y)) ∨
     ((u - v) x = -F.signs i (f x) ∧ (u - v) y = F.signs i (f y))) := by
  rcases a with rfl | ⟨j,hj,rfl⟩ <;> rcases b with rfl | ⟨k,hk,rfl⟩
  · simp at hx
  · have xk : x = k := by by_contra h; simp [atSite,h] at hx
    have yk : y = k := by by_contra h; simp [atSite,h] at hy
    exact (hne (xk.trans yk.symm)).elim
  · have xj : x = j := by by_contra h; simp [atSite,h] at hx
    have yj : y = j := by by_contra h; simp [atSite,h] at hy
    exact (hne (xj.trans yj.symm)).elim
  have inx : x = j ∨ x = k := by
    by_contra! h
    simp [atSite,h] at hx
  have iny : y = j ∨ y = k := by
    by_contra! h
    simp [atSite,h] at hy
  rcases inx with rfl | rfl <;> rcases iny with rfl | rfl
  all_goals first | contradiction | simp [hj,hk,atSite,hne,Ne.symm hne]

theorem balanced {m : ℕ} {L : Matrix (Fin m) (Fin s) ℤ}
    (h : ∀ j, Allows F B f (L j)) {U : Finset (Fin s)} {V : Finset (Fin F.t)}
    (inc : ∀ i ∈ B, F.sites i ⊆ V) (hb : F.balanced (U.image f ∩ V)) :
    Balanced (physical L) U := by
  obtain ⟨η,signs,sw⟩ := hb
  refine ⟨fun i ↦ decide (η (f i) = 1),?_⟩
  rintro ⟨x,p⟩ ⟨y,w⟩ hx hy ⟨(ne : x ≠ y),⟨j,r⟩,he⟩
  obtain ⟨i,hi,u,v,a,b,eq⟩ := h j
  have rule (k) := congrFun he k
  have coord : Stable.Box.act r ((u-v) x) = Stable.Box.act p (1:ℤ) ∧
      Stable.Box.act r ((u-v) y) = Stable.Box.act w (1:ℤ) := by
    constructor
    · simpa [Gain.Reading.row,eq,Gain.Reading.unit,ne] using rule x
    simpa [Gain.Reading.row,eq,Gain.Reading.unit,Ne.symm ne] using rule y
  obtain ⟨sx,sy,rel⟩ := law a b x y ne
    (by intro e;rw [e] at coord;cases p <;> cases r <;> simp [Stable.Box.act] at coord)
    (by intro e;rw [e] at coord;cases w <;> cases r <;> simp [Stable.Box.act] at coord)
  have m := sw i _ (mem_inter.mpr ⟨mem_image_of_mem f hx,inc _ hi sx⟩) _
    (mem_inter.mpr ⟨mem_image_of_mem f hy,inc _ hi sy⟩) sx sy
  have opposite : η (f x) * (u-v) x + η (f y) * (u-v) y = 0 := by
    rcases rel with ⟨a',b'⟩ | ⟨a',b'⟩ <;> rw [a',b'] <;> simp [m]
  have guard : η (f x) * Stable.Box.act p (1:ℤ) + η (f y) * Stable.Box.act w (1:ℤ) = 0 := by
    rw [← coord.1,← coord.2]
    cases r
    · simp only [Stable.Box.act,Bool.false_eq_true,ite_false,mul_neg,←neg_add,opposite,neg_zero]
    exact opposite
  have ax := abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp (signs (f x))
  have ay := abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp (signs (f y))
  change (decide (η (f x) = 1) == p) ≠ (decide (η (f y) = 1) == w)
  rcases ax with a|a <;> rcases ay with b|b <;> cases p <;> cases w <;>
    simp [Stable.Box.act,a,b] at guard ⊢

def PackOn (F : Frame n) (V : Finset (Fin F.t)) (q : ℕ) :=
  ∀ {m : ℕ} (U : Fin m → Finset (Fin F.t)), Pairwise (fun i j ↦ Disjoint (U i) (U j)) →
    (∀ j, U j ⊆ V) → (∀ j, ¬ F.balanced (U j)) → m ≤ q

theorem packing {m : ℕ} {L : Matrix (Fin m) (Fin s) ℤ}
    (inj : Injective f) (h : ∀ j, Allows F B f (L j)) {V : Finset (Fin F.t)}
    (inc : ∀ i ∈ B, F.sites i ⊆ V) (hp : PackOn F V q) :
    Packing (physical L) q := by
  intro d U dis bad
  refine hp (fun j ↦ (U j).image f ∩ V) ?_ (fun _ ↦ inter_subset_right)
    fun i a ↦ bad i (balanced h inc a)
  intro i j ne
  refine disjoint_left.mpr fun k x y ↦ ?_
  obtain ⟨l,a,e⟩ := mem_image.mp (mem_inter.mp x).1
  obtain ⟨p,b,r⟩ := mem_image.mp (mem_inter.mp y).1
  exact disjoint_left.mp (dis ne) a ((inj (r.trans e.symm)) ▸ b)

end Catalogue

end GroupOptimization.GeneralDeltaIP.Astra.Systems
