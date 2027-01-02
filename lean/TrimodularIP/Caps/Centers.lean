import TrimodularIP.Caps.Ramsey
import TrimodularIP.Caps.Bound
import TrimodularIP.Caps.Three

/-! # Homogeneous centers in a large hit set, Claim 7.G, Step 2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {m d : ℕ} {A : Fin m → Fin 3 → κ} {p : Fin m → ι} {a b : Fin 3}


def Overlap (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι) (d : ℕ) :=
  ∀ R, ThreeCover D F I R → (doubleSites D F I R).card ≤ d

def CenterCover (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (i : ι) (R : Fin 3 → κ) :=
  ThreeCover D F I R ∧ ∀ a, Through D F I (R a) i

structure Centers (h : LocalData D F γ I) (p : Fin m → ι)
    (A : Fin m → Fin 3 → κ) (a b : Fin 3) : Prop where
  inj : Injective p
  hit : Hit h (univ.image p)
  cover : ∀ i, CenterCover D F I (p i) (A i)
  forward : ∀ i j, i < j → ∀ t, Through D F I (A i t) (p j) ↔ t = a
  backward : ∀ i j, i < j → ∀ t, Through D F I (A j t) (p i) ↔ t = b

theorem Centers.inside (c : Centers h p A a b) (i) : p i ∈ I :=
  ((hit_def _ _).mp c.hit).1 (mem_image_of_mem p (mem_univ i))

theorem largeHit (h : LocalData D F γ I) (hc : Complete h)
    (hi : 1 < I.card) (hm : 6*m < I.card) :
    ∃ S, Hit h S ∧ m < S.card := by
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hi
  have hl := hc _ hp _ hq hpq
  obtain ⟨Z,hz,hv,hw⟩ := six h hp (hl.mono (by simp))
  have hsub : I ⊆ Z.biUnion (hitSet h) := by
    intro i hi
    apply mem_biUnion.mpr
    by_cases he : i = p
    · subst i
      obtain ⟨z,he,_⟩ := hw _ hq hpq.symm hl
      exact ⟨z,he,(hv z he).2.2⟩
    exact hw _ hi he (hc _ hp _ hi (Ne.symm he))
  by_contra! hn
  have hle := (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum (g := fun _ ↦ m) (fun z hz ↦ hn _ (hitSet_hit h (hv _ hz).1 (hv _ hz).2.1))))
  rw [sum_const,smul_eq_mul] at hle
  exact hm.not_ge (hle.trans (Nat.mul_le_mul_right _ hz))

def centerSize (d m : ℕ) := (2*d+1) * fanSize 9 (9*m+1)

theorem centers (h : LocalData D F γ I) (ho : Overlap D F I d)
    (hc : ∀ i ∈ I, ∃ R, CenterCover D F I i R)
    (hs : Hit h S) (hn : centerSize d m < S.card) :
    ∃ p A a b, Centers (m := m) h p A a b := by
  have hsi := ((hit_def _ _).mp hs).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨R₀,_⟩ := hc _ (hsi hx)
  have ex (i) : ∃ R, i ∈ I → CenterCover D F I i R := by
    by_cases hi : i ∈ I
    · obtain ⟨R,hr⟩ := hc _ hi
      exact ⟨R,fun _ ↦ hr⟩
    exact ⟨R₀,fun hh ↦ (hi hh).elim⟩
  choose R hr using ex
  let E := fun i j ↦ j ∈ doubleSites D F I (R i)
  have hd (i) (hi : i ∈ S) : (S.filter (E i)).card ≤ d :=
    (card_le_card (show S.filter (E i) ⊆ doubleSites D F I (R i) from
      fun _ hj ↦ (mem_filter.mp hj).2)).trans (ho _ (hr i (hsi hi)).1)
  obtain ⟨T,ht,hh,he⟩ := sparse E (by convert hd using 1; congr! 4) (show (2*d+1)*fanSize 9 (9*m+1) < S.card from hn)
  have hti := ht.trans hsi
  have pick (i j) : ∃ a, i ∈ T → j ∈ T → Through D F I (R i a) j := by
    by_cases hi : i ∈ T ∧ j ∈ T
    · obtain ⟨a,ha⟩ := (hr i (hti hi.1)).1.cover _ (hti hi.2)
      exact ⟨a,fun _ _ ↦ ha⟩
    exact ⟨0,fun h g ↦ (hi ⟨h,g⟩).elim⟩
  choose f hf using pick
  have uniq (i j) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) (t) :
      Through D F I (R i t) j ↔ t = f i j := by
    refine ⟨fun hb ↦ ?_,fun e ↦ e.symm ▸ hf _ _ hi hj⟩
    by_contra hn
    exact he _ hi _ hj hne (mem_filter.mpr ⟨hti hj,_,_,hn,hb,hf _ _ hi hj⟩)
  obtain ⟨p,⟨a,b⟩,hp,hp',hv⟩ := homogeneous (m := m) (S := T) (fun i j ↦ (f i j,f j i))
    (by simpa using hh)
  have hs' : univ.image p ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ht (hp' _)
  refine ⟨p,R ∘ p,a,b,hp,hs.mono hs',fun i ↦ hr _ (hti (hp' i)),?_,?_⟩
  · intro i j hij t
    exact (uniq _ _ (hp' i) (hp' j) (hp.ne hij.ne) t).trans
      (by rw [show f (p i) (p j) = a from congrArg Prod.fst (hv _ _ hij)])
  intro i j hij t
  exact (uniq _ _ (hp' j) (hp' i) (hp.ne hij.ne') t).trans
    (by rw [show f (p j) (p i) = b from congrArg Prod.snd (hv _ _ hij)])

end GroupOptimization.TrimodularIP.Caps
