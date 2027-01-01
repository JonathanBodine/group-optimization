import GeneralDeltaIP.Paper3.DiamondImprove

/-!
# Eastbound tracks as one-Lipschitz height functions
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
variable {w : Bits (Tile n)} {u : Bits (Place n)} {A B X K : Set (Place n)} {e : Tile n}

theorem trace {p q : Place n} {D : Set (Place n)} (hp : p ∈ front n) (hd : p ∈ D)
    (path : Relation.ReflTransGen (TrackNet.link (arrows w u) D) p q) :
    ∃ z : ℕ → Place n, z q.1.val = q ∧
      (∀ i ≤ q.1.val, z i ∈ D ∧ (z i).1.val = i) ∧
      ∀ i < q.1.val, arrows w u (z i) (z (i+1)) := by
  induction path with
  | refl =>
    change p.1.val = 0 at hp
    exact ⟨fun _ ↦ p,rfl,fun _ h ↦ ⟨hd,by dsimp only; omega⟩,fun _ h ↦ by omega⟩
  | @tail r s _ edge ih =>
    obtain ⟨z,final,good,step⟩ := ih
    have next : s.1.val = r.1.val + 1 := by
      obtain ⟨e,_,eq,eq'⟩ := edge.2.2
      rw [← eq',← eq]
      exact (slope e).1
    refine ⟨fun i ↦ if i ≤ r.1.val then z i else s,ite_eq_right (by omega),?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact good i ‹_›
      exact ⟨edge.2.1,by omega⟩
    intro i hi
    simp only [ite_eq_left (show i ≤ r.1.val by omega)]
    split
    · exact step i (by omega)
    rw [show i = r.1.val by omega,final]
    exact edge.2.2

structure Track (w : Bits (Tile n)) (u : Bits (Place n)) (h : ℕ → ℕ) : Prop where
  valid : ∀ i ≤ 2*n, h i ≤ 2*n
  even : ∀ i ≤ 2*n, (i + h i) % 2 = 0
  speed : ∀ i < 2*n, h (i+1) = h i + 1 ∨ h i = h (i+1) + 1
  arc : ∀ i < 2*n, arrows w u (place n i (h i)) (place n (i+1) (h (i+1)))

theorem asTrack (wide : 0 < n) (join : TrackNet.joins (arrows w u) X (front n) (back n)) :
    ∃ h : ℕ → ℕ, Track w u h ∧ ∀ i ≤ 2*n, place n i (h i) ∈ X := by
  obtain ⟨p,hp,q,hq,hd,_,path⟩ := join
  obtain ⟨z,_,good,step⟩ := trace hp hd path
  change q.1.val = 2*n at hq
  rw [hq] at good step
  let h := fun i ↦ (z i).2.val
  have atz (i) (hi : i ≤ 2*n) : place n i (h i) = z i := by
    exact (show place n i (h i) = place n (z i).1.val (z i).2.val from by rw [(good i hi).2]).trans
      (place_eta _)
  have advances (i) (hi : i < 2*n) :
      (h (i+1) = h i + 1 ∨ h i = h (i+1) + 1) ∧ (i + h i) % 2 = 0 := by
    obtain ⟨e,_,src,dst⟩ := step i hi
    have s := slope e
    rw [src,dst,(good i (by omega)).2] at s
    exact s.2
  refine ⟨h,⟨fun i _ ↦ Nat.le_of_lt_succ (z i).2.isLt,?_,fun i hi ↦ (advances i hi).1,?_⟩,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact (advances i lt).2
    obtain ⟨j,eq⟩ : ∃ j, 2*n = j+1 := ⟨2*n-1,by omega⟩
    have := advances j (by omega)
    rw [eq]
    omega
  · intro i hi
    rw [atz i (by omega),atz (i+1) hi]
    exact step i hi
  intro i hi
  rw [atz i hi]
  exact (good i hi).1

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
