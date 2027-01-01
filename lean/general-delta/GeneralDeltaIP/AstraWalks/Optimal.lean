import GeneralDeltaIP.AstraWalks.Progress

/-! # Recovering an optimal order without an a priori width parameter -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


def place (F : Fin m → Dart (Fin n)) (w : ℕ) (x : Fin n) :=
  (univ.filter fun i : Fin n ↦ x ∉ chain F w (i.val+1)).card

theorem full (h : live F w ∅) : chain F w n = univ :=
  eq_univ_of_card _ (by rw [(progress h n le_rfl).2.1,Fintype.card_fin])

theorem place_lt (h : live F w ∅) (x : Fin n) : place F w x < n := by
  have pos := x.isLt
  have r := card_lt_card (show (univ.filter fun i : Fin n ↦ x ∉ chain F w (i.val+1)) ⊂ univ by
    refine ⟨subset_univ _,fun sub ↦ ?_⟩
    have p := (mem_filter.mp (sub (mem_univ (⟨n-1,by omega⟩ : Fin n)))).2
    simp [Nat.sub_add_cancel (show 1 ≤ n by omega),full h] at p)
  simpa [place] using r

theorem earlier (h : live F w ∅) (x : Fin n) (k : ℕ) :
    place F w x < k ↔ x ∈ chain F w k := by
  rcases lt_or_ge n k with l|l
  · exact iff_of_true ((place_lt h x).trans l)
      (monotone F w l.le (show x ∈ chain F w n by simp [full h]))
  cases k with
  | zero => simp [chain]
  | succ k =>
    let i : Fin n := ⟨k,l⟩
    constructor
    · contrapose!
      intro miss
      have u : Iic i ⊆ (univ.filter fun j : Fin n ↦ x ∉ chain F w (j.val+1)) := by
        intro j m
        exact mem_filter.mpr ⟨mem_univ _,fun p ↦ miss
          (monotone F w (Nat.succ_le_succ (show j ≤ i from mem_Iic.mp m)) p)⟩
      simpa [place,Fin.card_Iic,i] using card_le_card u
    intro m
    have u : (univ.filter fun j : Fin n ↦ x ∉ chain F w (j.val+1)) ⊆ Iio i := by
      intro j p
      exact mem_Iio.mpr (lt_of_not_ge fun l ↦ (mem_filter.mp p).2
        (monotone F w (Nat.succ_le_succ (show k ≤ j.val from l)) m))
    simpa [place,Fin.card_Iio,i] using Nat.lt_succ_of_le (card_le_card u)

theorem order_width (h : live F w ∅) : Width F univ (place F w) w := by
  constructor
  · intro x y e
    let k := place F w x
    have p := place_lt h x
    obtain ⟨a,c,_⟩ := progress h k p.le
    obtain ⟨v,_,d⟩ := next_eq a (fun d ↦ by simp [d,k] at c; omega)
    have one (z : Fin n) (e : place F w z = k) : z = v := by
      have m := (earlier h z (k+1)).mp (by omega)
      rw [chain,d,mem_insert] at m
      exact m.resolve_right fun u ↦ (lt_irrefl k) (e ▸ (earlier h z k).mpr u)
    exact (one x rfl).trans (one y e.symm).symm
  intro t
  by_cases l : t ≤ n
  · simpa only [crosses,earlier h,boundary] using (progress h t l).2.2
  simp [crosses,fun x ↦ (place_lt h x).trans (lt_of_not_ge l)]

def scan (F : Fin m → Dart (Fin n)) : ℕ → ℕ
  | 0 => 0
  | k+1 => if live F (scan F k) ∅ then scan F k else scan F k+1

theorem scan_le (h : live F w ∅) (k : ℕ) : scan F k ≤ w := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [scan]
    split
    · exact ih
    next p => exact Nat.succ_le_of_lt (lt_of_le_of_ne ih fun e ↦ p (e.symm ▸ h))

theorem scan_size (F : Fin m → Dart (Fin n)) (k : ℕ) : scan F k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [scan]; split <;> omega

theorem found (F : Fin m → Dart (Fin n)) : live F (scan F m) ∅ := by
  have claim (k : ℕ) : live F (scan F k) ∅ ∨ scan F k = k := by
    induction k with
    | zero => exact Or.inr rfl
    | succ k ih =>
      rw [scan]
      split
      next l => exact Or.inl l
      next l => exact Or.inr (congrArg Nat.succ (ih.resolve_left l))
  rcases claim m with h|h
  · exact h
  rw [h]
  exact begin_live (r := Fin.val) ⟨Fin.val_injective,fun t ↦ by
    simpa using card_le_univ (univ.filter fun i ↦ crosses Fin.val t (F i))⟩

end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

