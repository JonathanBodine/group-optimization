import GeneralDeltaChallenges.MarkZones
import GeneralDeltaIP.MarkOrder.Select

/-! # Runs of positions in homogeneous triples

Orient the homogeneous family so that the middle entries increase.
Each adjacent pair is then globally separated or occurs in runs in
this order. If both pairs form runs, three indices witness a run of
whole triples.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Zoning

open Function

variable {s p d m n : ℕ} {f : Fin p → Fin 3 → ℕ}

def Apart (f : Fin p → Fin 3 → ℕ) (a b : Fin 3) : Prop :=
  ∀ i j, f i a < f j b

def Run (f : Fin p → Fin 3 → ℕ) (a b : Fin 3) : Prop :=
  ∀ ⦃i j⦄, i < j → f i b < f j a

theorem restrict (h : Positions p d m f) {q : Fin s → Fin p} (inj : Injective q) :
    Positions s d m (f ∘ q) := by
  refine ⟨h.degree,fun i ↦ h.sorted _,fun i ↦ h.onLine _,fun i ↦ h.hub _,?_⟩
  intro i j k l line eq
  have same := h.unique (q i) j (q k) l line eq
  exact Prod.ext (inj (congrArg Prod.fst same)) (show j = l from congrArg Prod.snd same)

theorem distinct (h : Positions p d m f) {i j : Fin p} (ne : i ≠ j)
    {a : Fin 3} (active : a.val < d) (b : Fin 3) : f i a ≠ f j b :=
  fun eq ↦ ne (congrArg Prod.fst (h.unique i a j b (h.onLine i a active) eq))

theorem reverse (h : Positions p d m f) (same : Consistent f) :
    Consistent (fun i : Fin p ↦ f i.rev) := by
  intro i j k l ij kl a b
  dsimp only
  by_cases line : a.val < d
  · have ji := Fin.rev_lt_rev.mpr ij
    have lk := Fin.rev_lt_rev.mpr kl
    have := distinct h ji.ne.symm line b
    have := distinct h lk.ne.symm line b
    have := same _ _ _ _ ji lk b a
    omega
  have bound (t) : f t b ≤ m := by
    by_cases hb : b.val < d
    · exact (h.onLine t b hb).le
    exact (h.hub t b (by omega)).le
  rw [h.hub _ a (by omega),h.hub _ a (by omega)]
  simp [not_lt.mpr (bound _)]

theorem orient {g : Fin s → Fin 3 → ℕ} (h : Positions s d m g)
    {q : Fin p → Fin s} (inj : Injective q) (same : Consistent (g ∘ q)) :
    ∃ r : Fin p → Fin s, Injective r ∧ Consistent (g ∘ r) ∧
      StrictMono (fun i ↦ g (r i) 1) := by
  by_cases up : ∃ i j, i < j ∧ g (q i) 1 < g (q j) 1
  · obtain ⟨i,j,ij,lt⟩ := up
    exact ⟨q,inj,same,fun _ _ ab ↦ (same _ _ _ _ ij ab 1 1).mp lt⟩
  have pos := restrict h inj
  refine ⟨fun i ↦ q i.rev,inj.comp Fin.rev_injective,reverse pos same,?_⟩
  intro i j ij
  have ji := Fin.rev_lt_rev.mpr ij
  have active : (1 : Fin 3).val < d := by have := h.degree; omega
  exact lt_of_le_of_ne (not_lt.mp fun lt ↦ up ⟨_,_,ji,lt⟩)
    (distinct pos ji.ne.symm active 1)

theorem classify (h : Positions p d m f) (same : Consistent f)
    (up : StrictMono (fun i ↦ f i 1)) {a b : Fin 3}
    (ab : a < b) (lo : a ≤ 1) (hi : 1 ≤ b) : Apart f a b ∨ Run f a b := by
  by_cases apart : Apart f a b
  · exact .inl apart
  unfold Apart at apart
  push Not at apart
  obtain ⟨i,j,le⟩ := apart
  have active : a.val < d := by have := h.degree; omega
  have lt : f j b < f i a := lt_of_le_of_ne le fun eq ↦
    ab.ne (congrArg Prod.snd (h.unique i a j b (h.onLine i a active) eq.symm))
  have ji : j < i := up.lt_iff_lt.mp
    (lt_of_le_of_lt ((h.sorted j).monotone hi) (lt_of_lt_of_le lt ((h.sorted i).monotone lo)))
  exact .inr fun _ _ kl ↦ (same _ _ _ _ ji kl b a).mp lt

def idx (i : Fin n) (j : Fin 3) : Fin (n * 3) := ⟨i.val * 3 + j.val,by omega⟩

theorem idx_inj : Injective (uncurry (@idx n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  have val : i.val * 3 + j.val = k.val * 3 + l.val := congrArg Fin.val eq
  exact Prod.ext (show i = k by omega) (show j = l by omega)

theorem idx_lt {i k : Fin n} (ik : i < k) (j l : Fin 3) : idx i j < idx k l := by
  change i.val * 3 + j.val < k.val * 3 + l.val
  omega

theorem idx_mono (i : Fin n) : StrictMono (idx i) := by
  intro j l h
  change i.val * 3 + j.val < i.val * 3 + l.val
  omega

variable {g : Fin (n * 3) → Fin 3 → ℕ}

theorem combine (hn : 1 ≤ n) (same : Consistent g) (a : Run g 0 1) (b : Run g 1 2) :
    Run g 0 2 := by
  let i : Fin n := ⟨0,hn⟩
  have first := idx_mono i (by decide : (0 : Fin 3) < 1)
  have last := idx_mono i (by decide : (1 : Fin 3) < 2)
  exact fun _ _ lt ↦ (same _ _ _ _ (first.trans last) lt 2 0).mp ((b first).trans (a last))

theorem degree_three (hn : 1 ≤ n) (h : Positions (n * 3) d m g) (b : Run g 1 2) :
    d = 3 := by
  rcases h.degree with rfl | hd
  · let i : Fin n := ⟨0,hn⟩
    have lt := b (idx_mono i (by decide : (0 : Fin 3) < 1))
    rw [h.hub _ 2 (by decide)] at lt
    exact ((h.onLine _ 1 (by decide)).not_ge lt.le).elim
  exact hd

end GroupOptimization.GeneralDeltaIP.Mark.Zoning
