import GeneralDeltaIP.BlockSupply.Shift
import Mathlib.Data.Fin.Tuple.Basic

/-! # Adjoining the new block to the old family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}
variable {d e m C : ℕ} {a : K} {Z P : Finset V} {b : ℚ}
  {T : Fin m → Tile V (Fin d)}
variable {R z w : ℚ} {U : Fin 1 → Tile V (Fin d)}

theorem Reward.glue (hr : Reward L F) (hR : ∀ A ∈ L, F A ≤ R)
    (hB : B ∈ L) (hS : S ∈ L) (hb : z ≤ F B) (hs : w ≤ F S) :
    z + w - R ≤ F (B ∪ S) := by
  linarith [hr.sup hB hS, hR _ (hr.inter hB hS)]

omit [DecidableEq I] in
theorem Tile.Good.enlarge (h : t.Good B f) (he : B ⊆ S) : t.Good S f :=
  ⟨h.sub.trans he, h.apart, h.free, h.active⟩

omit [DecidableEq I] in
theorem Tile.Offers.raise (h : t.Offers L F B z) (hr : Reward L F)
    (hR : ∀ A ∈ L, F A ≤ R) (hS : S ∈ L) (hs : w ≤ F S)
    (hd : Disjoint t.whole S) : t.Offers L F (B ∪ S) (z+w-R) := by
  intro A
  obtain ⟨hm,hv⟩ := h A
  have he : (B ∪ S) \ t.cut A = (B \ t.cut A) ∪ S := by
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (hd.mono_left (t.cut_sub A)).symm]
  rw [he]
  exact ⟨hr.union hm hS, hr.glue hR hm hS hv hs⟩

omit [DecidableEq I] [Fintype I] in
theorem Tile.Offers.afterTrim (h : t.Offers L F S w) (hr : Reward L F)
    (hR : ∀ A ∈ L, F A ≤ R) (hB : B ∈ L) (hb : z ≤ F B) :
    (t.trim B).Offers L F (B ∪ S) (z+w-R) := by
  intro A
  obtain ⟨hm,hv⟩ := h A
  have he : (B ∪ S) \ (t.trim B).cut A = B ∪ (S \ t.cut A) := by
    rw [Tile.trim_cut]
    ext x
    simp only [mem_union, mem_sdiff]
    grind
  rw [he]
  exact ⟨hr.union hB hm, hr.glue hR hB hm hb hv⟩

omit [AddCommGroup G] in
theorem Stock.extend (old : Stock L F f g B T z)
    (next : Stock L F (fun X => f (B ∪ X)) (fun X => g (B ∪ X)) S U w)
    (hr : Reward L F) (hR : ∀ A ∈ L, F A ≤ R) (hf : Degree d f)
    (hd : ∀ i, Disjoint (T i).whole S) :
    ∃ T' : Fin (m+1) → Tile V (Fin d), Stock L F f g (B ∪ S) T' (z+w-R) := by
  let u := (U 0).trim B
  have hh : ∀ i, Disjoint (T i).whole u.whole := by
    intro i
    dsimp only [u]
    rw [Tile.trim_whole]
    exact (hd i).mono_right (sdiff_subset.trans (next.good _).sub)
  refine ⟨Fin.cons u T, hr.union old.mem next.mem, ?_, ?_,
    hr.glue hR old.mem next.mem old.value next.value, ?_, ?_, ?_⟩
  · simpa [old.primary] using next.primary
  · simpa [old.second] using next.second
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp
    · exact fun _ => (hh _).symm
    · exact hh _
    exact old.split _ _
  · intro i
    cases i using Fin.cases
    · simp only [Fin.cons_zero]
      exact tileTransfer (by simpa using hf : Degree (Fintype.card (Fin d)) f) (next.good 0)
    · simp only [Fin.cons_succ]
      exact (old.good _).enlarge subset_union_left
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]
    exact (next.offers 0).afterTrim hr hR old.mem old.value
  simp only [Fin.cons_succ]
  exact (old.offers _).raise hr hR next.mem next.value (hd _)

end GroupOptimization.GeneralDeltaIP.PolyHit
