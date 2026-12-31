import GeneralDeltaIP.FlowOrder.Radius

/-! # Choosing the next center at a maximal membership profile -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

structure Gate (T : Trace d) (k : ℕ) (a : ℚ) (s : ℕ → Finset ℕ)
    (B : Finset (Fin n)) (u : Fin n) : Prop where
  form : Form d k B
  hit : ∃ i ∈ active k s, T.x (tip (s i)) ∈ B
  init : ∀ i ∈ active k s, T.Initial (s i) B
  close : ∀ i ∈ active k s, ∀ j ∈ s i, T.x j ∈ B → T.x j ∈ near d u
  slack : ∀ i ∈ active k s, T.x (tip (s i)) ∈ B →
    ∀ v, d.dist v (T.x (tip (s i))) ≤ 2*a → v ∈ B

theorem Short.gate (h : T.Short k a s) (non : (active k s).Nonempty) :
    ∃ B u, T.Gate k a s B u := by
  let v := fun i ↦ T.x (tip (s i))
  choose r lo hi initial slack using fun i ↦ h.radius (v i)
  let J := fun i ↦ (active k s).filter fun j ↦ d.dist (v i) (v j) ≤ r j
  have self (i) (hi : i ∈ active k s) : i ∈ J i :=
    mem_filter.mpr ⟨hi,by rw [d.self]; linarith [lo i]⟩
  obtain ⟨i,ai,max⟩ := (active k s).exists_max_image (fun i ↦ (J i).card) non
  let B := meet (J i) (fun j ↦ ball d false (v j) (r j))
  have eq (x) : x ∈ B ↔ ∀ j ∈ J i, d.dist x (v j) ≤ r j := by simp [B,ball]
  have init (l) (hl : l ∈ active k s) : T.Initial (s l) B := by
    intro p hp q hq le hq'
    exact mem_meet.mpr fun j hj ↦ initial j l hl p hp q hq le (mem_meet.mp hq' j hj)
  refine ⟨B,v i,⟨?_,⟨i,ai,(eq _).mpr fun j hj ↦ (mem_filter.mp hj).2⟩,init,?_,?_⟩⟩
  · refine (Form.meetAll (k := 0) (J i) _ (fun j _ ↦ Form.disk ..)).up ?_
    rw [zero_add]
    exact (card_filter_le ..).trans active_size
  · intro l hl p hp bp
    have bv := init l hl _ (tip_mem ⟨p,hp⟩) p hp (tip_le hp) bp
    have sub : J i ⊆ J l := fun j hj ↦ mem_filter.mpr
      ⟨(mem_filter.mp hj).1,(eq _).mp bv j hj⟩
    have ll : l ∈ J i := (eq_of_subset_of_card_le sub (max l hl)).symm ▸ self l hl
    have b := (mem_filter.mp ll).2
    have f : d.dist (v l) (T.x p) ≤ a :=
      (T.cost _ _ (tip_le hp)).trans (h.span l hl p hp _ (tip_mem ⟨p,hp⟩))
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · linarith [d.tri (v i) (v l) (T.x p),hi l,h.tiny]
    linarith [(eq _).mp bp i (self i ai),hi i]
  intro l hl bl x hx
  change d.dist x (v l) ≤ 2*a at hx
  refine (eq _).mpr fun j hj ↦ ?_
  have b : d.dist (v l) (v j) + 3*a ≤ r j := slack j l hl ((eq _).mp bl j hj)
  linarith [d.tri x (v l) (v j),h.pos]

end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
