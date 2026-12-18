import GroupOptimization.Local.FiniteTables
import GroupOptimization.Local.Deletion

/-!
# Isolating an optimal set with local choices

Lemma 6.3. Freeze the choices incurring positive penalty, then use
Theorem 6.1 for both extensions and deletions with the enlarged forbidden set.
The resulting pins make the set a least minimizer of the ordinary cost.
-/

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset GroupOptimization.GroupSFM GroupOptimization.CongruencySubmodular.Tables
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G] {d : ℕ}
variable {L : Finset (Finset V)} {f : Finset V → ℝ} {M : Menu V G ι d}
variable {S : Finset V} {J I : Finset ι} {r : G} {a b : ι → G} {p : ι → ℝ}

/-- After the switched tables have been fixed, the enlarged forbidden set
gives enough pins for all strict comparisons with subsets. -/
theorem Minimal.deletion_pins (hs : M.Minimal L J f r S a p)
    (hL : UnionInterClosed L) (hF : RewardSupermodular L (-f)) (h : M.Valid L J (-f))
    (hd : 1 ≤ d) (hc : M.FiniteOffers L J)
    (hf : M.Fixed J I S r a b (∑ j ∈ J, p j))
    (hsame : ∀ X ∈ L, ∀ j ∈ I, M.Same j X S) :
    ∃ P ⊆ S, P.card ≤ beta (Fintype.card G) d
        (enlarged {r} r (fun j ↦ b j - a j) I).card ∧
      ∀ X ∈ L, P ⊆ X → f S ≤ f (S ∩ X) ∧ (f (S ∩ X) ≤ f S → S ⊆ X) := by
  obtain ⟨ε, hε, hgap⟩ := hs.gap (fun X hx ↦ costs_finite (hc X hx))
  let Z := enlarged {r} r (fun j ↦ b j - a j) I
  let N := M.pull (S \ ·) I a r
  have hp := deletions_pullback L S f ε
  have he : (∅ : Finset V) ∈ deletions L S := by simp [hs.member]
  have hsafe : N.Safe (deletions L S) (J \ I) (removal f S ε) Z := by
    intro X hx c q hq ht
    have hxs := (mem_deletions.mp hx).1
    have hxl := hp.maps hx
    obtain ⟨w, v, hw, hr, hcost⟩ :=
      hf.lift h hs.member hxl (hsame _ hxl) hq ht
    have hle := hgap _ hxl w v hw (mem_singleton.mp hr) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hxs] at hle
    unfold removal
    linarith
  obtain ⟨P, hpc, hit⟩ := finiteTransversal hd (M := N) (Z := Z) (deletions_ring hL S) he
    (hp.supermodular hF) (by simp [removal]) (h.pull hp) (hf.zero sdiff_empty)
    (zero_mem_enlarged (mem_singleton_self r)) hsafe
    (fun _ hx j hj ↦ hc _ (hp.maps hx) j (mem_sdiff.mp hj).1)
  refine ⟨P ∩ S, inter_subset_right, (card_le_card inter_subset_left).trans hpc, ?_⟩
  intro X hx hpx
  have hm : S \ X ∈ deletions L S :=
    mem_deletions.mpr ⟨sdiff_subset, by rw [sdiff_sdiff_self_left]; exact hL.inter hs.member hx⟩
  have hle : removal f S ε (S \ X) ≤ 0 := by
    by_contra! hpos
    obtain ⟨v, hv⟩ := hit _ hm hpos
    obtain ⟨hvs, hvp⟩ := mem_inter.mp hv
    exact (mem_sdiff.mp hvs).2 (hpx (mem_inter.mpr ⟨hvp, (mem_sdiff.mp hvs).1⟩))
  unfold removal at hle
  rw [sdiff_sdiff_self_left] at hle
  have hn : 0 ≤ ε * (S \ X).card := by positivity
  refine ⟨by linarith, fun ht ↦ ?_⟩
  by_contra hbad
  have hpos : (0 : ℝ) < (S \ X).card := by
    exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr hbad)
  linarith [mul_pos hε hpos]

/-- Extensions require only weak comparisons, without any perturbation. -/
theorem Minimum.addition_pins (hs : M.Minimum L J f r S a p)
    (hL : UnionInterClosed L) (hF : RewardSupermodular L (-f)) (h : M.Valid L J (-f))
    (hd : 1 ≤ d) (hc : M.FiniteOffers L J)
    (hf : M.Fixed J I S r a b (∑ j ∈ J, p j))
    (hsame : ∀ X ∈ L, ∀ j ∈ I, M.Same j X S) :
    ∃ Q : Finset V, Disjoint S Q ∧ Q.card ≤ beta (Fintype.card G) d
        (enlarged {r} r (fun j ↦ b j - a j) I).card ∧
      ∀ X ∈ L, Disjoint X Q → f S ≤ f (S ∪ X) := by
  let Z := enlarged {r} r (fun j ↦ b j - a j) I
  let N := M.pull (S ∪ ·) I a r
  let H (X : Finset V) := f S - f (S ∪ X)
  have hp : Pullback L (additions L S ∅) (-f) H (S ∪ ·) := by
    refine additions_pullback fun X _ Y _ ↦ ?_
    rw [add_slack]
    simp only [slack, H, Pi.neg_apply]
    linarith
  have hsafe : N.Safe (additions L S ∅) (J \ I) H Z := by
    intro X hx c q hq ht
    have hxl := hp.maps hx
    obtain ⟨w, v, hw, hr, hcost⟩ :=
      hf.lift h hs.member hxl (hsame _ hxl) hq ht
    have hle := hs.best _ hxl w v hw (mem_singleton.mp hr)
    unfold H
    linarith
  obtain ⟨Q, hqc, hit⟩ := finiteTransversal hd (M := N) (Z := Z) (additions_ring hL S ∅)
    (empty_additions hs.member _) (hp.supermodular hF) (by simp [H]) (h.pull hp)
    (hf.zero (union_empty _)) (zero_mem_enlarged (mem_singleton_self r)) hsafe
    (fun _ hx j hj ↦ hc _ (hp.maps hx) j (mem_sdiff.mp hj).1)
  refine ⟨Q \ S, disjoint_sdiff, (card_le_card sdiff_subset).trans hqc, ?_⟩
  intro X hx hd
  have hm : X \ S ∈ additions L S ∅ := mem_additions.mpr
    ⟨sdiff_disjoint, by simp, by rw [union_sdiff_self_eq_union]; exact hL.union hs.member hx⟩
  have hle : H (X \ S) ≤ 0 := by
    by_contra! hpos
    obtain ⟨v, hv⟩ := hit _ hm hpos
    obtain ⟨hvx, hvq⟩ := mem_inter.mp hv
    exact disjoint_left.mp hd (mem_sdiff.mp hvx).1 (mem_sdiff.mpr ⟨hvq, (mem_sdiff.mp hvx).2⟩)
  simpa [H, union_sdiff_self_eq_union] using hle

/-- Lemma 6.3 for menus with finite sets of costs. The pins isolate the ordinary
cost, using the bound β of Theorem 6.1 for both sides. -/
theorem Minimal.isolation (hs : M.Minimal L J f r S a p)
    (hL : UnionInterClosed L) (hf : SubmodularOn L f) (h : M.Valid L J (-f))
    (hd : 1 ≤ d) (hc : M.FiniteOffers L J) :
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧
      P.card ≤ beta (Fintype.card G) d 1 ∧ Q.card ≤ beta (Fintype.card G) d 1 ∧
      LeastOptimizer (pin L P Q) f S := by
  let I := paid J p
  let b := fun j ↦ M.defaultLabel j S
  let N := M.reset S a p
  let Z := enlarged {r} r (fun j ↦ b j - a j) I
  have hblock : N.Fixed J I S r a b (∑ j ∈ J, p j) := hs.toMinimum.fixed h
  obtain ⟨A, B, ha, hb, has, hsb, hpin⟩ := h.pins hblock.sub S
  let D := pin L A B
  have sub : D ⊆ L := filter_subset _ _
  have hD := pin_ring hL A B
  have hN : N.Valid D J (-f) := (h.reset hs.member hs.choices).restrict sub
  have hneg : RewardSupermodular D (-f) := by
    intro X Y hx hy
    simp only [Pi.neg_apply]
    linarith [hf (sub hx) (sub hy)]
  have hs' : N.Minimal D J f r S a p := by
    refine ⟨⟨mem_pin.mpr ⟨hs.member, has, hsb⟩, hs.choices, hs.label, ?_⟩, ?_⟩
    · exact fun X hx ↦ hs.best X (sub hx)
    exact fun X hx ↦ hs.least X (sub hx)
  have hsame : ∀ X ∈ D, ∀ j ∈ I, N.Same j X S := by
    intro X hx
    obtain ⟨hx', hax, hxb⟩ := mem_pin.mp hx
    exact hpin hx' hax hxb
  obtain ⟨P, hp, hpc, left⟩ := hs'.deletion_pins hD hneg hN hd
    (fun X hx ↦ hc X (sub hx)) hblock hsame
  obtain ⟨Q, hq, hqc, right⟩ := hs'.toMinimum.addition_pins hD hneg hN hd (fun X hx ↦ hc X (sub hx)) hblock hsame
  have hcard : 1 + I.card ≤ Z.card := hs.toMinimum.paid_card h
  have hbudget : d * I.card + beta (Fintype.card G) d Z.card ≤ beta (Fintype.card G) d 1 :=
    calc
      _ ≤ I.card * (d + 2 * nu (Fintype.card G) d) + beta (Fintype.card G) d Z.card := by
        rw [Nat.mul_comm d]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
      _ ≤ _ := by
        unfold beta
        rw [← Nat.add_mul]
        have hz := card_le_univ Z
        exact Nat.mul_le_mul_right _ (by omega)
  have all (X : Finset V) (hx : X ∈ pin L (A ∪ P) (B ∪ Q)) :
      f S ≤ f X ∧ (f X ≤ f S → S ⊆ X) := by
    obtain ⟨hxl, hinc, hexc⟩ := mem_pin.mp hx
    obtain ⟨hax, hpx⟩ := union_subset_iff.mp hinc
    obtain ⟨hxb, hxq⟩ := disjoint_union_right.mp hexc
    have hxd : X ∈ D := mem_pin.mpr ⟨hxl, hax, hxb⟩
    obtain ⟨hl, hleast⟩ := left X hxd hpx
    have hr := right X hxd hxq
    have hsub := hf hs.member hxl
    exact ⟨by linarith, fun hle ↦ hleast (by linarith)⟩
  have hinc := union_subset has hp
  have hexc := disjoint_union_right.mpr ⟨hsb, hq⟩
  exact ⟨A ∪ P, B ∪ Q, hinc, hexc,
    (card_union_le _ _).trans ((Nat.add_le_add ha hpc).trans hbudget),
    (card_union_le _ _).trans ((Nat.add_le_add hb hqc).trans hbudget),
    ⟨mem_pin.mpr ⟨hs.member, hinc, hexc⟩, fun X hx ↦ (all X hx).1⟩,
    fun X hx ↦ (all X hx).2⟩

end GroupOptimization.Positive.Local.Menu
