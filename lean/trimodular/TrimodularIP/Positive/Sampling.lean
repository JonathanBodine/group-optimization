import TrimodularIP.Positive.BadLeaves

/-!
# A finite weighted replacement for independent sampling

At each insertion avoid the selected sites, each bad pair tail and
each bad triple tail corresponding to an already available pair.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical


variable {ι τ : Type} [Fintype τ] {w : τ → ℝ} {B : Finset τ} {f : τ → ι}
  {I J K : Finset ι} {a b : ℝ} {P : ι → ι → Prop} {Q : ι → ι → ι → Prop}

theorem mass_nonneg (hw : 0 ≤ w) (B : Finset τ) (f : τ → ι) (J : Finset ι) :
    0 ≤ mass w B f J := by
  apply sum_nonneg
  intro i _
  split;exact hw i;exact le_rfl

theorem mass_mono (hw : 0 ≤ w) (h : J ⊆ K) :
    mass w B f J ≤ mass w B f K := by
  apply sum_le_sum
  intro i _
  have h₀ : 0 ≤ w i := hw i
  split_ifs <;> first | exact le_rfl | exact h₀ | grind

theorem mass_union (hw : 0 ≤ w) (J K : Finset ι) :
    mass w B f (J ∪ K) ≤ mass w B f J + mass w B f K := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h₀ : 0 ≤ w i := hw i
  simp only [mem_union]
  split_ifs <;> grind

theorem mass_many {α : Type} (hw : 0 ≤ w) (s : Finset α) (t : α → Finset ι)
    (h : ∀ i ∈ s, mass w B f (t i) ≤ a) :
    mass w B f (s.biUnion t) ≤ s.card * a := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    apply (mass_union hw _ _).trans
    linarith [h i (mem_insert_self _ _),ih (fun k hk ↦ h k (mem_insert_of_mem hk))]

structure Tails (w : τ → ℝ) (B : Finset τ) (f : τ → ι) (I : Finset ι)
    (P : ι → ι → Prop) (Q : ι → ι → ι → Prop) (a b : ℝ) : Prop where
  nonneg : 0 ≤ w
  one : ∀ p, mass w B f {p} ≤ 1
  two : ∀ p ∈ I, ∀ J ⊆ I, p ∉ J → (∀ k ∈ J, ¬P p k) → mass w B f J ≤ a
  three : ∀ p ∈ I, ∀ k ∈ I, p ≠ k → P p k →
    ∀ J ⊆ I, p ∉ J → k ∉ J → (∀ l ∈ J, ¬Q p k l) → mass w B f J ≤ b

def budget (a b : ℝ) (m : ℕ) : ℝ := m * 1 + m * a + m * (m * b)


theorem Tails.next (h : Tails w B f I P Q a b) (hb : 0 ≤ b)
    (hJ : J ⊆ I) (hm : budget a b J.card < mass w B f I) :
    ∃ l ∈ I, l ∉ J ∧ (∀ i ∈ J, P i l) ∧ ∀ i ∈ J, ∀ k ∈ J, i ≠ k → P i k → Q i k l := by
  let U := fun i ↦ I.filter (fun k ↦ k ≠ i ∧ ¬ P i k)
  let V := fun i k ↦ I.filter (fun l ↦ i ≠ k ∧ P i k ∧ l ≠ i ∧ l ≠ k ∧ ¬Q i k l)
  have hu : mass w B f (J.biUnion U) ≤ J.card * a := by
    refine mass_many h.nonneg J U fun i hi ↦ h.two i (hJ hi) _ (filter_subset _ _) ?_ ?_
    · exact fun hh ↦ (mem_filter.mp hh).2.1 rfl
    exact fun k hk ↦ (mem_filter.mp hk).2.2
  have hv : mass w B f (J.biUnion (fun i ↦ J.biUnion (V i))) ≤ J.card * (J.card * b) := by
    refine mass_many h.nonneg J _ fun i hi ↦ mass_many h.nonneg J _ fun k hk ↦ ?_
    by_cases he : i ≠ k ∧ P i k
    · refine h.three i (hJ hi) k (hJ hk) he.1 he.2 _ (filter_subset _ _) ?_ ?_ ?_
      · exact fun hh ↦ (mem_filter.mp hh).2.2.2.1 rfl
      · exact fun hh ↦ (mem_filter.mp hh).2.2.2.2.1 rfl
      exact fun l hl ↦ (mem_filter.mp hl).2.2.2.2.2
    have he' : V i k = ∅ := by ext; simp [V];tauto
    simpa [he',mass] using hb
  have hj : mass w B f J ≤ J.card * (1:ℝ) := by
    have e : J.biUnion (fun i ↦ ({i}:Finset ι)) = J := by ext; simp
    simpa only [e] using mass_many h.nonneg J (fun i ↦ ({i}:Finset ι)) (fun i _ ↦ h.one i)
  let R := J.biUnion (fun i ↦ J.biUnion (V i))
  have hsub : ¬ I ⊆ (J ∪ J.biUnion U) ∪ R := by
    intro hs
    have hh := (mass_mono (B := B) (f := f) h.nonneg hs).trans (mass_union h.nonneg _ _)
    have hh' := mass_union (B := B) (f := f) h.nonneg J (J.biUnion U)
    unfold budget at hm
    change mass w B f R ≤ _ at hv
    linarith
  obtain ⟨l,hl,hout⟩ := not_subset.mp hsub
  simp only [mem_union,not_or] at hout
  refine ⟨l,hl,hout.1.1,?_,?_⟩
  · intro i hi
    by_contra hn
    exact hout.1.2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,fun e ↦ hout.1.1 (e.symm ▸ hi),hn⟩⟩)
  intro i hi k hk hne hp
  by_contra hn
  exact hout.2 (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨k,hk,mem_filter.mpr
    ⟨hl,hne,hp,fun e ↦ hout.1.1 (e.symm ▸ hi),fun e ↦ hout.1.1 (e.symm ▸ hk),hn⟩⟩⟩)


def Orient (P : ι → ι → Prop) (Q : ι → ι → ι → Prop) (J : Finset ι) : Prop :=
  (∀ i ∈ J, ∀ k ∈ J, i ≠ k → P i k ∨ P k i) ∧
  ∀ i ∈ J, ∀ k ∈ J, ∀ l ∈ J, i ≠ k → i ≠ l → k ≠ l →
    ∃ x ∈ J, ∃ y ∈ J, ∃ z ∈ J, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Q x y z ∧
      ({x,y,z} : Finset ι) = {i,k,l}

theorem Tails.select (h : Tails w B f I P Q a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ)
    (hm : budget a b m < mass w B f I) :
    ∃ J ⊆ I, J.card = m ∧ Orient P Q J := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Orient]⟩
  | succ m ih =>
    have hle : budget a b m ≤ budget a b (m+1) := by
      unfold budget
      gcongr <;> exact Nat.le_succ _
    obtain ⟨J,hJ,hc,hp,hq⟩ := ih (hle.trans_lt hm)
    obtain ⟨l,hl,hn,h₁,h₂⟩ := h.next hb hJ (by rw [hc];exact hle.trans_lt hm)
    refine ⟨insert l J,insert_subset hl hJ,by rw [card_insert_of_notMem hn,hc],?_,?_⟩
    · simp only [mem_insert]; grind
    have hf (i) (hi : i ∈ J) (k) (hk : k ∈ J) (hne : i ≠ k) :
        ∃ x ∈ insert l J, ∃ y ∈ insert l J, ∃ z ∈ insert l J, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          Q x y z ∧ ({x,y,z} : Finset ι) = {i,k,l} := by
      rcases hp _ hi _ hk hne with he|he
      · exact ⟨i,mem_insert_of_mem hi,k,mem_insert_of_mem hk,l,mem_insert_self _ _,
          hne,by grind,by grind,h₂ i hi k hk hne he,rfl⟩
      exact ⟨k,mem_insert_of_mem hk,i,mem_insert_of_mem hi,l,mem_insert_self _ _,
        Ne.symm hne,by grind,by grind,h₂ k hk i hi (Ne.symm hne) he,insert_comm _ _ _⟩
    intro i hi k hk t ht hik hit hkt
    rcases mem_insert.mp hi with rfl|hi₀
    · have hk' := (mem_insert.mp hk).resolve_left (Ne.symm hik)
      have ht' := (mem_insert.mp ht).resolve_left (Ne.symm hit)
      rw [show ({i,k,t} : Finset ι) = {k,t,i} by ext; simp; tauto]
      exact hf _ hk' _ ht' hkt
    rcases mem_insert.mp hk with rfl|hk₀
    · have ht' := (mem_insert.mp ht).resolve_left (Ne.symm hkt)
      rw [show ({i,k,t} : Finset ι) = {i,t,k} by ext; simp; tauto]
      exact hf _ hi₀ _ ht' hit
    rcases mem_insert.mp ht with rfl|ht₀
    · exact hf _ hi₀ _ hk₀ hik
    obtain ⟨x,hx,y,hy,z,hz,h'⟩ := hq i hi₀ k hk₀ t ht₀ hik hit hkt
    exact ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,z,mem_insert_of_mem hz,h'⟩

end GroupOptimization.TrimodularIP.Positive
