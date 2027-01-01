import GeneralDeltaIP.AstraDisk.PairSpace

/-! # Simultaneous choices at disjoint, nonadjacent pairs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}
    {I : Type} {S : I → Site r} {L R : I → Grid.Vertex n}
    {F : I → Bool → Site r → Prop} {d e : I}

def select (_S : I → Site r) (L R : I → Grid.Vertex n)
    (F : I → Bool → Site r → Prop) (a : I → Bool) (P : Site r) : Grid.Vertex n :=
  if h : ∃ d, label n P ∈ blocks L R d then
    pick (L h.choose) (R h.choose) (F h.choose (a h.choose) P)
  else label n P

namespace Batch

variable (g : Batch r n c S L R F) {a : I → Bool}
include g

lemma value (m : label n P ∈ blocks L R d) :
    select S L R F a P = pick (L d) (R d) (F d (a d) P) := by
  have h : ∃ e, label n P ∈ blocks L R e := ⟨d,m⟩
  rw [select,dite_eq_left h,g.identify h.choose_spec m (.inl rfl)]

lemma region : select S L R F a P ∈ blocks L R d ↔ label n P ∈ blocks L R d := by
  constructor
  · intro h
    unfold select at h
    split at h
    · rename_i m
      exact (g.identify (pick.mem _) h (.inl rfl)) ▸ m.choose_spec
    exact h
  intro h
  rw [g.value h]
  exact pick.mem _

lemma unused (off : ¬ ∃ d, i ∈ blocks L R d) :
    select S L R F a ⁻¹' {i} = cell r i := by
  ext P
  rw [g.proper.location,mem_preimage,mem_singleton_iff]
  by_cases m : ∃ d, label n P ∈ blocks L R d
  · obtain ⟨d,h⟩ := m
    exact iff_of_false (fun e ↦ off ⟨d,e ▸ (g.region.mpr h : select S L R F a P ∈ _)⟩)
      (fun e ↦ off ⟨d,e ▸ h⟩)
  rw [select,dite_eq_right m]

lemma home : label n P ∈ blocks L R d ↔ P ∈ cell r (L d) ∪ cell r (R d) := by
  rw [mem_union,g.proper.location,g.proper.location]
  rfl

lemma first (a : I → Bool) (d : I) :
    select S L R F a ⁻¹' {L d} = lower r (L d) (R d) (F d (a d)) := by
  ext P
  rw [mem_preimage,mem_singleton_iff,lower,mem_ofPred_eq,← g.home]
  have ne := (g.cuts d).adj.ne
  constructor
  · intro e
    have m := g.region.mp (show select S L R F a P ∈ blocks L R d by rw [e]; exact .inl rfl)
    rw [g.value m] at e
    refine ⟨m,?_⟩
    unfold pick at e
    split at e
    · assumption
    exact (ne e.symm).elim
  rintro ⟨m,h⟩
  rw [g.value m,pick,ite_eq_left h]

lemma second (a : I → Bool) (d : I) :
    select S L R F a ⁻¹' {R d} = upper r (L d) (R d) (F d (a d)) := by
  ext P
  rw [mem_preimage,mem_singleton_iff,upper,mem_ofPred_eq,← g.home]
  have ne := (g.cuts d).adj.ne
  constructor
  · intro e
    have m := g.region.mp (show select S L R F a P ∈ blocks L R d by rw [e]; exact .inr rfl)
    rw [g.value m] at e
    refine ⟨m,?_⟩
    intro h
    rw [pick,ite_eq_left h] at e
    exact ne e
  rintro ⟨m,h⟩
  rw [g.value m,pick,ite_eq_right h]

lemma live (a : I → Bool) (i : Grid.Vertex n) :
    (select S L R F a ⁻¹' {i}).Nonempty ∧ joined (select S L R F a ⁻¹' {i}) := by
  by_cases m : ∃ d, i ∈ blocks L R d
  · obtain ⟨d,hd⟩ := m
    have k := (g.cuts d).ok (a d)
    rcases hd with e|e
    · rw [e,g.first]
      exact ⟨k.first.nonempty g.proper,k.connected1⟩
    rw [mem_singleton_iff.mp e,g.second]
    exact ⟨k.second.nonempty g.proper,k.connected2⟩
  rw [g.unused m]
  exact ⟨g.proper.nonempty i,g.proper.tied i⟩

lemma external (a : I → Bool) (adj : near i j) (off : ¬ ∃ d, j ∈ blocks L R d) :
    contact (select S L R F a ⁻¹' {i}) (select S L R F a ⁻¹' {j}) := by
  rw [g.unused off]
  by_cases m : ∃ d, i ∈ blocks L R d
  · obtain ⟨d,hd⟩ := m
    have k := (g.cuts d).ok (a d)
    rcases hd with e|e
    · subst i
      rw [g.first]
      exact k.first.outgoing g.proper adj (fun e ↦ off ⟨d,.inr e⟩)
    have eq := mem_singleton_iff.mp e
    subst i
    rw [g.second]
    exact k.second.outgoing g.proper adj (fun e ↦ off ⟨d,.inl e⟩)
  rw [g.unused m]
  exact g.proper.bridge adj

lemma contacts (a : I → Bool) (adj : near i j) :
    contact (select S L R F a ⁻¹' {i}) (select S L R F a ⁻¹' {j}) := by
  by_cases m : ∃ d, i ∈ blocks L R d
  · by_cases k : ∃ e, j ∈ blocks L R e
    · obtain ⟨d,h⟩ := m
      obtain ⟨e,l⟩ := k
      obtain rfl := g.identify h l (.inr adj)
      have w := ((g.cuts d).ok (a d)).link
      simp only [blocks,mem_insert_iff,mem_singleton_iff] at h l
      rcases h with rfl|rfl <;> rcases l with rfl|rfl
      · exact (adj.ne rfl).elim
      · rw [g.first,g.second]
        exact w
      · rw [g.second,g.first]
        exact w.rev
      exact (adj.ne rfl).elim
    exact g.external a adj k
  exact (g.external a adj.rev m).rev

end Batch

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk
