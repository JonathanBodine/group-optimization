import GroupOptimization.Verifier.Pieces
import GroupOptimization.Verifier.Normalize

/-!
# Gluing ternary pieces

Each active overlap has one odd key. Reverse all bags on one side
of a separating link when their signings disagree on this key.
All previously established agreements then remain valid.
-/

namespace GroupOptimization.Verifier

open StarRefinement

variable {T : SumTree} {x : Vector} {n : ℕ} {l : Link} {z : Bag → Vector}

def Agree (T : SumTree) (z : Bag → Vector) (l : Link) : Prop :=
  ∀ b ∈ T.bags, b.id = l.left → ∀ d ∈ T.bags, d.id = l.right →
    ∀ a ∈ l.keys, a ∈ b.labels → a ∈ d.labels → z b a = z d a

theorem Agree.reverse (h : Agree T z l) {c : ℕ → Bool} (hc : c l.left = c l.right) :
    Agree T (Verifier.reverse z c) l := by
  intro b hb hi d hd hj a ha hu hv
  have he := h b hb hi d hd hj a ha hu hv
  unfold Verifier.reverse
  rw [hi, hj, hc]
  split <;> simp [he]

theorem Shape.fix (h : Shape T n) (hs : Sparse T x) (hz : Pieces T x z)
    (hl : l ∈ T.links) (he : ¬ Agree T z l) {c : ℕ → Bool} (hc : c l.left ≠ c l.right) :
    Agree T (reverse z c) l := by
  unfold Agree at he
  push Not at he
  obtain ⟨B,hB,hI,D,hD,hJ,a,ha,haB,haD,hne⟩ := he
  intro b hb hi d hd hj r hr hrb hrd
  have h₁ := (hz B hB).2 _ haB
  have h₂ := (hz D hD).2 _ haD
  have ho : x a % 2 = 1 := by
    by_contra hzero
    exact hne ((h₁.zero hzero).trans (h₂.zero hzero).symm)
  have hm : z b r = -z d r := by
    by_cases hv : x r % 2 = 1
    · rw [h.ids b hb B hB (hi.trans hI.symm), h.ids d hd D hD (hj.trans hJ.symm),
        hs l hl r hr a ha hv ho]
      exact h₁.opposite h₂ hne
    rw [((hz b hb).2 _ hrb).zero hv, ((hz d hd).2 _ hrd).zero hv, neg_zero]
  unfold reverse
  rw [hi,hj]
  cases e₁ : c l.left <;> cases e₂ : c l.right <;> simp [e₁,e₂,hm] at hc ⊢

theorem Shape.agree (h : Shape T n) (hx : Ker T x) (hs : Sparse T x) :
    ∃ z, Pieces T x z ∧ ∀ l ∈ T.links, Agree T z l := by
  classical
  suffices ∀ S : Finset Link, (∀ l ∈ S, l ∈ T.links) →
      ∃ z, Pieces T x z ∧ ∀ l ∈ S, Agree T z l by
    simpa using this T.links.toFinset (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := h.pieces hx
    exact fun _ ↦ ⟨z,hz,by simp⟩
  | @insert l S hl ih =>
    intro hS
    have hl' := hS l (Finset.mem_insert_self ..)
    obtain ⟨z,hz,he⟩ := ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
    by_cases ha : Agree T z l
    · exact ⟨z,hz,(Finset.forall_mem_insert _ _ _).mpr ⟨ha,he⟩⟩
    obtain ⟨c,hc,hd⟩ := h.separates _ hl'
    refine ⟨_, hz.reverse c, (Finset.forall_mem_insert _ _ _).mpr ⟨h.fix hs hz hl' ha hc,
      fun k hk ↦ (he k hk).reverse (hd k (hS k (Finset.mem_insert_of_mem hk)) ?_)⟩⟩
    exact fun e ↦ hl (e ▸ hk)

theorem Shape.shared (h : Shape T n) (he : ∀ l ∈ T.links, Agree T z l)
    {b d : Bag} (hb : b ∈ T.bags) (hd : d ∈ T.bags)
    {a : ℕ} (ha : a ∈ b.labels) (ha' : a ∈ d.labels) : z b a = z d a := by
  by_cases hi : b.id = d.id
  · rw [h.ids b hb d hd hi]
  obtain ⟨l,hl,hj,hm⟩ := h.overlap b hb d hd hi a ha ha'
  rcases hj with ⟨u,v⟩ | ⟨u,v⟩
  · exact he l hl b hb u.symm d hd v.symm a hm ha ha'
  exact (he l hl d hd u.symm b hb v.symm a hm ha' ha).symm

theorem Shape.ternary (h : Shape T n) (hx : Ker T x) (hs : Sparse T x) :
    ∃ y, Ker T y ∧ ∀ a, Matches (y a) (x a) := by
  obtain ⟨z,hz,he⟩ := h.agree hx hs
  have hu (a : ℕ) : ∃ u, Matches u (x a) ∧ ∀ b ∈ T.bags, a ∈ b.labels → u = z b a := by
    by_cases ha : ∃ b ∈ T.bags, a ∈ b.labels
    · obtain ⟨b,hb,hm⟩ := ha
      exact ⟨_, (hz b hb).2 a hm, fun _ hd hr ↦ h.shared he hb hd hm hr⟩
    exact ⟨_, matches_mod _, fun b hb hm ↦ (ha ⟨b,hb,hm⟩).elim⟩
  choose y hy hw using hu
  refine ⟨y, fun b hb ↦ ?_, hy⟩
  have hc : coords b y = coords b (z b) := by
    funext i
    rw [coords, hw _ b hb ⟨i,rfl⟩]
    rfl
  rw [hc]
  exact (hz b hb).1

end GroupOptimization.Verifier
