import Mathlib

/-!
# A three-color graph with mandatory vertices

A non-bipartite graph loses that property when any one color is
removed. If each vertex is mandatory for some color, the graph is a
triangle. We avoid shortest odd walks by looking at the neighbors and
non-neighbors of a single vertex.
-/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Sites.Clique

open Finset Function
open scoped Classical

variable {A K : Type}

/-- Edges may have several colors, with no parallel-edge restriction. -/
structure Paint (A K : Type) where
  edge : K → A → A → Prop
  symm : ∀ {k x y}, edge k x y → edge k y x
  ne : ∀ {k x y}, edge k x y → x ≠ y
  used : ∀ k, ∃ x y, edge k x y
  required : ∀ x, ∃ k, ∀ a b, edge k a b → x = a ∨ x = b
  two : ∀ k, ∃ f : A → Bool, ∀ d, d ≠ k → ∀ x y, edge d x y → f x ≠ f y
  odd : ¬ ∃ f : A → Bool, ∀ k x y, edge k x y → f x ≠ f y

namespace Paint
variable (G : Paint A K)

def Adj (x y : A) : Prop := ∃ k, G.edge k x y

theorem adj_symm {x y} (h : G.Adj x y) : G.Adj y x :=
  h.imp fun _ he ↦ G.symm he

theorem adj_ne {x y} (h : G.Adj x y) : x ≠ y := by
  obtain ⟨_, he⟩ := h
  exact G.ne he

/-- Every vertex has a neighbor different from any prescribed other vertex. -/
theorem other (x y : A) (h : x ≠ y) : ∃ z, G.Adj x z ∧ z ≠ y := by
  obtain ⟨k, hk⟩ := G.required x
  obtain ⟨f, hf⟩ := G.two k
  by_contra! hn
  apply G.odd
  refine ⟨fun z ↦ if z = x then !f y else f z, fun d a b he ↦ ?_⟩
  by_cases ha : a = x
  · subst a
    have hy := hn b ⟨d, he⟩
    subst b
    simp [h.symm]
  by_cases hb : b = x
  · subst b
    have hy := hn a ⟨d, G.symm he⟩
    subst a
    simp [ha]
  have hd : d ≠ k := by
    rintro rfl
    exact (hk _ _ he).elim (Ne.symm ha) (Ne.symm hb)
  simpa [ha, hb] using hf d hd a b he

variable [Fintype A] [Fintype K]

theorem five (hn : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) :
    5 ≤ Fintype.card A := by
  obtain ⟨k, x, y, he⟩ : ∃ k x y, G.edge k x y := by
    by_contra! ha
    exact G.odd ⟨fun _ ↦ true, fun k x y h ↦ (ha k x y h).elim⟩
  obtain ⟨z, hz, hzy⟩ := G.other x y (G.ne he)
  have hxy : G.Adj x y := ⟨k, he⟩
  obtain ⟨u,v,huv,hu,hv⟩ : ∃ u v, G.Adj u v ∧ ¬ G.Adj x u ∧ ¬ G.Adj x v := by
    by_contra! ha
    apply G.odd
    refine ⟨fun a ↦ decide (G.Adj x a), fun d a b hab ↦ ?_⟩
    by_cases ha' : G.Adj x a
    · have hb : ¬ G.Adj x b := fun h ↦ hn ⟨x,a,b,ha',⟨d,hab⟩,G.adj_symm h⟩
      simp [ha', hb]
    · simp [ha', ha a b ⟨d,hab⟩ ha']
  have hux : u ≠ x := by rintro rfl; exact hv huv
  have hvx : v ≠ x := by rintro rfl; exact hu (G.adj_symm huv)
  have e : ({u,v,x,y,z} : Finset A).card = 5 := by
    have huy : u ≠ y := by rintro rfl; exact hu hxy
    have huz : u ≠ z := by rintro rfl; exact hu hz
    have hvy : v ≠ y := by rintro rfl; exact hv hxy
    have hvz : v ≠ z := by rintro rfl; exact hv hz
    simp [G.adj_ne huv, hux, hvx, huy, huz, hvy, hvz, G.ne he, G.adj_ne hz, hzy.symm]
  exact e ▸ card_le_univ _


omit [Fintype A] in
theorem three {a b c : K} (hk : Fintype.card K = 3) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (k : K) : k = a ∨ k = b ∨ k = c := by
  have he : ({a,b,c} : Finset K) = univ :=
    eq_univ_of_card _ (by simp [hab,hac,hbc,hk])
  simpa using (show k ∈ ({a,b,c} : Finset K) by rw [he]; simp)

theorem triangle (hk : Fintype.card K = 3) : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  by_contra hn
  have h5 := G.five hn
  choose f hf using G.required
  have fixed {a b : A} (hab : a ≠ b) (he : f a = f b) :
      ∀ x y, G.edge (f a) x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y h
    have h1 := hf a x y h
    have h2 := hf b x y (he ▸ h : G.edge (f b) x y)
    grind
  have avoid {a b : A} (hab : a ≠ b) (he : f a = f b) (x : A)
      (hx : x ≠ a ∧ x ≠ b) : f x ≠ f a := by
    intro h
    obtain ⟨u,v,huv⟩ := G.used (f a)
    have h₁ := fixed hab he u v huv
    have h₂ := hf x u v (by rw [h]; exact huv)
    grind
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by omega)
  let S := (univ : Finset A) \ {a,b}
  have hS : (univ.erase (f a)).card < S.card := by
    rw [card_erase_of_mem (mem_univ _), show S.card = _ from
      card_sdiff_of_subset (subset_univ {a,b}), card_pair hab, card_univ, card_univ]
    omega
  obtain ⟨c,hc,d,hd,hcd,he'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hS (f := f)
    (fun x hx ↦ mem_erase.mpr ⟨avoid hab he x (by simpa [S] using hx), mem_univ _⟩)
  simp only [S, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc hd
  have hu : 0 < (univ \ ({a,b,c,d} : Finset A)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have h : ({a,b,c,d} : Finset A).card ≤ 4 := (card_insert_le _ _).trans
      (Nat.succ_le_succ card_le_three)
    omega
  obtain ⟨e,hee⟩ := card_pos.mp hu
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hee
  have hca := avoid hab he c hc
  have hea := avoid hab he e ⟨hee.1,hee.2.1⟩
  have hec := avoid hcd he' e hee.2.2
  have hstar (x y : A) (hxy : x ≠ y) (h : x = a ∧ y = b ∨ x = b ∧ y = a) : G.Adj x e := by
    obtain ⟨z,⟨k,hz⟩,hne⟩ := G.other x y hxy
    rcases three hk hca hec.symm hea.symm k with h' | h' | h' <;> subst k
    · have := fixed hcd he' _ _ hz
      grind
    · have := fixed hab he _ _ hz
      grind
    · have : z = e := by have := hf e _ _ hz; grind
      exact this ▸ (show G.Adj x z from ⟨_,hz⟩)
  have hadj : G.Adj a b := by
    obtain ⟨x,y,hxy⟩ := G.used (f a)
    rcases fixed hab he x y hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,hxy⟩
    · exact ⟨_,G.symm hxy⟩
  exact hn ⟨a,b,e,hadj,hstar b a hab.symm (by simp),G.adj_symm (hstar a b hab (by simp))⟩



omit [Fintype A] [Fintype K] in
theorem colors {a b c : A} {p q r : K} (hp : G.edge p a b) (hq : G.edge q b c)
    (hr : G.edge r c a) (k : K) : k = p ∨ k = q ∨ k = r := by
  by_contra! hn
  obtain ⟨f,hf⟩ := G.two k
  have h₁ := hf p hn.1.symm _ _ hp
  have h₂ := hf q hn.2.1.symm _ _ hq
  have h₃ := hf r hn.2.2.symm _ _ hr
  cases h : f a <;> cases h' : f b <;> cases h'' : f c <;> simp_all

omit [Fintype A] in
theorem located {a b c : A} {p q r : K} (hp : G.edge p a b) (hq : G.edge q b c)
    (hr : G.edge r c a) (hk : Fintype.card K = 3) :
    ∀ d x y, G.edge d x y → (c = x ∨ c = y ↔ d ≠ p) := by
  have each (x : A) : x = a ∨ x = b ∨ x = c := by
    obtain ⟨k, h⟩ := G.required x
    rcases G.colors hp hq hr k with rfl | rfl | rfl
    · have := h _ _ hp; grind
    · have := h _ _ hq; grind
    · have := h _ _ hr; grind
  have card : ({p,q,r} : Finset K).card = 3 := by
    rw [show ({p,q,r} : Finset K) = univ by ext k; simp [G.colors hp hq hr k], card_univ,hk]
  have h₁ : p ≠ q := by rintro rfl; have := @card_le_two K _ p r; simp at card; omega
  have h₂ : p ≠ r := by rintro rfl; have := @card_le_two K _ q p; simp at card; omega
  have h₃ : q ≠ r := by rintro rfl; have := @card_le_two K _ p q; simp at card; omega
  have hab := G.ne hp
  have hbc := G.ne hq
  have hca := G.ne hr
  intro d x y hd
  have hx := each x
  have hy := each y
  have hxy := G.ne hd
  have hsym := G.symm hd
  have pab : G.edge d a b → d = p := by
    intro h; have := G.colors h hq hr p; grind
  have pbc : G.edge d b c → d = q := by
    intro h; have := G.colors hp h hr q; grind
  have pca : G.edge d c a → d = r := by
    intro h; have := G.colors hp hq h r; grind
  grind

/-- The vertex opposite color k is incident exactly to the other colors. -/
theorem opposite (hk : Fintype.card K = 3) (k : K) :
    ∃ z, ∀ d x y, G.edge d x y → (z = x ∨ z = y ↔ d ≠ k) := by
  obtain ⟨a,b,c,⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩⟩ := G.triangle hk
  rcases G.colors hp hq hr k with rfl | rfl | rfl
  · exact ⟨c, G.located hp hq hr hk⟩
  · exact ⟨a, G.located hq hr hp hk⟩
  · exact ⟨b, G.located hr hp hq hk⟩

end Paint
end GroupOptimization.TrimodularIP.Sites.Clique
