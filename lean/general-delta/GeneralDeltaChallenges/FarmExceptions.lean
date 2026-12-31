import GeneralDeltaChallenges.SiteOracle

/-! # Branching on the sites at which the unmarked choice needs correction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


def SelGood (select : Site.Selector) : Prop :=
  ∀ {n k : ℕ} (D : Site n k) (h : Fin 3 → ℤ), D.Valid →
    D.Optimal h (fun _ ↦ True) (select D h)

namespace Farm

variable {n s : ℕ} (F : Farm n s)

abbrev Boxes := ∀ i, Box (F.N i)

def restrict (I : F.Boxes) : Farm n s :=
  { F with site := fun i ↦ { F.site i with I := I i } }

def baseline (select : Site.Selector) (h : Fin n → ℤ) : F.Word :=
  fun i ↦ (select (F.site i) (place (F.path i) h)).x

structure Narrows (I : F.Boxes) (g : ℕ) : Prop where
  inside : ∀ i x, (I i).Contains x → (F.site i).I.Contains x
  few : ∃ S : Finset (Fin s), S.card < g ∧
    (∀ i ∉ S, I i = (F.site i).I) ∧ ∀ i ∈ S, (I i).lower = (I i).upper

def CoversMarks {H : Type} [AddCommGroup H] (γ : ∀ i, Fin (F.N i) → H)
    {m : ℕ} (I : Fin m → F.Boxes) : Prop :=
  ∀ (select : Site.Selector), SelGood select →
  ∀ h x, F.accepts h x → ∃ j : Fin m,
    let R := F.restrict (I j)
    let y := R.baseline select h
    R.accepts h y ∧ F.gain γ y = F.gain γ x ∧ F.price x ≤ F.price y

end Farm

def FarmExceptions : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {g : ℕ} {n s p B : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i j, Fin ((F i).N j) → (L i).G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (F i).input) → BitData src (fun i ↦ .idx (B i)) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)) →
    (∀ i, (F i).Valid) → (∀ i, (F i).Limits (B i)) → (∀ i, (L i).m ≤ g) →
    ∃ (m : Ω → ℕ) (I : ∀ i, Fin (m i) → (F i).Boxes),
      BitData src (fun i ↦ .idx (m i)) ∧
      BitData src (fun i ↦ .vec (m i) fun j ↦ ((F i).restrict (I i j)).input) ∧
      (∀ i j, (F i).Narrows (I i j) g) ∧ ∀ i, (F i).CoversMarks (γ i) (I i)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
