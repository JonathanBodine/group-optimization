import GeneralDeltaIP.FarmExceptions.Legal

/-! # Correcting only the terms of a short subsum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Exc
open Finset

variable {n k s B g m : ℕ} {H : Type} [AddCommGroup H] {F : Farm n s}

structure Guess (s : ℕ) (H : Type) where
  sites : Finset (Fin s)
  h : Fin s → Fin 3 → ℤ
  a : Fin s → H

def Complete (B g : ℕ) (G : Fin m → Guess s H) : Prop :=
  ∀ (S : Finset (Fin s)) (h : Fin s → Fin 3 → ℤ) (a : Fin s → H),
    S.card < g → (∀ i j, |h i j| ≤ (B:ℤ)) →
    ∃ j, (G j).sites = S ∧ ∀ i ∈ S, (G j).h i = h i ∧ (G j).a i = a i

def fixed (D : Site n k) (r : Site.Result n) (active : Prop)
    (inside : r.yes = true → D.I.Contains r.x) : Box n :=
  if e : active ∧ r.yes = true then
    ⟨r.x,r.x,fun i ↦ ⟨(D.I.bounds i).1.trans (inside e.2 i).1,le_rfl,
      (inside e.2 i).2.trans (D.I.bounds i).2.2⟩⟩
  else D.I

theorem unchanged {D : Site n k} {r : Site.Result n} {active : Prop}
    {inside : r.yes = true → D.I.Contains r.x} (e : ¬(active ∧ r.yes = true)) :
    fixed D r active inside = D.I := dite_eq_right e

theorem rigid {D : Site n k} {r : Site.Result n} {active : Prop}
    {inside : r.yes = true → D.I.Contains r.x} (e : active ∧ r.yes = true) :
    (fixed D r active inside).lower = r.x ∧ (fixed D r active inside).upper = r.x := by
  simp [fixed,e]

variable {γ : ∀ i, Fin (F.N i) → H} {G : Guess s H}
  {r : ∀ i, Site.Result (F.N i)}

def Answers (F : Farm n s) (γ : ∀ i, Fin (F.N i) → H) (G : Guess s H)
    (r : ∀ i, Site.Result (F.N i)) : Prop :=
  ∀ i, (F.site i).Optimal (G.h i) (fun x ↦ Gain.label (γ i) x = G.a i) (r i)

def boxes (ok : Answers F γ G r) : F.Boxes :=
  fun i ↦ fixed (F.site i) (r i) (i ∈ G.sites) fun a ↦ ((ok i).accepts a).1

theorem narrows (ok : Answers F γ G r) (bound : G.sites.card < g) :
    F.Narrows (boxes ok) g := by
  constructor
  · intro i x hx
    by_cases e : i ∈ G.sites ∧ (r i).yes = true
    · have eq : x = (r i).x := by
        funext j
        have p := hx j
        simp only [boxes,rigid e |>.1,rigid e |>.2] at p
        exact le_antisymm p.2 p.1
      exact eq.symm ▸ ((ok i).accepts e.2).1
    simpa only [boxes,unchanged e] using hx
  · exact ⟨_,lt_of_le_of_lt (card_filter_le G.sites (fun i ↦ (r i).yes = true)) bound,
      fun i hi ↦ unchanged (fun h ↦ hi (mem_filter.mpr h)),
      fun i hi ↦ by simp [boxes,fixed,(mem_filter.mp hi).1,(mem_filter.mp hi).2]⟩

theorem pick {select : Site.Selector} (sel : SelGood select) {D : Site n k}
    (valid : D.Valid) {h : Fin 3 → ℤ} {x : Fin n → ℤ} (hx : D.accepts h x) :
    D.accepts h (select D h).x ∧ D.w ⬝ᵥ x ≤ D.w ⬝ᵥ (select D h).x := by
  have opt := sel D h valid
  exact ⟨opt.accepts (opt.iff_exists.mpr ⟨x,hx,trivial⟩),opt.best x hx trivial⟩

theorem localWin {select : Site.Selector} (sel : SelGood select) (valid : F.Valid)
    (ok : Answers F γ G r) {h x} (hx : F.accepts h x) (i : Fin s)
    (hit : i ∈ G.sites → G.h i = place (F.path i) h ∧ G.a i = Gain.label (γ i) (x i)) :
    let R := F.restrict (boxes ok)
    let u := place (F.path i) h
    let y := R.baseline select h i
    (R.site i).accepts u y ∧
    (F.site i).w ⬝ᵥ x i ≤ (F.site i).w ⬝ᵥ y ∧
    Gain.label (γ i) y = if i ∈ G.sites then Gain.label (γ i) (x i)
      else Gain.label (γ i) (F.baseline select h i) := by
  intro R u y
  by_cases hi : i ∈ G.sites
  · obtain ⟨he,ae⟩ := hit hi
    have ha : (F.site i).accepts (G.h i) (x i) := he.symm ▸ hx i
    have yes := (ok i).iff_exists.mpr ⟨x i,ha,ae.symm⟩
    have lo : (R.site i).I.lower = (r i).x := by simp [R,Farm.restrict,boxes,fixed,hi,yes]
    have up : (R.site i).I.upper = (r i).x := by simp [R,Farm.restrict,boxes,fixed,hi,yes]
    have yes' := (ok i).accepts yes
    rw [he] at yes'
    have own : (R.site i).accepts u (r i).x :=
      ⟨fun j ↦ by rw [lo,up]; exact ⟨le_rfl,le_rfl⟩,yes'.2⟩
    have live : (R.site i).accepts u y := (pick (D := R.site i) sel (valid i) own).1
    have eq : y = (r i).x := by
      funext j
      have h' := live.1 j
      rw [lo,up] at h'
      exact le_antisymm h'.2 h'.1
    refine ⟨live,?_⟩
    rw [eq,ite_eq_left hi]
    exact ⟨(ok i).best _ ha ae.symm,((ok i).mark yes).trans ae⟩
  have eq : R.site i = F.site i := by
    have old : boxes ok i = (F.site i).I := unchanged (fun z ↦ hi z.1)
    change { F.site i with I := boxes ok i } = _
    rw [old]
  have ey : y = F.baseline select h i := congrArg (fun D ↦ (select D u).x) eq
  rw [eq,ey,ite_eq_right hi]
  exact ⟨(pick sel (valid i) (hx i)).1,(pick sel (valid i) (hx i)).2,rfl⟩

theorem covers [Fintype H] (hv : F.Valid) (lim : F.Limits B) (size : Fintype.card H ≤ g)
    {A : Fin m → Guess s H} (all : Complete B g A)
    {wins : Fin m → ∀ i, Site.Result (F.N i)} (ok : ∀ j, Answers F γ (A j) (wins j)) :
    F.CoversMarks γ (fun j ↦ boxes (ok j)) := by
  intro select sel h x hx
  let u := fun i ↦ place (F.path i) h
  let a := fun i ↦ Gain.label (γ i) (x i)
  let b := fun i ↦ Gain.label (γ i) (F.baseline select h i)
  obtain ⟨S,small,eq⟩ := short (fun i ↦ a i - b i)
  have bounds (i j) : |u i j| ≤ (B:ℤ) := by
    unfold u place
    split
    · simp
    · rename_i t z _
      unfold Stable.Box.act
      split <;> simpa using lim h x hx t
  obtain ⟨j,sites,keys⟩ := all S u a (small.trans_le size) bounds
  have good (i) := localWin sel hv (ok j) hx i (fun hi ↦ keys i (sites ▸ hi))
  refine ⟨j,fun i ↦ (good i).1,?_,sum_le_sum (fun i _ ↦ (good i).2.1)⟩
  unfold Farm.gain
  rw [← sub_add_cancel (∑ i, Gain.label (γ i) ((F.restrict (boxes (ok j))).baseline select h i))
      (∑ i, b i),← sum_sub_distrib]
  suffices he : ∑ i, (Gain.label (γ i) ((F.restrict (boxes (ok j))).baseline select h i) - b i) =
      ∑ i ∈ S, (a i - b i) by
    rw [he,eq,sum_sub_distrib,sub_add_cancel]
  symm
  refine sum_subset_zero_on_sdiff (subset_univ S) ?_ ?_
  · intro i hi
    have no : i ∉ (A j).sites := sites.symm ▸ (mem_sdiff.mp hi).2
    exact sub_eq_zero.mpr ((good i).2.2.trans (ite_eq_right no))
  · intro i hi
    have yes : i ∈ (A j).sites := sites.symm ▸ hi
    exact congrArg (· - b i) ((good i).2.2.trans (ite_eq_left yes)).symm

end Exc
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
