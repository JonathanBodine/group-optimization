import GroupOptimization.Local.PrimeMenus
import GroupOptimization.CongruencySubmodular.Data.TableData

/-!
# Theorem 6.1. Transversal with tables
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive Tables

namespace Tables

open Finset
open scoped Classical

variable {G V R : Type*} [AddCommGroup G] [DecidableEq V] [AddCommGroup R] [LE R]
    {k d : ℕ} {L : Finset (Finset V)} {T : Fin k → Table V G R d}

/-- Choose the default by pattern so equality of traces gives equality of defaults. -/
private def rowLabel (T : Table V G R d) (x : Fin d → ℕ) : G :=
  if h : ∃ r ∈ T.rows, r.lengths = x then h.choose.defaultLabel else 0

private theorem default_offer (h : ∀ j, (T j).Valid L) (j : Fin k)
    {X} (hx : X ∈ L) : (T j).Offers X (rowLabel (T j) ((T j).pattern X), 0) := by
  have hr := (h j).2.2.1 X hx
  rw [rowLabel, dite_eq_left hr]
  exact ⟨_, hr.choose_spec.1, hr.choose_spec.2, List.mem_cons_self⟩

/-- Realize the explicit lists as a menu with real penalties. -/
def menu (T : Fin k → Table V G R d) (g : V → G) (a : G) (φ : R →+ ℝ) :
    Local.Menu V G (Fin k) d where
  chain j i := ((T j).chains i).toFinset
  base X := a + ∑ v ∈ X, g v
  offer j X b p := ∃ q, (T j).Offers X (b, q) ∧ φ q = p
  defaultLabel j X := rowLabel (T j) ((T j).pattern X)

theorem admissible (h : ∀ j, (T j).Valid L) (g : V → G) (a : G)
    (φ : R →+ ℝ) (hφ : ∀ x y, x ≤ y → φ x ≤ φ y)
    : (menu T g a φ).Admissible L univ := by
  refine ⟨Local.offset_modular _ _ _, ?_, ?_, ?_, ?_⟩
  · intro j _ i X Y hx hy
    obtain ⟨p, hp⟩ := (h j).1 i |>.2 X hx
    obtain ⟨q, hq⟩ := (h j).1 i |>.2 Y hy
    dsimp only [menu]
    rw [hp, hq]
    have sub {p q : ℕ} (he : p ≤ q) :
        (((T j).chains i).take p).toFinset ⊆ (((T j).chains i).take q).toFinset :=
      fun _ hv ↦ List.mem_toFinset.mpr (List.take_subset_take_left _ he (List.mem_toFinset.mp hv))
    exact (le_total p q).imp sub sub
  · intro j _ X Y _ _ hs
    have he : (T j).pattern X = (T j).pattern Y :=
      funext fun i ↦ congrArg Finset.card (hs i)
    simp only [menu, Table.Offers, he, and_self]
  · rintro j _ X b p _ ⟨q, ⟨r, hr, _, ho⟩, rfl⟩
    rcases List.mem_cons.mp ho with he|he
    · rw [show q = 0 from congrArg Prod.snd he, map_zero]
    · simpa using hφ 0 q (((h j).2.2.2 r hr).2 (b, q) he)
  · exact fun j _ _ hx ↦ ⟨0, default_offer h j hx, map_zero _⟩

theorem valid_menu (h : ∀ j, (T j).Valid L) (g : V → G) (a : G)
    (φ : R →+ ℝ) (hφ : ∀ x y, x ≤ y → φ x ≤ φ y)
    {F : Finset V → R} (hu : Uncross L T F) :
    (menu T g a φ).Valid L univ (fun X ↦ φ (F X)) := by
  have m := admissible h g a φ hφ
  refine ⟨m.modular, m.ordered, m.depends, m.nonneg, m.defaults, ?_⟩
  · rintro j _ X Y b c p q hx hy ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := hu j X hx Y hy _ _ hr hs
    exact ⟨u.1, v.1, φ u.2, φ v.2, ⟨_, h₁, rfl⟩, ⟨_, h₂, rfl⟩, h₃,
      by simpa only [map_add, map_sub, slack, Local.slack] using hφ _ _ h₄⟩

theorem bound_le_beta (m d z : ℕ) : Local.bound m d z ≤ beta m d z := by
  apply Nat.mul_le_mul_left
  unfold Local.threshold Local.depth nu
  rw [Nat.add_mul, one_mul]
  omega

variable {T' : Fin k → Table V G ℝ d} {a : G}

theorem empty_total (h : ∀ j, (T' j).Valid L) (h0 : ∅ ∈ L) (g : V → G)
    (ht : DefaultZero a T') : (menu T' g a (AddMonoidHom.id ℝ)).total univ ∅ = 0 := by
  let T := T'
  let M := menu T g a (AddMonoidHom.id ℝ)
  obtain ⟨w, hw, hw'⟩ := ht
  have eq (j) : M.defaultLabel j ∅ = w j := by
    obtain ⟨r, hr, hr', hw⟩ := hw j
    have hp : (T j).pattern ∅ = 0 := by ext; simp [Table.pattern]
    have hr0 := (h j).2.2.1 ∅ h0
    have he : hr0.choose = r :=
      (List.inj_on_of_nodup_map (h j).2.1) hr0.choose_spec.1 hr
        (hr0.choose_spec.2.trans (hp.trans hr'.symm))
    change rowLabel _ _ = _
    rw [rowLabel, dite_eq_left hr0, he, hw]
  change M.total univ ∅ = 0
  unfold Local.Menu.total Local.Menu.value
  simp_rw [eq]
  simpa only [M, menu, Finset.sum_empty, add_zero] using hw'

theorem safe_menu {g : V → G} {F : Finset V → ℝ} {Z : Finset G}
    (ha : Avoids L g a T' F Z) :
    (menu T' g a (AddMonoidHom.id ℝ)).Safe L univ F Z := by
  intro X hx b p hchoice hval
  by_contra! hlt
  refine ha X hx (fun j ↦ (b j, p j)) (fun j ↦ ?_) (sub_pos.mpr hlt) hval
  obtain ⟨q, hq, he⟩ := hchoice j (Finset.mem_univ _)
  exact (show q = p j from he) ▸ hq

end Tables

/-- Theorem 6.1 (Transversal with tables). Assume (6.1), zero default label at ∅,
and that every choice of positive net value avoids Z, where 0 ∈ Z. Then at most
β(G,d,Z) elements meet every member on which F is positive. -/
theorem transversalWithTables :
  ∀ (G : Type*) [AddCommGroup G] [Fintype G] (d : ℕ) (_hd : 1 ≤ d)
    (V : Type*) [DecidableEq V] [Fintype V] (L : Finset (Finset V))
    (_hL : RingFamily L) (_h0 : ∅ ∈ L) (labels : V → G) (offset : G)
    {k : ℕ} (T : Fin k → Table V G ℝ d) (_tables : ∀ j, (T j).Valid L)
    (F : Finset V → ℝ) (_hs : Supermodular L F) (_hz : F ∅ = 0)
    (_hu : Uncross L T F) (Z : Finset G) (_hZ : 0 ∈ Z)
    (_ht : DefaultZero offset T) (_ha : Avoids L labels offset T F Z),
    ∃ P : Finset V, P.card ≤ beta (Fintype.card G) d Z.card ∧ Meets L F P := by
  intro G _ _ d _ V _ _ L hL h0 g a k T h F hs hz hu Z hZ ht ha
  let M := menu T g a (AddMonoidHom.id ℝ)
  have hm : M.Valid L Finset.univ F := valid_menu h g a _ (fun _ _ he ↦ he) hu
  have he := empty_total h h0 g ht
  have safe := safe_menu ha
  obtain ⟨P, hp, hit⟩ := Local.localTransversal V G (Fin k) d Z L Finset.univ F M
    hL.closed h0 hs.reward hz hm he hZ safe
  exact ⟨P, hp.trans (bound_le_beta _ _ _), hit⟩

end GroupOptimization.CongruencySubmodular
