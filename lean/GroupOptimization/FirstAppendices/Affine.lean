module

public import GroupOptimization.FirstAppendices.WittCheck
public import GroupOptimization.Positive.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Affine blocks on 23 points

Every pair of parameter triples reduces to one of the normalized
tests by pulling back under the first affine map. Distinct triples
yield blocks with fewer than five points in common.
-/

@[expose] public section

namespace GroupOptimization.Witt

open Finset

abbrev Point := ZMod 23

def units : Finset Point := univ.filter fun x ↦ x.val ∈ scales

theorem units_card : units.card = 11 := by decide +kernel

private theorem units_closed :
    ∀ a ∈ units, ∀ b ∈ units, ∃ c ∈ units, a*c = b := by decide +kernel

private theorem units_ne : ∀ a ∈ units, a ≠ 0 := by decide +kernel

def basis (i : Fin 3) : Finset Point := univ.filter fun x ↦ x.val ∈ seed i

theorem basis_card (i : Fin 3) :
    (basis i).card = if i = 0 then 7 else 8 := by fin_cases i <;> decide +kernel

abbrev Index := Fin 3 × ↥units × Point

theorem point_count : Fintype.card Point = 23 := ZMod.card _

def move (a : ↥units) (b x : Point) := a.val*x+b

theorem injective (a : ↥units) (b : Point) : Function.Injective (move a b) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  intro x y h
  exact mul_left_cancel₀ (units_ne a a.property) (add_right_cancel h)

def block (i : Index) := (basis i.1).image (move i.2.1 i.2.2)

theorem block_card (i : Index) :
    (block i).card = if i.1 = 0 then 7 else 8 := by
  rw [block,card_image_of_injective _ (injective _ _),basis_card]

private theorem normalized {i j : Fin 3} {c : ↥units} {t : Point}
    (h : ¬ (i = j ∧ c.val = 1 ∧ t = 0)) :
    (basis i ∩ (basis j).image (move c t)).card ≤ 4 := by
  let test := (seed j).filter fun x ↦ (seed i).contains ((c.val.val*x+t.val)%23)
  let vals := test.toFinset.image (fun x : ℕ ↦ move c t x)
  have hs : basis i ∩ (basis j).image (move c t) ⊆ vals := by
    intro x hx
    obtain ⟨hi,hj⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    refine mem_image.mpr ⟨y.val,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(mem_filter.mp hy).2,?_⟩),by rw [ZMod.natCast_zmod_val]⟩
    have he : (move c t y).val = (c.val.val*y.val+t.val)%23 := by
      simp [move,ZMod.val_add,ZMod.val_mul,Nat.mod_add_mod]
    rw [← he,List.contains_iff_mem]
    exact (mem_filter.mp hi).2
  refine (card_le_card hs).trans
    (card_image_le.trans (test.toFinset_card_le.trans ?_))
  apply certified (i := i) (j := j) (mem_filter.mp c.property).2 (ZMod.val_lt t)
  rintro ⟨h₁,h₂,h₃⟩
  apply h
  exact ⟨h₁,ZMod.val_injective 23 (by rw [h₂]; rfl),
    ZMod.val_injective 23 (by rw [h₃]; rfl)⟩

theorem small_intersection {i j : Index} (h : i ≠ j) :
    (block i ∩ block j).card ≤ 4 := by
  obtain ⟨i,a,b⟩ := i
  obtain ⟨j,d,e⟩ := j
  obtain ⟨c,hc,he⟩ := units_closed a a.property d d.property
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective (injective a b) e
  have hn : ¬ (i = j ∧ c = 1 ∧ t = 0) := by
    rintro ⟨rfl,rfl,rfl⟩
    have hd : a = d := Subtype.ext (by simpa only [mul_one] using he)
    have hb : b = e := by simpa [move] using ht
    exact h (by rw [hd,hb])
  have hf : block (j,d,e) = ((basis j).image (move ⟨c,hc⟩ t)).image (move a b) := by
    rw [image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,move,mul_add,← mul_assoc,he,add_assoc,← ht]
  rw [hf]
  change ((basis i).image (move a b) ∩ _).card ≤ 4
  rw [← image_inter_of_injOn _ _ (injective a b).injOn,card_image_of_injective _ (injective a b)]
  exact normalized hn

end GroupOptimization.Witt
