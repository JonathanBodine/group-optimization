import GeneralDeltaIP.FarmExceptions.Cover
import GeneralDeltaIP.SmallSets.Results
import GeneralDeltaIP.ForestParentCode.Results

/-! # Enumerating bounded sets of triples of heights with one prescribed group value -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Exc
open Graphic.Grid Finset
open Stable (Numbering smallSet)
variable {s B p g : ℕ} {L : Labelling.{0} p}

abbrev side (B : ℕ) := B + B + 1
abbrev width (B m : ℕ) := side B * side B * side B * m

def coord (B : ℕ) (j : Fin (side B)) : ℤ := (j.val : ℤ) - B

def heights (B m : ℕ) (t : Fin (width B m)) : Fin 3 → ℤ :=
  ![coord B (row (row (row t))),coord B (col (row (row t))),coord B (col (row t))]

def target (B : ℕ) (L : Labelling.{0} p) (t : Fin (width B L.m)) : L.G :=
  L.e (col t)

theorem encode (L : Labelling.{0} p) (u : Fin 3 → ℤ) (a : L.G) (lim : ∀ j, |u j| ≤ (B:ℤ)) :
    ∃ t : Fin (width B L.m), heights B L.m t = u ∧ target B L t = a := by
  have digit (j) : ∃ x, coord B x = u j := by
    obtain ⟨l,h⟩ := abs_le.mp (lim j)
    refine ⟨⟨(u j + B).toNat,by unfold side; omega⟩,?_⟩
    simp only [coord]; omega
  choose x hx using digit
  refine ⟨pack (pack (pack (x 0) (x 1)) (x 2)) (L.e.symm a),?_,?_⟩
  · funext i
    fin_cases i <;> simp [heights,row_pack,col_pack,hx]
  · simp [target,col_pack]

def options {w : ℕ} (R : Finset (Fin (s*w))) (i : Fin s) :=
  univ.filter (fun j : Fin w ↦ pack i j ∈ R)

def selected (B : ℕ) (L : Labelling.{0} p) (R : Finset (Fin (s * width B L.m))) (i : Fin s) :
    Fin (width B L.m) :=
  ForestCode.prefer ⟨0,by
    have pos : 0 < L.m := (L.e.symm 0).val.zero_le.trans_lt (L.e.symm 0).isLt
    unfold width side
    positivity⟩ (options R i)

def decode (B : ℕ) (L : Labelling.{0} p) (R : Finset (Fin (s * width B L.m))) :
    Guess s L.G where
  sites := univ.filter fun i ↦ (options R i).Nonempty
  h i := heights B L.m (selected B L R i)
  a i := target B L (selected B L R i)

theorem few (R : Finset (Fin (s * width B L.m))) : (decode B L R).sites.card ≤ R.card := by
  refine le_trans (b := (R.image row).card) (card_le_card ?_) card_image_le
  intro i hi
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  exact mem_image.mpr ⟨pack i j,(mem_filter.mp hj).2,row_pack i j⟩

abbrev count (s B m g : ℕ) := (s * width B m + 1) ^ (g-1)

def list (s B g : ℕ) (L : Labelling.{0} p) (j : Fin (count s B L.m g)) : Guess s L.G :=
  decode B L (smallSet (Numbering.fin (s * width B L.m)) (g-1) j)

theorem bound (ord : L.m ≤ g) (j : Fin (count s B L.m g)) :
    (list s B g L j).sites.card < g := by
  have lt := (L.e.symm 0).isLt
  exact lt_of_le_of_lt ((few _).trans (Stable.smallSet_card _ _ _)) (by omega)

theorem complete : Complete B g (list s B g L) := by
  intro S h a card lim
  choose t ht using fun i ↦ encode L (h i) (a i) (lim i)
  let R := S.image (fun i ↦ pack i (t i))
  have opt (i j) : j ∈ options R i ↔ i ∈ S ∧ j = t i := by
    simp only [options,mem_filter,mem_univ,true_and,R,mem_image]
    constructor
    · rintro ⟨l,hl,eq⟩
      have e := congrArg row eq
      have f := congrArg col eq
      rw [row_pack,row_pack] at e
      rw [col_pack,col_pack] at f
      subst l
      exact ⟨hl,f.symm⟩
    rintro ⟨hi,rfl⟩
    exact ⟨i,hi,rfl⟩
  obtain ⟨j,hj⟩ := Stable.smallSet_covers (Numbering.fin _) (g-1) R
    (card_image_le.trans (by omega))
  refine ⟨j,?_⟩
  unfold list
  rw [hj]
  constructor
  · ext i
    change i ∈ univ.filter (fun i ↦ (options R i).Nonempty) ↔ i ∈ S
    simp [Finset.Nonempty,opt]
  · intro i hi
    have eq : selected B L R i = t i := by
      have ne : (options R i).Nonempty := ⟨t i,(opt _ _).mpr ⟨hi,rfl⟩⟩
      exact (opt i _).mp (by
        rw [selected,ForestCode.prefer,dite_eq_left ne]
        exact min'_mem _ _) |>.2
    simp only [decode,eq]
    exact ht i

end Exc
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
