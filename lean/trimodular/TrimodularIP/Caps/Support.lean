import TrimodularIP.Caps.SupportMinor

/-! # Disjointness and the nonnegative direction in Claim 7.E -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {i j : ι} {q : Option T → ι}


omit [Fintype ι] in
theorem others (ht : T.card = 3) (a : T) : ∃ b e : T, a ≠ b ∧ a ≠ e ∧ b ≠ e := by
  obtain ⟨b,e,hbe,he⟩ := card_eq_two.mp
    (show ((univ : Finset T).erase a).card = 2 by simp [card_erase_of_mem,ht])
  have hn := notMem_erase a (univ : Finset T)
  rw [he] at hn
  exact ⟨b,e,by simpa [hbe] using hn⟩

omit [Fintype ι] in
theorem remaining (ht : T.card = 3) (hab : a ≠ b) : ∃ e : T, a ≠ e ∧ b ≠ e := by
  obtain ⟨e,_,hea,heb⟩ := Linkage.third (K := univ) (by simp [ht]) hab
  exact ⟨e,hea.symm,heb.symm⟩

def Separate (D : Matrix ι (Fin n) ℤ) (u : τ → Fin n → ℝ) :=
  ∀ i a b, a ≠ b → position D i (u a) = 1 → position D i (u b) = 1 → False

namespace PrivateAt

variable (U : PrivateAt D F I T l u) (h : LocalData D F γ I) (ht : T.card = 3)
  (hd : Witness D I c q u (tested T) d)
include U h ht hd

theorem centerZero (ho : position D i (u none) = 1) : position D i d ≤ 0 := by
  by_contra! hn
  obtain ⟨a,b,e,hab,hae,hbe⟩ := tripleIndices ht
  obtain ⟨j,_,hj⟩ := hd.hits _ (tested_mem a)
  obtain ⟨z,hz⟩ := (Reading.pos i).integral h hd.improves.1 (hd.edge.pivot hj)
  have hz' : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith)
  have hle : position D i d ≤ 1 := (abs_le.mp (((hd.edge.pivot hj).bound h.rows).pos i)).2
  have hon : 1 ≤ position D i d := by rw [hz];exact_mod_cast (show 1 ≤ z by omega)
  have hu (v : T) : position D i (u (some v)) = 1 := by
    obtain ⟨w,x,hvw,hvx,hwx⟩ := others ht v
    obtain ⟨r,tr⟩ := U.traces hvw hvx
    exact (U.family.binary h _ _).resolve_left fun hv ↦ by
      linarith only [ho,hon,hv,removeSecond h hd tr hvw hwx i]
  linarith only [removeThird h hd hab hae hbe i,hu a,hu b,hu e,hle]

theorem separates : Separate D u := by
  intro i
  have hc (a : T) (ha : position D i (u (some a)) = 1) (ho : position D i (u none) = 1) :
      False := by
    obtain ⟨b,e,hab,hae,hbe⟩ := others ht a
    obtain ⟨_,tr⟩ := U.traces hae.symm hbe.symm
    linarith only [U.centerZero h ht hd ho,ha,ho,U.family.nonneg h (some b) i,
      removeFirst h hd tr hab i]
  rintro (_|a) (_|b) hab ha hb
  · exact hab rfl
  · exact hc b hb ha
  · exact hc a ha hb
  obtain ⟨e,hae,hbe⟩ := remaining ht (fun he ↦ hab (congrArg some he) : a ≠ b)
  obtain ⟨_,tr⟩ := U.traces (fun he ↦ hab (congrArg some he) : a ≠ b) hae
  obtain ⟨_,ts⟩ := U.traces (fun he ↦ hab (congrArg some he.symm) : b ≠ a) hbe
  exact removeFourth h hd tr ts hae hbe i ha hb ((U.family.binary h none i).resolve_right (hc a ha))

theorem nonnegative (hz : ∀ j, CommonZero D u j → position D j d = 0) :
    0 ≤ realMat D *ᵥ d := by
  intro i
  change 0 ≤ position D i d
  by_contra! hn
  obtain ⟨a,b,e,hab,hae,hbe⟩ := tripleIndices ht
  obtain ⟨j,_,hj⟩ := hd.hits _ (tested_mem a)
  obtain ⟨z,hz'⟩ := (Reading.pos i).integral h hd.improves.1 (hd.edge.pivot hj)
  have hl : z < 0 := by exact_mod_cast (show (z:ℝ) < 0 by linarith)
  have he : position D i d ≤ -1 := by rw [hz'];exact_mod_cast (show z ≤ -1 by omega)
  apply hn.ne
  apply hz
  have pair (a : T) : position D i (u (some a)) = 0 ∧ position D i (u none) = 0 := by
    obtain ⟨b,e,hab,hae,hbe⟩ := others ht a
    obtain ⟨_,tr⟩ := U.traces hae.symm hbe.symm
    have h1 := removeFirst h hd tr hab i
    constructor
    · exact (U.family.binary h _ _).resolve_right fun h' ↦ by
        linarith only [he,h',h1,U.family.nonneg h (some b) i,U.family.nonneg h none i]
    exact (U.family.binary h _ _).resolve_right fun h' ↦ by
      linarith only [he,h',h1,U.family.nonneg h (some b) i,U.family.nonneg h (some a) i]
  rintro (_|x)
  · exact (pair a).2
  exact (pair x).1

theorem support (hz : ∀ j, CommonZero D u j → position D j d = 0)
    (hi : position D i d = 1) : ∃ a : T, position D i (u (some a)) = 1 := by
  by_contra! hn
  suffices position D i d = 0 by linarith
  apply hz
  rintro (_|a)
  · exact (U.family.binary h none i).resolve_right (fun ho ↦ by
      linarith only [U.centerZero h ht hd ho,hi])
  exact (U.family.binary h _ _).resolve_right (hn a)

end PrivateAt

end GroupOptimization.TrimodularIP.Caps
