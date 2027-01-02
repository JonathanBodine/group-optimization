import TrimodularIP.FallbackCode.Padded

/-! # A single procedure from covering prices to an outer answer -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.FallbackCode

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open UnitBox TrimodularIP.Positive Finset Function
open scoped Classical

/-- Both moduli use the same machine. The prices on loose rows may have
arbitrary sign. Their magnitudes are used because padded rows vanish. -/
theorem priced (near : Nearby.DynamicRepresentative)
    (rep : RepresentativeCode.TimedRepresentative) : Priced := by
  intro Ω K m n X v u B D t w z H s x src p c
    seed box ht' hs' hd hh hx' hp hc' hk hf hm h ht hu hs hx hb hc hpay hbudget
  let input := hd.pair (hh.pair (hx'.pair (hp.pair hc')))
  let Good (a : ∀ i, Vec ℤ (m i)) : Prop := ∀ i,
    (∀ y : Vec ℤ (n i), (a i ∘ Subtype.val) ⬝ᵥ (D i *ᵥ y) ≡ H i ⬝ᵥ y [ZMOD p i]) ∧
    Representatives.cost (realVec (a i ∘ Subtype.val))
      (realMat (D i) *ᵥ coordinatesOf (B i) (v i) (u i)) ≤ (K i : ℝ)
  have run : ∃ a : ∀ i, Vec ℤ (m i), Binary src (fun i ↦ .integerVector (a i)) ∧ Good a := by
    refine mapped (P := Good) (out := fun a i ↦ .integerVector (a i)) seed input ?_
    intro E g
    have f := functionalCode g.fst g.snd.fst (fun i ↦ Pad.identity (h i).identity)
    obtain ⟨a,ha,hok⟩ := rep g.fst g.snd.fst.len g.snd.snd.snd.fst f g.snd.snd.fst
      (positiveCode g.snd.snd.snd.snd) (fun i ↦ Pad.tu (h i).tu)
      (fun i ↦ by have := (h i).prime; omega) (fun i ↦ functional_bound (h i) (hb i))
      (fun i ↦ ⟨_,(hx i).symm⟩)
      (fun i j ↦ by
        have hn : 0 ≤ ((x i).val j : ℝ) := positions_nn (h i) (hu i) (hx i) j
        exact_mod_cast hn)
      (fun i ↦ positive_nn _) (fun i ↦ functional_cover (h i) (hc i) (hpay i))
    exact ⟨a,ha,fun i ↦ ⟨tight_congr (h i) (hok i).1,
      tight_cost (h i) (hu i) (hx i) (hc i) (hbudget i) (hok i).2⟩⟩
  obtain ⟨a,ha,hok⟩ := run
  obtain ⟨out,prog,ok⟩ := Procedure.iff_binary.mp
    (near K (w := w) (t := t) (x := fun i ↦ (x i).val) hf hm h ht hu hs
      (fun i j ↦ congrFun (positions_at (hx i)) j)
      (fun i ↦ (hok i).1) (fun i ↦ (hok i).2))
  have vals := Binary.map seed hx' fun _ g ↦ g.fractionValues
  exact Procedure.iff_binary.mpr ⟨out,((seed.pair (box.pair (ht'.pair
    (hs'.pair (hd.pair (ha.pair (vals.pair hp))))))).pair hk).seq prog,ok⟩

end GroupOptimization.TrimodularIP.FallbackCode
