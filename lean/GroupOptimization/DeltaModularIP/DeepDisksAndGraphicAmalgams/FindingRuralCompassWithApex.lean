import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.ApexPreparations

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

/-- Theorem 8.14 (Finding a rural compass with an apex). The first edit costs at most b + 1
and the second costs strictly less than ν, which depends only on p and b. On the subsequence
the polarity is fixed (true selects the dual) and device-complement widths grow uniformly. -/
theorem findingRuralCompassWithApex (p b : ℕ) (hp : 5 ≤ p) (hb : 1 ≤ b) :
    ∃ ν : ℕ, ∀ α : ℕ, 1 ≤ α → ∀ {X : ℕ → Type} [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i))
      (r t : ℕ → ℕ), Tendsto r atTop atTop → Tendsto t atTop atTop →
      (∀ i, excludes (V i) p ∧ excludes (dual (V i)) p) →
      (∀ i, nearWall (V i) b α (r i) (t i)) →
      ∃ (s : ℕ → ℕ) (polarity : Bool) (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i))
        (V' : ∀ i, BinarySpace (X (s i))) (D : ∀ i, Compression (X (s i)) (Y i))
        (W V'' : ∀ i, BinarySpace (Y i)) (h : ℕ → ℕ),
        StrictMono s ∧ Tendsto h atTop atTop ∧ wideComplements V' D ∧
        ∀ i, dist (if polarity then dual (V (s i)) else V (s i)) (V' i) ≤ b + 1 ∧
          (D i).Realizes (V' i) (W i) ∧ dist (W i) (V'' i) < ν ∧ RuralCompass (V'' i) (h i) := by
  obtain ⟨p',_,_,central,supports,_⟩ := apexPreparations p b hp hb
  refine ⟨p'.choose 2,?_⟩
  intro α hα X inst V r t hr ht hc hw
  obtain ⟨τ,a,A,_,ha,hτ,grow,matchV⟩ := central α hα V r t hr ht hc
    (fun i ↦ Classical.choice ((nearWall_iff _ _ _ _ _).mp (hw i)))
  obtain ⟨σ,pol,P,S,F,j,hσ,sel⟩ :=
    findingRuralCompassWithApex_aux_selection A grow (supports a (hα.trans ha))
  -- Separate the exterior at the fringe, compress the inner pieces and
  -- identify the deleted vertices to form the single apex.
  have finish : ∀ᶠ i in atTop, findingRuralCompassWithApex_aux_output (F i) pol := by
    exact Eventually.of_forall fun i ↦ findingRuralCompassWithApex_aux_finish (sel i).1 (sel i).2.2
  have data (w : ℕ) : ∀ᶠ i in atTop,
      findingRuralCompassWithApex_aux_result (V (τ (σ i))) pol b (p'.choose 2) w (2*(i+1)) := by
    filter_upwards [finish,(grow.comp hσ.tendsto_atTop).eventually
      (findingRuralCompassWithApex_aux_complements p b a 1 w)] with i out wide
    rw [← (sel i).2.1]
    exact findingRuralCompassWithApex_aux_return (F i) pol out w
      (fun L h ↦ wide _ rfl (P i) L pol (sel i).1 h) _ (matchV _).ground (matchV _).space
  obtain ⟨ρ,hρ,chosen⟩ := extraction_forall_of_eventually data
  unfold findingRuralCompassWithApex_aux_result at chosen
  choose Y fin V' D W V'' info using chosen
  refine ⟨τ ∘ σ ∘ ρ,pol,Y,fin,V',D,W,V'',fun i ↦ 2*(ρ i+1),hτ.comp (hσ.comp hρ),?_,?_,?_⟩
  · exact tendsto_atTop_mono (f := ρ) (fun i ↦ by omega) hρ.tendsto_atTop
  · intro w
    filter_upwards [eventually_ge_atTop w] with i hi
    exact fun j ↦ hi.trans ((info i).2.2.2.2 j)
  exact fun i ↦ ⟨(info i).1,(info i).2.1,(info i).2.2.1,(info i).2.2.2.1⟩

end GroupOptimization.DeltaModularIP.Disk
end
