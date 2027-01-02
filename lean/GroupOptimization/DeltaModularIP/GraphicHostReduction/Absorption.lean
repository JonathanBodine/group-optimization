import GroupOptimization.DeltaModularIP.GraphicHostReduction.AbsorptionHelpers.Labels

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
  (η : ℤˣ) (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν) (hy : SpansAnchors H Xᶜ)

private theorem absorption_aux_remaining :
    RemainingDirections D η (absorption_aux_host D η sep dim hy) := by
  let A := absorption_aux_host D η sep dim hy
  let C := absorption_aux_C D η
  let L := absorption_aux_entries D η
  let e : Fin (privateSize H X ν .Y) ⊕ Fin ν ≃ Fin A.d := finSumFinEquiv
  refine ⟨e,fun ξ ↦ absorption_aux_apply D (H.ω ξ),?_⟩
  have para (c : Fin A.h) (u) :
      Parallel ((overQ A.C).col c ∘ e) (D.onSide .Y u) ↔
        Parallel ((overQ A.C).col c) (absorption_aux_project D u) := by
    rw [← absorption_aux_apply D u]
    have inj : Function.Injective (fun f : Fin A.d → ℚ ↦ f ∘ e) :=
      fun _ _ h ↦ funext fun i ↦ by obtain ⟨j,rfl⟩ := e.surjective i; exact congrFun h j
    let a := (overQ A.C).col c
    let v : Fin A.d → ℚ := absorption_aux_project D u
    change (a ∘ e ≠ 0 ∧ v ∘ e ≠ 0 ∧ ∃ t : ℚ, a ∘ e = (t • v) ∘ e) ↔ Parallel a v
    have h (x : Fin A.d → ℚ) : x ∘ e ≠ 0 ↔ x ≠ 0 := not_congr (inj.eq_iff (a := x) (b := 0))
    rw [h,h]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun t ↦ inj.eq_iff
  constructor
  · intro c
    let j := (firstConfiguration_aux_keep C).orderEmbOfFin rfl c
    have h : L.get j ∈ absorption_aux_pool D η := (absorption_aux_mem D η _).mp (List.get_mem L j)
    refine ⟨_,h,(para c _).mpr ?_⟩
    have eq : (overQ A.C).col c = absorption_aux_project D (L.get j) := by
      change (overQ (absorption_aux_C D η)).col j = _
      rw [absorption_aux_cast D η sep]
      rfl
    rw [eq]
    have nz := absorption_aux_project_nonzero D η sep dim h
    exact ⟨nz,nz,1,(one_smul _ _).symm⟩
  intro u hu
  obtain ⟨c,hc⟩ := absorption_aux_rep D η sep dim hu
  have hp : Parallel ((overQ A.C).col c) (absorption_aux_project D u) := by
    refine ⟨absorption_aux_nz,absorption_aux_project_nonzero D η sep dim hu,?_⟩
    rcases hc with h|h
    · exact ⟨1,by erw [one_smul]; exact h.symm⟩
    exact ⟨-1,by erw [neg_one_smul,h,neg_neg]; rfl⟩
  exact ⟨c,(para c u).mpr hp,fun i hi ↦ absorption_aux_unique A ((para i u).mp hi) hp⟩

end

section

variable {b : Block} (K : Configuration b) {X : Finset (Fin K.H.h)} {ν : ℕ}
  (D : Coordinates K.H X ν) (η : ℤˣ) (sep : D.Separator η)
  (least : LeastSeparation K.H ν X) (hy : SpansAnchors K.H Xᶜ)

/-- Ordering the rows by their identity columns preserves the old X-site
rows and adds one row for each member of the private basis on X. -/
private theorem absorption_aux_starRows :
    (absorption_aux_group K D η sep least hy none).r =
      (∑ i : absorption_aux_XS K X, (K.site i.val).r) + privateSize K.H X ν .X := by
  have h := Fintype.card_congr (absorption_aux_order K D)
  simp only [absorption_aux_R,absorption_aux_rows,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_fin] at h
  exact h

private theorem absorption_aux_rowCount :
    (∑ j, ((absorption_aux_K K D η sep least hy).site j).r) =
      (∑ j, (K.site j).r) + privateSize K.H X ν .X := by
  let G := absorption_aux_group K D η sep least hy
  let e := absorption_aux_sites K X
  have split : (∑ j, (K.site j).r) =
      (∑ i : absorption_aux_XS K X, (K.site i.val).r) +
        ∑ i : absorption_aux_YS K X, (K.site i.val).r := by
    rw [← Equiv.sum_comp (Equiv.sumCompl (absorption_aux_isX K X)),Fintype.sum_sum_type]
    rfl
  change (∑ j, (G (e j)).r) = _
  rw [Equiv.sum_comp e (fun i ↦ (G i).r),Fintype.sum_option,split]
  rw [show (G none).r = _ from absorption_aux_starRows K D η sep least hy]
  exact add_right_comm _ _ _

/-- The merged site has a positive number of private rows by the rank
condition on X. Every row-free site therefore comes from Y. -/
private theorem absorption_aux_singletons
    (old : ∀ j, (K.site j).r = 0 → (K.site j).F.card = 1) :
    ∀ j, ((absorption_aux_K K D η sep least hy).site j).r = 0 →
      ((absorption_aux_K K D η sep least hy).site j).F.card = 1 := by
  let G := absorption_aux_group K D η sep least hy
  let e := absorption_aux_sites K X
  change ∀ j, (G (e j)).r = 0 → (G (e j)).F.card = 1
  rw [e.forall_congr_right (q := fun i ↦ (G i).r = 0 → (G i).F.card = 1)]
  rintro (_|i) h
  · have pos : 0 < privateSize K.H X ν .X := Nat.sub_pos_of_lt least.2.1.2.1
    have rows : (G none).r = _ := absorption_aux_starRows K D η sep least hy
    exact (ne_of_gt (Nat.add_pos_right _ pos) (rows.symm.trans h)).elim
  change ((K.site i.val).F.map (absorption_aux_old K X)).card = 1
  rw [Finset.card_map]
  exact old i.val h

end

section

variable {Ω : Type} {N m n : Ω → ℕ} {H : ∀ u, Host (m u)}

set_option maxHeartbeats 1200000 in
private theorem absorption_aux_words {b : Ω → Block} {K : ∀ u, Configuration (b u)}
    {ν : Ω → ℕ} {X : ∀ u, Finset (Fin (K u).H.h)}
    (least : ∀ u, LeastSeparation (K u).H (ν u) (X u)) :
    Time (fun u ↦ (K u).size) (fun u ↦
      (Value.pair (K u).encode (.pair (.idx (ν u)) (.mask (X u)))).words) := by
  let size := fun u ↦ (K u).size
  have hn : Time size (fun u ↦ (b u).size) := Small.base.mono fun u ↦ by
    unfold size Configuration.size; omega
  have he : Time size (fun u ↦ (K u).newCols) := Small.base.mono fun u ↦ by
    unfold size Configuration.size; omega
  have hm : Time size (fun u ↦ (b u).m) := Small.base.mono fun u ↦ by
    unfold size Configuration.size; omega
  have hd : Time size (fun u ↦ (K u).H.d) := Small.base.mono fun u ↦ by
    unfold size Configuration.size; omega
  have hh : Time size (fun u ↦ (K u).H.h) := Small.base.mono fun u ↦ by
    unfold size Configuration.size; omega
  have hs : Time size (fun u ↦ (K u).s) := Small.base.mono fun u ↦ by
    unfold size Configuration.size; omega
  have hk : Time size (fun u ↦ (Value.idx (ν u)).words) :=
    (Small.const 3).mono fun u ↦ Nat.succ_le_succ (least u).1
  refine WordCost.pair (WordCost.pair (WordCost.pair (hn.add (.const 1)) (he.add (.const 1)))
    (WordCost.pair (coordinatesAtASeparation_aux_words hm hd hh) (WordCost.vec hs ?_)))
    (WordCost.pair hk (WordCost.vec hh (.const 1)))
  exact absorption_aux_siteWords (Ω := Steps (fun u ↦ (K u).s))
    (H := fun i ↦ (K i.1).H) (F := fun i ↦ (K i.1).site i.2)
    ((hn.add he).pull Sigma.fst) (hd.pull Sigma.fst) (hh.pull Sigma.fst)

end

/-- Lemma F.6 (Absorption). At a least separation of order ν ≤ 2 with all anchors in ⟨Y⟩, the
program returns the encoding of a configuration K′ in polynomial time. Its matrices are ternary.
Its host has dimension d − rank(X) + ν < d and at most |𝒞| + 2 columns, one per direction of
Y ∪ Tₓᵧ. The terminal map is ω in the same Y and XY coordinates. The total number of private rows
increases by rank(X) − ν. If every row-free site of K is a singleton, so is each such site of K′.

Only K′ is encoded. The separator coordinates, sign and two bijections are existential witnesses.
The column bijection fixes the old labels and appends one column per c ∈ X. For any values z on
these fresh columns E′ₓ, the new relation is equivalent to the old private equations together
with the old export equation after adding ∑ c ∈ X, z(c)c to its left side. Setting just E′ₓ to
zero recovers the old relation for arbitrary values on Eᵢ and E′₀. -/
theorem absorption :
    ∃ (q : Program) (a e : ℕ), ∀ {b : Block} (K : Configuration b) (ν : ℕ)
      (X : Finset (Fin K.H.h)), LeastSeparation K.H ν X → SpansAnchors K.H Xᶜ →
      BitRun q a e K.size (.pair K.encode (.pair (.idx ν) (.mask X))) fun out ↦
        ∃ K' : Configuration b, out = K'.encode ∧
          K'.H.d = K.H.d - rankOf (overQ K.H.C) X + ν ∧ K'.H.d < K.H.d ∧
          (∃ (D : Coordinates K.H X ν) (η : ℤˣ), D.Separator η ∧
            RemainingDirections D η K'.H) ∧
          K'.H.h ≤ K.H.h + 2 ∧ K'.newCols = K.newCols + X.card ∧ K'.Ternary ∧
          (∑ j, (K'.site j).r) = (∑ j, (K.site j).r) + privateSize K.H X ν .X ∧
          ((∀ j, (K.site j).r = 0 → (K.site j).F.card = 1) →
            ∀ j, (K'.site j).r = 0 → (K'.site j).F.card = 1) ∧
          -- Keep the old labels. In the original host coordinates, e′_c contributes z c • c.
          (∃ labels : (Fin (b.size + K.newCols) ⊕ ↥X) ≃ Fin (b.size + K'.newCols),
            (∀ i, (labels (.inl i)).val = i.val) ∧
            ∀ (x : Fin (b.size + K.newCols) → ℚ) (z : ↥X → ℚ) (ξ : zeroSum b.m),
              let xF := fun j (f : (K.site j).F) ↦ x f.val
              relation K'.H K'.site (Sum.elim x z ∘ labels.symm) ξ ↔
                (∀ j, xF j ∈ kernel (K.site j).M) ∧
                (∑ j, overQ (K.site j).P *ᵥ xF j) +
                  (∑ c : ↥X, z c • (overQ K.H.C).col c.val) = K.H.ω ξ) ∧
          ∀ (x : Fin (b.size + K.newCols) → ℚ) (ξ : zeroSum b.m),
            let y := fun i : Fin (b.size + K'.newCols) ↦
              if hi : i.val < b.size + K.newCols then x ⟨i.val, hi⟩ else 0
            relation K'.H K'.site y ξ ↔ relation K.H K.site x ξ := by
  let Ω := Σ b : Block, Σ K : Configuration b, Σ ν : ℕ,
    {X : Finset (Fin K.H.h) // LeastSeparation K.H ν X ∧ SpansAnchors K.H Xᶜ}
  let K := fun u : Ω ↦ u.2.1
  let ν := fun u : Ω ↦ u.2.2.1
  let X := fun u : Ω ↦ u.2.2.2.val
  have least : ∀ u, LeastSeparation (K u).H (ν u) (X u) := fun u ↦ u.2.2.2.property.1
  have hy : ∀ u, SpansAnchors (K u).H (X u)ᶜ := fun u ↦ u.2.2.2.property.2
  have dim : ∀ u, finrank ℚ (shared (K u).H (X u)) = ν u := fun u ↦ (least u).2.1.1
  let src := fun u ↦ Value.pair (K u).encode (.pair (.idx (ν u)) (.mask (X u)))
  let E : Env Ω := ⟨fun _ ↦ silent,fun u ↦ (K u).size,src,
    fun u B ↦ (start (src u)).width ≤ B,absorption_aux_words least,
    Small.budget fun _ _ h ↦ le_trans (le_max_right _ _) h⟩
  let D := fun u ↦ coordinatesAtASeparation_aux_coordinates (dim u)
  let η := fun u ↦ coordinatesAtASeparation_aux_sign (D u)
  have sep : ∀ u, (D u).Separator (η u) := fun u ↦ coordinatesAtASeparation_aux_correct
    (K u) (least u) (D u)
  have hd := coordinatesAtASeparation_aux_program dim (Run.arg E).fst.snd.fst (Run.arg E).snd.snd
  have prog := absorption_aux_program (K := K) (D := D) (η := η) sep least hy
    (Run.arg E).fst (Run.arg E).snd.snd hd
  obtain ⟨q,t,run,⟨a,ht⟩,e,hb⟩ := Seed.Integral.simulated (prog.integer fun _ ↦ rfl)
  refine ⟨.code q,a,e,?_⟩
  intro b A k S h g
  let u : Ω := ⟨b,A,k,S,h,g⟩
  let A' := absorption_aux_K A (D u) (η u) (sep u) h g
  obtain ⟨rank,lt,count⟩ := absorption_aux_bounds (D u) (η u) (sep u) (dim u) g h
  exact ⟨t u,_,.code (run u),(Seed.Integral.noCalls (run u)).1,
    ht u (start (src u)).width trivial,hb u _ le_rfl,A',rfl,rank,lt,
    ⟨D u,η u,sep u,absorption_aux_remaining (D u) (η u) (sep u) (dim u) g⟩,
    count,rfl,absorption_aux_ternary A',absorption_aux_rowCount A (D u) (η u) (sep u) h g,
    absorption_aux_singletons A (D u) (η u) (sep u) h g,
    ⟨absorption_aux_labels A S,fun _ ↦ rfl,absorption_aux_fullRelation A (D u) (η u) (sep u) h g⟩,
    absorption_aux_relation A (D u) (η u) (sep u) h g⟩

end GroupOptimization.DeltaModularIP
end
