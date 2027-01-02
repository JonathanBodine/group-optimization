import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.GainBalancingAtLargeCliqueModel
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.HubLocalization

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

private theorem largeCliquesForceGraphicFrame_aux_localize (k t c : ℕ) {E Θ : ℕ → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (Θ i)] (V Y : ∀ i, BinarySpace (E i))
    (F : ∀ i, Frame (E i) (Θ i)) (P Q : ∀ i, Set (E i)) (n : ℕ → ℕ)
    (hl : ∀ i, layers (V i) ≤ k) (hY : ∀ i, (F i).F.Represents (Y i))
    (hd : ∀ i, dist (V i) (Y i) ≤ t) (hQ : ∀ i, CliqueAfter (V i) (P i) (Q i) (n i))
    (hn : Tendsto n atTop atTop) (hc : ∀ i, (F i).FewPerCell (Q i) c) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Localized (fun i ↦ V (σ i)) (fun i ↦ Q (σ i)) (Θ ∘ σ) (largeCliquesForceGraphicFrame_aux_bound k) := by
  obtain ⟨τ,d,m,ht,hm,balanced⟩ :=
    gainBalancingAtLargeCliqueModel k t c V Y F P Q n hl hY hd hQ hn hc
  choose B R U sub three near gain using fun i ↦
    largeCliquesForceGraphicFrame_aux_zero (F (τ i)) (V (τ i)) _ _ (balanced i)
  let a := k + 2 * f k
  have low (i) : layers (U i) ≤ a := by
    have h := hl (τ i)
    have b := near i
    obtain ⟨l,r⟩ := layerNumberLipschitz (V (τ i)) (U i)
    unfold a
    omega
  obtain ⟨ρ,hr,W,H,d',m',M,all,large,many,last⟩ :=
    hubLocalization a U B (fun i ↦ P (τ i) ∪ R i) (fun i ↦ Q (τ i) \ R i)
      low (max t d) m hm gain
  refine ⟨τ ∘ ρ,ht.comp hr,W,H,d',m',M,?_,large,?_,last⟩
  · intro i
    obtain ⟨dist',out,hH,groups⟩ := all i
    exact ⟨(Binary.distance_triangle _ (U (ρ i)) _).trans (Nat.add_le_add (near (ρ i)) dist'),
      out,hH,groups⟩
  intro ω N
  filter_upwards [many ω N] with i hi
  intro I enc
  refine (hi I enc).trans (Set.ncard_le_ncard ?_)
  rintro b ⟨count,e,he,hb⟩
  exact ⟨count,e,he.1,hb⟩

set_option maxHeartbeats 500000 in
/-- Theorem 7.10 (Large cliques force a graphic frame). At bounded layer
number, a sufficiently large clique minor gives a nearby frame with boundedly
many of the specified clique elements per cell. -/
theorem largeCliquesForceGraphicFrame (k : ℕ) :
    let b := frameDistanceBound k
    let c := Nat.choose (2 * b + 3) 2
    ∃ n₀ : ℕ, ∀ (E : Type) [Fintype E] (V : BinarySpace E) (Q : Set E) (n : ℕ),
      layers V ≤ k → CliqueOn V Q n → n₀ ≤ n →
      ∃ (Y : BinarySpace E) (Θ : Type) (_ : Fintype Θ) (F : Frame E Θ),
        F.F.Represents Y ∧ dist V Y ≤ b ∧ F.FewPerCell Q c := by
  intro b c
  have hb : f k ≤ b := by
    unfold b frameDistanceBound
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hc : 1 ≤ c := Nat.choose_pos (by omega)
  suffices
      ∀ {E Θ : ℕ → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (Θ i)]
        (V : ∀ i, BinarySpace (E i)) (Q : ∀ i, Set (E i)) (n : ℕ → ℕ),
        (∀ i, layers (V i) ≤ k) → (∀ i, CliqueOn (V i) (Q i) (n i)) →
        Tendsto n atTop atTop → Localized V Q Θ (largeCliquesForceGraphicFrame_aux_bound k) →
        ∃ i, largeCliquesForceGraphicFrame_aux_near (V i) (Q i) b c by
    by_contra no
    have counter (i : ℕ) :
        ∃ (E : Type) (_ : Fintype E) (V : BinarySpace E) (P Q : Set E) (n : ℕ),
          i + 1 ≤ n ∧ layers V ≤ k ∧ CliqueAfter V P Q n ∧
          largeCliquesForceGraphicFrame_aux_near V Q (b+1) c ∧ ¬ largeCliquesForceGraphicFrame_aux_near V Q b c := by
      by_contra h
      apply no
      refine ⟨i+1,?_⟩
      intro E inst U Q n low minor large
      change largeCliquesForceGraphicFrame_aux_near U Q b c
      by_contra fail
      obtain ⟨V,P,steps⟩ := largeCliquesForceGraphicFrame_aux_threshold U Q low (by omega) hb hc minor fail
      exact h ⟨E,inst,V,P,Q,n,large,steps⟩
    choose E inst V P Q n large low minor near bad using counter
    unfold largeCliquesForceGraphicFrame_aux_near at near
    choose Y Θ fΘ F rep dist' few using near
    have hn : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun i ↦ (Nat.le_succ i).trans (large i)) tendsto_id
    obtain ⟨σ,mono,data⟩ := largeCliquesForceGraphicFrame_aux_localize k (b+1) c
      V Y F P Q n low rep dist' minor hn few
    obtain ⟨j,good⟩ := this (Θ := fun i ↦ Θ (σ i)) (fun i ↦ V (σ i)) (fun i ↦ Q (σ i)) (n ∘ σ)
      (fun i ↦ low _) (fun i ↦ ⟨_,minor _⟩) (hn.comp mono.tendsto_atTop) data
    exact bad _ good
  let a := largeCliquesForceGraphicFrame_aux_bound k
  have total : a + (GraphicReadouts.h₁ (f (k + 2 * a)) + 7 * f (k + 2 * a)) = b :=
    (Nat.add_assoc _ _ _).symm
  suffices ∀ d : ℕ, ∃ ω m₀ : ℕ,
      ∀ {E : Type} [Fintype E] (W : BinarySpace E) (H : Hub E)
        {m : ℕ} (M : CliqueModel H.adjacency m),
        layers W ≤ k + 2*a → H.Presentation W d → H.Groups → H.Local M d → m₀ ≤ m →
        ∃ I, H.Enclosure M ω I ∧ largeCliquesForceGraphicFrame_aux_Junction H I W (k + 2*a) by
    rintro E Θ instE instΘ V Q n low minor _ ⟨W,H,d,m,M,data,large,survive,loc⟩
    obtain ⟨ω,m₀,fix⟩ := this d
    obtain ⟨i,size,exterior⟩ := ((large.eventually (eventually_ge_atTop m₀)).and
      (survive ω (c + 2))).exists
    obtain ⟨near,_,present,groups⟩ := data i
    have lw : layers (W i) ≤ k + 2*a := by
      have hi := low i
      obtain ⟨h,h'⟩ := layerNumberLipschitz (V i) (W i)
      change dist (V i) (W i) ≤ a at near
      omega
    obtain ⟨I,enc,patch⟩ := fix (W i) (H i) (M i) lw present groups (loc i) size
    obtain ⟨Y,X,inst,F,rep,cost,sep⟩ := largeCliquesForceGraphicFrame_aux_repair (k + 2 * a)
      (H i) I (W i) (largeCliquesForceGraphicFrame_aux_terminals _ _ _ patch)
    have close : dist (V i) Y ≤ b :=
      (Binary.distance_triangle _ (W i) _).trans ((Nat.add_le_add near cost).trans_eq total)
    exact ⟨i,Y,X,inst,F,rep,close,largeCliquesForceGraphicFrame_aux_count _ _ _ (minor i) F rep close
      (largeCliquesForceGraphicFrame_aux_outside _ _ _ _ (exterior I enc) sep)⟩
  suffices ∀ {E : Type} [Fintype E] (V : BinarySpace E) (H : Hub E) (I : Set (Nodes H.T))
      {d t l : ℕ} (D : largeCliquesForceGraphicFrame_aux_Layout H I t),
      layers V ≤ l → H.Presentation V d → H.Groups →
      (∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I) → 5 ≤ t → D.S.ncard + 4*2^f l < t →
      largeCliquesForceGraphicFrame_aux_Junction H I V l by
    intro d
    let n := 2^d
    let c := 4*n+1
    let ω := d + c*n
    let t := ω + n + 4*2^f (k + 2*a) + 5
    let p := 4*(t+3*n+1)
    refine ⟨ω,p+ω,?_⟩
    rintro E inst V H m M low pres groups ⟨Y,⟨Z,sep,ord,j,miss⟩,loc⟩ size
    let L := {x | ∃ z ∈ H.K₀, x ∈ hubLocalization_aux_flag H z}
    have sub : L ⊆ Y := by
      rintro x ⟨z,hz,h|⟨i,b,tag,nz,h⟩⟩
      · exact (loc z hz).1 h
      exact (loc z hz).2 i b tag nz h
    have ordinary (b) : Sum.inr b ∉ L := by
      rintro ⟨z,hz,⟨_,_,e⟩|⟨_,_,_,_,_,_,e⟩⟩ <;> cases e
    obtain ⟨I,B,opt,bound⟩ := largeCliquesForceGraphicFrame_aux_choose H M c L Y Z
      ⟨(largeCliquesForceGraphicFrame_aux_cutIff _ _ _).mpr sep,sub,j,miss.symm⟩
    have le : (I ∩ B).ncard ≤ ω :=
      (Nat.le_add_right _ _).trans (bound.trans
        (Nat.add_le_add ord (Nat.mul_le_mul_left c (largeCliquesForceGraphicFrame_aux_number H pres.1 Y))))
    have room : ω + n + 4*2^f (k + 2*a) + 5 = t := rfl
    obtain ⟨D,small⟩ := largeCliquesForceGraphicFrame_aux_layout H M (p := p) opt groups ordinary (largeCliquesForceGraphicFrame_aux_number H pres.1 I)
      (by unfold c n; omega) (by unfold p; omega)
      (by omega) (t := t) (by change _ + n ≤ t; omega) (by omega) (by unfold p; omega)
    obtain ⟨i,clear⟩ := opt.1.2.2
    refine ⟨I,⟨B,(largeCliquesForceGraphicFrame_aux_cutIff _ _ _).mp opt.1.1,le,i,clear.symm⟩,
      this V H I D low pres groups (fun z hz _ hx ↦ opt.1.2.1 ⟨z,hz,hx⟩) (by omega) ?_⟩
    change D.S.ncard ≤ _ + n at small
    omega
  intro E inst V H I d t l D low pres groups cover large size
  choose a place using largeCliquesForceGraphicFrame_aux_seats H D large
  obtain ⟨w,absorb⟩ := largeCliquesForceGraphicFrame_aux_absorption H D large
  choose z endpt inside linked using largeCliquesForceGraphicFrame_aux_endpoint H D
  have chosen : largeCliquesForceGraphicFrame_aux_chosen H D z := fun h ↦ ⟨endpt h,inside h,linked h⟩
  have pins := largeCliquesForceGraphicFrame_aux_batches H D w z pres groups absorb endpt
  have trees := largeCliquesForceGraphicFrame_aux_contract H D w z a pres groups cover absorb chosen place
  have minor := largeCliquesForceGraphicFrame_aux_realize H I a pres cover large _ (largeCliquesForceGraphicFrame_aux_pure H D w z) pins trees
  exact largeCliquesForceGraphicFrame_aux_complete H D a pres groups cover large place size (minor.trans low)

end GroupOptimization.DeltaModularIP
end
