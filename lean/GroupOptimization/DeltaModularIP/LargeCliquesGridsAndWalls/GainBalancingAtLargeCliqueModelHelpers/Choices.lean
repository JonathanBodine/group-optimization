import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.GeelenGerards
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.SpanningCliquesHelpers
import GroupOptimization.DeltaModularIP.Shared.Clique.Spokes
import GroupOptimization.DeltaModularIP.Shared.Grid.Count
import GroupOptimization.DeltaModularIP.Shared.Terminal.Block

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Terminal

variable {E Θ W : Type} [Fintype E] [Fintype Θ] [AddCommGroup W] [Module 𝔽₂ W]

def gainBalancingAtLargeCliqueModel_aux_rows (x : E → W) : BinarySpace E :=
  LinearMap.range (LinearMap.pi (fun i ↦ Module.Dual.eval 𝔽₂ W (x i)))

omit [Fintype E] in
theorem gainBalancingAtLargeCliqueModel_aux_mem (x : E → W) (z : E → 𝔽₂) :
    z ∈ gainBalancingAtLargeCliqueModel_aux_rows x ↔ ∃ α : W →ₗ[𝔽₂] 𝔽₂, ∀ i, z i = α (x i) := by
  constructor
  · rintro ⟨α,rfl⟩
    exact ⟨α,fun i ↦ rfl⟩
  rintro ⟨α,h⟩
  exact ⟨α,(funext h).symm⟩

theorem gainBalancingAtLargeCliqueModel_aux_eval (x : E → W) (a : W →ₗ[𝔽₂] 𝔽₂) (z : E → 𝔽₂) :
    a (combination x z) = (fun e ↦ a (x e)) ⬝ᵥ z := by
  rw [combination,LinearMap.sum_apply,map_sum,dotProduct_comm]
  simp only [LinearMap.smulRight_apply,LinearMap.proj_apply,map_smul,smul_eq_mul,dotProduct]

theorem gainBalancingAtLargeCliqueModel_aux_dual (x : E → W) :
    Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows x) = LinearMap.ker (combination x) := by
  ext z
  rw [Binary.mem_dual,LinearMap.mem_ker]
  constructor
  · intro h
    exact (Module.forall_dual_apply_eq_zero_iff 𝔽₂ _).mp fun a ↦
      (gainBalancingAtLargeCliqueModel_aux_eval x a z).trans (h _ ((gainBalancingAtLargeCliqueModel_aux_mem _ _).mpr ⟨a,fun _ ↦ rfl⟩))
  intro h y hy
  obtain ⟨a,ha⟩ := (gainBalancingAtLargeCliqueModel_aux_mem _ _).mp hy
  rw [funext ha, ← gainBalancingAtLargeCliqueModel_aux_eval, h,map_zero]

theorem gainBalancingAtLargeCliqueModel_aux_mod (x : E → W) (V : BinarySpace E)
    (sub : V ≤ gainBalancingAtLargeCliqueModel_aux_rows x) :
    RepresentsMod x ((Binary.dual V).map (combination x)) V := by
  intro v
  constructor
  · intro hv
    obtain ⟨a,ha⟩ := (gainBalancingAtLargeCliqueModel_aux_mem _ _).mp (sub hv)
    refine ⟨a,?_,ha⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [LinearMap.mem_ker,gainBalancingAtLargeCliqueModel_aux_eval,← funext ha]
    exact Binary.mem_dual.mp hz v hv
  rintro ⟨a,vanish,ha⟩
  apply (Binary.dual_dual V).le
  refine Binary.mem_dual.mpr fun z hz ↦ ?_
  rw [dotProduct_comm,funext ha,← gainBalancingAtLargeCliqueModel_aux_eval]
  exact LinearMap.mem_ker.mp (vanish ⟨z,hz,rfl⟩)

omit [Fintype E] in
theorem gainBalancingAtLargeCliqueModel_aux_reading (V : BinarySpace E) (P : Set E) {n : ℕ} (q : Clique.Edge n → E) :
    Replication.copies (Block.center V P) q = Clique.gradient n ↔
      ∀ y : Clique.Edge n → 𝔽₂,
        (∃ z ∈ V, (∀ e ∈ P, z e = 0) ∧ ∀ e, y e = z (q e)) ↔
          ∃ a : Fin n → 𝔽₂, ∀ e, y e = a e.val.1 + a e.val.2 := by
  change Grid.pinRead V P q = LinearMap.range (Clique.difference n) ↔ _
  rw [SetLike.ext_iff]
  refine forall_congr' fun y ↦ ?_
  rw [Grid.mem_pinRead,LinearMap.mem_range]
  apply iff_congr
  · exact exists_congr fun z ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun eq e ↦ congrFun eq.symm e,fun h ↦ (funext h).symm⟩
  refine exists_congr fun a ↦ ?_
  rw [eq_comm,funext_iff]
  simp only [Clique.difference,LinearMap.coe_mk,AddHom.coe_mk,CharTwo.sub_eq_add]

open Shared.Block

abbrev gainBalancingAtLargeCliqueModel_aux_domain (F : Frame E Θ) :=
  LinearMap.ker ((LinearMap.snd 𝔽₂ _ _).comp (combination F.F.column))

abbrev gainBalancingAtLargeCliqueModel_aux_public (F : Frame E Θ) :=
  (LinearMap.fst 𝔽₂ _ _).comp (combination F.F.column)

theorem gainBalancingAtLargeCliqueModel_aux_cells (Y : BinarySpace E) (F : Frame E Θ) (rep : F.F.Represents Y) :
    Binary.dual Y = gainBalancingAtLargeCliqueModel_aux_domain F ⊓ LinearMap.ker (gainBalancingAtLargeCliqueModel_aux_public F) ∧
    Pair.Cells (gainBalancingAtLargeCliqueModel_aux_domain F) F.F.cell (gainBalancingAtLargeCliqueModel_aux_public F) := by
  let m := combination F.F.column
  let f := (LinearMap.fst 𝔽₂ _ _).comp m
  let g := (LinearMap.snd 𝔽₂ _ _).comp m
  have formula (x : E → 𝔽₂) : m x = ∑ e, x e • F.F.column e := by
    simp only [m, combination, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  have dualKer : Binary.dual Y = LinearMap.ker g ⊓ LinearMap.ker f := by
    ext x
    rw [Binary.mem_dual, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    have eval (a : F.Ambient →ₗ[𝔽₂] 𝔽₂) :
        a (m x) = (fun e ↦ a (F.F.column e)) ⬝ᵥ x := by
      rw [formula, map_sum, dotProduct_comm]
      simp only [map_smul, smul_eq_mul, dotProduct]
    constructor
    · intro hx
      have zero : m x = 0 := (Module.forall_dual_apply_eq_zero_iff 𝔽₂ _).mp fun a ↦
        (eval a).trans (hx _ ((rep _).mpr ⟨a, fun _ ↦ rfl⟩))
      change (m x).2 = 0 ∧ (m x).1 = 0
      simp [zero]
    · rintro ⟨hg, hf⟩ y hy
      obtain ⟨a, ha⟩ := (rep y).mp hy
      have zero : m x = 0 := Prod.ext hf hg
      rw [funext ha, ← eval, zero, map_zero]
  have cells : Pair.Cells (LinearMap.ker g) F.F.cell f := by
    refine ⟨?_, ?_, ?_⟩
    · intro T x hx
      have val (y : E → 𝔽₂) (j : F.C) : g y j = ∑ e, y e • (F.F.column e).2 j := by
        change (m y).2 j = _
        simp only [formula, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
      apply LinearMap.mem_ker.mpr
      funext j
      rw [val]
      by_cases hj : j ∈ T
      · rw [← LinearMap.mem_ker.mp hx, val]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : F.F.cell e = j
        · rw [Set.indicator_of_mem (show e ∈ F.F.cell ⁻¹' T by simpa [he])]
        · rw [F.F.privatePart e j he, smul_zero, smul_zero]
      · apply Finset.sum_eq_zero
        intro e _
        by_cases he : F.F.cell e = j
        · rw [Set.indicator_of_notMem (show e ∉ F.F.cell ⁻¹' T by simpa [he]), zero_smul]
        · rw [F.F.privatePart e j he, smul_zero]
    · intro x _
      change ∑ v, (m x).1 v = 0
      simp only [formula, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun e _ ↦ by rw [← Finset.smul_sum, F.F.even, smul_zero]
    · intro j
      obtain ⟨T, hT, small⟩ := F.small j
      refine ⟨T, by rwa [Nat.card_coe_set_eq], ?_⟩
      intro x hx supp
      let S := Finset.univ.filter (fun e ↦ x e ≠ 0)
      have sum : m x = ∑ e ∈ S, F.F.column e := by
        rw [formula, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        rcases (show x e = 0 ∨ x e = 1 from (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) _) with h|h <;>
          simp [h]
      change support (m x).1 ⊆ T
      rw [sum]
      apply small S (fun e he ↦ supp (Finset.mem_filter.mp he).2)
      rw [← sum]
      exact LinearMap.mem_ker.mp hx
  exact ⟨dualKer,cells⟩

theorem gainBalancingAtLargeCliqueModel_aux_pinTrace (F : Frame E Θ) (P : Set E) (y : Θ → 𝔽₂) :
    y ∈ Clique.pinTrace (gainBalancingAtLargeCliqueModel_aux_domain F) P (gainBalancingAtLargeCliqueModel_aux_public F) ↔
    (y,0) ∈ Submodule.span 𝔽₂ (F.F.column '' P) := by
  have span := lin_columns (combination F.F.column) P
  simp only [combination_single,lin] at span
  rw [span]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hx,sub⟩ := Pair.mem_onSet.mp hx
    exact ⟨x,mem_only.mpr sub,Prod.ext rfl (LinearMap.mem_ker.mp hx)⟩
  rintro ⟨x,hx,eq⟩
  exact ⟨x,Pair.mem_onSet.mpr ⟨LinearMap.mem_ker.mpr (congrArg Prod.snd eq),
    mem_only.mp hx⟩,congrArg Prod.fst eq⟩

theorem gainBalancingAtLargeCliqueModel_aux_boundary (F : Frame E Θ) :
    Clique.boundary (gainBalancingAtLargeCliqueModel_aux_domain F) F.F.cell (gainBalancingAtLargeCliqueModel_aux_public F) = F.T := by
  funext c
  ext u
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,nz⟩
    obtain ⟨hw,sub⟩ := Pair.mem_onSet.mp hx
    let S := Finset.univ.filter (fun e ↦ x e ≠ 0)
    have sum : combination F.F.column x = ∑ e ∈ S, F.F.column e := by
      simp only [combination,LinearMap.sum_apply,LinearMap.smulRight_apply,
        LinearMap.proj_apply,S,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      rcases (show x e = 0 ∨ x e = 1 from (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) _) with h|h <;>
        simp [h]
    refine ⟨S,⟨fun e he ↦ sub (Finset.mem_filter.mp he).2,?_⟩,?_⟩
    · change (combination F.F.column x).2 = 0 at hw
      rw [sum,Prod.snd_sum] at hw
      exact hw
    change (combination F.F.column x).1 u ≠ 0 at nz
    rwa [sum,Prod.fst_sum] at nz
  rintro ⟨S,⟨cell,hw⟩,nz⟩
  let x (i : E) : 𝔽₂ := if i ∈ S then 1 else 0
  have sum : combination F.F.column x = ∑ e ∈ S, F.F.column e := by
    simp only [combination,LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply,x,ite_smul,one_smul,zero_smul,← Finset.sum_filter]
    rw [show Finset.univ.filter (· ∈ S) = S by ext; simp]
  refine ⟨_,⟨x,Pair.mem_onSet.mpr ⟨?_,?_⟩,rfl⟩,?_⟩
  · change (combination F.F.column x).2 = 0
    rw [sum,Prod.snd_sum]
    exact hw
  · exact fun e he ↦ cell e (by_contra fun h ↦ he (by simp [x,h]))
  · change (combination F.F.column x).1 u ≠ 0
    rwa [sum,Prod.fst_sum]

open Shared.Signed

private theorem gainBalancingAtLargeCliqueModel_aux_imageConnected {U A : Type} (G : Net U) (H : SimpleGraph A)
    (S : Set U) (f : U → A) (ne : S.Nonempty) (conn : Signed.Connected G S)
    (map : ∀ u ∈ S, ∀ v ∈ S, ∀ b, G.adj u v b → f u ≠ f v → H.Adj (f u) (f v)) :
    (H.induce (f '' S)).Connected := by
  have := Set.nonempty_coe_sort.mpr (ne.image f)
  refine ⟨?_⟩
  let V := H.induce (f '' S)
  rintro ⟨_,u,hu,rfl⟩ ⟨_,v,hv,rfl⟩
  suffices ∀ w, Reaches G S u w → ∃ hw : w ∈ S,
      V.Reachable ⟨f u,⟨u,hu,rfl⟩⟩ ⟨f w,⟨w,hw,rfl⟩⟩ by
    exact (this v (conn _ hu _ hv).reaches).choose_spec
  intro w path
  induction path with
  | refl => exact ⟨hu,.rfl⟩
  | @tail x y _ step ih =>
    obtain ⟨hx,walk⟩ := ih
    obtain ⟨⟨b,edge⟩,hy⟩ := step
    refine ⟨hy,walk.trans ?_⟩
    by_cases eq : f x = f y
    · exact (Subtype.ext eq : (⟨_,⟨_,hx,rfl⟩⟩ : ↥(f '' S)) = ⟨_,⟨_,hy,rfl⟩⟩) ▸
        SimpleGraph.Reachable.rfl
    exact SimpleGraph.Adj.reachable (map _ hx _ hy b edge eq)

/-- Suppress the extra incidence vertices of links, keeping their owners. -/
theorem gainBalancingAtLargeCliqueModel_aux_suppress {C : Type} [Nonempty Θ] {n : ℕ} (T : C → Set Θ)
    (size : ∀ c, (T c).ncard ≤ 3) (L : Fin n → Set (Θ ⊕ C))
    (full : Signed.Full (Clique.stars T) L)
    (owner : ∀ i c, Sum.inr c ∈ L i → ∃ x ∈ T c, Sum.inl x ∈ L i) :
    ∃ M : CliqueModel (frameAdjacency T) n, ∀ i x, Sum.inl x ∈ M.branch i ↔ Sum.inl x ∈ L i := by
  have pick (i) (c) : ∃ x : Θ, Sum.inr c ∈ L i → x ∈ T c ∧ Sum.inl x ∈ L i := by
    by_cases h : Sum.inr c ∈ L i
    · obtain ⟨x,hx,hi⟩ := owner i c h
      exact ⟨x,fun _ ↦ ⟨hx,hi⟩⟩
    exact ⟨Classical.arbitrary _,fun h' ↦ (h h').elim⟩
  choose leaf good using pick
  let f (i : Fin n) : Θ ⊕ C → Nodes T := Sum.elim Sum.inl fun c ↦
    if h : (T c).ncard = 3 then Sum.inr ⟨c,h⟩ else Sum.inl (leaf i c)
  let B (i) := f i '' L i
  let lift : Nodes T → Θ ⊕ C := Sum.elim Sum.inl (Sum.inr ∘ Subtype.val)
  have back (i) (v) (hv : v ∈ B i) : lift v ∈ L i := by
    obtain ⟨x,hx,rfl⟩ := hv
    cases x with
    | inl x => exact hx
    | inr c =>
      by_cases star : (T c).ncard = 3
      · simpa only [f,Sum.elim_inr,star,dite_true,lift,comp_apply] using hx
      simpa only [f,Sum.elim_inr,star,dite_false,lift,Sum.elim_inl] using (good i c hx).2
  have apart : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj ↦ Set.disjoint_left.mp (full.2.1 ne)
      (back i _ hi) (back j _ hj)
  have arm (i c) (hc : Sum.inr c ∈ L i) (x : Θ) (hx : x ∈ T c)
      (ne : f i (.inr c) ≠ .inl x) :
      (frameAdjacency T).Adj (f i (.inr c)) (.inl x) := by
    by_cases star : (T c).ncard = 3
    · rw [show f i (.inr c) = .inr ⟨c,star⟩ by simp [f,star]]
      exact ⟨by simp,.inl hx⟩
    have eq : f i (.inr c) = .inl (leaf i c) := by simp [f,star]
    rw [eq] at ne ⊢
    have diff : leaf i c ≠ x := fun e ↦ ne (congrArg Sum.inl e)
    have sub : ({leaf i c,x} : Set Θ) ⊆ T c :=
      Set.insert_subset (good i c hc).1 (Set.singleton_subset_iff.mpr hx)
    have card := size c
    exact ⟨ne,.inl ⟨c,(Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair diff]; omega)).symm⟩⟩
  have step (i j) (u) (hu : u ∈ L i) (v) (hv : v ∈ L j) (b)
      (edge : (Clique.stars T).adj u v b) (ne : f i u ≠ f j v) :
      (frameAdjacency T).Adj (f i u) (f j v) := by
    rcases u with u|u <;> rcases v with v|v
    · exact False.elim edge
    · exact (arm j v hv u edge.1 ne.symm).symm
    · exact arm i u hu v edge.1 ne
    · exact False.elim edge
  refine ⟨⟨B,apart,fun i ↦ gainBalancingAtLargeCliqueModel_aux_imageConnected _ _ _ _ (full.1 i) (full.2.2.1 i) (step i i),?_⟩,
    fun i x ↦ ⟨fun h ↦ back i _ h,fun h ↦ ⟨.inl x,h,rfl⟩⟩⟩
  intro i j ne
  obtain ⟨b,u,hu,v,hv,e⟩ := full.2.2.2 i j ne
  exact ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,step i j _ hu _ hv b e (fun eq ↦
    Set.disjoint_left.mp (apart ne) ⟨_,hu,rfl⟩ ⟨_,hv,eq.symm⟩)⟩

omit [Fintype E] in
theorem gainBalancingAtLargeCliqueModel_aux_small (F : Frame E Θ) (c : F.C) : (F.T c).ncard ≤ 3 := by
  obtain ⟨T,ht,sub⟩ := F.small c
  suffices F.T c ⊆ T from (Set.ncard_le_ncard this).trans ht
  rintro v ⟨S,⟨cell,priv⟩,nz⟩
  apply sub S cell
  · rwa [Prod.snd_sum]
  rwa [Prod.fst_sum]

theorem gainBalancingAtLargeCliqueModel_aux_ordinary {C : Type} [Fintype C] {T : C → Set Θ} {m : ℕ}
    (M : CliqueModel (frameAdjacency T) m) (large : 5 ≤ m) (i : Fin m) :
    ∃ u, Sum.inl u ∈ M.branch i := by
  by_contra! none
  have hc := (geelenGerards_aux_conn _).mp (M.connected i)
  obtain ⟨x,hx⟩ := hc.1
  rcases x with x | c
  · exact none x hx
  have all (v) (hv : v ∈ M.branch i) : v = .inr c := by
    have path := (hc.2 _ hx v hv).reaches
    clear hv
    induction path with
    | refl => rfl
    | @tail u v _ step ih =>
      obtain ⟨⟨b,edge⟩,hv⟩ := step
      rw [ih] at edge
      rcases v with y|d
      · exact (none y hv).elim
      exact False.elim (edge.2.elim id id)
  let S : Set (Nodes T) := Sum.inl '' T c.val
  have sub : ({i} : Set (Fin m))ᶜ ⊆ {j | ¬ Disjoint (M.branch j) S} := by
    intro j hj
    obtain ⟨u,hu,v,hv,e⟩ := M.adjacent (show i ≠ j from fun h ↦ hj h.symm)
    rw [all u hu] at e
    apply Set.not_disjoint_iff.mpr
    refine ⟨v,hv,?_⟩
    rcases v with y|d
    · exact ⟨y,e.2.resolve_right (fun h ↦ h),rfl⟩
    exact False.elim (e.2.elim id id)
  have bound := (Set.ncard_le_ncard sub).trans (Signed.touched M.branch M.disjoint S)
  have low : S.ncard ≤ 3 := (Set.ncard_image_le (f := Sum.inl) (T c.val).toFinite).trans_eq c.property
  have total := Set.ncard_add_ncard_compl ({i} : Set (Fin m))
  rw [Nat.card_fin,Set.ncard_singleton] at total
  omega

def gainBalancingAtLargeCliqueModel_aux_bound (k t d : ℕ) : Prop :=
  ∀ {E Θ : Type} [Fintype E] [Fintype Θ] {g s : ℕ} (F : Frame E Θ) (V : BinarySpace E)
    (η : E → Cliques.Bits g) (M : CliqueModel F.adjacency s), F.Connected →
    F.Gained V η t → layers V ≤ k → g ≤ t → d + 5 ≤ s →
    ∃ X : Set Θ, X.ncard ≤ d ∧ F.Balanced η (geelenGerards_aux_core M (Sum.inl '' X)) (f k)

/-- In a rectangle of representatives, select rows with distinct old tail
branches. At each step the unused rows carry more edges than the used
tail branches can supply. -/
private theorem gainBalancingAtLargeCliqueModel_aux_transversal {n d k : ℕ} (a : Fin n × Fin n ↪ Fin d × Fin d)
    (room : k*d < (n-k)*n) :
    ∃ (p : Fin k ↪ Fin n) (q : Fin k ↪ Fin d), ∀ i, ∃ j, (a (p i,j)).1 = q i := by
  induction k with
  | zero => exact ⟨⟨Fin.elim0,fun i ↦ i.elim0⟩,⟨Fin.elim0,fun i ↦ i.elim0⟩,fun i ↦ i.elim0⟩
  | succ k ih =>
    have small : k*d < (n-k)*n :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k))
        (lt_of_lt_of_le room (Nat.mul_le_mul_right _ (by omega)))
    obtain ⟨p,q,ok⟩ := ih small
    have ex : ∃ i ∉ Set.range p, ∃ j, (a (i,j)).1 ∉ Set.range q := by
      by_contra! h
      have bound := Set.ncard_le_ncard_of_injOn a
        (show Set.MapsTo a ((Set.range p)ᶜ ×ˢ Set.univ) (Set.range q ×ˢ Set.univ)
         from fun x hx ↦ ⟨h x.1 hx.1 x.2,Set.mem_univ _⟩) a.injective.injOn
      have total := Set.ncard_add_ncard_compl (Set.range p)
      rw [Set.ncard_range_of_injective p.injective,Nat.card_fin,Nat.card_fin] at total
      rw [Set.ncard_prod,Set.ncard_prod,Set.ncard_range_of_injective q.injective,
        Set.ncard_univ,Set.ncard_univ,Nat.card_fin,Nat.card_fin,Nat.card_fin,
        show (Set.range p)ᶜ.ncard = n-k by omega] at bound
      exact small.not_ge bound
    obtain ⟨i,hi,j,hj⟩ := ex
    have extend {X : Type} (b : Fin k ↪ X) (x : X) (hx : x ∉ Set.range b) :
        Injective (Fin.cons x (b : Fin k → X)) := by
      intro u v
      cases u using Fin.cases <;> cases v using Fin.cases
      · exact fun _ ↦ rfl
      · exact fun h ↦ (hx ⟨_,h.symm⟩).elim
      · exact fun h ↦ (hx ⟨_,h⟩).elim
      exact fun h ↦ congrArg Fin.succ (b.injective h)
    refine ⟨⟨_,extend p i hi⟩,⟨_,extend q _ hj⟩,?_⟩
    intro t
    cases t using Fin.cases with
    | zero => exact ⟨j,rfl⟩
    | succ u => exact ok u

section

variable {G U : Type} [AddCommGroup G] {s m d : ℕ}
  {H : GainGraph G U E} {M : CliqueModel (H.graph Set.univ) s}
  {R : Set E} {A : AddSubgroup G}

/-- Every retained branch meets a different branch of the original clique.
This suffices for comparison of the two distinguished blocks. -/
private def gainBalancingAtLargeCliqueModel_aux_attached (H : GainGraph G U E) (M : CliqueModel (H.graph Set.univ) s)
    (R : Set E) (A : AddSubgroup G) (m : ℕ) : Prop :=
  ∃ (φ : U → G) (C : Fin m → Set U) (p : Fin m ↪ Fin s),
    (∀ i, (C i ∩ M.branch (p i)).Nonempty) ∧
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
    (∀ i, ((geelenGerards_aux_net H φ).induce (C i)).Connected) ∧ geelenGerards_aux_links H A R φ C

omit [Fintype E] in
private theorem gainBalancingAtLargeCliqueModel_aux_attach {n : ℕ} {L : Set E} (e : Fin d → Fin d → E)
    (a : Fin d ↪ Fin s) (tail : ∀ i j, H.tail (e i j) ∈ M.branch (a i))
    (sub : L ⊆ Set.range (Function.uncurry e)) (minor : H.LabeledMinor A (n+n) L)
    (room : m*d < (n-m)*n) : gainBalancingAtLargeCliqueModel_aux_attached H M (Set.range (Function.uncurry e)) A m := by
  obtain ⟨φ,C,f,apart,conn,inc⟩ := minor
  let left (i : Fin n) := finSumFinEquiv (Sum.inl (β := Fin n) i)
  let right (j : Fin n) := finSumFinEquiv (Sum.inr (α := Fin n) j)
  have ne (i j) : left i ≠ right j := fun h ↦ nomatch finSumFinEquiv.injective h
  let g (z : Fin n × Fin n) : LabeledEdges A (n+n) := (⟨(left z.1,right z.2),ne _ _⟩,0)
  have inj : Injective g := by
    intro x y h
    have eq : (left x.1,right x.2) = (left y.1,right y.2) := congrArg (fun z ↦ z.1.val) h
    exact Prod.ext (Sum.inl.inj (finSumFinEquiv.injective (congrArg Prod.fst eq)))
      (Sum.inr.inj (finSumFinEquiv.injective (congrArg Prod.snd eq)))
  choose b eq using fun z ↦ sub (f (g z)).property
  have ib : Injective b := by
    intro x y h
    apply inj
    apply f.injective
    exact Subtype.ext ((eq x).symm.trans ((congrArg _ h).trans (eq y)))
  obtain ⟨p,q,h⟩ := gainBalancingAtLargeCliqueModel_aux_transversal ⟨b,ib⟩ room
  let r : Fin m ↪ Fin (n+n) :=
    ⟨left ∘ p,(finSumFinEquiv.injective.comp Sum.inl_injective).comp p.injective⟩
  refine ⟨φ,C ∘ r,q.trans a,?_,fun _ _ ne ↦ apart (r.injective.ne ne),
    fun _ ↦ conn _,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := h i
    refine ⟨_,(inc (g (p i,j))).1,?_⟩
    change H.tail _ ∈ M.branch (a (q i))
    rw [← eq (p i,j),← hj]
    exact tail _ _
  intro i j h a ha
  let z : LabeledEdges A (n+n) := (⟨(r i,r j),r.injective.ne h⟩,⟨a,ha⟩)
  exact ⟨f z,sub (f z).property,inc z⟩

theorem gainBalancingAtLargeCliqueModel_aux_compare [Fintype U] {J : SimpleGraph U} (P : CliqueModel J s) (N : CliqueModel J m)
    (a : Fin m ↪ Fin s) (share : ∀ i, (N.branch i ∩ P.branch (a i)).Nonempty)
    (X : Set U) (small : 2*(X.ncard+1) < m) :
    geelenGerards_aux_core P X = geelenGerards_aux_core N X := by
  suffices ∀ Z : Set U, Z.ncard ≤ 1 → ∃ i, Disjoint (N.branch i) (X ∪ Z) ∧
      Disjoint (P.branch (a i)) (X ∪ Z) by
    ext x
    constructor
    · intro hx Z few out
      obtain ⟨i,clean,clean'⟩ := this Z few
      obtain ⟨v,hv,hv'⟩ := share i
      exact ⟨i,clean,v,hv,geelenGerards_aux_regionConnected P (hx Z few out)
        ⟨a i,clean',v,hv',Signed.Joined.refl (Set.disjoint_left.mp clean' hv')⟩⟩
    intro hx Z few out
    obtain ⟨i,clean,clean'⟩ := this Z few
    obtain ⟨v,hv,hv'⟩ := share i
    exact ⟨a i,clean',v,hv',geelenGerards_aux_regionConnected N (hx Z few out)
      ⟨i,clean,v,hv,Signed.Joined.refl (Set.disjoint_left.mp clean hv)⟩⟩
  intro Z few
  let D := X ∪ Z
  have size : D.ncard ≤ X.ncard + 1 := (Set.ncard_union_le _ _).trans (Nat.add_le_add_left few _)
  obtain ⟨i,clean,clean'⟩ :
      ∃ i, Disjoint (N.branch i) D ∧ Disjoint (P.branch (a i)) D := by
    by_contra! bad
    have cover : (Set.univ : Set (Fin m)) ⊆ {i | ¬ Disjoint (N.branch i) D} ∪
        {i | ¬ Disjoint ((P.branch ∘ a) i) D} := by
      intro i _
      by_cases h : Disjoint (N.branch i) D
      · exact .inr (bad i h)
      exact .inl h
    have bound := (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Signed.touched N.branch N.disjoint D)
        (Signed.touched (P.branch ∘ a) (fun _ _ h ↦ P.disjoint (a.injective.ne h)) D)))
    rw [Set.ncard_univ,Nat.card_fin] at bound
    omega
  exact ⟨i,clean,clean'⟩

variable [Fintype G] [Fintype U]

private theorem gainBalancingAtLargeCliqueModel_aux_step {n : ℕ} (hn : 1 ≤ n) (hm : m = 32*n*Nat.card G^2)
    (attached : gainBalancingAtLargeCliqueModel_aux_attached H M R A m) :
    (∃ X : Set U, X.ncard ≤ m ∧ H.BalancedOn A (geelenGerards_aux_core M X)) ∨
      ∃ B : AddSubgroup G, A < B ∧ ∃ L ⊆ R, H.LabeledMinor B n L := by
  obtain ⟨φ,C,p,share,apart,conn,links⟩ := attached
  obtain ⟨L,sub,e,inc⟩ := geelenGerards_aux_representatives H A R φ C apart links
  have minor : H.LabeledMinor A m L := ⟨φ,C,e,apart,conn,inc⟩
  subst m
  rcases (geelenGerards G n hn).1 A U E H L minor with
    ⟨X,J,size,_,uniq,bal⟩ | ⟨B,lt,Z,inc,ok⟩
  · left
    let t := 8*n*Nat.card G^2
    have pos : 1 ≤ t := Nat.mul_pos (Nat.mul_pos (by decide) hn) (pow_pos Nat.card_pos _)
    have hs : 32*n*Nat.card G^2 = 4*t := by unfold t; ring
    change X.ncard < t at size
    obtain ⟨conn',adj⟩ := geelenGerards_aux_forget H _ _ _ _ apart conn links
    let N : CliqueModel (H.graph Set.univ) _ := ⟨C,apart,conn',adj⟩
    have eq := uniq _ (geelenGerards_aux_majority H pos hs N e (fun z ↦ ⟨(inc z).1,(inc z).2.1⟩) X size)
    rw [← eq] at bal
    obtain ⟨q,b⟩ := bal
    have inside := (gainBalancingAtLargeCliqueModel_aux_compare M N p share X (by omega)).le
    exact ⟨X,by omega,q,fun v ht hh ↦ b v (inside ht) (inside hh)⟩
  exact .inr ⟨B,lt,Z,inc.trans sub,ok⟩

/-- Iterate Theorem 7.6(a). The number of original tail branches is bounded
by a fixed multiple of the current order. Each subgroup increase costs only
a constant factor in this order. -/
private theorem gainBalancingAtLargeCliqueModel_aux_iterate (G : Type) [AddCommGroup G] [Fintype G] (b : ℕ) (hb : 1 ≤ b)
    (r c : ℕ) : ∃ m ≥ b, ∀ {U E : Type} [Fintype U] [Fintype E] {s d : ℕ}
      (H : GainGraph G U E) (M : CliqueModel (H.graph Set.univ) s)
      (e : Fin d → Fin d → E) (a : Fin d ↪ Fin s) (A : AddSubgroup G),
      (∀ i j, H.tail (e i j) ∈ M.branch (a i)) → d ≤ c*m →
      Nat.card G ≤ (A : Set G).ncard + r →
      gainBalancingAtLargeCliqueModel_aux_attached H M (Set.range (Function.uncurry e)) A m →
      ∃ (B : AddSubgroup G) (X : Set U) (l : ℕ), b ≤ l ∧ X.ncard ≤ m ∧
        H.BalancedOn B (geelenGerards_aux_core M X) ∧ gainBalancingAtLargeCliqueModel_aux_attached H M (Set.range (Function.uncurry e)) B l := by
  induction r generalizing c with
  | zero =>
    refine ⟨b,le_rfl,?_⟩
    intro U E _ _ s d H M e a A _ _ large attached
    have eq : (A : Set G) = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rwa [Set.ncard_univ,← Nat.add_zero (A : Set G).ncard]
    refine ⟨A,∅,b,le_rfl,by simp,⟨0,fun z _ _ _ ↦ ?_⟩,attached⟩
    exact show H.shift 0 z ∈ (A : Set G) from eq.symm ▸ Set.mem_univ _
  | succ r ih =>
    let w := 64 * Nat.card G ^ 2
    let q := c*w
    obtain ⟨t,bt,recur⟩ := ih (q*(q+2))
    let n := (q+1)*t+1
    let m := w*n
    have hw : 1 ≤ w := Nat.mul_pos (by decide) (pow_pos Nat.card_pos _)
    have tn : t ≤ n := by unfold n; rw [Nat.add_mul,one_mul]; omega
    have nm : n ≤ m := Nat.le_mul_of_pos_left n hw
    refine ⟨m,bt.trans (tn.trans nm),?_⟩
    intro U E _ _ s d H M e a A tail small large attached
    have eq : m = 32*(n+n)*Nat.card G^2 := by unfold m w; ring
    rcases gainBalancingAtLargeCliqueModel_aux_step (n := n+n) (by omega) eq attached with
      ⟨X,size,ok⟩ | ⟨B,lt,L,sub,minor⟩
    · exact ⟨A,X,m,bt.trans (tn.trans nm),size,ok,attached⟩
    have bound : d ≤ q*n := by rwa [show q*n = c*m by unfold m q; ring]
    have room : t*d < (n-t)*n := by
      have slack : t*q < n-t := by unfold n; rw [Nat.add_mul,one_mul,mul_comm q]; omega
      exact (Nat.mul_le_mul_left t bound).trans_lt
        ((Nat.mul_assoc t q n).symm.le.trans_lt (Nat.mul_lt_mul_of_pos_right slack (by omega)))
    have cost : d ≤ q*(q+2)*t := by
      rw [Nat.mul_assoc]
      exact bound.trans (Nat.mul_le_mul_left _ (by unfold n; rw [Nat.add_mul,Nat.add_mul]; omega))
    have more := Set.ncard_lt_ncard (show (A : Set G) ⊂ (B : Set G) from lt)
    obtain ⟨D,X,l,bl,size,bal,keep⟩ :=
      recur H M e a B tail cost (by omega) (gainBalancingAtLargeCliqueModel_aux_attach e a tail sub minor room)
    exact ⟨D,X,l,bl,size.trans (tn.trans nm),bal,keep⟩

private def gainBalancingAtLargeCliqueModel_aux_distinct (H : GainGraph G U E) (R : Set E) : Prop :=
  ∀ e ∈ R, ∀ z ∈ R, H.tail e ≠ H.head z ∧
    (H.tail e = H.tail z → H.head e = H.head z → e = z)

/-- The labeled-clique claim of Appendix C.6. Start with the two sides of
the constant rectangle in the proof of Theorem 7.6(b). -/
private theorem gainBalancingAtLargeCliqueModel_aux_labeled (G : Type) [AddCommGroup G] [Fintype G] (b : ℕ) (hb : 1 ≤ b) :
    ∃ m N : ℕ, ∀ {U E : Type} [Fintype U] [Fintype E] {s : ℕ}
      (H : GainGraph G U E) (M : CliqueModel (H.graph Set.univ) s), N ≤ s →
      ∃ (B : AddSubgroup G) (X : Set U) (l : ℕ) (R : Set E), b ≤ l ∧ X.ncard ≤ m ∧
        H.BalancedOn B (geelenGerards_aux_core M X) ∧ gainBalancingAtLargeCliqueModel_aux_distinct H R ∧ gainBalancingAtLargeCliqueModel_aux_attached H M R B l := by
  obtain ⟨m,hm,run⟩ := gainBalancingAtLargeCliqueModel_aux_iterate G b hb (Nat.card G) 8
  let n := 4*m
  obtain ⟨N,rect⟩ := geelenGerards_aux_rectangles G (n+n)
  refine ⟨m,N,?_⟩
  intro U E _ _ s H M hs
  let i : Fin N ↪ Fin s := ⟨Fin.castLE hs,Fin.castLE_injective hs⟩
  let P : CliqueModel (H.graph Set.univ) N := ⟨M.branch ∘ i,
    fun _ _ h ↦ M.disjoint (i.injective.ne h),fun _ ↦ M.connected _,
    fun _ _ h ↦ M.adjacent (i.injective.ne h)⟩
  obtain ⟨φ,conn⟩ := geelenGerards_aux_shift H P
  obtain ⟨g,a,z,e,ok⟩ := rect H P φ
  obtain ⟨L,minor,sub⟩ := geelenGerards_aux_join H P φ conn g a z e ok
  have room : m*(n+n) < (n-m)*n := by
    rw [show n-m = 3*m by unfold n; omega,show m*(n+n) = (2*m)*n by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold n; omega)
  have tail : ∀ u v, H.tail (e u v) ∈ M.branch ((a.trans i) u) :=
    fun u v ↦ (ok.2 u v).1
  obtain ⟨B,X,l,bl,size,bal,keep⟩ := run H M e (a.trans i) ⊥ tail
    (by unfold n; omega) (by omega) (gainBalancingAtLargeCliqueModel_aux_attach e (a.trans i) tail sub minor room)
  refine ⟨B,X,l,Set.range (Function.uncurry e),bl,size,bal,?_,keep⟩
  rintro _ ⟨⟨u,v⟩,rfl⟩ _ ⟨⟨w,y⟩,rfl⟩
  change H.tail (e u v) ≠ H.head (e w y) ∧
    (H.tail (e u v) = H.tail (e w y) → H.head (e u v) = H.head (e w y) → e u v = e w y)
  obtain ⟨ht,hd,_⟩ := ok.2 u v
  obtain ⟨ht',hd',_⟩ := ok.2 w y
  refine ⟨fun eq ↦ Set.disjoint_left.mp (P.disjoint (ok.1 u y)) ht (eq.symm ▸ hd'),?_⟩
  intro h k
  have uw : u = w := by_contra fun ne ↦
    Set.disjoint_left.mp (P.disjoint (a.injective.ne ne)) ht (h.symm ▸ ht')
  have vy : v = y := by_contra fun ne ↦
    Set.disjoint_left.mp (P.disjoint (z.injective.ne ne)) hd (k.symm ▸ hd')
  rw [uw,vy]

end

section

variable {I C D : Type} {W : C → Type}

/-- The successful tests for one scalar each use a disjoint set of cells.
One changed cell can therefore spoil at most one test. -/
private theorem gainBalancingAtLargeCliqueModel_aux_loss [Fintype I] (S : I → Set C)
    (apart : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (test : I → (∀ c, W c) → Prop)
    (locality : ∀ i x y, (∀ c ∈ S i, x c = y c) → test i x → test i y)
    {x y : ∀ c, W c} {c : C} (same : ∀ d, d ≠ c → y d = x d) :
    {i | test i x}.ncard ≤ {i | test i y}.ncard + 1 := by
  let T := {i | c ∈ S i}
  have single : T.Subsingleton := by
    intro i hi j hj
    exact by_contra fun ne ↦ Set.disjoint_left.mp (apart ne) hi hj
  have sub : {i | test i x} ⊆ {i | test i y} ∪ T := by
    intro i h
    by_cases hit : c ∈ S i
    · exact .inr hit
    exact .inl (locality i x y (fun d hd ↦ (same d (fun e ↦ hit (e ▸ hd))).symm) h)
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_le_one_iff_subsingleton.mpr single) _))

/-- A finite version of the simultaneous choice in Appendix C.6. Keep
twice the requested number of successful tests for the earlier scalars
before assigning the cells for the last one. -/
private theorem gainBalancingAtLargeCliqueModel_aux_simultaneous [Fintype I] (S : D → I → Set C)
    (apart : ∀ a, Pairwise fun i j ↦ Disjoint (S a i) (S a j))
    (test : D → I → (∀ c, W c) → Prop)
    (locality : ∀ a i x y, (∀ c ∈ S a i, x c = y c) → test a i x → test a i y)
    (force : ∀ a i x, ¬ test a i x →
      ∃ c ∈ S a i, ∃ y, (∀ d, d ≠ c → y d = x d) ∧ test a i y)
    (x₀ : ∀ c, W c) (L : Finset D) (k : ℕ) (large : 2^L.card * k ≤ Fintype.card I) :
    ∃ x, ∀ a ∈ L, k ≤ {i | test a i x}.ncard := by
  induction L using Finset.induction_on generalizing k with
  | empty => exact ⟨x₀,by simp⟩
  | @insert a L fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,pow_succ,Nat.mul_assoc] at large
    have room := (Nat.le_mul_of_pos_left _ (show 0 < 2^L.card by positivity)).trans large
    obtain ⟨x,ok⟩ := ih (2*k) large
    have repair (j : ℕ) (hj : j ≤ k) :
        ∃ y, j ≤ {i | test a i y}.ncard ∧ ∀ b ∈ L, 2*k ≤ {i | test b i y}.ncard + j := by
      induction j with
      | zero => exact ⟨x,Nat.zero_le _,ok⟩
      | succ j rec =>
        obtain ⟨v,hv,old⟩ := rec (by omega)
        by_cases enough : j+1 ≤ {i | test a i v}.ncard
        · exact ⟨v,enough,fun b hb ↦ (old b hb).trans (by omega)⟩
        obtain ⟨i,miss⟩ : ∃ i, ¬ test a i v := by
          by_contra! full
          rw [show {i | test a i v} = Set.univ from Set.eq_univ_of_forall full,
            Set.ncard_univ,Nat.card_eq_fintype_card] at enough
          omega
        obtain ⟨c,hc,w,same,good⟩ := force a i v miss
        have inc : {i | test a i v} ⊂ {i | test a i w} := by
          refine ⟨?_,fun h ↦ miss (h good)⟩
          intro t ht
          have ne : i ≠ t := fun e ↦ miss (e.symm ▸ ht)
          exact locality a t v w (fun d hd ↦ (same d (fun e ↦
            Set.disjoint_left.mp (apart a ne) hc (e ▸ hd))).symm) ht
        refine ⟨w,hv.trans_lt (Set.ncard_lt_ncard inc),?_⟩
        intro b hb
        have lose := gainBalancingAtLargeCliqueModel_aux_loss (S b) (apart b) (test b) (locality b) same
        have prev := old b hb
        omega
    obtain ⟨y,good,rest⟩ := repair k le_rfl
    refine ⟨y,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|h
    · exact good
    have := rest b h
    omega

end

section

variable {U D : Type} {s m : ℕ}

/-- A scalar obstruction with a single prescribed gain per ordered pair.
The underlying graph may have parallel edges. -/
private def gainBalancingAtLargeCliqueModel_aux_odd (H : GainGraph 𝔽₂ U D) (S : Set U) :=
  ∃ f : U → U → 𝔽₂, ¬ ∃ p : U → 𝔽₂, ∀ e : D, H.tail e ∈ S → H.head e ∈ S →
    H.η e = f (H.tail e) (H.head e) → H.shift p e = 0

private theorem gainBalancingAtLargeCliqueModel_aux_along (H : GainGraph 𝔽₂ U D) (φ p : U → 𝔽₂) (L : Set U)
    (conn : Signed.Connected (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) L)
    (zero : ∀ e, H.tail e ∈ L → H.head e ∈ L → H.shift φ e = 0 → H.shift p e = 0)
    {u v : U} (hu : u ∈ L) (hv : v ∈ L) : p v - φ v = p u - φ u := by
  have agree (e) (ht : H.tail e ∈ L) (hh : H.head e ∈ L) (a : H.shift φ e = 0) :
      p (H.head e) - φ (H.head e) = p (H.tail e) - φ (H.tail e) := by
    have b := zero e ht hh a
    rw [GainGraph.shift,sub_eq_zero] at a b
    rw [← a,← b]
    abel
  obtain ⟨a,S,inside,path⟩ := conn u hu v hv
  apply geelenGerards_aux_Paths.follow path inside (L := {x | p x - φ x = p u - φ u}) rfl
  intro x y b hx hy edge prev
  change p y - φ y = _
  refine Eq.trans ?_ prev
  rcases edge.2 with ⟨e,h,rfl,rfl⟩|⟨e,h,rfl,rfl⟩
  · exact agree e hx hy h
  exact (agree e hy hx h).symm

private theorem gainBalancingAtLargeCliqueModel_aux_cycle (H : GainGraph 𝔽₂ U D) (φ : U → 𝔽₂)
    {L R : Set U} (dis : Disjoint L R)
    (left : Signed.Connected (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) L)
    (right : Signed.Connected (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) R)
    (e z : D) (et : H.tail e ∈ L) (eh : H.head e ∈ R) (ez : H.shift φ e = 0)
    (zt : H.tail z ∈ L) (zh : H.head z ∈ R) (zo : H.shift φ z = 1)
    (diff : H.tail e = H.tail z → H.head e = H.head z → e = z) :
    gainBalancingAtLargeCliqueModel_aux_odd H (L ∪ R) := by
  let b (x y : U) : 𝔽₂ := if x = H.tail z ∧ y = H.head z then 1 else 0
  refine ⟨fun x y ↦ b x y - φ y + φ x,?_⟩
  rintro ⟨p,ok⟩
  have clear (a : D) (ht : H.tail a ∈ L ∪ R) (hh : H.head a ∈ L ∪ R)
      (ha : H.shift φ a = b (H.tail a) (H.head a)) : H.shift p a = 0 := by
    apply ok a ht hh
    change H.η a = b (H.tail a) (H.head a) - φ (H.head a) + φ (H.tail a)
    rw [← ha,GainGraph.shift]
    abel
  have l := gainBalancingAtLargeCliqueModel_aux_along H φ p L left (fun a ht hh h ↦ clear a (.inl ht) (.inl hh)
    (h.trans (ite_eq_right (fun he : H.tail a = H.tail z ∧ H.head a = H.head z ↦ Set.disjoint_left.mp dis
      ((show H.head a = H.head z from he.2) ▸ hh) zh)).symm)) et zt
  have r := gainBalancingAtLargeCliqueModel_aux_along H φ p R right (fun a ht hh h ↦ clear a (.inr ht) (.inr hh)
    (h.trans (ite_eq_right (fun he : H.tail a = H.tail z ∧ H.head a = H.head z ↦ Set.disjoint_left.mp dis zt
      ((show H.tail a = H.tail z from he.1) ▸ ht))).symm)) eh zh
  have one := clear z (.inl zt) (.inr zh) (by simpa [b] using zo)
  have ne : ¬ (H.tail e = H.tail z ∧ H.head e = H.head z) := by
    intro h
    rw [diff h.1 h.2,zo] at ez
    exact one_ne_zero ez
  have zero := clear e (.inl et) (.inr eh) (ez.trans (ite_eq_right ne).symm)
  have val (a : D) : H.shift p a = H.shift φ a + (p (H.head a) - φ (H.head a)) -
      (p (H.tail a) - φ (H.tail a)) := by unfold GainGraph.shift; abel
  rw [val,l,r,zo,add_sub_assoc] at one
  rw [val,ez,zero_add] at zero
  rw [zero,add_zero] at one
  exact one_ne_zero one

/-- Opposite representatives on matched branch pairs yield disjoint scalar
obstructions. Retain only the parts common to every surviving block. -/
private theorem gainBalancingAtLargeCliqueModel_aux_obstacles [Fintype U] (H : GainGraph 𝔽₂ U D)
    (M : CliqueModel (H.graph Set.univ) s) {R : Set D}
    (diff : gainBalancingAtLargeCliqueModel_aux_distinct H R) (attached : gainBalancingAtLargeCliqueModel_aux_attached H M R ⊤ m)
    (n k : ℕ) (enough : n+n ≤ m) (size : 2*(k+1) < m) :
    ∃ (B S : Fin n → Set U), (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
      ∀ i, S i ⊆ B i ∧ gainBalancingAtLargeCliqueModel_aux_odd H (S i) ∧
        ∀ X : Set U, X.ncard ≤ k → Disjoint (B i) X → S i ⊆ geelenGerards_aux_core M X := by
  obtain ⟨φ,C,p,share,apart,conn,links⟩ := attached
  obtain ⟨conn',adj⟩ := geelenGerards_aux_forget H _ _ _ _ apart conn links
  let N : CliqueModel (H.graph Set.univ) m := ⟨C,apart,conn',adj⟩
  let r : Fin n ⊕ Fin n ↪ Fin m := finSumFinEquiv.toEmbedding.trans
    ⟨Fin.castLE enough,Fin.castLE_injective enough⟩
  let a (i) := r (.inl i)
  let z (i) := r (.inr i)
  let B (i) := C (a i) ∪ C (z i)
  let L (i) := {v | ∀ X : Set U, X.ncard ≤ k → Disjoint (B i) X → v ∈ geelenGerards_aux_core M X}
  let S (i) := (C (a i) ∩ L i) ∪ (C (z i) ∩ L i)
  refine ⟨B,S,?_,?_⟩
  · intro i j ne
    exact Disjoint.union_left (Disjoint.union_right
      (apart (r.injective.ne (Sum.inl_injective.ne ne))) (apart (r.injective.ne (by simp))))
      (Disjoint.union_right (apart (r.injective.ne (by simp)))
        (apart (r.injective.ne (Sum.inr_injective.ne ne))))
  intro i
  refine ⟨Set.union_subset_union Set.inter_subset_left Set.inter_subset_left,?_,?_⟩
  case refine_2 =>
    intro X small free v hv
    exact (show v ∈ L i from hv.elim And.right And.right) X small free
  have ne : a i ≠ z i := r.injective.ne (by simp)
  have meet (e) (ht : H.tail e ∈ C (a i)) (hh : H.head e ∈ C (z i)) :
      H.tail e ∈ L i ∧ H.head e ∈ L i := by
    have edge : (H.graph Set.univ).Adj (H.tail e) (H.head e) :=
      ⟨fun h ↦ Set.disjoint_left.mp (apart ne) ht (h.symm ▸ hh),.inl ⟨e,Set.mem_univ _,rfl,rfl⟩⟩
    constructor <;> intro X small free <;> rw [gainBalancingAtLargeCliqueModel_aux_compare M N p share X (by omega)]
    · exact geelenGerards_aux_inCore N (free.mono_left Set.subset_union_left)
        (free.mono_left Set.subset_union_right) ne ht hh edge
    exact geelenGerards_aux_inCore N (free.mono_left Set.subset_union_right)
      (free.mono_left Set.subset_union_left) ne.symm hh ht edge.symm
  have connected (j) (sub : C j ⊆ B i) :
      Signed.Connected (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) (C j ∩ L i) := by
    rintro u ⟨hu,lu⟩ v ⟨hv,lv⟩
    obtain ⟨b,T,inside,h⟩ := ((geelenGerards_aux_conn _).mp (conn j)).2 u hu v hv
    refine ⟨b,T,Set.subset_inter inside ?_,h⟩
    intro w hw X cost free
    exact geelenGerards_aux_closed M _ (lu X cost free) _ (lv X cost free) b T
      (h.sub (fun _ _ _ e ↦ geelenGerards_aux_sub H e))
      (fun _ t ↦ Set.disjoint_left.mp free (sub (inside t))) hw
  obtain ⟨e,he,et,eh,ez⟩ := links _ _ ne 0 (by simp)
  obtain ⟨f,hf,ft,fh,fo⟩ := links _ _ ne 1 (by simp)
  exact gainBalancingAtLargeCliqueModel_aux_cycle H φ ((apart ne).mono Set.inter_subset_left Set.inter_subset_left)
    (connected _ Set.subset_union_left) (connected _ Set.subset_union_right)
    e f ⟨et,(meet e et eh).1⟩ ⟨eh,(meet e et eh).2⟩ ez
    ⟨ft,(meet f ft fh).1⟩ ⟨fh,(meet f ft fh).2⟩ fo (diff e he f hf).2

end

section

variable {G U D C : Type} [AddCommGroup G] [Module 𝔽₂ G] {W' : C → Type}

/-- A choice at a cell specifies the labels of all its incident arms.
Every arm of the cell has the same tail. A link is a single arm. -/
structure gainBalancingAtLargeCliqueModel_aux_Choices (G U D : Type) {C : Type} (W : C → Type) where
  cell : D → C
  source : C → U
  target : D → U
  different : ∀ e, source (cell e) ≠ target e
  gain : ∀ e : D, W (cell e) → G
  start : ∀ c, W c

namespace gainBalancingAtLargeCliqueModel_aux_Choices

variable (F : gainBalancingAtLargeCliqueModel_aux_Choices G U D W') (α : G →ₗ[𝔽₂] 𝔽₂)

def net (x : ∀ c, W' c) : GainGraph G U D :=
  ⟨F.source ∘ F.cell,F.target,fun e ↦ F.gain e (x (F.cell e))⟩

def scalar (x : ∀ c, W' c) (e : D) : 𝔽₂ := α (F.gain e (x (F.cell e)))

def diff (p : U → 𝔽₂) (e : D) := p (F.source (F.cell e)) - p (F.target e)

/-- A doubled arm is a single-bit difference of two choices, up to a shift
at the cell vertex. -/
def Free (e : D) : Prop :=
  ∃ (x y : ∀ c, W' c) (p : U → 𝔽₂), (∀ i, i ≠ F.cell e → x i = y i) ∧
    ∀ z, (if z = e then (1 : 𝔽₂) else 0) = F.scalar α x z - F.scalar α y z + F.diff p z

abbrev Edges := {p : D × 𝔽₂ // p.2 = F.scalar α F.start p.1 ∨ F.Free α p.1}

def expanded : GainGraph 𝔽₂ U (F.Edges α) :=
  ⟨fun e ↦ F.source (F.cell e.val.1),fun e ↦ F.target e.val.1,fun e ↦ e.val.2⟩

private theorem underlying :
    (F.expanded α).graph Set.univ = (F.net F.start).graph Set.univ := by
  have eq (x y : U) : (∃ e ∈ (Set.univ : Set (F.Edges α)), (F.expanded α).tail e = x ∧
      (F.expanded α).head e = y) ↔ ∃ e ∈ (Set.univ : Set D), (F.net F.start).tail e = x ∧
        (F.net F.start).head e = y := by
    constructor
    · rintro ⟨e,_,h,k⟩
      exact ⟨e.val.1,Set.mem_univ _,h,k⟩
    rintro ⟨e,_,h,k⟩
    exact ⟨⟨(e,F.scalar α F.start e),.inl rfl⟩,Set.mem_univ _,h,k⟩
  unfold GainGraph.graph
  exact congrArg SimpleGraph.fromRel (funext fun x ↦ funext fun y ↦ propext (eq x y))

private def Flat (S : Set U) (x : ∀ c, W' c) : Prop :=
  ∃ p, ∀ e, F.source (F.cell e) ∈ S → F.target e ∈ S → F.scalar α x e = F.diff p e

private theorem toggle {S : Set U} {x : ∀ c, W' c}
    (all : ∀ c, F.source c ∈ S → ∀ y : ∀ c, W' c, (∀ i, i ≠ c → y i = x i) → F.Flat α S y)
    (e : D) (he : F.Free α e) (ht : F.source (F.cell e) ∈ S) :
    ∃ p, ∀ z, F.source (F.cell z) ∈ S → F.target z ∈ S →
      (if z = e then (1 : 𝔽₂) else 0) = F.diff p z := by
  obtain ⟨u,v,r,agree,val⟩ := he
  let a := update x (F.cell e) (u (F.cell e))
  let b := update x (F.cell e) (v (F.cell e))
  obtain ⟨p,hp⟩ := all (F.cell e) ht a (fun _ ne ↦ update_of_ne ne _ _)
  obtain ⟨q,hq⟩ := all (F.cell e) ht b (fun _ ne ↦ update_of_ne ne _ _)
  refine ⟨p-q+r,?_⟩
  intro z hz hw
  have pair : F.scalar α u z - F.scalar α v z = F.scalar α a z - F.scalar α b z := by
    unfold scalar
    by_cases eq : F.cell z = F.cell e
    · have l : a (F.cell z) = u (F.cell z) := by rw [eq]; exact update_self ..
      have k : b (F.cell z) = v (F.cell z) := by rw [eq]; exact update_self ..
      rw [l,k]
    simp only [a,b,update_of_ne eq,agree _ eq,sub_self]
  rw [val,pair,hp z hz hw,hq z hz hw]
  simp only [diff,Pi.add_apply,Pi.sub_apply]
  abel

private theorem force [Fintype D] (S : Set U) (odd : gainBalancingAtLargeCliqueModel_aux_odd (F.expanded α) S)
    (x : ∀ c, W' c) (base : F.Flat α S x) :
    ∃ c ∈ F.source ⁻¹' S, ∃ y : ∀ c, W' c, (∀ i, i ≠ c → y i = x i) ∧ ¬ F.Flat α S y := by
  by_contra! all
  obtain ⟨f,bad⟩ := odd
  let a (e : D) := f (F.source (F.cell e)) (F.target e)
  have start : F.Flat α S F.start := by
    obtain ⟨p,hp⟩ := base
    have ex (c : C) : ∃ q : U → 𝔽₂, ∀ z, F.source (F.cell z) ∈ S → F.target z ∈ S →
        F.diff q z = if F.cell z = c then F.scalar α F.start z - F.scalar α x z else 0 := by
      by_cases inS : F.source c ∈ S
      · let y := update x c (F.start c)
        obtain ⟨r,hr⟩ := all c inS y (fun _ ne ↦ update_of_ne ne _ _)
        refine ⟨r-p,?_⟩
        intro z hz ht
        rw [show F.diff (r-p) z = F.diff r z - F.diff p z by simp only [diff,Pi.sub_apply]; abel,
          ← hp z hz ht,← hr z hz ht]
        by_cases h : F.cell z = c
        · have l : y (F.cell z) = F.start (F.cell z) := by rw [h]; exact update_self ..
          rw [ite_eq_left h,scalar,scalar,scalar,l]
        simp only [ite_eq_right h,scalar,y,update_of_ne h,sub_self]
      refine ⟨0,?_⟩
      intro z hz _
      rw [ite_eq_right (show F.cell z ≠ c from fun e ↦ inS (e ▸ hz))]
      simp [diff]
    choose q hq using ex
    let L := Finset.univ.image F.cell
    refine ⟨p + ∑ c ∈ L, q c,?_⟩
    intro z hz ht
    have mem : F.cell z ∈ L := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
    rw [show F.diff (p + ∑ c ∈ L, q c) z = F.diff p z + ∑ c ∈ L, F.diff (q c) z by
      simp only [diff,Pi.add_apply,Finset.sum_apply,Finset.sum_sub_distrib]; abel,
      ← hp z hz ht]
    simp only [fun c ↦ hq c z hz ht,Finset.sum_ite_eq,mem,ite_true]
    abel
  obtain ⟨p,hp⟩ := start
  let L := Finset.univ.filter fun e ↦ F.source (F.cell e) ∈ S ∧ F.Free α e ∧
    a e ≠ F.scalar α F.start e
  have add (e : D) (he : e ∈ L) :=
    F.toggle α (x := x) all e (Finset.mem_filter.mp he).2.2.1 (Finset.mem_filter.mp he).2.1
  choose! q hq using add
  apply bad
  refine ⟨p + ∑ e ∈ L, q e,?_⟩
  rintro ⟨⟨e,b⟩,he⟩ ht hw hb
  change F.source (F.cell e) ∈ S at ht
  change F.target e ∈ S at hw
  change b = a e at hb
  change b = F.scalar α F.start e ∨ F.Free α e at he
  let r := p + ∑ e ∈ L, q e
  suffices b = F.diff r e by
    change b + r (F.target e) - r (F.source (F.cell e)) = 0
    rw [this,diff,sub_add_cancel,sub_self]
  have sum : (∑ z ∈ L, F.diff (q z) e) = if e ∈ L then (1 : 𝔽₂) else 0 := by
    rw [← Finset.sum_ite_eq L e (fun _ ↦ (1 : 𝔽₂))]
    exact Finset.sum_congr rfl fun z hz ↦ (hq z hz e ht hw).symm
  rw [show F.diff r e = F.diff p e + ∑ z ∈ L, F.diff (q z) e by
    simp only [r,diff,Pi.add_apply,Finset.sum_apply,Finset.sum_sub_distrib]; abel,
    ← hp _ ht hw,sum]
  by_cases eq : b = F.scalar α F.start e
  · simp [L,← hb,eq]
  have mem : e ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,ht,he.resolve_left eq,hb ▸ eq⟩
  rw [ite_eq_left mem]
  exact (by decide : ∀ u v : 𝔽₂, u ≠ v → u = v + 1) _ _ eq

variable [Fintype U] [Fintype D] {s : ℕ}

private theorem scalarTests (H : GainGraph 𝔽₂ U D) (J : SimpleGraph U)
    (eq : H.graph Set.univ = J) (M : CliqueModel J s) (n k : ℕ)
    {m N : ℕ}
    (label : ∀ {U D : Type} [Fintype U] [Fintype D] {s : ℕ}
      (H : GainGraph 𝔽₂ U D) (M : CliqueModel (H.graph Set.univ) s), N ≤ s →
      ∃ (B : AddSubgroup 𝔽₂) (X : Set U) (l : ℕ) (R : Set D), n+n+2*(k+1)+1 ≤ l ∧
        X.ncard ≤ m ∧ H.BalancedOn B (geelenGerards_aux_core M X) ∧ gainBalancingAtLargeCliqueModel_aux_distinct H R ∧ gainBalancingAtLargeCliqueModel_aux_attached H M R B l)
    (large : N ≤ s) (resist : ¬∃ X : Set U, X.ncard ≤ m ∧ H.BalancedOn ⊥ (geelenGerards_aux_core M X)) :
    ∃ (B S : Fin n → Set U), (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
      ∀ i, S i ⊆ B i ∧ gainBalancingAtLargeCliqueModel_aux_odd H (S i) ∧
        ∀ X : Set U, X.ncard ≤ k → Disjoint (B i) X → S i ⊆ geelenGerards_aux_core M X := by
  subst J
  obtain ⟨A,X,l,R,big,cost,bal,dist,att⟩ := label H M large
  have ne : A ≠ ⊥ := fun h ↦ resist ⟨X,cost,h ▸ bal⟩
  have top : A = ⊤ := by
    have one : (1 : 𝔽₂) ∈ A := by
      by_contra miss
      apply ne
      apply le_bot_iff.mp
      intro a ha
      rcases (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) a with rfl|rfl
      · exact AddSubgroup.zero_mem _
      exact (miss ha).elim
    apply top_unique
    intro a _
    rcases (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) a with rfl|rfl
    · exact A.zero_mem
    exact one
  rw [top] at att
  exact gainBalancingAtLargeCliqueModel_aux_obstacles H M dist att n k (by omega) (by omega)

private theorem chooseAll (G : Type) [AddCommGroup G] [Module 𝔽₂ G] [Fintype G] (k : ℕ) :
    ∃ m N : ℕ, ∀ {U D C : Type} [Fintype U] [Fintype D] {W : C → Type} {s : ℕ}
      (F : gainBalancingAtLargeCliqueModel_aux_Choices G U D W) (M : CliqueModel ((F.net F.start).graph Set.univ) s), N ≤ s →
      ∃ x : ∀ c, W c, ∀ α : G →ₗ[𝔽₂] 𝔽₂, ∀ X : Set U, X.ncard ≤ k →
        F.Flat α (geelenGerards_aux_core M X) x →
          ∃ Y : Set U, Y.ncard ≤ m ∧ (F.expanded α).BalancedOn ⊥ (geelenGerards_aux_core M Y) := by
  let T := G →ₗ[𝔽₂] 𝔽₂
  let : Fintype T := Fintype.ofInjective (fun a : T ↦ (a : G → 𝔽₂))
    (fun _ _ h ↦ LinearMap.ext fun z ↦ congrFun h z)
  let n := 2^(Fintype.card T) * (k+1)
  obtain ⟨m,N,label⟩ := gainBalancingAtLargeCliqueModel_aux_labeled 𝔽₂ (n+n+2*(k+1)+1) (by omega)
  refine ⟨m,N,?_⟩
  intro U D C _ _ W s F M large
  let weak (a : T) := ∃ Y : Set U, Y.ncard ≤ m ∧ (F.expanded a).BalancedOn ⊥ (geelenGerards_aux_core M Y)
  let I := {a : T // ¬ weak a}
  have tests (a : I) := scalarTests (F.expanded a.val) _ (F.underlying a.val)
    M n k label large a.property
  choose B S sep ok using tests
  let active (a : I) (i : Fin n) := F.source ⁻¹' S a i
  have dis (a : I) : Pairwise fun i j ↦ Disjoint (active a i) (active a j) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun c h g ↦
      Set.disjoint_left.mp (sep a ne) ((ok a i).1 (show F.source c ∈ S a i from h)) ((ok a j).1 g)
  let test (a : I) (i : Fin n) (x : ∀ c, W c) := ¬ F.Flat a.val (S a i) x
  have loc (a i) (x y : ∀ c, W c) (same : ∀ c ∈ active a i, x c = y c) : test a i x → test a i y := by
    rintro miss ⟨p,h⟩
    apply miss
    refine ⟨p,?_⟩
    intro e ht hh
    rw [scalar,same _ ht]
    exact h _ ht hh
  have changeOne (a i x) (bad : ¬ test a i x) :=
    F.force a.val _ (ok a i).2.1 x (not_not.mp bad)
  have room : 2^(Finset.univ : Finset I).card * (k+1) ≤ Fintype.card (Fin n) := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Fintype.card_le_of_injective (Subtype.val : I → T) Subtype.val_injective))
  obtain ⟨x,many⟩ := gainBalancingAtLargeCliqueModel_aux_simultaneous active dis test loc changeOne F.start Finset.univ (k+1) room
  refine ⟨x,?_⟩
  intro a X cost balanced
  by_contra bad
  let i : I := ⟨a,bad⟩
  have sub : {j | test i j x} ⊆ {j | ¬ Disjoint (B i j) X} := by
    intro j h free
    obtain ⟨p,hp⟩ := balanced
    have inside := (ok i j).2.2 X cost free
    exact h ⟨p,fun e ht hh ↦ hp e (inside ht) (inside hh)⟩
  have bound := ((many i (Finset.mem_univ _)).trans (Set.ncard_le_ncard sub)).trans
    ((Signed.touched _ (sep i) X).trans cost)
  omega

theorem uniform (G : Type) [AddCommGroup G] [Module 𝔽₂ G] [Fintype G]
    (b : ℕ) (hb : 1 ≤ b) :
    ∃ m N : ℕ, ∀ {U D C : Type} [Fintype U] [Fintype D] {W : C → Type} {s : ℕ}
      (F : gainBalancingAtLargeCliqueModel_aux_Choices G U D W) (M : CliqueModel ((F.net F.start).graph Set.univ) s), N ≤ s →
      ∃ (x : ∀ c, W c) (B : Submodule 𝔽₂ G) (R : Set D),
        (F.net x).LabeledMinor B.toAddSubgroup b R ∧
        ∀ α : G →ₗ[𝔽₂] 𝔽₂, B ≤ LinearMap.ker α →
          ∃ Y : Set U, Y.ncard ≤ m ∧ (F.expanded α).BalancedOn ⊥ (geelenGerards_aux_core M Y) := by
  obtain ⟨k,L,label⟩ := gainBalancingAtLargeCliqueModel_aux_labeled G b hb
  obtain ⟨m,N,choose⟩ := chooseAll G k
  refine ⟨m,max L N,?_⟩
  intro U D C _ _ W s F M large
  obtain ⟨x,keep⟩ := choose F M ((le_max_right _ _).trans large)
  obtain ⟨A,X,l,R,bl,small,⟨q,bal⟩,_,φ,Z,_,_,apart,conn,link⟩ :=
    label (F.net x) M ((le_max_left _ _).trans large)
  let i : Fin b ↪ Fin l := ⟨Fin.castLE bl,Fin.castLE_injective bl⟩
  obtain ⟨R',_,minor⟩ := geelenGerards_aux_realize (F.net x) A R φ (Z ∘ i)
    (fun _ _ ne ↦ apart (i.injective.ne ne)) (fun j ↦ conn (i j))
    (fun _ _ ne ↦ link _ _ (i.injective.ne ne))
  let B := AddSubgroup.toZModSubmodule 2 A
  refine ⟨x,B,R',minor,?_⟩
  intro α van
  apply keep α X small
  refine ⟨α ∘ q,?_⟩
  intro e ht hh
  have zero := LinearMap.mem_ker.mp (van (show (F.net x).shift q e ∈ B from
    bal e ht hh (F.different e)))
  rw [GainGraph.shift,map_sub,map_add,sub_eq_zero] at zero
  exact eq_sub_iff_add_eq.mpr zero

end gainBalancingAtLargeCliqueModel_aux_Choices
end
end
end GroupOptimization.DeltaModularIP
end
