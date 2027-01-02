import GroupOptimization.DeltaModularIP.ApproximationByTUBlocks.Approximation.Indexed

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open GroupConstrainedIP.Certificates TrimodularIP.Program Approx
open scoped Classical
open Shared

section

variable {n k : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {D : approximationByTUBlocks_aux_decoders Y}
    {H : Graph (Y.ports E₀).Center} {V : BinarySpace (Fin n)} {L : RationalSpace (Fin n)}

private theorem approximationByTUBlocks_aux_psiCut
    (inv : ∀ i, (Y.block i).stack * D i = 1)
    (part : (Y.ports E₀).Partition)
    (join : (Y.ports E₀).Join V H.cut Y.spaces)
    (ext : (Y.ports E₀).Extends H.cut Y.spaces) :
    V.map (approximationByTUBlocks_aux_psi Y E₀ D (ZMod 2)) =
      Replication.copies H.cut Sum.swap := by
  let Z := Y.ports E₀
  let ψ := approximationByTUBlocks_aux_psi Y E₀ D (ZMod 2)
  have eq (x : Fin n → ZMod 2) (z : Z.Center → ZMod 2) (w : ∀ j, Z.Side j → ZMod 2)
      (t : Z.Tuple H.cut Y.spaces z w) (p : ∀ y : E₀, x y = z (.inl y))
      (q : ∀ j (y : Y.X j), x y = w j (.inl y)) : ψ x = z ∘ Sum.swap := by
    let c := approximationByTUBlocks_aux_coeff Y E₀ D (ZMod 2) x
    funext a
    change (c ᵥ* (intervalSum Y.block E₀).map (Int.castRingHom (ZMod 2))) a = _
    rcases a with ⟨i,a⟩|a
    · refine (approximationByTUBlocks_aux_diagonal (fun j ↦ Approx.J (Y.block j).r) c i a).trans ?_
      have val := approximationByTUBlocks_aux_portValues (inv i) (w := w i) (t.2 i).1
      have ep : w i ∘ Sum.inl = fun y : Y.X i ↦ x y.val := (funext (q i)).symm
      erw [ep] at val
      exact (congrFun val.symm a).trans ((t.2 i).2 a)
    · exact (approximationByTUBlocks_aux_untouched (fun j ↦ Approx.J (Y.block j).r) c a).trans (p a)
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,w,t,p,q⟩ := (join x).mp hx
    exact ⟨z,t.1,(eq x z w t p q).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,t⟩ := ext z hz
    let e := Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)
    let v : approximationByTUBlocks_aux_physical Y E₀ → ZMod 2 :=
      Sum.elim (fun a ↦ w a.1 (.inl a.2)) (fun y ↦ z (.inl y))
    let x := v ∘ e.symm
    have p (y : E₀) : x y = z (.inl y) := congrArg v (e.symm_apply_apply (.inr y))
    have q (i) (y : Y.X i) : x y = w i (.inl y) := congrArg v (e.symm_apply_apply (.inl ⟨i,y⟩))
    exact ⟨x,(join x).mpr ⟨z,w,t,p,q⟩,eq x z w t p q⟩

private theorem approximationByTUBlocks_aux_privateLe
    (part : (Y.ports E₀).Partition) (small : ∀ i, row (Y.block i).T = sect L (Y.X i)) :
    row (privateCharts Y.block E₀) ≤
      Replication.copies L (approximationByTUBlocks_aux_flat Y E₀) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,a⟩,rfl⟩
  have mem : (overQ (Y.block i).T).row a ∈ sect L (Y.X i) := by
    rw [← small]
    exact Submodule.subset_span ⟨a,rfl⟩
  obtain ⟨x,hx,val⟩ := mem
  have out := approximationByTUBlocks_aux_zeroOff L hx
  refine ⟨x,hx.1,funext fun j ↦ ?_⟩
  rcases j with ⟨j,y⟩|y
  · change x y.val = ((privateCharts Y.block E₀ ⟨i,a⟩ (.inl ⟨j,y⟩) : ℤ) : ℚ)
    by_cases h : i = j
    · subst j
      simpa [privateCharts,overQ,read] using congrFun val y
    have hy : y.val ∉ Y.X i := Set.disjoint_right.mp (part.1 h) y.property
    rw [out _ hy]
    exact (Int.cast_zero (R := ℚ)).symm.trans (congrArg (Int.cast : ℤ → ℚ) (show (privateCharts Y.block E₀) ⟨i,a⟩ (.inl ⟨j,y⟩) = 0 from
      dite_eq_right h).symm)
  · have hy : y.val ∉ Y.X i := by
      intro h
      have he : y.val ∈ E₀ := y.property
      have off := Eq.mp (congrArg (fun s : Set (Fin n) ↦ y.val ∈ s)
        (show E₀ = (⋃ j, Y.X j)ᶜ from part.2)) he
      exact off (Set.mem_iUnion.mpr ⟨i,h⟩)
    change x y.val = ((privateCharts Y.block E₀ ⟨i,a⟩ (.inr y) : ℤ) : ℚ)
    simp [privateCharts,out _ hy]

private theorem approximationByTUBlocks_aux_decompose
    (inv : ∀ i, (Y.block i).stack * D i = 1)
    (big : ∀ i, row (Y.block i).stack = proj L (Y.X i))
    {x : Fin n → ℚ} (hx : x ∈ L) :
    let c := approximationByTUBlocks_aux_coeff Y E₀ D ℚ x
    x ∘ approximationByTUBlocks_aux_flat Y E₀ - c ᵥ* overQ (terminalRows Y.block E₀)
      ∈ row (privateCharts Y.block E₀) := by
  let c := approximationByTUBlocks_aux_coeff Y E₀ D ℚ x
  let p := fun i ↦ (fun y : Y.X i ↦ x y.val) ᵥ* overQ (D i)
  let u := fun a : Σ i, Fin (Y.block i).b ↦ p a.1 (.inl a.2)
  apply (approximationByTUBlocks_aux_combo _ _).mpr
  refine ⟨u,eq_sub_iff_add_eq.mpr (funext fun a ↦ ?_)⟩
  rcases a with ⟨i,y⟩|y
  · have h : (fun z : Y.X i ↦ x z.val) ∈ row (Y.block i).stack := by
      rw [big]
      exact ⟨x,hx,rfl⟩
    have eq := approximationByTUBlocks_aux_resolve (inv i) h
    exact (congrArg₂ (· + ·) (approximationByTUBlocks_aux_privateValue
      (E₀ := ↥E₀) Y.block u i y) (approximationByTUBlocks_aux_diagonal
        (fun j ↦ (Y.block j).A) c i y)).trans (congrFun eq.symm y)
  · have val : (u ᵥ* overQ (privateCharts Y.block E₀)) (.inr y) = 0 := by
      simp [vecMul,dotProduct,privateCharts,overQ]
    exact (congrArg₂ (· + ·) val (approximationByTUBlocks_aux_untouched
      (fun j ↦ (Y.block j).A) c y)).trans (zero_add _)

end

section

variable {n k : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {D : approximationByTUBlocks_aux_decoders Y}
    {L : RationalSpace (Fin n)}

private theorem approximationByTUBlocks_aux_termIn
    (part : (Y.ports E₀).Partition)
    (inv : ∀ i, (Y.block i).stack * D i = 1)
    (small : ∀ i, row (Y.block i).T = sect L (Y.X i))
    (big : ∀ i, row (Y.block i).stack = proj L (Y.X i)) :
    (L.map (approximationByTUBlocks_aux_coeff Y E₀ D ℚ)).map
      (overQ (terminalRows Y.block E₀)).vecMulLinear ≤
        Replication.copies L (approximationByTUBlocks_aux_flat Y E₀) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have h := approximationByTUBlocks_aux_privateLe part small
    (approximationByTUBlocks_aux_decompose (E₀ := E₀) inv big hx)
  have hx' : x ∘ approximationByTUBlocks_aux_flat Y E₀ ∈
      Replication.copies L (approximationByTUBlocks_aux_flat Y E₀) := ⟨x,hx,rfl⟩
  simpa only [sub_sub_cancel] using! Submodule.sub_mem _ hx' h

private theorem approximationByTUBlocks_aux_substitute {s : ℕ}
    (part : (Y.ports E₀).Partition)
    (inv : ∀ i, (Y.block i).stack * D i = 1)
    (small : ∀ i, row (Y.block i).T = sect L (Y.X i))
    (big : ∀ i, row (Y.block i).stack = proj L (Y.X i))
    (C : Matrix (Fin s) (Channels Y.block E₀) ℤ)
    (rep : row C = L.map (approximationByTUBlocks_aux_coeff Y E₀ D ℚ)) :
    row ((privateCharts Y.block E₀).fromRows (C * terminalRows Y.block E₀)) =
      Replication.copies L (approximationByTUBlocks_aux_flat Y E₀) ∧
    row (C * intervalSum Y.block E₀) = L.map (approximationByTUBlocks_aux_psi Y E₀ D ℚ) := by
  have image {Z : Type} (M : Matrix (Channels Y.block E₀) Z ℤ) :
      row (C * M) = (L.map (approximationByTUBlocks_aux_coeff Y E₀ D ℚ)).map
        (overQ M).vecMulLinear := by
    rw [← rep]
    have h := RowSpectrum.mapRows M C id
    rw [submatrix_id_id] at h
    exact h.symm
  rw [RowSpectrum.stackRows,image,image]
  refine ⟨le_antisymm (sup_le (approximationByTUBlocks_aux_privateLe part small)
    (approximationByTUBlocks_aux_termIn part inv small big)) ?_,(Submodule.map_comp _ _ _).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  let c := approximationByTUBlocks_aux_coeff Y E₀ D ℚ x
  let v := c ᵥ* overQ (terminalRows Y.block E₀)
  exact Submodule.mem_sup.mpr ⟨_,approximationByTUBlocks_aux_decompose (E₀ := E₀) inv big hx,
    v,⟨c,⟨x,hx,rfl⟩,rfl⟩,sub_add_cancel _ _⟩

private theorem approximationByTUBlocks_aux_readVec (Y : Charts n k) (E₀ : Set (Fin n))
    (good : ∀ i, (Y.block i).Good) (c : Channels Y.block E₀ → ℚ) :
    (c ᵥ* overQ (intervalSum Y.block E₀)) ∘ approximationByTUBlocks_aux_first Y.block E₀ = c := by
  let I := Channels Y.block E₀
  have h := approximationByTUBlocks_aux_readUnit Y.block good (1 : Matrix I I ℤ)
  rw [Matrix.one_mul] at h
  have eq : (overQ (intervalSum Y.block E₀)).submatrix id
      (approximationByTUBlocks_aux_first Y.block E₀) = 1 := by
    change overQ ((intervalSum Y.block E₀).submatrix id _) = _
    rw [h]
    ext i j
    simp [overQ,Matrix.one_apply]
  exact (congrArg (fun M ↦ c ᵥ* M) eq).trans (vecMul_one _)

private theorem approximationByTUBlocks_aux_termCoord
    (inv : ∀ i, (Y.block i).stack * D i = 1)
    (c : Channels Y.block E₀ → ℚ)
    (x : Fin n → ℚ)
    (h : x ∘ approximationByTUBlocks_aux_flat Y E₀ = c ᵥ* overQ (terminalRows Y.block E₀)) :
    approximationByTUBlocks_aux_coeff Y E₀ D ℚ x = c := by
  funext a
  rcases a with ⟨i,a⟩|a
  · let v := fun j ↦ c (.inl ⟨i,j⟩)
    let u : Fin (Y.block i).b ⊕ Fin (Y.block i).r → ℚ := Sum.elim (fun _ ↦ 0) v
    have ep : (fun z : Y.X i ↦ x z.val) = v ᵥ* overQ (Y.block i).A :=
      funext fun z ↦ (congrFun h (.inl ⟨i,z⟩)).trans
        (approximationByTUBlocks_aux_diagonal (fun j ↦ (Y.block j).A) c i z)
    have stack : overQ (Y.block i).stack = (overQ (Y.block i).T).fromRows (overQ (Y.block i).A) :=
      by ext j z; cases j <;> rfl
    have eq : u ᵥ* overQ (Y.block i).stack = v ᵥ* overQ (Y.block i).A := by
      rw [stack]
      exact (sumElim_vecMul_fromRows _ _ 0 v).trans (by rw [zero_vecMul,zero_add])
    change ((fun z : Y.X i ↦ x z.val) ᵥ* overQ (D i)) (.inr a) = _
    rw [ep,← eq]
    exact congrFun (approximationByTUBlocks_aux_right (inv i) u) (.inr a)
  · exact (congrFun h (.inr a)).trans (approximationByTUBlocks_aux_untouched
      (fun j ↦ (Y.block j).A) c a)

end

section

variable {n k : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {D : approximationByTUBlocks_aux_decoders Y} {L : RationalSpace (Fin n)}

private theorem approximationByTUBlocks_aux_psiCast
    (Y : Charts n k) (E₀ : Set (Fin n)) (D : approximationByTUBlocks_aux_decoders Y)
    (K : Type) [CommRing K] (x : Fin n → ℤ) :
    approximationByTUBlocks_aux_psi Y E₀ D K (fun i ↦ (x i : K)) =
      fun a ↦ (((approximationByTUBlocks_aux_coeff Y E₀ D ℤ x) ᵥ* intervalSum Y.block E₀) a : K) := by
  rw [approximationByTUBlocks_aux_psi,LinearMap.comp_apply,approximationByTUBlocks_aux_coeffCast,
    Matrix.vecMulLinear_apply,approximationByTUBlocks_aux_vecCast]

private theorem approximationByTUBlocks_aux_psiBin
    (part : (Y.ports E₀).Partition) (good : ∀ i, (Y.block i).Good)
    (inv : ∀ i, (Y.block i).stack * D i = 1)
    (small : ∀ i, row (Y.block i).T = sect L (Y.X i))
    (big : ∀ i, row (Y.block i).stack = proj L (Y.X i)) :
    (bin L).map (approximationByTUBlocks_aux_psi Y E₀ D (ZMod 2)) =
      bin (L.map (approximationByTUBlocks_aux_psi Y E₀ D ℚ)) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨_,hx,approximationByTUBlocks_aux_psiCast Y E₀ D ℚ x⟩,
      (approximationByTUBlocks_aux_psiCast Y E₀ D (ZMod 2) x).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,eq⟩ := hz
    let c := approximationByTUBlocks_aux_coeff Y E₀ D ℚ x
    let a := z ∘ approximationByTUBlocks_aux_first Y.block E₀
    have ze : c ᵥ* overQ (intervalSum Y.block E₀) = fun j ↦ (z j : ℚ) := eq
    have integ : (fun j ↦ (a j : ℚ)) = c := by
      have h := approximationByTUBlocks_aux_readVec Y E₀ good c
      rw [ze] at h
      exact h
    let e := Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)
    let y := (a ᵥ* terminalRows Y.block E₀) ∘ e.symm
    let v := fun i ↦ (y i : ℚ)
    have val : v ∘ approximationByTUBlocks_aux_flat Y E₀ = c ᵥ* overQ (terminalRows Y.block E₀) := by
      have h : y ∘ e = a ᵥ* terminalRows Y.block E₀ :=
        funext fun i ↦ congrArg (a ᵥ* terminalRows Y.block E₀) (e.symm_apply_apply i)
      have ec := approximationByTUBlocks_aux_vecCast (K := ℚ) (terminalRows Y.block E₀) a
      rw [integ] at ec
      exact (congrArg (fun w ↦ fun j ↦ (w j : ℚ)) h).trans ec
    have vy : v ∈ L := by
      obtain ⟨w,hw,h⟩ := approximationByTUBlocks_aux_termIn part inv small big
        (show c ᵥ* overQ (terminalRows Y.block E₀) ∈
          (L.map (approximationByTUBlocks_aux_coeff Y E₀ D ℚ)).map
            (overQ (terminalRows Y.block E₀)).vecMulLinear from ⟨_,⟨x,hx,rfl⟩,rfl⟩)
      have t : w = v := Replication.read_injective
        (K := ℚ) (approximationByTUBlocks_aux_indexed Y E₀ part).2 (h.trans val.symm)
      exact t ▸ hw
    have cy : approximationByTUBlocks_aux_coeff Y E₀ D ℚ v = c :=
      approximationByTUBlocks_aux_termCoord inv c v val
    have dy : approximationByTUBlocks_aux_coeff Y E₀ D ℤ y = a := by
      have t := approximationByTUBlocks_aux_coeffCast Y E₀ D ℚ y
      exact funext fun i ↦ Int.cast_injective (α := ℚ)
        (congrFun ((t.symm.trans cy).trans integ.symm) i)
    have ay : a ᵥ* intervalSum Y.block E₀ = z := by
      have t := approximationByTUBlocks_aux_vecCast (K := ℚ) (intervalSum Y.block E₀) a
      rw [integ] at t
      exact funext fun j ↦ Int.cast_injective (α := ℚ) (congrFun (t.trans ze) j)
    refine ⟨_,⟨y,vy,rfl⟩,?_⟩
    rw [approximationByTUBlocks_aux_psiCast,dy,ay]

end

private theorem approximationByTUBlocks_aux_replicateMu {X Z : Type} [Fintype X] [Fintype Z]
    {e : Z → X} (h : Function.Surjective e) (L : RationalSpace X) :
    μ (Replication.copies L e) = μ L :=
  Replication.rho_copies h L

section

variable {n k m s : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {D : approximationByTUBlocks_aux_decoders Y}
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    {H : Graph (Y.ports E₀).Center}

private def approximationByTUBlocks_aux_graphOn (Y : Charts n k) (E₀ : Set (Fin n))
    (H : Graph (Y.ports E₀).Center)
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀) : Graph (Fin m) :=
  ⟨H.vertices,H.left ∘ Sum.swap ∘ e,H.right ∘ Sum.swap ∘ e⟩

private theorem approximationByTUBlocks_aux_betaGraph
    (part : (Y.ports E₀).Partition) (good : ∀ i, (Y.block i).Good)
    (inv : ∀ i, (Y.block i).stack * D i = 1)
    (small : ∀ i, row (Y.block i).T = sect L (Y.X i))
    (big : ∀ i, row (Y.block i).stack = proj L (Y.X i))
    (join : (Y.ports E₀).Join V H.cut Y.spaces)
    (ext : (Y.ports E₀).Extends H.cut Y.spaces)
    (C : Matrix (Fin s) (Channels Y.block E₀) ℤ)
    (rep : row C = L.map (approximationByTUBlocks_aux_coeff Y E₀ D ℚ))
    (full : LinearIndependent ℚ (overQ C).row)
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀) :
    let N := (C * intervalSum Y.block E₀).submatrix id e
    LinearIndependent ℚ (overQ N).row ∧
      (approximationByTUBlocks_aux_graphOn Y E₀ H e).β' (row N) ≤ defect L V := by
  let N := C * intervalSum Y.block E₀
  let M := (privateCharts Y.block E₀).fromRows (C * terminalRows Y.block E₀)
  have ind : LinearIndependent ℚ (overQ N).row := by
    apply LinearIndependent.of_comp (read ℚ (approximationByTUBlocks_aux_first Y.block E₀))
    change LinearIndependent ℚ
      (overQ (N.submatrix id (approximationByTUBlocks_aux_first Y.block E₀))).row
    rw [show N.submatrix id (approximationByTUBlocks_aux_first Y.block E₀) = C from
      approximationByTUBlocks_aux_readUnit Y.block good C]
    exact full
  obtain ⟨a,b⟩ := approximationByTUBlocks_aux_substitute part inv small big C rep
  have mu : μ (row N) = μ L := by
    have h : μ (row M) = μ (row N) :=
      congrArg sSup (approximationByTUBlocks_aux_substitution Y.block good C full).2
    rw [← h,show row M = _ from a]
    exact approximationByTUBlocks_aux_replicateMu (approximationByTUBlocks_aux_indexed Y E₀ part).2 _
  let ψ := approximationByTUBlocks_aux_psi Y E₀ D (ZMod 2)
  refine ⟨ind.map' (Replication.read ℚ e)
    (LinearMap.ker_eq_bot.mpr (Replication.read_injective e.surjective)),?_⟩
  apply approximationByTUBlocks_aux_error L V _ _ ((Replication.read (ZMod 2) e).comp ψ)
  · rw [Submodule.map_comp,show (bin L).map ψ = bin (row N) from
      (approximationByTUBlocks_aux_psiBin part good inv small big).trans (congrArg bin b.symm),
      approximationByTUBlocks_aux_copyRows]
    exact (Replication.modTwo_copies e.surjective (row N)).symm
  · rw [Submodule.map_comp,show V.map ψ = Replication.copies H.cut Sum.swap from
      approximationByTUBlocks_aux_psiCut inv part join ext]
    change Replication.copies (Replication.copies H.cut Sum.swap) e = _
    erw [Replication.copies_comp]
    let A : Matrix (Fin H.vertices) (Y.ports E₀).Center ℤ := Matrix.of fun u f ↦
      (if H.left f = u then 1 else 0) + if H.right f = u then 1 else 0
    exact (Replication.span_read (K := ZMod 2) A (Sum.swap ∘ e)).symm
  · rw [approximationByTUBlocks_aux_copyRows,approximationByTUBlocks_aux_replicateMu e.surjective]
    exact mu

end

section

variable {m r : ℕ}

private def approximationByTUBlocks_aux_triAt (h : r = 2) : Fin 3 ≃ Fin (portCount r) :=
  finCongr (by rw [h]; rfl)

private def approximationByTUBlocks_aux_rho (f : Fin (portCount r) → Fin m) :
    IP.Fractions m where
  num := if h : r = 2 then
    let g := f ∘ approximationByTUBlocks_aux_triAt h
    Pi.single (g 0) 1 + Pi.single (g 1) 1 - Pi.single (g 2) 1
    else 0
  den := fun _ ↦ 1
  pos := fun _ ↦ Nat.zero_lt_one

private theorem approximationByTUBlocks_aux_rhoVal (f : Fin (portCount r) → Fin m)
    (h : r = 2) :
    let g := f ∘ approximationByTUBlocks_aux_triAt h
    (approximationByTUBlocks_aux_rho f).val =
      Pi.single (g 0) 1 + Pi.single (g 1) 1 - Pi.single (g 2) 1 := by
  funext j
  simp [IP.Fractions.val,approximationByTUBlocks_aux_rho,dite_eq_left h,Pi.single_apply]

private theorem approximationByTUBlocks_aux_rhoZero (f : Fin (portCount r) → Fin m)
    (h : r ≠ 2) : (approximationByTUBlocks_aux_rho f).val = 0 := by
  funext j
  simp [IP.Fractions.val,approximationByTUBlocks_aux_rho,h]

private theorem approximationByTUBlocks_aux_rhoEq (f : Fin (portCount r) → Fin m)
    (x : Fin m → ℚ) :
    x ⬝ᵥ (approximationByTUBlocks_aux_rho f).val = 0 ↔
      ∀ h : r = 2, let g := f ∘ approximationByTUBlocks_aux_triAt h
        x (g 0) + x (g 1) = x (g 2) := by
  by_cases h : r = 2
  · rw [approximationByTUBlocks_aux_rhoVal f h]
    simp only [dotProduct_sub,dotProduct_add,dotProduct_single,mul_one,sub_eq_zero]
    exact ⟨fun q _ ↦ q,fun q ↦ q h⟩
  · simp [approximationByTUBlocks_aux_rhoZero f h,h]

private theorem approximationByTUBlocks_aux_Jrel (c : Fin r → ℚ) (h : r = 2) :
    let x := c ᵥ* overQ (Approx.J r)
    let g := approximationByTUBlocks_aux_triAt h
    x (g 0) + x (g 1) = x (g 2) := by
  subst r
  change (c ᵥ* overQ (Approx.J 2)) (0 : Fin 3) + (c ᵥ* overQ (Approx.J 2)) (1 : Fin 3) =
    (c ᵥ* overQ (Approx.J 2)) (2 : Fin 3)
  have eq : overQ (Approx.J 2) = (!![1,0,1;0,1,1] : Matrix (Fin 2) (Fin 3) ℚ) := by
    ext (i : Fin 2) (j : Fin 3)
    fin_cases i <;> fin_cases j <;> decide
  rw [eq]
  simp [vecMul,dotProduct,Fin.sum_univ_two]

private theorem approximationByTUBlocks_aux_Jrestore (hr : r ≤ 2)
    (x : Fin (portCount r) → ℤ)
    (h : ∀ h : r = 2, let g := approximationByTUBlocks_aux_triAt h
      x (g 0) + x (g 1) = x (g 2)) :
    ((x ∘ approximationByTUBlocks_aux_axis) ᵥ* Approx.J r) = x := by
  interval_cases r
  · exact funext fun i ↦ Fin.elim0 i
  · change Fin 1 → ℤ at x
    funext j
    change Fin 1 at j
    rw [Fin.eq_zero j]
    simp only [vecMul,dotProduct,Fin.sum_univ_one]
    exact mul_one _
  · have q : x (0 : Fin 3) + x (1 : Fin 3) = x (2 : Fin 3) := h rfl
    funext j
    change Fin 3 at j
    have eq : Approx.J 2 = (!![1,0,1;0,1,1] : Matrix (Fin 2) (Fin 3) ℤ) := by
      ext (i : Fin 2) (z : Fin 3)
      fin_cases i <;> fin_cases z <;> decide
    rw [eq]
    change Fin 3 → ℤ at x
    fin_cases j <;> simp [vecMul,dotProduct,Fin.sum_univ_two] <;> first | rfl | exact q

end

section

variable {n k m s : ℕ} (Y : Charts n k) (E₀ : Set (Fin n))
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀)

private def approximationByTUBlocks_aux_portIndex (i : Fin k)
    (a : Fin (portCount (Y.block i).r)) : Fin m := e.symm (.inl ⟨i,a⟩)

private def approximationByTUBlocks_aux_relations (i : Fin k) : IP.Fractions m :=
  approximationByTUBlocks_aux_rho (approximationByTUBlocks_aux_portIndex Y E₀ e i)

private theorem approximationByTUBlocks_aux_orthogonal
    (C : Matrix (Fin s) (Channels Y.block E₀) ℤ) (i : Fin k) :
    (approximationByTUBlocks_aux_relations Y E₀ e i).val ∈
      dual (row ((C * intervalSum Y.block E₀).submatrix id e)) := by
  rw [approximationByTUBlocks_aux_copyRows]
  have eq : row (C * intervalSum Y.block E₀) =
      (row C).map (overQ (intervalSum Y.block E₀)).vecMulLinear := by
    have h := RowSpectrum.mapRows (intervalSum Y.block E₀) C id
    rw [submatrix_id_id] at h
    exact h.symm
  rw [eq]
  rintro _ ⟨_,⟨c,_,rfl⟩,rfl⟩
  apply (approximationByTUBlocks_aux_rhoEq (approximationByTUBlocks_aux_portIndex Y E₀ e i)
    (Replication.read ℚ e (c ᵥ* overQ (intervalSum Y.block E₀)))).mpr
  intro h
  let v := fun a ↦ c (.inl ⟨i,a⟩)
  have val (j) : Replication.read ℚ e (c ᵥ* overQ (intervalSum Y.block E₀))
      (approximationByTUBlocks_aux_portIndex Y E₀ e i j) =
      (v ᵥ* overQ (Approx.J (Y.block i).r)) j := by
    rw [Replication.read_apply,approximationByTUBlocks_aux_portIndex,Equiv.apply_symm_apply]
    exact approximationByTUBlocks_aux_diagonal (fun i ↦ Approx.J (Y.block i).r) c i j
  dsimp only [Function.comp_apply]
  rw [val,val,val]
  exact approximationByTUBlocks_aux_Jrel v h

end

section

variable {n k m s : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {H : Graph (Y.ports E₀).Center}
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀)

private theorem approximationByTUBlocks_aux_touch
    (ports : (Y.ports E₀).PortEdges H) (i : Fin k) :
    ((approximationByTUBlocks_aux_graphOn Y E₀ H e).touched
      (approximationByTUBlocks_aux_relations Y E₀ e i).val).ncard ≤ 3 := by
  let G := approximationByTUBlocks_aux_graphOn Y E₀ H e
  let f := approximationByTUBlocks_aux_portIndex Y E₀ e i
  change (G.touched (approximationByTUBlocks_aux_rho f).val).ncard ≤ 3
  by_cases h : (Y.block i).r = 2
  · have count : (Y.ports E₀).p i = 3 := by
      change portCount (Y.block i).r = _
      rw [h]; rfl
    obtain ⟨u,v,w,_,_,_,eq⟩ := (ports i).2 count
    let S : Set (Fin H.vertices) := {u,v,w}
    have bound : S.ncard ≤ 3 :=
      (Set.ncard_insert_le u {v,w}).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le v {w}).trans (by simp)) _)
    apply le_trans _ bound
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro x ⟨j,hj,_,hx⟩
    obtain ⟨a,rfl⟩ : j ∈ Set.range f := by
      by_contra ne
      have out (a) : j ≠ f a := fun t ↦ ne ⟨a,t.symm⟩
      apply hj
      rw [approximationByTUBlocks_aux_rhoVal f h]
      simp [out]
    let p := (Y.ports E₀).port i a
    have both : s(H.left p,H.right p) ∈ ({s(u,v),s(v,w),s(w,u)} : Set _) := by
      rw [← eq]
      exact ⟨a,rfl⟩
    have ends : x = H.left p ∨ x = H.right p := by
      change x = H.left (Sum.swap (e (e.symm (.inl ⟨i,a⟩)))) ∨
        x = H.right (Sum.swap (e (e.symm (.inl ⟨i,a⟩)))) at hx
      rw [Equiv.apply_symm_apply] at hx
      exact hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Sym2.eq_iff] at both
    change x = u ∨ x = v ∨ x = w
    rcases both with (a|a)|(a|a)|(a|a) <;> rcases ends with q|q <;>
      first | exact .inl (q.trans a.1) | exact .inl (q.trans a.2) |
        exact .inr (.inl (q.trans a.1)) | exact .inr (.inl (q.trans a.2)) |
        exact .inr (.inr (q.trans a.1)) | exact .inr (.inr (q.trans a.2))
  · rw [approximationByTUBlocks_aux_rhoZero f h]
    have empty : G.touched 0 = ∅ := by ext; simp [Graph.touched]
    simp [empty]

private def approximationByTUBlocks_aux_restoreMatrix
    (Y : Charts n k) (E₀ : Set (Fin n))
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀)
    (Q : Matrix (Fin s) (Fin m) ℤ) : Matrix (Fin s) (Channels Y.block E₀) ℤ :=
  Q.submatrix id (e.symm ∘ approximationByTUBlocks_aux_first Y.block E₀)

private theorem approximationByTUBlocks_aux_factorLift
    (good : ∀ i, (Y.block i).Good) (Q : Matrix (Fin s) (Fin m) ℤ)
    (rel : ∀ i, overQ Q *ᵥ (approximationByTUBlocks_aux_relations Y E₀ e i).val = 0) :
    approximationByTUBlocks_aux_restoreMatrix Y E₀ e Q * intervalSum Y.block E₀ =
      Q.submatrix id e.symm := by
  let P := approximationByTUBlocks_aux_restoreMatrix Y E₀ e Q
  ext a b
  change ((P a) ᵥ* intervalSum Y.block E₀) b = Q a (e.symm b)
  have cast : (intervalSum Y.block E₀).map (Int.castRingHom ℤ) =
      intervalSum Y.block E₀ := by ext; simp
  rw [← cast]
  rcases b with ⟨i,t⟩|y
  · let f := approximationByTUBlocks_aux_portIndex Y E₀ e i
    let x := fun j ↦ Q a (f j)
    have q := (approximationByTUBlocks_aux_rhoEq f ((overQ Q) a)).mp (congrFun (rel i) a)
    have eq := approximationByTUBlocks_aux_Jrestore (good i).2.2.1 x (by
      intro h
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add]
      exact q h)
    exact (approximationByTUBlocks_aux_diagonal (fun j ↦ Approx.J (Y.block j).r) (P a) i t).trans
      (congrFun eq t)
  · exact approximationByTUBlocks_aux_untouched (fun j ↦ Approx.J (Y.block j).r) (P a) y

end

/-! ## Transferring cycles to the signed lift -/

section

variable {V W R S : Type} {G : SignedGraph V R} {H : SignedGraph W S}

private theorem approximationByTUBlocks_aux_period {m : ℕ} {i j : Fin m}
    (e : SignedGraph.next i = j) (f : SignedGraph.next j = i) (ne : i ≠ j) :
    m = 2 := by
  have step (a : Fin m) :
      (SignedGraph.next a).val = a.val + 1 ∨ (SignedGraph.next a).val = 0 := by
    by_cases h : a.val + 1 < m
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · exact Or.inr (by change (a.val + 1) % m = 0; rw [show a.val + 1 = m by omega,Nat.mod_self])
  have u := step i
  have v := step j
  have hi : i.val + 1 < m → (SignedGraph.next i).val = i.val + 1 := Nat.mod_eq_of_lt
  have hj : j.val + 1 < m → (SignedGraph.next j).val = j.val + 1 := Nat.mod_eq_of_lt
  rw [e] at u hi
  rw [f] at v hj
  have := mt Fin.ext ne
  omega

private theorem approximationByTUBlocks_aux_twoProduct {m : ℕ}
    (g : Fin m → ℤˣ) (neg : ∏ i, g i = -1) (h : m = 2)
    (i j : Fin m) (ne : i ≠ j) : g i ≠ g j := by
  subst m
  rw [Fin.prod_univ_two] at neg
  have nz : g 0 ≠ g 1 := by
    intro he
    rw [he] at neg
    rcases Int.units_eq_one_or (g 1) with e|e <;> rw [e] at neg <;> revert neg <;> decide
  fin_cases i <;> fin_cases j <;> first | exact nz | exact Ne.symm nz | exact False.elim (ne rfl)

private theorem approximationByTUBlocks_aux_transferCycles {k : ℕ}
    (v : V ↪ W)
    (map : ∀ a, ∃ b, H.Joins b (v (G.left a)) (v (G.right a)) ∧ H.σ b = G.σ a)
    (pack : H.PackingAtMost k) : G.PackingAtMost k := by
  choose f edge sign using map
  have send (C : G.Cycle) (bad : C.Unbalanced) :
      ∃ D : H.Cycle, D.Unbalanced ∧ Set.range D.vertex = v '' Set.range C.vertex := by
    have adj (i) : H.Joins (f (C.edge i)) (v (C.vertex i))
        (v (C.vertex (SignedGraph.next i))) := by
      have h := edge (C.edge i)
      rcases C.follows i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at h
      · exact h
      · exact Or.elim h (fun a ↦ Or.inr a) (fun a ↦ Or.inl a)
    have inj : Function.Injective (f ∘ C.edge) := by
      intro i j eq
      by_contra ne
      have hi := adj i
      change f (C.edge i) = f (C.edge j) at eq
      rw [eq] at hi
      have hn (a b) (u : v (C.vertex a) = v (C.vertex b)) : a = b :=
        C.vertex.injective (v.injective u)
      have two : C.length = 2 := by
        rcases hi with ⟨a,b⟩|⟨a,b⟩ <;> rcases adj j with ⟨c,d⟩|⟨c,d⟩
        · exact (ne (hn _ _ (a.symm.trans c))).elim
        · exact approximationByTUBlocks_aux_period (hn _ _ (b.symm.trans d))
            (hn _ _ (c.symm.trans a)) ne
        · exact approximationByTUBlocks_aux_period (hn _ _ (a.symm.trans c))
            (hn _ _ (d.symm.trans b)) ne
        · exact (ne (hn _ _ (b.symm.trans d))).elim
      exact approximationByTUBlocks_aux_twoProduct (fun a ↦ G.σ (C.edge a)) bad two i j ne
        ((sign _).symm.trans ((congrArg H.σ eq).trans (sign _)))
    let D : H.Cycle := ⟨C.length,C.positive,C.vertex.trans v,⟨f ∘ C.edge,inj⟩,adj⟩
    refine ⟨D,?_,Set.range_comp v C.vertex⟩
    change ∏ i, H.σ (f (C.edge i)) = -1
    simp only [sign]
    exact bad
  rintro ⟨C,h,disj⟩
  choose D neg range using fun i ↦ send (C i) (h i)
  apply pack
  refine ⟨D,neg,fun i j ne ↦ ?_⟩
  dsimp only
  rw [range,range]
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
  exact Set.disjoint_left.mp (disj ne) ha (v.injective eq ▸ hb)

end

section

variable {n m s : ℕ} {H : Graph (Fin m)} (P : H.Lift) (v : Fin s ≃ P.keep)

private theorem approximationByTUBlocks_aux_pairWitness {u w : Fin s} (ne : u ≠ w)
    {a b : ℤˣ} {f : Fin m}
    (val : (P.matrix.submatrix v id).col f = signedUnit u a + signedUnit w b ∨
      (P.matrix.submatrix v id).col f = -(signedUnit u a + signedUnit w b)) :
    ∃ g, P.pairs.Joins g (v u) (v w) ∧ P.pairs.σ g = -(a * b) := by
  have values : (P.matrix (v u) f = (a : ℤ) ∧ P.matrix (v w) f = (b : ℤ)) ∨
      (P.matrix (v u) f = -(a : ℤ) ∧ P.matrix (v w) f = -(b : ℤ)) := by
    rcases val with h|h
    · exact .inl (by simpa [signedUnit,ne,Ne.symm ne] using And.intro (congrFun h u) (congrFun h w))
    · exact .inr (by simpa [signedUnit,ne,Ne.symm ne] using And.intro (congrFun h u) (congrFun h w))
  have prod : P.matrix (v u) f * P.matrix (v w) f = (a : ℤ) * (b : ℤ) := by
    rcases values with ⟨x,y⟩|⟨x,y⟩ <;> simp [x,y]
  have nz : P.matrix (v u) f * P.matrix (v w) f ≠ 0 := by rw [prod]; simp
  have loop : H.left f ≠ H.right f := by
    intro h
    simp [Graph.Lift.matrix,h] at nz
  have ends (x : Fin s) (h : P.matrix (v x) f ≠ 0) :
      H.left f = (v x).val ∨ H.right f = (v x).val := by
    by_contra! no
    simp [Graph.Lift.matrix,loop,no] at h
  have distinct : (v u).val ≠ (v w).val := fun e ↦ ne (v.injective (Subtype.ext e))
  obtain ⟨nu,nw⟩ := mul_ne_zero_iff.mp nz
  have eq : (H.left f = (v u).val ∧ H.right f = (v w).val) ∨
      (H.left f = (v w).val ∧ H.right f = (v u).val) := by
    rcases ends u nu with e|e <;> rcases ends w nw with d|d
    · exact (distinct (e.symm.trans d)).elim
    · exact .inl ⟨e,d⟩
    · exact .inr ⟨d,e⟩
    · exact (distinct (e.symm.trans d)).elim
  have h : P.Pair f := by
    rcases eq with ⟨e,d⟩|⟨e,d⟩ <;> simp only [Graph.Lift.Pair,e,d] <;> simp [distinct,Ne.symm distinct]
  refine ⟨⟨f,h⟩,?_,?_⟩
  · exact eq.imp (fun t ↦ ⟨Subtype.ext t.1,Subtype.ext t.2⟩)
      (fun t ↦ ⟨Subtype.ext t.1,Subtype.ext t.2⟩)
  · change - (P.ε f * P.ε' f) = _
    apply congrArg Neg.neg
    apply Units.ext
    rcases eq with ⟨e,d⟩|⟨e,d⟩ <;>
      simpa [Graph.Lift.matrix,e,d,distinct,Ne.symm distinct,mul_comm] using prod

private theorem approximationByTUBlocks_aux_packed {k : ℕ} (pack : P.pairs.PackingAtMost k)
    (S : TUBlocks n) (eq : S.v = s)
    (edge : ∀ j, S.EdgeColumn j → ∃ f, S.P.col j =
      ((P.matrix.submatrix v id).col f) ∘ Fin.cast eq)
    (lists : ∀ i u w a b, u ≠ w → (S.Λ i).sign u = some a → (S.Λ i).sign w = some b →
      ∃ f, let q := ((P.matrix.submatrix v id).col f) ∘ Fin.cast eq
           let z := signedUnit u a - signedUnit w b
           q = z ∨ q = -z) :
    S.linkGraph.PackingAtMost k := by
  subst s
  apply approximationByTUBlocks_aux_transferCycles v.toEmbedding _ pack
  rintro ⟨⟨src,u,w,a,b⟩,lt,h⟩
  have ne : u ≠ w := ne_of_lt lt
  cases src with
  | inl i =>
    obtain ⟨f,hf⟩ := lists i u w a (-b) ne h.1 h.2
    have e : signedUnit w (-b) = -signedUnit w b := by funext j; simp [signedUnit]; split <;> simp
    rw [e,sub_neg_eq_add] at hf
    exact approximationByTUBlocks_aux_pairWitness P v (f := f) ne hf
  | inr j =>
    obtain ⟨f,hf⟩ := edge j h.1
    exact approximationByTUBlocks_aux_pairWitness P v (f := f) ne (.inl (hf.symm.trans h.2))

end

/-! ## Terminal lists for single ports and triangles -/

section

variable {U : Type} {s : ℕ}

private theorem approximationByTUBlocks_aux_orderThree (f : Fin 3 → Sym2 U)
    {u v w : U} (uv : u ≠ v) (vw : v ≠ w) (wu : w ≠ u)
    (h : Set.range f = {s(u,v),s(v,w),s(w,u)}) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      f 0 = s(a,b) ∧ f 1 = s(b,c) ∧ f 2 = s(a,c) := by
  obtain ⟨i,hi⟩ := (show s(u,v) ∈ Set.range f by rw [h]; simp)
  obtain ⟨j,hj⟩ := (show s(v,w) ∈ Set.range f by rw [h]; simp)
  obtain ⟨k,hk⟩ := (show s(w,u) ∈ Set.range f by rw [h]; simp)
  have ij : i ≠ j := by
    rintro rfl
    exact (Sym2.eq_iff.mp (hi.symm.trans hj)).elim (fun e ↦ uv e.1) (fun e ↦ wu e.1.symm)
  have jk : j ≠ k := by
    rintro rfl
    exact (Sym2.eq_iff.mp (hj.symm.trans hk)).elim (fun e ↦ vw e.1) (fun e ↦ uv e.1.symm)
  have ki : k ≠ i := by
    rintro rfl
    exact (Sym2.eq_iff.mp (hk.symm.trans hi)).elim (fun e ↦ wu e.1) (fun e ↦ vw e.1.symm)
  have cases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
    simp only [ne_eq,Fin.ext_iff] at ij jk ki ⊢
    omega
  rcases cases with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩
  · exact ⟨u,v,w,uv,vw,wu,hi,hj,hk.trans Sym2.eq_swap⟩
  · exact ⟨v,u,w,uv.symm,wu.symm,vw.symm,hi.trans Sym2.eq_swap,hk.trans Sym2.eq_swap,hj⟩
  · exact ⟨w,v,u,vw.symm,uv.symm,wu.symm,hj.trans Sym2.eq_swap,hi.trans Sym2.eq_swap,hk⟩
  · exact ⟨w,u,v,wu,uv,vw,hk,hi,hj.trans Sym2.eq_swap⟩
  · exact ⟨v,w,u,vw,wu,uv,hj,hk,hi.trans Sym2.eq_swap⟩
  · exact ⟨u,w,v,wu.symm,vw.symm,uv.symm,hk.trans Sym2.eq_swap,hj.trans Sym2.eq_swap,hi⟩

private def approximationByTUBlocks_aux_signOf (a : ℤ) : Option ℤˣ :=
  if a = 1 then some 1 else if a = -1 then some (-1) else none

private def approximationByTUBlocks_aux_listOf (z : Fin s → ℤ) : TerminalList s :=
  ⟨true,fun u ↦ approximationByTUBlocks_aux_signOf (z u)⟩

private def approximationByTUBlocks_aux_point (v : Fin s ↪ U) (z : Fin s → ℤ) (u : U) :
    Fin s → ℤ := fun i ↦ if v i = u then z i else 0

private theorem approximationByTUBlocks_aux_pointMem (v : Fin s ↪ U) (z : Fin s → ℤ)
    (unit : ∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1) (u : U) :
    approximationByTUBlocks_aux_point v z u ∈ (approximationByTUBlocks_aux_listOf z).entries := by
  by_cases h : u ∈ Set.range v
  · obtain ⟨j,rfl⟩ := h
    rcases unit j with e|e|e
    · refine .inl ⟨rfl,funext fun i ↦ ?_⟩
      by_cases a : i = j <;> simp [approximationByTUBlocks_aux_point,a,e]
    · refine .inr ⟨j,1,by simp [approximationByTUBlocks_aux_listOf,
        approximationByTUBlocks_aux_signOf,e],funext fun i ↦ ?_⟩
      by_cases a : i = j <;> simp [approximationByTUBlocks_aux_point,a,e,signedUnit]
    · refine .inr ⟨j,-1,by simp [approximationByTUBlocks_aux_listOf,
        approximationByTUBlocks_aux_signOf,e],funext fun i ↦ ?_⟩
      by_cases a : i = j <;> simp [approximationByTUBlocks_aux_point,a,e,signedUnit]
  · exact .inl ⟨rfl,funext fun i ↦ ite_eq_right (fun e ↦ h ⟨i,e⟩)⟩

private theorem approximationByTUBlocks_aux_listSound (v : Fin s ↪ U) (z : Fin s → ℤ)
    (j : Fin s) (a : ℤˣ) (h : (approximationByTUBlocks_aux_listOf z).sign j = some a) :
    z j ≠ 0 ∧ approximationByTUBlocks_aux_point v z (v j) = signedUnit j a := by
  have eq : z j = (a : ℤ) := by
    change approximationByTUBlocks_aux_signOf _ = _ at h
    unfold approximationByTUBlocks_aux_signOf at h
    split_ifs at h <;> cases h <;> simp_all
  exact ⟨by rw [eq]; simp,funext fun i ↦ by
    by_cases e : i = j <;> simp [approximationByTUBlocks_aux_point,e,eq,signedUnit]⟩

private theorem approximationByTUBlocks_aux_arity [Fintype U] (v : Fin s ↪ U) (z : Fin s → ℤ)
    (S : Set U) (bound : S.ncard ≤ 3) (h : ∀ i, z i ≠ 0 → v i ∈ S) :
    (approximationByTUBlocks_aux_listOf z).arity ≤ 3 := by
  let A := Finset.univ.filter fun i ↦ ((approximationByTUBlocks_aux_listOf z).sign i).isSome
  have sub : A.map v ⊆ S.toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
    apply Set.mem_toFinset.mpr
    apply h
    intro e
    simpa [approximationByTUBlocks_aux_listOf,approximationByTUBlocks_aux_signOf,e]
      using (Finset.mem_filter.mp hj).2
  have le := Finset.card_le_card sub
  rw [Finset.card_map,← Set.ncard_eq_toFinset_card'] at le
  exact le.trans bound

private def approximationByTUBlocks_aux_represents {T : Type} (v : Fin s ↪ U)
    (z : Fin s → ℤ) (q : T → Fin s → ℤ) : Prop :=
  (∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1) ∧
  (∃ S : Set U, S.ncard ≤ 3 ∧ ∀ i, z i ≠ 0 → v i ∈ S) ∧
  (∀ t, ∃ a b, q t = approximationByTUBlocks_aux_point v z a -
    approximationByTUBlocks_aux_point v z b) ∧
  (∀ i j, i ≠ j → z i ≠ 0 → z j ≠ 0 →
    ∃ t, q t = approximationByTUBlocks_aux_point v z (v i) -
      approximationByTUBlocks_aux_point v z (v j) ∨
      q t = approximationByTUBlocks_aux_point v z (v j) -
        approximationByTUBlocks_aux_point v z (v i))

end

section

variable {s : ℕ} {U : Type} (v : Fin s ↪ U)

private theorem approximationByTUBlocks_aux_singlePort
    (q z : Fin s → ℤ) (a b : U) (ab : a ≠ b)
    (unit : ∀ i, q i = 0 ∨ q i = 1 ∨ q i = -1)
    (supp : ∀ i, q i ≠ 0 → v i = a ∨ v i = b)
    (val : ∀ i, z i = if v i = a then q i else -q i) :
    approximationByTUBlocks_aux_represents v z (fun _ : Fin 1 ↦ q) := by
  have nz (i) (h : z i ≠ 0) : v i = a ∨ v i = b := by
    apply supp
    intro e
    simp [val,e] at h
  have pair : q = approximationByTUBlocks_aux_point v z a -
      approximationByTUBlocks_aux_point v z b := by
    funext i
    by_cases h : v i = a
    · simp [approximationByTUBlocks_aux_point,val,h,ab]
    by_cases k : v i = b
    · simp [approximationByTUBlocks_aux_point,val,k,ab.symm]
    have zero : q i = 0 := Classical.byContradiction fun t ↦ (supp i t).elim h k
    simp [approximationByTUBlocks_aux_point,h,k,zero]
  refine ⟨fun i ↦ ?_,⟨{a,b},(Set.ncard_insert_le a {b}).trans (by simp),nz⟩,
    fun _ ↦ ⟨a,b,pair⟩,fun i j ne hi hj ↦ ⟨0,?_⟩⟩
  · rw [val]
    have := unit i
    split <;> omega
  · rcases nz i hi with p|p <;> rcases nz j hj with t|t
    · exact (ne (v.injective (p.trans t.symm))).elim
    · exact .inl (by rw [p,t]; exact pair)
    · exact .inr (by rw [p,t]; exact pair)
    · exact (ne (v.injective (p.trans t.symm))).elim

private theorem approximationByTUBlocks_aux_triPorts
    (q : Fin 3 → Fin s → ℤ) (z : Fin s → ℤ)
    (a b c : U) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (unit : ∀ t i, q t i = 0 ∨ q t i = 1 ∨ q t i = -1)
    (rel : ∀ i, q 0 i + q 1 i = q 2 i)
    (f : ∀ i, q 0 i ≠ 0 → v i = a ∨ v i = b)
    (g : ∀ i, q 1 i ≠ 0 → v i = b ∨ v i = c)
    (h : ∀ i, q 2 i ≠ 0 → v i = a ∨ v i = c)
    (val : ∀ i, z i = if q 0 i = 0 then -q 1 i else
      if q 1 i = 0 then q 0 i else -q 0 i) :
    approximationByTUBlocks_aux_represents v z q := by
  let P := approximationByTUBlocks_aux_point v z
  have nz (i) (hi : z i ≠ 0) : v i = a ∨ v i = b ∨ v i = c := by
    by_cases w : q 0 i = 0
    · exact .inr (g i (by intro e; simp [val,w,e] at hi))
    exact (f i w).imp_right Or.inl
  have eq (i) : q 0 i = P a i - P b i ∧ q 1 i = P b i - P c i := by
    have e := rel i
    by_cases x : v i = a
    · have t : q 1 i = 0 := Classical.byContradiction fun u ↦
        (g i u).elim (fun k ↦ ab (x.symm.trans k)) (fun k ↦ ca (k.symm.trans x))
      simp [P,approximationByTUBlocks_aux_point,x,ab,ca.symm,val,t]
    by_cases y : v i = b
    · have t : q 2 i = 0 := Classical.byContradiction fun u ↦
        (h i u).elim (fun k ↦ ab (k.symm.trans y)) (fun k ↦ bc (y.symm.trans k))
      simp only [P,approximationByTUBlocks_aux_point,ite_eq_left y,ite_eq_right x,
        ite_eq_right (show v i ≠ c from fun k ↦ bc (y.symm.trans k)),val]
      split_ifs <;> omega
    have t : q 0 i = 0 := Classical.byContradiction fun u ↦ (f i u).elim x y
    by_cases w : v i = c
    · simp [P,approximationByTUBlocks_aux_point,w,ca,bc.symm,val,t]
    have t' : q 1 i = 0 := Classical.byContradiction fun u ↦ (g i u).elim y w
    simp [P,approximationByTUBlocks_aux_point,x,y,w,t,t']
  have left : q 0 = P a - P b := funext fun i ↦ (eq i).1
  have right : q 1 = P b - P c := funext fun i ↦ (eq i).2
  have both : q 2 = P a - P c := funext fun i ↦ by
    rw [Pi.sub_apply,← rel,(eq i).1,(eq i).2]
    abel
  refine ⟨fun i ↦ ?_,⟨{a,b,c},(Set.ncard_insert_le a {b,c}).trans
    (Nat.add_le_add_right ((Set.ncard_insert_le b {c}).trans (by simp)) _),nz⟩,?_,?_⟩
  · rw [val]
    have e := unit 0 i
    have d := unit 1 i
    split_ifs <;> omega
  · intro t
    fin_cases t
    · exact ⟨a,b,left⟩
    · exact ⟨b,c,right⟩
    · exact ⟨a,c,both⟩
  · intro i j ne hi hj
    have distinct : v i ≠ v j := fun h ↦ ne (v.injective h)
    rcases nz i hi with u|u|u <;> rcases nz j hj with w|w|w <;>
      rw [u,w] <;> first
      | exact (distinct (u.trans w.symm)).elim
      | exact ⟨0,.inl left⟩
      | exact ⟨0,.inr left⟩
      | exact ⟨1,.inl right⟩
      | exact ⟨1,.inr right⟩
      | exact ⟨2,.inl both⟩
      | exact ⟨2,.inr both⟩

end

section

variable {m s r : ℕ} {G : Graph (Fin m)}

private def approximationByTUBlocks_aux_weightOf (f : Fin (portCount r) → Fin m)
    (Q : Matrix (Fin s) (Fin m) ℤ) (v : Fin s → Fin G.vertices) (i : Fin s) : ℤ :=
  if h : r = 2 then
    let x := Q i (f (approximationByTUBlocks_aux_triAt h 0))
    let y := Q i (f (approximationByTUBlocks_aux_triAt h 1))
    if x = 0 then -y else if y = 0 then x else -x
  else if h : r = 1 then
    let a := f ⟨0,by rw [h]; decide⟩
    if v i = G.left a then Q i a else -Q i a
  else 0

private theorem approximationByTUBlocks_aux_liftRepresents
    (f : Fin (portCount r) → Fin m) (P : G.Lift) (v : Fin s ≃ P.keep)
    (hr : r ≤ 2) (sep : ∀ t, G.left (f t) ≠ G.right (f t))
    (tri : r = 2 → ∃ a b c : Fin G.vertices, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      Set.range (fun t ↦ s(G.left (f t),G.right (f t))) = {s(a,b),s(b,c),s(c,a)})
    (rel : overQ (P.matrix.submatrix v id) *ᵥ (approximationByTUBlocks_aux_rho f).val = 0) :
    let q := P.matrix.submatrix v id
    let u : Fin s ↪ Fin G.vertices := v.toEmbedding.trans (Function.Embedding.subtype _)
    approximationByTUBlocks_aux_represents u
      (approximationByTUBlocks_aux_weightOf (G := G) f q u) (q.col ∘ f) := by
  let q := P.matrix.submatrix v id
  let u : Fin s ↪ Fin G.vertices := v.toEmbedding.trans (Function.Embedding.subtype _)
  have unit (t i) : q i (f t) = 0 ∨ q i (f t) = 1 ∨ q i (f t) = -1 := by
    have ne := sep t
    change P.matrix (v i) (f t) = 0 ∨ P.matrix (v i) (f t) = 1 ∨ P.matrix (v i) (f t) = -1
    simp only [Graph.Lift.matrix,Matrix.of_apply,ite_eq_right ne]
    split_ifs with a b b
    · exact (ne (a.trans b.symm)).elim
    · rcases Int.units_eq_one_or (P.ε (f t)) with e|e <;> simp [e]
    · rcases Int.units_eq_one_or (P.ε' (f t)) with e|e <;> simp [e]
    · simp
  have supp (t i) (h : q i (f t) ≠ 0) : u i = G.left (f t) ∨ u i = G.right (f t) := by
    change (v i).val = _ ∨ (v i).val = _
    by_contra! no
    have a := Ne.symm no.1
    have b := Ne.symm no.2
    change P.matrix (v i) (f t) ≠ 0 at h
    simp [Graph.Lift.matrix,sep t,a,b] at h
  interval_cases r
  · refine ⟨fun _ ↦ .inl rfl,⟨∅,by simp,fun i h ↦ (h rfl).elim⟩,
      fun t ↦ Fin.elim0 t,fun _ _ _ h ↦ (h rfl).elim⟩
  · let t : Fin (portCount 1) := ⟨0,by decide⟩
    have eq : q.col ∘ f = fun _ ↦ q.col (f t) := by
      funext j
      rw [show j = t from Fin.eq_zero (j : Fin 1)]
      rfl
    dsimp only
    erw [eq]
    exact approximationByTUBlocks_aux_singlePort u _ _ (G.left (f t)) (G.right (f t))
      (sep t) (unit t) (supp t) (fun i ↦ by
        unfold approximationByTUBlocks_aux_weightOf
        rw [dite_eq_right (by decide),dite_eq_left rfl]
        dsimp only
        by_cases h : u i = G.left (f t) <;>
          simp [u,t,q] at h ⊢)
  · obtain ⟨x,y,z,xy,yz,zx,eq⟩ := tri rfl
    let F := fun j : Fin 3 ↦ s(G.left (f j),G.right (f j))
    obtain ⟨a,b,c,ab,bc,ca,l,d,w⟩ := approximationByTUBlocks_aux_orderThree F xy yz zx eq
    have side (t : Fin 3) {a b : Fin G.vertices} (e : F t = s(a,b))
        (i) (h : q i (f t) ≠ 0) : u i = a ∨ u i = b := by
      rcases Sym2.eq_iff.mp e with ⟨p,r⟩|⟨p,r⟩ <;> rcases supp t i h with z|z
      · exact .inl (z.trans p)
      · exact .inr (z.trans r)
      · exact .inr (z.trans p)
      · exact .inl (z.trans r)
    have h (i) : q i (f (0 : Fin 3)) + q i (f (1 : Fin 3)) = q i (f (2 : Fin 3)) := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add]
      exact (approximationByTUBlocks_aux_rhoEq f ((overQ q) i)).mp (congrFun rel i) rfl
    exact approximationByTUBlocks_aux_triPorts u (q.col ∘ f) _ a b c ab bc ca unit h
      (side 0 l) (side 1 d) (side 2 w) (fun _ ↦ rfl)

end

private def approximationByTUBlocks_aux_listSpec {s : ℕ} {T : Type} (Λ : TerminalList s)
    (q : T → Fin s → ℤ) : Prop :=
  Λ.grounded ∧ Λ.arity ≤ 3 ∧
  (∀ t, ∃ x ∈ Λ.entries, ∃ y ∈ Λ.entries, q t = x - y) ∧
  (∀ i j a b, i ≠ j → Λ.sign i = some a → Λ.sign j = some b →
    ∃ t, q t = signedUnit i a - signedUnit j b ∨ q t = -(signedUnit i a - signedUnit j b))

private theorem approximationByTUBlocks_aux_sound {s : ℕ} {U T : Type} [Fintype U]
    {v : Fin s ↪ U} {z : Fin s → ℤ} {q : T → Fin s → ℤ}
    (h : approximationByTUBlocks_aux_represents v z q) :
    approximationByTUBlocks_aux_listSpec (approximationByTUBlocks_aux_listOf z) q := by
  obtain ⟨unit,⟨S,bound,supp⟩,all,links⟩ := h
  refine ⟨rfl,approximationByTUBlocks_aux_arity v z S bound supp,fun t ↦ ?_,?_⟩
  · obtain ⟨a,b,eq⟩ := all t
    exact ⟨_,approximationByTUBlocks_aux_pointMem v z unit a,_,
      approximationByTUBlocks_aux_pointMem v z unit b,eq⟩
  · intro i j a b ne hi hj
    obtain ⟨ni,x⟩ := approximationByTUBlocks_aux_listSound v z i a hi
    obtain ⟨nj,y⟩ := approximationByTUBlocks_aux_listSound v z j b hj
    obtain ⟨t,eq⟩ := links i j ne ni nj
    rw [x,y] at eq
    exact ⟨t,by rw [neg_sub]; exact eq⟩

section

variable {n m k s : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {H : Graph (Y.ports E₀).Center}

private def approximationByTUBlocks_aux_terminals
    (Y : Charts n k) (E₀ : Set (Fin n)) (H : Graph (Y.ports E₀).Center)
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀)
    (Q : Matrix (Fin s) (Fin m) ℤ) (v : Fin s → Fin H.vertices) (i : Fin k) : TerminalList s :=
  approximationByTUBlocks_aux_listOf
    (approximationByTUBlocks_aux_weightOf (G := approximationByTUBlocks_aux_graphOn Y E₀ H e)
      (approximationByTUBlocks_aux_portIndex Y E₀ e i) Q v)

private theorem approximationByTUBlocks_aux_terminalSpec
    (good : ∀ i, (Y.block i).Good) (ports : (Y.ports E₀).PortEdges H)
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀)
    (P : (approximationByTUBlocks_aux_graphOn Y E₀ H e).Lift)
    (v : Fin s ≃ P.keep)
    (rel : ∀ i, overQ P.matrix *ᵥ (approximationByTUBlocks_aux_relations Y E₀ e i).val = 0)
    (i : Fin k) :
    let Q := P.matrix.submatrix v id
    approximationByTUBlocks_aux_listSpec
      (approximationByTUBlocks_aux_terminals Y E₀ H e Q (Subtype.val ∘ v) i)
      (Q.col ∘ approximationByTUBlocks_aux_portIndex Y E₀ e i) := by
  let G := approximationByTUBlocks_aux_graphOn Y E₀ H e
  let f := approximationByTUBlocks_aux_portIndex Y E₀ e i
  have eq (j) : (G.left (f j),G.right (f j)) = (H.left ((Y.ports E₀).port i j),
      H.right ((Y.ports E₀).port i j)) := by
    change (H.left (Sum.swap (e (e.symm _))),H.right (Sum.swap (e (e.symm _)))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have l (j) : G.left (f j) = H.left ((Y.ports E₀).port i j) := congrArg Prod.fst (eq j)
  have r (j) : G.right (f j) = H.right ((Y.ports E₀).port i j) := congrArg Prod.snd (eq j)
  apply approximationByTUBlocks_aux_sound (v := v.toEmbedding.trans (Function.Embedding.subtype _))
  refine approximationByTUBlocks_aux_liftRepresents f P v (good i).2.2.1 ?_ ?_
    (funext fun j ↦ congrFun (rel i) (v j))
  · intro j
    rw [l,r]
    exact (ports i).1 _
  · intro h
    obtain ⟨a,b,c,ab,bc,ca,edges⟩ := (ports i).2 (by
      change portCount (Y.block i).r = _
      rw [h]; rfl)
    refine ⟨a,b,c,ab,bc,ca,?_⟩
    refine Eq.trans (congrArg Set.range ?_) edges
    funext j
    exact congrArg (fun p ↦ s(p.1,p.2)) (eq j)

end

/-! ## Returning to the physical column labels -/

section

variable {X R T : Type} [Fintype X]

private theorem approximationByTUBlocks_aux_padded {M : Matrix R X ℤ} {B : Matrix T X ℤ}
    (tu : TU B) (h : ∀ i, (∀ j, M i j = 0) ∨ ∃ a, ∀ j, M i j = B a j)
    (all : ∀ a, ∃ i, ∀ j, M i j = B a j) :
    TU M ∧ kernel M = kernel B := by
  constructor
  · apply (isTotallyUnimodular_iff M).mpr
    intro k f g
    by_cases zero : ∃ i, ∀ j, M (f i) j = 0
    · obtain ⟨i,hi⟩ := zero
      rw [det_eq_zero_of_row_eq_zero i (fun j ↦ hi (g j))]
      exact ⟨0,rfl⟩
    choose a ha using fun i ↦ (h (f i)).resolve_left (fun z ↦ zero ⟨i,z⟩)
    have e : M.submatrix f g = B.submatrix a g := Matrix.ext fun i j ↦ ha i (g j)
    rw [e]
    exact (isTotallyUnimodular_iff B).mp tu _ _ _
  · ext x
    simp only [kernel,LinearMap.mem_ker,mulVecLin_apply,funext_iff,mulVec,Pi.zero_apply]
    constructor
    · intro hx a
      obtain ⟨i,e⟩ := all a
      simpa only [overQ,map_apply,e] using hx i
    · intro hx i
      rcases h i with z|⟨a,e⟩
      · simp [dotProduct,overQ,z]
      · simpa only [overQ,dotProduct,map_apply,e] using hx a

private def approximationByTUBlocks_aux_blockRule {s : ℕ} (M : Matrix R X ℤ)
    (P : Matrix (Fin s) X ℤ) (Λ : TerminalList s) : Prop :=
  TU M ∧ finrank ℚ ((kernel M).map (overQ P).mulVecLin) ≤ 2 ∧
    ∀ z, Circuit (kernel M) z → P *ᵥ z = 0 ∨
      ∃ x ∈ Λ.entries, ∃ y ∈ Λ.entries, P *ᵥ z = x - y

private theorem approximationByTUBlocks_aux_convert {n s : ℕ} (M : Matrix R (Fin n) ℤ)
    (P : Matrix (Fin s) (Fin n) ℤ) (Λ : TerminalList s)
    (U : Set (Fin n)) (F : Finset (Fin n)) (e : ↑F = U)
    (h : approximationByTUBlocks_aux_blockRule (M.submatrix id (Subtype.val : U → Fin n))
      (P.submatrix id (Subtype.val : U → Fin n)) Λ) :
    approximationByTUBlocks_aux_blockRule (M.submatrix id (Subtype.val : ↥F → Fin n))
      (P.submatrix id (Subtype.val : ↥F → Fin n)) Λ := by
  subst U
  convert h using 1

private theorem approximationByTUBlocks_aux_rankTwo {s r : ℕ} (A : Matrix (Fin r) X ℤ)
    (W : Matrix (Fin s) (Fin r) ℤ) (T : RationalSpace X) (hr : r ≤ 2) :
    finrank ℚ (T.map (overQ (W * A)).mulVecLin) ≤ 2 := by
  have sub : T.map (overQ (W * A)).mulVecLin ≤ LinearMap.range (overQ W).mulVecLin := by
    rintro _ ⟨x,_,rfl⟩
    refine ⟨overQ A *ᵥ x,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]
    exact congrArg (fun Z : Matrix (Fin s) X ℚ ↦ Z *ᵥ x)
      (Matrix.map_mul (L := W) (M := A) (f := Int.castRingHom ℚ)).symm
  exact (Submodule.finrank_mono sub).trans
    ((LinearMap.finrank_range_le _).trans (by simpa using hr))

end

section

variable {n m k p s : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {H : Graph (Y.ports E₀).Center}

private abbrev approximationByTUBlocks_aux_private (Y : Charts n k) := Σ i, Fin (Y.block i).b

private def approximationByTUBlocks_aux_systemOf (part : (Y.ports E₀).Partition)
    (H : Graph (Y.ports E₀).Center) (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀)
    (a : Fin p ≃ approximationByTUBlocks_aux_private Y)
    (Q : Matrix (Fin s) (Fin m) ℤ) (v : Fin s → Fin H.vertices) : TUBlocks n where
  m := p
  v := s
  t := k
  M := (privateCharts Y.block E₀).submatrix a
    (Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)).symm
  P := (approximationByTUBlocks_aux_restoreMatrix Y E₀ e Q * terminalRows Y.block E₀).submatrix id
    (Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)).symm
  part i := (Y.X i).toFinset
  Λ := approximationByTUBlocks_aux_terminals Y E₀ H e Q v

private theorem approximationByTUBlocks_aux_onPart (part : (Y.ports E₀).Partition)
    (i : Fin k) (x : Y.X i) :
    (Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)).symm x.val = .inl ⟨i,x⟩ :=
  (Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)).symm_apply_apply (.inl ⟨i,x⟩)

private theorem approximationByTUBlocks_aux_onFree (part : (Y.ports E₀).Partition) (x : E₀) :
    (Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)).symm x.val = .inr x :=
  (Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)).symm_apply_apply (.inr x)

private theorem approximationByTUBlocks_aux_localP (part : (Y.ports E₀).Partition)
    (W : Matrix (Fin s) (Channels Y.block E₀) ℤ) (i : Fin k) :
    let d := Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)
    ((W * terminalRows Y.block E₀).submatrix id d.symm).submatrix id
      (Subtype.val : Y.X i → Fin n) =
      W.submatrix id (fun t ↦ Sum.inl ⟨i,t⟩) * (Y.block i).A := by
  ext u y
  simp only [submatrix_apply,id_eq]
  rw [approximationByTUBlocks_aux_onPart part i y]
  simpa [terminalRows,vecMul,dotProduct,Matrix.mul_apply] using
    approximationByTUBlocks_aux_diagonal (fun j ↦ (Y.block j).A) (W u) i y

end

section

variable {n k p s : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    (part : (Y.ports E₀).Partition)
    (a : Fin p ≃ approximationByTUBlocks_aux_private Y)

private def approximationByTUBlocks_aux_privateRow (Y : Charts n k) (w : approximationByTUBlocks_aux_private Y)
    (j : Fin n) : ℤ :=
  if h : j ∈ Y.X w.1 then (Y.block w.1).T w.2 ⟨j,h⟩ else 0

private theorem approximationByTUBlocks_aux_offPart {ι E : Type} {Z : ι → Type}
    (B : ∀ i, Block (Z i)) {i j : ι} (x : Fin (B i).b) (y : Z j) (h : i ≠ j) :
    privateCharts B E ⟨i,x⟩ (.inl ⟨j,y⟩) = 0 := by
  simp [privateCharts,blockDiagonal'_apply_ne _ _ _ h]

private theorem approximationByTUBlocks_aux_privateRows :
    (privateCharts Y.block E₀).submatrix a (Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)).symm =
      Matrix.of (approximationByTUBlocks_aux_privateRow Y ∘ a) := by
  ext u j
  let d := Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)
  obtain ⟨w,hw⟩ := d.surjective j
  subst j
  change privateCharts Y.block E₀ (a u) (d.symm (d w)) = approximationByTUBlocks_aux_privateRow Y (a u) (d w)
  rw [Equiv.symm_apply_apply]
  rcases a u with ⟨i,b⟩
  rcases w with ⟨l,y⟩|x
  · by_cases h : i = l
    · subst l
      change _ = approximationByTUBlocks_aux_privateRow Y _ y.val
      simp [privateCharts,approximationByTUBlocks_aux_privateRow,y.property]
    · have hy : y.val ∉ Y.X i := fun hy ↦ Set.disjoint_left.mp (part.1 h) hy y.property
      change _ = approximationByTUBlocks_aux_privateRow Y _ y.val
      simp only [approximationByTUBlocks_aux_privateRow,dite_eq_right hy]
      exact approximationByTUBlocks_aux_offPart _ _ _ h
  · have eq : E₀ = (⋃ j, Y.X j)ᶜ := part.2
    have hx := Eq.mp (congrArg (fun U : Set (Fin n) ↦ x.val ∈ U) eq) x.property
    have hi : x.val ∉ Y.X i := fun h ↦ hx (Set.mem_iUnion.mpr ⟨i,h⟩)
    change _ = approximationByTUBlocks_aux_privateRow Y _ x.val
    simp [privateCharts,approximationByTUBlocks_aux_privateRow,hi]

private theorem approximationByTUBlocks_aux_localM (i : Fin k) (h : (Y.block i).Good) :
    let d := Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)
    let M := ((privateCharts Y.block E₀).submatrix a d.symm).submatrix id
      (Subtype.val : Y.X i → Fin n)
    TU M ∧ kernel M = kernel (Y.block i).T := by
  dsimp only
  apply approximationByTUBlocks_aux_padded h.1.1
  · intro u
    simp only [submatrix_apply,id_eq,approximationByTUBlocks_aux_onPart part i]
    rcases a u with ⟨l,b⟩
    by_cases eq : l = i
    · subst l
      exact .inr ⟨b,fun y ↦ by simp [privateCharts]⟩
    · exact .inl fun y ↦ approximationByTUBlocks_aux_offPart _ _ _ eq
  · intro b
    obtain ⟨u,hu⟩ := a.surjective ⟨i,b⟩
    exact ⟨u,fun y ↦ by simp only [submatrix_apply,id_eq,approximationByTUBlocks_aux_onPart part i,hu]; simp [privateCharts]⟩

include part in
private theorem approximationByTUBlocks_aux_freeP (W : Matrix (Fin s) (Channels Y.block E₀) ℤ) (x : E₀) :
    let d := Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)
    ((W * terminalRows Y.block E₀).submatrix id d.symm).col x.val = W.col (.inr x) := by
  funext u
  change (W * terminalRows Y.block E₀) u ((Equiv.ofBijective _
    (approximationByTUBlocks_aux_indexed Y E₀ part)).symm x.val) = W u (.inr x)
  rw [approximationByTUBlocks_aux_onFree part x]
  simpa [terminalRows,dotProduct,vecMul,Matrix.mul_apply] using approximationByTUBlocks_aux_untouched (fun j ↦ (Y.block j).A) (W u) x

end

section

variable {n m k p s : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {H : Graph (Y.ports E₀).Center}
    (part : (Y.ports E₀).Partition) (good : ∀ i, (Y.block i).Good)
    (ports : (Y.ports E₀).PortEdges H)
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀) (a : Fin p ≃ approximationByTUBlocks_aux_private Y)
    (P : (approximationByTUBlocks_aux_graphOn Y E₀ H e).Lift) (v : Fin s ≃ P.keep)
    (rel : ∀ i, overQ P.matrix *ᵥ (approximationByTUBlocks_aux_relations Y E₀ e i).val = 0)

include good ports rel in
private theorem approximationByTUBlocks_aux_blocksOK
    (full : LinearIndependent ℚ (overQ (approximationByTUBlocks_aux_restoreMatrix Y E₀ e (P.matrix.submatrix v id))).row)
    (i : Fin k) :
    let S := approximationByTUBlocks_aux_systemOf part H e a (P.matrix.submatrix v id) (Subtype.val ∘ v)
    approximationByTUBlocks_aux_blockRule (S.block i) (S.coupling i) (S.Λ i) := by
  let Q := P.matrix.submatrix v id
  let W := approximationByTUBlocks_aux_restoreMatrix Y E₀ e Q
  let S := approximationByTUBlocks_aux_systemOf part H e a Q (Subtype.val ∘ v)
  have h := approximationByTUBlocks_aux_terminalSpec good ports e P v rel i
  have eq : W * intervalSum Y.block E₀ = Q.submatrix id e.symm :=
    approximationByTUBlocks_aux_factorLift e good Q (fun l ↦ funext fun j ↦ congrFun (rel l) (v j))
  apply approximationByTUBlocks_aux_convert S.M S.P (S.Λ i) (Y.X i) _ (Set.coe_toFinset _)
  obtain ⟨tu,ker⟩ := approximationByTUBlocks_aux_localM part a i (good i)
  refine ⟨tu,?_,?_⟩
  · rw [show S.P.submatrix id (Subtype.val : Y.X i → Fin n) = _ from approximationByTUBlocks_aux_localP part W i]
    exact approximationByTUBlocks_aux_rankTwo _ _ _ (good i).2.2.1
  · intro z hz
    have hi : Circuit (kernel (Y.block i).T) z := ker ▸ hz
    have val : S.P.submatrix id (Subtype.val : Y.X i → Fin n) =
        (W * terminalRows Y.block E₀).submatrix id (fun y ↦ Sum.inl ⟨i,y⟩) := by
      ext j y
      exact congrArg ((W * terminalRows Y.block E₀) j) (approximationByTUBlocks_aux_onPart part i y)
    rw [val]
    have sub := (substitutingTerminalCoordinates Y.block good W full).2.1 i z hi
    rcases sub with zero|⟨t,ht⟩
    · exact .inl zero
    rw [eq] at ht
    obtain ⟨x,hx,y,hy,hxy⟩ := h.2.2.1 t
    rcases ht with pos|neg
    · exact .inr ⟨x,hx,y,hy,pos.trans hxy⟩
    · exact .inr ⟨y,hy,x,hx,neg.trans ((congrArg Neg.neg hxy).trans (neg_sub _ _))⟩

private theorem approximationByTUBlocks_aux_edgeOK (j : Fin n)
    (h : (approximationByTUBlocks_aux_systemOf part H e a (P.matrix.submatrix v id) (Subtype.val ∘ v)).EdgeColumn j) :
    ∃ f, (approximationByTUBlocks_aux_systemOf part H e a (P.matrix.submatrix v id) (Subtype.val ∘ v)).P.col j =
        (P.matrix.submatrix v id).col f := by
  have hj : j ∈ E₀ := by
    rw [show E₀ = (⋃ i, Y.X i)ᶜ from part.2]
    intro h'
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h'
    exact h i (Set.mem_toFinset.mpr hi)
  exact ⟨e.symm (.inr ⟨j,hj⟩),approximationByTUBlocks_aux_freeP part (approximationByTUBlocks_aux_restoreMatrix Y E₀ e
    (P.matrix.submatrix v id)) ⟨j,hj⟩⟩

end

section

variable {X Z U I : Type} {s : ℕ}

private theorem approximationByTUBlocks_aux_restack
    (M : Matrix I X ℤ) (P : Matrix (Fin s) X ℤ) (a : U ≃ I) (d : Z ≃ X)
    (hi : LinearIndependent ℚ (overQ (M.fromRows P)).row) :
    let R := (M.submatrix a d).fromRows (P.submatrix id d)
    LinearIndependent ℚ (overQ R).row ∧ row R = Replication.copies (row (M.fromRows P)) d := by
  let b := Equiv.sumCongr a (Equiv.refl (Fin s))
  let T := (M.fromRows P).submatrix id d
  have eq : (overQ ((M.submatrix a d).fromRows (P.submatrix id d))).row = (overQ T).row ∘ b := by
    funext i j
    cases i <;> rfl
  constructor
  · rw [eq]
    have ind : LinearIndependent ℚ (overQ T).row := hi.map' (Replication.read ℚ d)
      (LinearMap.ker_eq_bot.mpr (Replication.read_injective d.surjective))
    exact ind.comp b b.injective
  · rw [← approximationByTUBlocks_aux_copyRows,row,eq,b.surjective.range_comp]
    rfl

private theorem approximationByTUBlocks_aux_relabelBounds [Fintype X] [Fintype Z] {k : ℕ}
    {A B : RationalSpace X} (d : Z ≃ X) (close : dist A B ≤ k)
    (cap : μ B ≤ 2^k) (powers : ThreeRead.dyadic B) :
    dist (Replication.copies A d) (Replication.copies B d) ≤ k ∧
    μ (Replication.copies B d) ≤ 2^k ∧ ThreeRead.dyadic (Replication.copies B d) := by
  refine ⟨(Binary.distance_map_le A B (Replication.read ℚ d)).trans close,?_,?_⟩
  · rwa [approximationByTUBlocks_aux_replicateMu d.surjective]
  · rwa [ThreeRead.dyadic,Replication.spectrum_copies d.surjective]

private theorem approximationByTUBlocks_aux_rowRename (M : Matrix I X ℤ) (a : U ≃ I) :
    row (M.submatrix a id) = row M := by
  change Submodule.span ℚ (Set.range ((overQ M).row ∘ a)) = _
  rw [a.surjective.range_comp]
  rfl

end

section

variable {n m k p s : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {H : Graph (Y.ports E₀).Center}
    (part : (Y.ports E₀).Partition) (good : ∀ i, (Y.block i).Good)
    (ports : (Y.ports E₀).PortEdges H)
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀) (a : Fin p ≃ approximationByTUBlocks_aux_private Y)
    (P : (approximationByTUBlocks_aux_graphOn Y E₀ H e).Lift) (v : Fin s ≃ P.keep)
    (rel : ∀ i, overQ P.matrix *ᵥ (approximationByTUBlocks_aux_relations Y E₀ e i).val = 0)

include good ports rel in
private theorem approximationByTUBlocks_aux_formed {b : ℕ}
    (full : LinearIndependent ℚ (overQ (approximationByTUBlocks_aux_restoreMatrix Y E₀ e (P.matrix.submatrix v id))).row)
    (pack : P.pairs.PackingAtMost b)
    (shape : ∀ f, TUBlocks.EdgeShape ((P.matrix.submatrix v id).col f))
    (ind : (approximationByTUBlocks_aux_systemOf part H e a (P.matrix.submatrix v id) (Subtype.val ∘ v)).Independent) :
    let S := approximationByTUBlocks_aux_systemOf part H e a (P.matrix.submatrix v id) (Subtype.val ∘ v)
    S.EdgeForm ∧ S.linkGraph.PackingAtMost b := by
  let S := approximationByTUBlocks_aux_systemOf part H e a (P.matrix.submatrix v id) (Subtype.val ∘ v)
  have blocks := approximationByTUBlocks_aux_blocksOK part good ports e a P v rel full
  have lists := approximationByTUBlocks_aux_terminalSpec good ports e P v rel
  have edges := approximationByTUBlocks_aux_edgeOK part e a P v
  refine ⟨⟨ind,⟨fun i ↦ ⟨?_,(blocks i).1⟩,?_,?_⟩,?_,
    fun i ↦ ⟨(lists i).1,(lists i).2.1,(blocks i).2.1⟩,fun i ↦ (blocks i).2.2⟩,?_⟩
  · obtain ⟨x⟩ := (good i).2.1.nonempty
    exact ⟨x.val,Set.mem_toFinset.mpr x.property⟩
  · intro i j ne
    exact Finset.disjoint_left.mpr fun _ hi hj ↦
      Set.disjoint_left.mp (part.1 ne) (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
  · intro u
    refine ⟨(a u).1,fun j hj ↦ ?_⟩
    have off : j ∉ Y.X (a u).1 := fun h ↦ hj (Set.mem_toFinset.mpr h)
    have eq : S.M = _ := approximationByTUBlocks_aux_privateRows part a
    change S.M u j = 0
    rw [eq]
    change approximationByTUBlocks_aux_privateRow Y (a u) j = 0
    simp [approximationByTUBlocks_aux_privateRow,off]
  · intro j hj
    obtain ⟨f,hf⟩ := edges j hj
    rw [hf]
    exact shape f
  · apply approximationByTUBlocks_aux_packed P v pack S rfl edges
    intro i u w c d ne hu hw
    obtain ⟨t,ht⟩ := (lists i).2.2.2 u w c d ne hu hw
    exact ⟨approximationByTUBlocks_aux_portIndex Y E₀ e i t,ht⟩

end

section

variable {n m k p s : ℕ} {Y : Charts n k} {E₀ : Set (Fin n)}
    {H : Graph (Y.ports E₀).Center}
    (part : (Y.ports E₀).Partition) (good : ∀ i, (Y.block i).Good)
    (ports : (Y.ports E₀).PortEdges H)
    (e : Fin m ≃ approximationByTUBlocks_aux_edgesOf Y E₀) (a : Fin p ≃ approximationByTUBlocks_aux_private Y)
    (P : (approximationByTUBlocks_aux_graphOn Y E₀ H e).Lift) (v : Fin s ≃ P.keep)
    (rel : ∀ i, overQ P.matrix *ᵥ (approximationByTUBlocks_aux_relations Y E₀ e i).val = 0)

include good ports rel in
private theorem approximationByTUBlocks_aux_finalSpec {r b c₀ : ℕ}
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    (C : Matrix (Fin r) (Channels Y.block E₀) ℤ)
    (rep : row ((privateCharts Y.block E₀).fromRows (C * terminalRows Y.block E₀)) =
      Replication.copies L (approximationByTUBlocks_aux_flat Y E₀))
    (cost : b ≤ 4 * c₀ * defect L V) (pack : P.pairs.PackingAtMost b)
    (close : dist (row ((C * intervalSum Y.block E₀).submatrix id e)) (row P.matrix) ≤ b)
    (cap : μ (row P.matrix) ≤ 2^b) (powers : ThreeRead.dyadic (row P.matrix))
    (ind : LinearIndependent ℚ (overQ (P.matrix.submatrix v id)).row)
    (shape : ∀ f, TUBlocks.EdgeShape ((P.matrix.submatrix v id).col f)) :
    approximationByTUBlocks_aux_target c₀ L V (approximationByTUBlocks_aux_systemOf part H e a (P.matrix.submatrix v id) (Subtype.val ∘ v)).input := by
  let Q := P.matrix.submatrix v id
  let S := approximationByTUBlocks_aux_systemOf part H e a Q (Subtype.val ∘ v)
  let d := Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed Y E₀ part)
  let W := approximationByTUBlocks_aux_restoreMatrix Y E₀ e Q
  have eq : W * intervalSum Y.block E₀ = Q.submatrix id e.symm :=
    approximationByTUBlocks_aux_factorLift e good Q (fun l ↦ funext fun j ↦ congrFun (rel l) (v j))
  have full : LinearIndependent ℚ (overQ (W * intervalSum Y.block E₀)).row := by
    rw [eq]
    exact ind.map' (Replication.read ℚ e.symm)
      (LinearMap.ker_eq_bot.mpr (Replication.read_injective e.symm.surjective))
  have bounds := approximationByTUBlocks_aux_relabelBounds e.symm close cap powers
  rw [approximationByTUBlocks_aux_copyRows,Replication.copies_leftInverse _ e.apply_symm_apply,
    ← approximationByTUBlocks_aux_rowRename P.matrix v,← approximationByTUBlocks_aux_copyRows _ e.symm,← eq] at bounds
  obtain ⟨hw,hm,hc,hs,ht⟩ := approximationByTUBlocks_aux_restore Y.block good C W full bounds.1 bounds.2.1 bounds.2.2
  obtain ⟨hi,hr⟩ := approximationByTUBlocks_aux_restack (privateCharts Y.block E₀) (W * terminalRows Y.block E₀) a d.symm hm
  obtain ⟨ok,bound⟩ := approximationByTUBlocks_aux_formed part good ports e a P v rel hw pack shape hi
  refine ⟨S,b,ok,bound,cost,?_,?_,?_,rfl⟩
  all_goals
    rw [show S.space false = _ from hr]
    have ans := approximationByTUBlocks_aux_relabelBounds d.symm hc hs ht
    rw [show row ((privateCharts Y.block E₀).fromRows (C * terminalRows Y.block E₀)) =
      Replication.copies L d from rep,Replication.copies_leftInverse _ d.apply_symm_apply] at ans
  · exact ans.1
  · exact ans.2.1
  · exact ans.2.2

end

/-! ## Numbering variable-length arrays -/

section

open Graphic.Grid

variable {k : ℕ} (d : Fin k → ℕ)

private def approximationByTUBlocks_aux_cells : Set (Fin (k * ∑ j, d j)) :=
  {i | (Graphic.Grid.col i).val < d (Graphic.Grid.row i)}

private abbrev approximationByTUBlocks_aux_length := (approximationByTUBlocks_aux_cells d).toFinset.card

private def approximationByTUBlocks_aux_number : Fin (approximationByTUBlocks_aux_length d) ≃ (Σ j, Fin (d j)) :=
  (approximationByTUBlocks_aux_labelsOf (approximationByTUBlocks_aux_cells d)).trans {
    toFun := fun i ↦ ⟨Graphic.Grid.row i.val,⟨(Graphic.Grid.col i.val).val,i.property⟩⟩
    invFun := fun j ↦ ⟨pack j.1 (j.2.castLE (Finset.single_le_sum
        (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))),by
      simp [approximationByTUBlocks_aux_cells]⟩
    left_inv := by
      intro i
      apply Subtype.ext
      exact pack_rc i.val
    right_inv := by
      rintro ⟨j,t⟩
      simp
      exact (Fin.heq_ext_iff (by simp)).mpr rfl
  }

end

section

variable {Ω : Type} {E : Env Ω} {k : Ω → ℕ} {d : ∀ i, Fin (k i) → ℕ}

private theorem approximationByTUBlocks_aux_flatten {x : ∀ i j, Fin (d i j) → Value}
    (h : SP E (fun i ↦ .vec (k i) fun j ↦ .vec (d i j) (x i j))) :
    SP E (fun i ↦ .vec (approximationByTUBlocks_aux_length (d i)) fun l ↦
      x i (approximationByTUBlocks_aux_number (d i) l).1 (approximationByTUBlocks_aux_number (d i) l).2) := by
  let w := fun i ↦ ∑ j, d i j
  have size : SP E (fun i ↦ .idx (w i)) :=
    h.len.sumIdx (x := d) fun _ f j ↦ ((h.pull f).get (i := fun i ↦ i.2) j).len
  have mask : SP E (fun i ↦ .vec (k i * w i) fun a ↦ .bit (decide (a ∈ approximationByTUBlocks_aux_cells (d i)))) := by
    refine (h.len.mul size).vec fun F f a ↦ ?_
    have l := (h.len.pull f).gridRow (size.pull f) a
    have t := (size.pull f).unpackVertex (h.len.pull f) a
    exact (t.lt ((h.pull f).get (i := fun i ↦ Graphic.Grid.row i.2) l).len).iff fun _ ↦ Iff.rfl
  have ids := approximationByTUBlocks_aux_ids (X := fun i ↦ approximationByTUBlocks_aux_cells (d i)) mask
  refine ids.len.vec fun F f j ↦ ?_
  let y := fun i : Steps (fun i ↦ approximationByTUBlocks_aux_length (d i)) ↦ approximationByTUBlocks_aux_number (d i.1) i.2
  have a := (ids.pull f).get (i := fun i ↦ i.2) j
  have l := (h.len.pull f).gridRow (size.pull f) a
  have t := (size.pull f).unpackVertex (h.len.pull f) a
  exact ((h.pull f).get (i := fun i ↦ (y i).1) l).get (i := fun i ↦ (y i).2) t

end

section

variable {n k : ℕ} (d : Fin k → ℕ) (X : Set (Fin n))

private abbrev approximationByTUBlocks_aux_total := approximationByTUBlocks_aux_length d + X.toFinset.card

private def approximationByTUBlocks_aux_orderAll : Fin (approximationByTUBlocks_aux_total d X) ≃ ((Σ j, Fin (d j)) ⊕ ↥X) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (approximationByTUBlocks_aux_number d) (approximationByTUBlocks_aux_labelsOf X))

private theorem approximationByTUBlocks_aux_orderLeft (j : Fin k) (t : Fin (d j)) :
    ((approximationByTUBlocks_aux_orderAll d X).symm (.inl ⟨j,t⟩)).val =
      ((approximationByTUBlocks_aux_number d).symm ⟨j,t⟩).val := by
  simp [approximationByTUBlocks_aux_orderAll]

private theorem approximationByTUBlocks_aux_orderRight (x : X) :
    ((approximationByTUBlocks_aux_orderAll d X).symm (.inr x)).val =
      approximationByTUBlocks_aux_length d + ((approximationByTUBlocks_aux_labelsOf X).symm x).val := by
  simp [approximationByTUBlocks_aux_orderAll]

end

section

variable {Ω : Type} {E : Env Ω} {k n : Ω → ℕ} {d : ∀ i, Fin (k i) → ℕ}
    {X : ∀ i, Set (Fin (n i))}

private theorem approximationByTUBlocks_aux_orderCode
    (x : ∀ i, ((Σ j, Fin (d i j)) ⊕ ↥(X i)) → Value)
    (l : SP E (fun i ↦ .vec (k i) fun j ↦ .vec (d i j) fun t ↦ x i (.inl ⟨j,t⟩)))
    (r : SP E (fun i ↦ .vec (X i).toFinset.card fun a ↦
      x i (.inr (approximationByTUBlocks_aux_labelsOf (X i) a)))) :
    SP E (fun i ↦ .vec (approximationByTUBlocks_aux_total (d i) (X i)) fun a ↦
      x i (approximationByTUBlocks_aux_orderAll (d i) (X i) a)) := by
  refine ((approximationByTUBlocks_aux_flatten (d := d) (x := fun i j t ↦ x i (.inl ⟨j,t⟩)) l).appendArray r).congr
    fun i ↦ congrArg (Value.vec _) ?_
  funext a
  induction a using Fin.addCases <;> simp [approximationByTUBlocks_aux_orderAll]

private theorem approximationByTUBlocks_aux_backCode
    (h : SP E (fun i ↦ .vec (k i) fun j ↦ .idx (d i j))) :
    SP E (fun i ↦ .vec (k i) fun j ↦ .indices fun t : Fin (d i j) ↦
      ((approximationByTUBlocks_aux_number (d i)).symm ⟨j,t⟩).val) := by
  let w := fun i ↦ ∑ j, d i j
  have size : SP E (fun i ↦ .idx (w i)) := h.sumIdxArray
  have mask : SP E (fun i ↦ .vec (k i * w i) fun a ↦ .bit (decide (a ∈ approximationByTUBlocks_aux_cells (d i)))) := by
    refine (h.len.mul size).vec fun F f a ↦ ?_
    have l := (h.len.pull f).gridRow (size.pull f) a
    have t := (size.pull f).unpackVertex (h.len.pull f) a
    exact (t.lt ((h.pull f).get (i := fun i ↦ Graphic.Grid.row i.2) l)).iff fun _ ↦ Iff.rfl
  have ids := approximationByTUBlocks_aux_ids (X := fun i ↦ approximationByTUBlocks_aux_cells (d i)) mask
  refine h.len.vec fun F f j ↦ ?_
  refine ((h.pull f).get (i := fun i ↦ i.2) j).vec fun G g t ↦ ?_
  let u := fun i : Steps (fun i : Steps k ↦ d i.1 i.2) ↦
    (approximationByTUBlocks_aux_number (d i.1.1)).symm ⟨i.1.2,i.2⟩
  let y := fun i : Steps (fun i : Steps k ↦ d i.1 i.2) ↦ approximationByTUBlocks_aux_labelsOf (approximationByTUBlocks_aux_cells (d i.1.1)) (u i)
  have key : SP G (fun i ↦ .idx (y i).val.val) := by
    let a := fun i : Steps (fun i : Steps k ↦ d i.1 i.2) ↦ (y i).val
    have code := (size.pull (g.trans f)).packIndex
      (i := fun i ↦ i.1.2) (v := fun i ↦ Graphic.Grid.col (a i)) (j.pull g)
    have hv (i) : Graphic.Grid.row (a i) = i.1.2 ∧ (Graphic.Grid.col (a i)).val = i.2.val := by
      have he := (approximationByTUBlocks_aux_number (d i.1.1)).apply_symm_apply ⟨i.1.2,i.2⟩
      exact ⟨congrArg Sigma.fst he,congrArg (fun j ↦ j.2.val) he⟩
    refine (code (t.congr fun i ↦ congrArg Value.idx (hv i).2.symm)).congr fun i ↦ ?_
    rw [← (hv i).1]
    exact congrArg (fun l ↦ Value.idx l.val) (Graphic.Grid.pack_rc (a i))
  refine (approximationByTUBlocks_aux_inverseLabel (E := G) (X := fun i ↦ approximationByTUBlocks_aux_cells (d i.1.1)) (y := y)
    (ids.pull (g.trans f)) key).congr fun i ↦ ?_
  simp [y,u]

end

section

variable {Ω : Type} {E : Env Ω} {m r : Ω → ℕ}
    {f : ∀ i, Fin (portCount (r i)) → Fin (m i)}

private theorem approximationByTUBlocks_aux_rhoCode
    (size : SP E (fun i ↦ .idx (m i))) (rank : SP E (fun i ↦ .idx (r i)))
    (keys : SP E (fun i ↦ .indices fun t ↦ (f i t).val)) :
    SP E (fun i ↦ .fractions (approximationByTUBlocks_aux_rho (f i))) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine (rank.eq (Run.const E 2)).branchOn ?_ ?_
    · intro F g
      let T := {i // r i = 2}
      let a := fun (i : T) ↦ f i.val ∘ approximationByTUBlocks_aux_triAt i.property
      have key (t : Fin 3) : SP F (fun i ↦ .idx (a i t).val) :=
        (keys.pull g).get (i := fun i ↦ approximationByTUBlocks_aux_triAt i.property t) (Run.const F t.val)
      refine (size.pull g).vec fun G h j ↦ ?_
      have u (t : Fin 3) := (j.eqFin ((key t).pull h)).iteQ (Run.oneQ G) (Run.zeroQ G)
      refine (((u 0).addQ (u 1)).subQ (u 2)).congr fun i ↦ ?_
      simp [approximationByTUBlocks_aux_rho,i.1.property,Pi.single_apply,a]
    · intro F g
      refine (size.pull g).vec fun G _ _ ↦ (Run.zeroQ G).congr fun i ↦ ?_
      simp [approximationByTUBlocks_aux_rho,i.1.property]
  · refine size.vec fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ ?_
    simp [approximationByTUBlocks_aux_rho]

end

section

variable {n k : ℕ} (Y : Charts n k) (E₀ : Set (Fin n))

private abbrev approximationByTUBlocks_aux_counts := fun i ↦ portCount (Y.block i).r

private abbrev approximationByTUBlocks_aux_edgeCount := approximationByTUBlocks_aux_total (approximationByTUBlocks_aux_counts Y) E₀

private abbrev approximationByTUBlocks_aux_enum := approximationByTUBlocks_aux_orderAll (approximationByTUBlocks_aux_counts Y) E₀

private abbrev approximationByTUBlocks_aux_numberRows := approximationByTUBlocks_aux_number fun j ↦ (Y.block j).b

private abbrev approximationByTUBlocks_aux_key := approximationByTUBlocks_aux_portIndex Y E₀ (approximationByTUBlocks_aux_enum Y E₀)

private abbrev approximationByTUBlocks_aux_net (H : Graph (Y.ports E₀).Center) :=
  approximationByTUBlocks_aux_graphOn Y E₀ H (approximationByTUBlocks_aux_enum Y E₀)

end

section

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ} {Y : ∀ i, Charts (n i) (k i)}
    {E₀ : ∀ i, Set (Fin (n i))}
    {H : ∀ i, Graph ((Y i).ports (E₀ i)).Center}

private theorem approximationByTUBlocks_aux_keysCode
    (sizes : SP E (fun i ↦ .vec (k i) fun j ↦ .idx (approximationByTUBlocks_aux_counts (Y i) j))) :
    SP E (fun i ↦ .vec (k i) fun j ↦ .indices fun t ↦
      (approximationByTUBlocks_aux_key (Y i) (E₀ i) j t).val) := by
  refine (approximationByTUBlocks_aux_backCode (d := fun i ↦ approximationByTUBlocks_aux_counts (Y i)) sizes).congr fun i ↦ ?_
  simp only [approximationByTUBlocks_aux_key,approximationByTUBlocks_aux_portIndex,approximationByTUBlocks_aux_enum,approximationByTUBlocks_aux_orderLeft]

private theorem approximationByTUBlocks_aux_endCode
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i))) :
    SP E (fun i ↦ .vec (approximationByTUBlocks_aux_edgeCount (Y i) (E₀ i)) (approximationByTUBlocks_aux_ends (approximationByTUBlocks_aux_net (Y i) (E₀ i) (H i)))) := by
  have ids := approximationByTUBlocks_aux_ids (X := E₀) data.fst.fst
  refine approximationByTUBlocks_aux_orderCode (d := fun i ↦ approximationByTUBlocks_aux_counts (Y i)) (X := E₀)
    (fun i j ↦ approximationByTUBlocks_aux_ends (H i) j.swap) data.snd.snd.snd ?_
  refine ids.len.vec fun F f a ↦ ?_
  let x := fun i : Steps (fun i ↦ (E₀ i).toFinset.card) ↦ approximationByTUBlocks_aux_labelsOf (E₀ i.1) i.2
  have j := (ids.pull f).get (i := fun i ↦ i.2) a
  refine ((data.snd.snd.fst.pull f).get (i := fun i ↦ (x i).val) j).congr fun i ↦ ?_
  exact dite_eq_left (x i).property

private theorem approximationByTUBlocks_aux_relCode
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i))) :
    SP E (fun i ↦ .vec (k i) fun j ↦ .fractions (approximationByTUBlocks_aux_relations (Y i) (E₀ i)
      (approximationByTUBlocks_aux_enum (Y i) (E₀ i)) j)) := by
  have sizes : SP E (fun i ↦ .vec (k i) fun j ↦ .idx (approximationByTUBlocks_aux_counts (Y i) j)) :=
    data.snd.snd.snd.len.vec fun _ f j ↦ ((data.snd.snd.snd.pull f).get (i := fun i ↦ i.2) j).len
  have keys := approximationByTUBlocks_aux_keysCode (Y := Y) (E₀ := E₀) sizes
  have len := (approximationByTUBlocks_aux_endCode (Y := Y) (E₀ := E₀) (H := H) data).len
  refine keys.len.vec fun F f j ↦ ?_
  exact approximationByTUBlocks_aux_rhoCode (E := F) (r := fun i ↦ ((Y i.1).block i.2).r)
    (f := fun i ↦ approximationByTUBlocks_aux_key (Y i.1) (E₀ i.1) i.2) (size := len.pull f)
    ((data.snd.fst.pull f).get (i := fun i ↦ i.2) j).snd.snd.len
    ((keys.pull f).get (i := fun i ↦ i.2) j)

end

section

variable {Ω : Type} {E : Env Ω} {m r s : Ω → ℕ}
    {G : ∀ i, Graph (Fin (m i))}
    {f : ∀ i, Fin (portCount (r i)) → Fin (m i)}
    {Q : ∀ i, Matrix (Fin (s i)) (Fin (m i)) ℤ}
    {v : ∀ i, Fin (s i) → Fin (G i).vertices} {u : ∀ i, Fin (s i)}

private theorem approximationByTUBlocks_aux_weightCode
    (rank : SP E (fun i ↦ .idx (r i)))
    (keys : SP E (fun i ↦ .indices fun t ↦ (f i t).val))
    (ends : SP E (fun i ↦ .vec (m i) (approximationByTUBlocks_aux_ends (G i))))
    (vert : SP E (fun i ↦ .idx (v i (u i)).val))
    (mat : SP E (fun i ↦ .integerVector (Q i (u i)))) :
    SP E (fun i ↦ .rat (approximationByTUBlocks_aux_weightOf (G := G i) (f i) (Q i) (v i) (u i))) := by
  refine (rank.eq (Run.const E 2)).branchOn ?_ ?_
  · intro F g
    let T := {i // r i = 2}
    let a := fun (i : T) ↦ f i.val ∘ approximationByTUBlocks_aux_triAt i.property
    have key (t : Fin 3) : SP F (fun i ↦ .idx (a i t).val) :=
      (keys.pull g).get (i := fun i ↦ approximationByTUBlocks_aux_triAt i.property t) (Run.const F t.val)
    have x := (mat.pull g).entry (j := fun i ↦ a i 0) (key 0)
    have y := (mat.pull g).entry (j := fun i ↦ a i 1) (key 1)
    refine ((x.eqQ (Run.zeroQ F)).iteQ y.negQ
      ((y.eqQ (Run.zeroQ F)).iteQ x x.negQ)).congr fun i ↦ ?_
    simp [approximationByTUBlocks_aux_weightOf,a,i.property,apply_ite (Int.cast : ℤ → ℚ)]
  · intro F g
    refine ((rank.pull g).eq (Run.one F)).branchOn ?_ ?_
    · intro D h
      let T := {i : {i // ¬ r i = 2} // r i.val = 1}
      let t := fun i : T ↦ (⟨0,by rw [i.property]; decide⟩ : Fin (portCount (r i.1.1)))
      let a := fun i : T ↦ f i.1.1 (t i)
      have key : SP D (fun i ↦ .idx (a i).val) :=
        (keys.pull (h.trans g)).get (i := t) (Run.zero D)
      have x := (mat.pull (h.trans g)).entry (j := a) key
      have b := ((ends.pull (h.trans g)).get (i := a) key).fst
      refine (((vert.pull (h.trans g)).eqFin b).iteQ x x.negQ).congr fun i ↦ ?_
      simp [approximationByTUBlocks_aux_weightOf,i.property,a,t,apply_ite (Int.cast : ℤ → ℚ)]
    · intro D _
      refine (Run.zeroQ D).congr fun i ↦ ?_
      simp [approximationByTUBlocks_aux_weightOf,i.1.property,i.property]

private theorem approximationByTUBlocks_aux_terminalSignCode {z : Ω → ℤ} (h : SP E (fun i ↦ .rat (z i))) :
    SP E (fun i ↦ .pair (.bit (approximationByTUBlocks_aux_signOf (z i)).isSome)
      (.bit (decide (approximationByTUBlocks_aux_signOf (z i) = some (-1))))) := by
  have pos := h.eqQ (Run.oneQ E)
  have neg := h.eqQ (Run.oneQ E).negQ
  refine ((pos.disj neg).both neg).congr fun i ↦ ?_
  by_cases a : z i = 1
  · norm_num [a,approximationByTUBlocks_aux_signOf,show (1 : ℤˣ) ≠ -1 by decide]
  by_cases b : z i = -1
  · simp [b,approximationByTUBlocks_aux_signOf]
  have w : (z i : ℚ) ≠ -1 := by exact_mod_cast b
  simp [approximationByTUBlocks_aux_signOf,a,b,w]

end

section

variable {Ω : Type} {E : Env Ω} {n k s : Ω → ℕ} {Y : ∀ i, Charts (n i) (k i)}
    {E₀ : ∀ i, Set (Fin (n i))}
    {H : ∀ i, Graph ((Y i).ports (E₀ i)).Center}
    {Q : ∀ i, Matrix (Fin (s i)) (Fin (approximationByTUBlocks_aux_edgeCount (Y i) (E₀ i))) ℤ}
    {v : ∀ i, Fin (s i) → Fin (H i).vertices}

private theorem approximationByTUBlocks_aux_listCode
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i)))
    (verts : SP E (fun i ↦ .indices fun j ↦ (v i j).val))
    (mat : SP E (fun i ↦ .integerMatrix (Q i))) :
    SP E (fun i ↦ .vec (k i) fun j ↦ .pair (.mask ((Y i).X j).toFinset)
      (approximationByTUBlocks_aux_terminals (Y i) (E₀ i) (H i) (approximationByTUBlocks_aux_enum (Y i) (E₀ i)) (Q i) (v i) j).input) := by
  have sizes : SP E (fun i ↦ .vec (k i) fun j ↦ .idx (approximationByTUBlocks_aux_counts (Y i) j)) :=
    data.snd.snd.snd.len.vec fun _ f j ↦ ((data.snd.snd.snd.pull f).get (i := fun i ↦ i.2) j).len
  have keys := approximationByTUBlocks_aux_keysCode (Y := Y) (E₀ := E₀) sizes
  have ends := approximationByTUBlocks_aux_endCode (Y := Y) (E₀ := E₀) (H := H) data
  refine keys.len.vec fun F f j ↦ ?_
  have mask : SP F (fun i ↦ .mask ((Y i.1).X i.2).toFinset) :=
    ((data.fst.snd.pull f).get (i := fun i ↦ i.2) j).congr fun i ↦ by
      refine congrArg (Value.vec _) ?_
      funext y
      by_cases h : y ∈ (Y i.1).X i.2 <;> simp [Charts.ports,h]
  refine mask.both (Q := fun _ _ ↦ True) ((Run.yes F).both (Q := fun _ _ ↦ True) ?_)
  have r := ((data.snd.fst.pull f).get (i := fun i ↦ i.2) j).snd.snd.len
  have ls := (keys.pull f).get (i := fun i ↦ i.2) j
  refine (verts.len.pull f).vec fun D g a ↦ ?_
  exact approximationByTUBlocks_aux_terminalSignCode (approximationByTUBlocks_aux_weightCode (E := D)
    (G := fun i ↦ approximationByTUBlocks_aux_net (Y i.1.1) (E₀ i.1.1) (H i.1.1))
    (r := fun i ↦ ((Y i.1.1).block i.1.2).r)
    (f := fun i ↦ approximationByTUBlocks_aux_key (Y i.1.1) (E₀ i.1.1) i.1.2)
    (Q := fun i ↦ Q i.1.1) (v := fun i ↦ v i.1.1) (u := fun i ↦ i.2)
    (r.pull g) (ls.pull g) (ends.pull (g.trans f))
    ((verts.pull (g.trans f)).get (i := fun i ↦ i.2) a)
    ((mat.pull (g.trans f)).get (i := fun i ↦ i.2) a))

end

section

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ} {Y : ∀ i, Charts (n i) (k i)}
    {E₀ : ∀ i, Set (Fin (n i))}
    {H : ∀ i, Graph ((Y i).ports (E₀ i)).Center}

private theorem approximationByTUBlocks_aux_privCode
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i))) :
    SP E (fun i ↦ .vec (approximationByTUBlocks_aux_length fun j ↦ ((Y i).block j).b) fun w ↦
      .integerVector (approximationByTUBlocks_aux_privateRow (Y i) (approximationByTUBlocks_aux_numberRows (Y i) w))) := by
  refine approximationByTUBlocks_aux_flatten (d := fun i j ↦ ((Y i).block j).b)
    (x := fun i j t ↦ .integerVector (approximationByTUBlocks_aux_privateRow (Y i) ⟨j,t⟩)) ?_
  refine data.snd.fst.len.vec fun F f j ↦ ?_
  have mask := (data.fst.snd.pull f).get (i := fun i ↦ i.2) j
  have ids := approximationByTUBlocks_aux_ids (X := fun i : Steps k ↦ (Y i.1).X i.2) mask
  have mat := ((data.snd.fst.pull f).get (i := fun i ↦ i.2) j).snd.fst
  refine mat.len.vec fun G g t ↦ (mask.len.pull g).vec fun D h x ↦ ?_
  have onPart : SP D (fun i ↦ .bit (decide (i.2 ∈ (Y i.1.1.1).X i.1.1.2))) :=
    (mask.pull (h.trans g)).get (i := fun i ↦ i.2) x
  refine onPart.branchOn ?_ ?_
  · intro R l
    have idx := approximationByTUBlocks_aux_inverseLabel (E := R) (X := fun i ↦ (Y i.1.1.1.1).X i.1.1.1.2)
      (y := fun i ↦ ⟨i.1.2,i.property⟩) (ids.pull (l.trans (h.trans g))) (x.pull l)
    have b := ((mat.pull g).get (i := fun i ↦ i.2) t).pull (l.trans h)
    refine (b.entry (j := fun i ↦ (approximationByTUBlocks_aux_labelsOf ((Y i.1.1.1.1).X i.1.1.1.2)).symm
      ⟨i.1.2,i.property⟩) idx).congr fun i ↦ ?_
    simp [approximationByTUBlocks_aux_privateRow,approximationByTUBlocks_aux_rename,i.property]
  · intro R _
    exact (Run.zeroQ R).congr fun i ↦ by simp [approximationByTUBlocks_aux_privateRow,i.property]

private theorem approximationByTUBlocks_aux_blockDot {m r : Ω → ℕ} {X : ∀ i, Set (Fin (n i))}
    {A : ∀ i, Matrix (Fin (r i)) (X i) ℤ}
    {x : ∀ i, X i} {q : ∀ i, Fin (m i) → ℤ}
    {f : ∀ i, Fin (portCount (r i)) → Fin (m i)}
    (mask : SP E (fun i ↦ .vec (n i) fun y ↦ .bit (decide (y ∈ X i))))
    (mat : SP E (fun i ↦ .integerMatrix ((A i).submatrix id (approximationByTUBlocks_aux_labelsOf (X i)))))
    (keys : SP E (fun i ↦ .indices fun a ↦ (f i a).val))
    (vec : SP E (fun i ↦ .integerVector (q i)))
    (pos : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .rat (((fun t : Fin (r i) ↦ q i (f i
      ⟨t.val,by have := t.isLt; unfold portCount; split <;> omega⟩)) ᵥ* A i) (x i))) := by
  let u := fun i ↦ (approximationByTUBlocks_aux_labelsOf (X i)).symm (x i)
  let p := fun i (t : Fin (r i)) ↦ (⟨t.val,by have := t.isLt; unfold portCount; split <;> omega⟩ :
    Fin (portCount (r i)))
  have idx := approximationByTUBlocks_aux_inverseLabel (X := X) (y := x) (approximationByTUBlocks_aux_ids (X := X) mask) pos
  have row : SP E (fun i ↦ .rats fun t ↦ q i (f i (p i t))) := by
    refine mat.len.vector fun F g t ↦ ?_
    exact (vec.pull g).entry (j := fun i : Steps r ↦ f i.1 (p i.1 i.2))
      ((keys.pull g).get (i := fun i ↦ p i.1 i.2) t)
  have col : SP E (fun i ↦ .rats fun t ↦ A i t (x i)) := by
    refine mat.len.vector fun F g t ↦ ?_
    refine (((mat.pull g).get (i := fun i ↦ i.2) t).entry
      (j := fun i ↦ u i.1) (idx.pull g)).congr fun i ↦ ?_
    simp [u]
  refine (row.dot col).congr fun i ↦ ?_
  simp [vecMul,dotProduct,p]

end

section

variable {Ω : Type} {E : Env Ω} {n k s : Ω → ℕ} {Y : ∀ i, Charts (n i) (k i)}
    {E₀ : ∀ i, Set (Fin (n i))}
    {H : ∀ i, Graph ((Y i).ports (E₀ i)).Center}
    {Q : ∀ i, Matrix (Fin (s i)) (Fin (approximationByTUBlocks_aux_edgeCount (Y i) (E₀ i))) ℤ}

private theorem approximationByTUBlocks_aux_coupleCode
    {u : ∀ i, Fin (s i)} {x : ∀ i, Fin (n i)}
    (part : ∀ i, ((Y i).ports (E₀ i)).Partition)
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i)))
    (vec : SP E (fun i ↦ .integerVector (Q i (u i))))
    (pos : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦
      let d := Equiv.ofBijective _ (approximationByTUBlocks_aux_indexed (Y i) (E₀ i) (part i))
      let W := approximationByTUBlocks_aux_restoreMatrix (Y i) (E₀ i) (approximationByTUBlocks_aux_enum (Y i) (E₀ i)) (Q i)
      .rat ((W * terminalRows (Y i).block (E₀ i)) (u i) (d.symm (x i)))) := by
  let e := fun i ↦ approximationByTUBlocks_aux_enum (Y i) (E₀ i)
  let W := fun i ↦ approximationByTUBlocks_aux_restoreMatrix (Y i) (E₀ i) (e i) (Q i)
  have sizes : SP E (fun i ↦ .vec (k i) fun j ↦ .idx (approximationByTUBlocks_aux_counts (Y i) j)) :=
    data.snd.snd.snd.len.vec fun _ f j ↦ ((data.snd.snd.snd.pull f).get (i := fun i ↦ i.2) j).len
  have keys := approximationByTUBlocks_aux_keysCode (Y := Y) (E₀ := E₀) sizes
  have free : SP E (fun i ↦ .bit (decide (x i ∈ E₀ i))) := data.fst.fst.get (i := x) pos
  refine free.branchOn ?_ ?_
  · intro F f
    let y := fun i : {i // x i ∈ E₀ i} ↦ (⟨x i.1,i.property⟩ : E₀ i.1)
    have ids := approximationByTUBlocks_aux_ids (X := E₀) data.fst.fst
    have a := approximationByTUBlocks_aux_inverseLabel (E := F) (X := fun i ↦ E₀ i.1)
      (y := y) (ids.pull f) (pos.pull f)
    have len := (approximationByTUBlocks_aux_flatten (d := fun i ↦ approximationByTUBlocks_aux_counts (Y i))
      (x := fun i j t ↦ .idx (approximationByTUBlocks_aux_key (Y i) (E₀ i) j t).val) keys).len
    have key : SP F (fun i ↦ .idx ((e i.1).symm (.inr (y i))).val) :=
      ((len.pull f).add a).congr fun i ↦ congrArg Value.idx (approximationByTUBlocks_aux_orderRight _ _ _).symm
    have result := (vec.pull f).entry
      (j := fun i : {i // x i ∈ E₀ i} ↦ (e i.1).symm (.inr (y i))) key
    refine result.congr fun i ↦ ?_
    exact congrArg (fun z : ℤ ↦ Value.rat z)
      (congrFun (approximationByTUBlocks_aux_freeP (part i.1) (W i.1) (y i)) (u i.1)).symm
  · intro F f
    let T := {i // ¬ x i ∈ E₀ i}
    have ex (i : T) : ∃ j, x i.1 ∈ (Y i.1).X j := by
      have h := i.property
      rw [show E₀ i.1 = (⋃ j, (Y i.1).X j)ᶜ from (part i.1).2] at h
      exact Set.mem_iUnion.mp (not_not.mp h)
    let j := fun i ↦ pick (ex i)
    let y := fun i : T ↦ (⟨x i.1,pick_spec (ex i)⟩ : (Y i.1).X (j i))
    have key : SP F (fun i ↦ .idx (j i).val) := by
      refine (sizes.len.pull f).selectIndex ex fun G g b ↦ ?_
      exact ((data.fst.snd.pull (g.trans f)).get (i := fun i ↦ i.2) b).get
        (i := fun i ↦ x i.1.1) (pos.pull (g.trans f))
    have h := approximationByTUBlocks_aux_blockDot (E := F) (X := fun i ↦ (Y i.1).X (j i))
      (A := fun i ↦ ((Y i.1).block (j i)).A) (x := y) (q := fun i ↦ Q i.1 (u i.1))
      (f := fun i ↦ approximationByTUBlocks_aux_key (Y i.1) (E₀ i.1) (j i))
      ((data.fst.snd.pull f).get (i := j) key)
      ((data.snd.fst.pull f).get (i := j) key).snd.snd
      ((keys.pull f).get (i := j) key) (vec.pull f) (pos.pull f)
    refine h.congr fun i ↦ ?_
    exact congrArg (fun z : ℤ ↦ Value.rat z)
      (congrArg (fun M ↦ M (u i.1) (y i)) (approximationByTUBlocks_aux_localP (part i.1) (W i.1) (j i))).symm

end

section

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
    {Y : ∀ i, Charts (n i) (k i)} {E₀ : ∀ i, Set (Fin (n i))}
    {H : ∀ i, Graph ((Y i).ports (E₀ i)).Center}
    {P : ∀ i, (approximationByTUBlocks_aux_net (Y i) (E₀ i) (H i)).Lift}

private theorem approximationByTUBlocks_aux_outputCode
    (part : ∀ i, ((Y i).ports (E₀ i)).Partition)
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i)))
    (out : SP E (fun i ↦ (P i).output)) :
    SP E (fun i ↦
      let v := approximationByTUBlocks_aux_labelsOf (P i).keep
      (approximationByTUBlocks_aux_systemOf (part i) (H i) (approximationByTUBlocks_aux_enum (Y i) (E₀ i)) (approximationByTUBlocks_aux_numberRows (Y i))
        ((P i).matrix.submatrix v id) (Subtype.val ∘ v)).input) := by
  let v := fun i ↦ approximationByTUBlocks_aux_labelsOf (P i).keep
  let Q := fun i ↦ (P i).matrix.submatrix (v i) id
  have verts := approximationByTUBlocks_aux_ids (X := fun i ↦ (P i).keep) out.fst
  have mat : SP E (fun i ↦ .integerMatrix (Q i)) := by
    refine verts.len.vec fun F f u ↦ ?_
    refine ((out.snd.pull f).get (i := fun i ↦ (v i.1 i.2).val)
      ((verts.pull f).get (i := fun i ↦ i.2) u)).congr fun i ↦ ?_
    exact dite_eq_left (v i.1 i.2).property
  have term := approximationByTUBlocks_aux_listCode (Y := Y) (H := H) (E₀ := E₀) (Q := Q)
    (v := fun i ↦ Subtype.val ∘ v i) data verts mat
  have size : SP E (fun i ↦ .idx (n i)) := data.fst.fst.len
  refine size.both (Q := fun _ _ ↦ True) (Run.both (P := fun _ _ ↦ True)
    (Q := fun _ _ ↦ True) ?_ (Run.both (P := fun _ _ ↦ True) ?_ term))
  · refine (approximationByTUBlocks_aux_privCode (Y := Y) (H := H) (E₀ := E₀) data).congr fun i ↦ ?_
    exact congrArg Value.integerMatrix (approximationByTUBlocks_aux_privateRows (part i) (approximationByTUBlocks_aux_numberRows (Y i))).symm
  · refine mat.len.vec fun F f u ↦ (size.pull f).vec fun D g x ↦ ?_
    exact approximationByTUBlocks_aux_coupleCode (E := D) (Y := fun i ↦ Y i.1.1) (E₀ := fun i ↦ E₀ i.1.1)
      (H := fun i ↦ H i.1.1) (Q := fun i ↦ Q i.1.1)
      (u := fun i ↦ i.1.2) (x := fun i ↦ i.2) (fun i ↦ part i.1.1)
      (data.pull (g.trans f)) (((mat.pull f).get (i := fun i ↦ i.2) u).pull g) x

end

/-! ## Computing the center matrix -/

section

variable {n : ℕ} {X : Set (Fin n)} (B : Block X)

private def approximationByTUBlocks_aux_design :=
  ((overQ B.stack).submatrix finSumFinEquiv.symm (approximationByTUBlocks_aux_labelsOf X))ᵀ

private theorem approximationByTUBlocks_aux_designInj (good : B.Good) :
    Function.Injective (approximationByTUBlocks_aux_design B).mulVec := by
  apply Matrix.mulVec_injective_iff.mpr
  have h := good.2.2.2.2.1.map' (Replication.read ℚ (approximationByTUBlocks_aux_labelsOf X))
    (LinearMap.ker_eq_bot.mpr (Replication.read_injective (approximationByTUBlocks_aux_labelsOf X).surjective))
  exact h.comp finSumFinEquiv.symm finSumFinEquiv.symm.injective

private theorem approximationByTUBlocks_aux_gramSolve {D : Matrix ↥X (Fin B.b ⊕ Fin B.r) ℤ} (inv : B.stack * D = 1)
    (good : B.Good) (x : X → ℚ) (hx : x ∈ row B.stack) :
    let T := approximationByTUBlocks_aux_design B
    ((Tᵀ * T)⁻¹ * Tᵀ) *ᵥ (x ∘ approximationByTUBlocks_aux_labelsOf X) =
      (x ᵥ* overQ D) ∘ finSumFinEquiv.symm := by
  obtain ⟨c,rfl⟩ := (approximationByTUBlocks_aux_combo _ _).mp hx
  let T := approximationByTUBlocks_aux_design B
  have gram : IsUnit (Tᵀ * T).det := by
    have h := Elimination.gram_regular T (approximationByTUBlocks_aux_designInj B good) (B.b + B.r) le_rfl
    rwa [Elimination.leading_full,← isUnit_iff_ne_zero] at h
  have eq : (c ᵥ* overQ B.stack) ∘ approximationByTUBlocks_aux_labelsOf X = T *ᵥ (c ∘ finSumFinEquiv.symm) := by
    dsimp only [T,approximationByTUBlocks_aux_design]
    rw [mulVec_transpose,submatrix_vecMul_equiv]
    simp [Function.comp_assoc]
  have hc : (c ᵥ* overQ B.stack) ᵥ* overQ D = c := approximationByTUBlocks_aux_right inv c
  change ((Tᵀ * T)⁻¹ * Tᵀ) *ᵥ _ = _
  rw [eq,hc,mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ gram,one_mulVec]

end

section

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {X : ∀ i, Set (Fin (n i))}
    {B : ∀ i, Block (X i)} {D : ∀ i, Matrix ↥(X i) (Fin (B i).b ⊕ Fin (B i).r) ℤ}
    {x : ∀ i, Fin (n i) → ℚ}

private theorem approximationByTUBlocks_aux_solveCode
    (good : ∀ i, (B i).Good) (inv : ∀ i, (B i).stack * D i = 1)
    (mem : ∀ i, (fun y : X i ↦ x i y.val) ∈ row (B i).stack)
    (mask : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (j ∈ X i))))
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_chartData (B i)))
    (vec : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .rats fun t : Fin (B i).r ↦
      ((fun y : X i ↦ x i y.val) ᵥ* overQ (D i)) (.inr t)) := by
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (X i)
  have ids := approximationByTUBlocks_aux_ids (X := X) mask
  have mat : SP E (fun i ↦ .mat (approximationByTUBlocks_aux_design (B i))ᵀ) := by
    refine (data.snd.fst.appendArray data.snd.snd).congr fun i ↦ ?_
    rw [approximationByTUBlocks_aux_design,transpose_transpose]
    refine congrArg (Value.vec _) ?_
    funext j
    induction j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,Value.integerVector] <;>
      apply congrArg Value.rats <;> funext y <;>
      simp only [submatrix_apply,finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd] <;> rfl
  have des : SP E (fun i ↦ .mat (approximationByTUBlocks_aux_design (B i))) :=
    (mat.transposed ids.len).congr fun _ ↦ by rw [transpose_transpose]
  have rhs : SP E (fun i ↦ .rats fun j ↦ x i (e i j).val) := by
    refine ids.len.vector fun F g j ↦ ?_
    exact (vec.pull g).entry (j := fun i : Steps (fun i ↦ (X i).toFinset.card) ↦ (e i.1 i.2).val)
      ((ids.pull g).get (i := fun i ↦ i.2) j)
  have sol := (des.leftInverse mat.len fun i ↦ approximationByTUBlocks_aux_designInj (B i) (good i)).mulVec rhs
  refine data.snd.snd.len.vector fun F g t ↦ ?_
  refine ((sol.pull g).entry (j := fun i ↦ i.2.natAdd (B i.1).b)
    ((data.snd.fst.len.pull g).add t)).congr fun i ↦ ?_
  have eq := approximationByTUBlocks_aux_gramSolve (B i.1) (inv i.1) (good i.1) _ (mem i.1)
  exact congrArg Value.rat ((congrFun eq (i.2.natAdd (B i.1).b)).trans (by simp))

end

section

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ} {Y : ∀ i, Charts (n i) (k i)}
    {E₀ : ∀ i, Set (Fin (n i))}
    {H : ∀ i, Graph ((Y i).ports (E₀ i)).Center}
    {D : ∀ i, approximationByTUBlocks_aux_decoders (Y i)} {x : ∀ i, Fin (n i) → ℚ}

private theorem approximationByTUBlocks_aux_psiCode
    (good : ∀ i j, ((Y i).block j).Good)
    (inv : ∀ i j, ((Y i).block j).stack * D i j = 1)
    (mem : ∀ i j, (fun y : (Y i).X j ↦ x i y.val) ∈ row ((Y i).block j).stack)
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i)))
    (vec : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .rats fun j ↦ approximationByTUBlocks_aux_psi (Y i) (E₀ i) (D i) ℚ (x i)
      (approximationByTUBlocks_aux_enum (Y i) (E₀ i) j)) := by
  let c := fun i ↦ approximationByTUBlocks_aux_coeff (Y i) (E₀ i) (D i) ℚ (x i)
  refine approximationByTUBlocks_aux_orderCode (d := fun i ↦ approximationByTUBlocks_aux_counts (Y i)) (X := E₀)
    (fun i j ↦ .rat (approximationByTUBlocks_aux_psi (Y i) (E₀ i) (D i) ℚ (x i) j)) ?_ ?_
  · refine data.snd.fst.len.vec fun F f j ↦ ?_
    let B := fun i : Steps k ↦ (Y i.1).block i.2
    have z := approximationByTUBlocks_aux_solveCode (E := F) (X := fun i ↦ (Y i.1).X i.2) (B := B)
      (D := fun i ↦ D i.1 i.2) (x := fun i ↦ x i.1)
      (fun i ↦ good i.1 i.2) (fun i ↦ inv i.1 i.2) (fun i ↦ mem i.1 i.2)
      ((data.fst.snd.pull f).get (i := fun i ↦ i.2) j)
      ((data.snd.fst.pull f).get (i := fun i ↦ i.2) j) (vec.pull f)
    refine (approximationByTUBlocks_aux_portCount (r := fun i ↦ (B i).r) z.len).vec fun G g t ↦ ?_
    have p : SP G (fun i ↦ .rats fun a ↦ Approx.J (B i.1).r a i.2) := by
      refine (z.len.pull g).vector fun R h a ↦ ?_
      exact approximationByTUBlocks_aux_portEntry (E := R) (r := fun i ↦ (B i.1.1).r)
        (a := fun i ↦ i.2) (t := fun i ↦ i.1.2) a (t.pull h)
    refine ((z.pull g).dot p).congr fun i ↦ ?_
    exact congrArg Value.rat (approximationByTUBlocks_aux_diagonal (fun j ↦ Approx.J ((Y i.1.1).block j).r)
      (c i.1.1) i.1.2 i.2).symm
  · have ids := approximationByTUBlocks_aux_ids (X := E₀) data.fst.fst
    refine ids.len.vec fun F f j ↦ ?_
    let y := fun i : Steps (fun i ↦ (E₀ i).toFinset.card) ↦ approximationByTUBlocks_aux_labelsOf (E₀ i.1) i.2
    have b := (ids.pull f).get (i := fun i ↦ i.2) j
    refine ((vec.pull f).entry (j := fun i ↦ (y i).val) b).congr fun i ↦ ?_
    exact congrArg Value.rat (approximationByTUBlocks_aux_untouched (fun j ↦ Approx.J ((Y i.1).block j).r)
      (c i.1) (y i)).symm

end

section

variable {n k r : ℕ} (Y : Charts n k) (E₀ : Set (Fin n))

private def approximationByTUBlocks_aux_allCoeff (D : approximationByTUBlocks_aux_decoders Y) (A : Matrix (Fin r) (Fin n) ℤ) :=
  Matrix.of fun u ↦ approximationByTUBlocks_aux_coeff Y E₀ D ℤ (A u)

private theorem approximationByTUBlocks_aux_coeffSpan (D : approximationByTUBlocks_aux_decoders Y) (A : Matrix (Fin r) (Fin n) ℤ) :
    row (approximationByTUBlocks_aux_allCoeff Y E₀ D A) = (row A).map (approximationByTUBlocks_aux_coeff Y E₀ D ℚ) := by
  unfold row
  rw [Submodule.map_span,← Set.range_comp]
  apply congrArg (Submodule.span ℚ)
  apply congrArg Set.range
  exact funext fun u ↦ (approximationByTUBlocks_aux_coeffCast Y E₀ D ℚ (A u)).symm

private def approximationByTUBlocks_aux_expanded (C : Matrix (Fin r) (Channels Y.block E₀) ℤ) :=
  (C * intervalSum Y.block E₀).submatrix id (approximationByTUBlocks_aux_enum Y E₀)

private theorem approximationByTUBlocks_aux_readSpan (good : ∀ j, (Y.block j).Good)
    (C : Matrix (Fin r) (Channels Y.block E₀) ℤ) :
    (row (approximationByTUBlocks_aux_expanded Y E₀ C)).map
      (read ℚ ((approximationByTUBlocks_aux_enum Y E₀).symm ∘ approximationByTUBlocks_aux_first Y.block E₀)) = row C := by
  let e := approximationByTUBlocks_aux_enum Y E₀
  let f := approximationByTUBlocks_aux_first Y.block E₀
  have eq : (approximationByTUBlocks_aux_expanded Y E₀ C).submatrix id (e.symm ∘ f) = C := by
    rw [approximationByTUBlocks_aux_expanded,submatrix_submatrix]
    change (C * intervalSum Y.block E₀).submatrix id (e ∘ (e.symm ∘ f)) = C
    rw [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp]
    exact approximationByTUBlocks_aux_readUnit Y.block good C
  unfold row
  rw [Submodule.map_span,← Set.range_comp]
  exact congrArg (fun M ↦ Submodule.span ℚ (Set.range (overQ M).row)) eq

open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

private abbrev approximationByTUBlocks_aux_reduceRows (C : Matrix (Fin r) (Channels Y.block E₀) ℤ) :=
  C.submatrix (IP.Greedy.order (overQ (approximationByTUBlocks_aux_expanded Y E₀ C)) ∅ rfl) id

private theorem approximationByTUBlocks_aux_greedy (good : ∀ j, (Y.block j).Good)
    (C : Matrix (Fin r) (Channels Y.block E₀) ℤ) :
    LinearIndependent ℚ (overQ (approximationByTUBlocks_aux_reduceRows Y E₀ C)).row ∧
      row (approximationByTUBlocks_aux_reduceRows Y E₀ C) = row C := by
  let M := approximationByTUBlocks_aux_expanded Y E₀ C
  let B := approximationByTUBlocks_aux_reduceRows Y E₀ C
  have eq : approximationByTUBlocks_aux_expanded Y E₀ B = independent M := rfl
  constructor
  · apply LinearIndependent.of_comp ((read ℚ (approximationByTUBlocks_aux_enum Y E₀)).comp
      (overQ (intervalSum Y.block E₀)).vecMulLinear)
    have h : ((read ℚ (approximationByTUBlocks_aux_enum Y E₀)).comp (overQ (intervalSum Y.block E₀)).vecMulLinear) ∘
        (overQ B).row = (overQ (independent M)).row := by
      rw [← eq]
      funext i j
      exact ((Int.castRingHom ℚ).map_vecMul (intervalSum Y.block E₀) (B i)
        (approximationByTUBlocks_aux_enum Y E₀ j)).symm
    rw [h]
    exact (sameRows M).1
  · rw [← approximationByTUBlocks_aux_readSpan Y E₀ good C,← approximationByTUBlocks_aux_readSpan Y E₀ good B,eq]
    exact congrArg (fun L : RationalSpace (Fin (approximationByTUBlocks_aux_edgeCount Y E₀)) ↦
      L.map (read ℚ ((approximationByTUBlocks_aux_enum Y E₀).symm ∘ approximationByTUBlocks_aux_first Y.block E₀))) (sameRows M).2

end

section

variable {Ω : Type} {E : Env Ω} {n k s : Ω → ℕ} {Y : ∀ i, Charts (n i) (k i)}
    {E₀ : ∀ i, Set (Fin (n i))}
    {H : ∀ i, Graph ((Y i).ports (E₀ i)).Center}
    {D : ∀ i, approximationByTUBlocks_aux_decoders (Y i)} {A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}

private theorem approximationByTUBlocks_aux_inputCode
    (good : ∀ i j, ((Y i).block j).Good)
    (inv : ∀ i j, ((Y i).block j).stack * D i j = 1)
    (big : ∀ i j, row ((Y i).block j).stack = proj (row (A i)) ((Y i).X j))
    (size : SP E (fun i ↦ .idx (H i).vertices))
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i)))
    (orig : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦
      let C := approximationByTUBlocks_aux_reduceRows (Y i) (E₀ i) (approximationByTUBlocks_aux_allCoeff (Y i) (E₀ i) (D i) (A i))
      (approximationByTUBlocks_aux_net (Y i) (E₀ i) (H i)).liftInput (approximationByTUBlocks_aux_expanded (Y i) (E₀ i) C)
        (approximationByTUBlocks_aux_relations (Y i) (E₀ i) (approximationByTUBlocks_aux_enum (Y i) (E₀ i)))) := by
  let B := fun i ↦ approximationByTUBlocks_aux_allCoeff (Y i) (E₀ i) (D i) (A i)
  let M := fun i ↦ approximationByTUBlocks_aux_expanded (Y i) (E₀ i) (B i)
  have mat : SP E (fun i ↦ .mat (overQ (M i))) := by
    refine orig.len.vec fun F f u ↦ ?_
    have h := approximationByTUBlocks_aux_psiCode (E := F) (Y := fun i ↦ Y i.1) (E₀ := fun i ↦ E₀ i.1)
      (H := fun i ↦ H i.1) (D := fun i ↦ D i.1) (x := fun i ↦ overQ (A i.1) i.2)
      (fun i ↦ good i.1) (fun i ↦ inv i.1) (by
        intro i j
        rw [big]
        exact ⟨_,Submodule.subset_span ⟨i.2,rfl⟩,rfl⟩) (data.pull f)
      ((orig.pull f).get (i := fun i ↦ i.2) u)
    refine h.congr fun i ↦ congrArg Value.rats (funext fun j ↦ ?_)
    exact congrFun (approximationByTUBlocks_aux_psiCast (Y i.1) (E₀ i.1) (D i.1) ℚ (A i.1 i.2))
      (approximationByTUBlocks_aux_enum (Y i.1) (E₀ i.1) j)
  have ends := approximationByTUBlocks_aux_endCode (Y := Y) (E₀ := E₀) (H := H) data
  have rel := approximationByTUBlocks_aux_relCode (Y := Y) (E₀ := E₀) (H := H) data
  exact (mat.pickRows (mat.greedyOrder mat.len.empty (fun _ ↦ rfl))).both ((size.both ends).both rel)

end

private theorem approximationByTUBlocks_aux_indexTime {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    (h : Act E (fun i ↦ .idx (n i))) : Time E.N n := by
  obtain ⟨_,q⟩ := h
  exact q.out.1.mono fun _ ↦ Nat.le_succ _

/-- Step 5. Compute a basis of the interval expansion, preserve the port
relations in the signed lift and substitute the terminal rows back. -/
private theorem approximationByTUBlocks_aux_graphicProgram {c₀ : ℕ} (lift : approximationByTUBlocks_aux_lift c₀) : approximationByTUBlocks_aux_finalProgram c₀ := by
  intro Ω E n k s Y E₀ L V H A _ basis ok seed mat size data
  have part (i) := (ok i).1
  have ports (i) := (ok i).2.1
  have good (i j) := ((ok i).2.2.2.2 j).1
  have small (i j) := ((ok i).2.2.2.2 j).2.1
  have big (i j) := ((ok i).2.2.2.2 j).2.2
  choose D inv using fun i j ↦ approximationByTUBlocks_aux_inverseBlock (good i j)
  let e := fun i ↦ approximationByTUBlocks_aux_enum (Y i) (E₀ i)
  let B := fun i ↦ approximationByTUBlocks_aux_allCoeff (Y i) (E₀ i) (D i) (A i)
  let C := fun i ↦ approximationByTUBlocks_aux_reduceRows (Y i) (E₀ i) (B i)
  let M := fun i ↦ approximationByTUBlocks_aux_expanded (Y i) (E₀ i) (C i)
  let G := fun i ↦ approximationByTUBlocks_aux_net (Y i) (E₀ i) (H i)
  let R := fun i ↦ approximationByTUBlocks_aux_relations (Y i) (E₀ i) (e i)
  have rep (i) : row (C i) = (L i).map (approximationByTUBlocks_aux_coeff (Y i) (E₀ i) (D i) ℚ) := by
    rw [show row (C i) = row (B i) from (approximationByTUBlocks_aux_greedy (Y i) (E₀ i) (good i) (B i)).2,
      approximationByTUBlocks_aux_coeffSpan,basis]
  have bounds (i) := approximationByTUBlocks_aux_betaGraph (part i) (good i) (inv i) (small i) (big i)
    (ok i).2.2.1 (ok i).2.2.2.1 (C i) (rep i)
    (approximationByTUBlocks_aux_greedy (Y i) (E₀ i) (good i) (B i)).1 (e i)
  have input : Act E (fun i ↦ (G i).liftInput (M i) (R i)) := by
    refine mapAct seed (size.pair (data.pair mat.snd)) fun F src ↦ ?_
    exact approximationByTUBlocks_aux_inputCode (E := F) (Y := Y) (E₀ := E₀) (H := H) (A := A) (D := D)
      good inv (fun i j ↦ by rw [basis]; exact big i j) src.fst src.snd.fst src.snd.snd
  have time := (((approximationByTUBlocks_aux_indexTime input.snd.fst.snd.len).add
    (approximationByTUBlocks_aux_indexTime input.fst.len)).add (approximationByTUBlocks_aux_indexTime input.snd.fst.fst)).add
      (approximationByTUBlocks_aux_indexTime input.snd.snd.len)
  obtain ⟨q,d,w,run⟩ := lift
  have call := ProgramBounds.call (q := q) (d := d) (e := w) (seed.pair input) time
    fun i ↦ run (M i) (G i) (R i) (defect (L i) (V i)) (bounds i).1
      (approximationByTUBlocks_aux_orthogonal (Y i) (E₀ i) (e i) (C i))
      (approximationByTUBlocks_aux_touch (e i) (ports i)) (bounds i).2
  refine ProgramBounds.recover (seed.pair data) call fun z reply F _ _ arg ans ↦ ?_
  choose P b cost root pack rel close cap powers shape out using reply
  let v := fun i ↦ approximationByTUBlocks_aux_labelsOf (P i).keep
  let S := fun i ↦ approximationByTUBlocks_aux_systemOf (part i) (H i) (e i) (approximationByTUBlocks_aux_numberRows (Y i))
    ((P i).matrix.submatrix (v i) id) (Subtype.val ∘ v i)
  have code : Act F (fun i ↦ (S i).input) :=
    mapAct arg.fst (arg.snd.pair (actCongr ans out)) fun J src ↦
      approximationByTUBlocks_aux_outputCode (E := J) (Y := Y) (E₀ := E₀) (H := H) (P := P) part src.fst src.snd
  obtain ⟨p,t,y,exec,silent,tm,bits,eq⟩ := approximationByTUBlocks_aux_value code
  refine ⟨p,t,y,exec,silent,tm,bits,fun i ↦ ?_⟩
  rw [eq]
  exact approximationByTUBlocks_aux_finalSpec (part i) (good i) (ports i) (e i) (approximationByTUBlocks_aux_numberRows (Y i))
    (P i) (v i) (rel i) (C i)
    (approximationByTUBlocks_aux_substitute (part i) (inv i) (small i) (big i) (C i) (rep i)).1
    (cost i) (pack i) (close i) (cap i) (powers i) (shape i (v i)).1 (shape i (v i)).2

/-- Theorem B (Section 3.3). Given an integral basis of L and any TU comparison T,
construct a coordinate sum of edge-form row spaces and kernels in polynomial
bit time, and in strongly polynomial time at fixed μ bound. With K = cB · β,
distance is at most K², nonzero minor magnitudes are powers of two up to 2^K,
and the union of link graphs has no K + 1 disjoint unbalanced cycles. -/
theorem approximationByTUBlocks :
    ∃ cB : ℕ, 0 < cB ∧ ApproximationBound cB := by
  obtain ⟨c₀,pos,lift⟩ := approximationByTUBlocks_aux_liftProgram
  apply approximationByTUBlocks_aux_finish (c₀ := c₀)
  apply approximationByTUBlocks_aux_recurse
  apply approximationByTUBlocks_aux_dispatch
  apply approximationByTUBlocks_aux_enter
  apply approximationByTUBlocks_aux_route
  apply approximationByTUBlocks_aux_prepare
  apply approximationByTUBlocks_aux_normalize
  apply approximationByTUBlocks_aux_partition
  apply approximationByTUBlocks_aux_signCharts
  exact approximationByTUBlocks_aux_graphicProgram lift

end GroupOptimization.DeltaModularIP
end
