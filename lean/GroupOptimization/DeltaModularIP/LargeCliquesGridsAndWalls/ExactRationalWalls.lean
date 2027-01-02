import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.WallsFromGridsHelpers
import GroupOptimization.DeltaModularIP.Shared.CapPrune.Vector
import GroupOptimization.DeltaModularIP.Shared.SignLift.Unit

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Binary Shared.Cap Shared.Saturation

variable {E : Type} {r t m : ℕ}

private def exactRationalWalls_aux_edge {S T : Set E} (h : T ⊆ S) {K : Type} [Field K] :=
  read K (Set.inclusion h)

private theorem exactRationalWalls_aux_proj {K : Type} [Field K] (L : Submodule K (E → K))
    {S T : Set E} (h : T ⊆ S) :
    (proj L S).map (exactRationalWalls_aux_edge h) = proj L T := by
  rw [proj, ← Submodule.map_comp]
  rfl

private def exactRationalWalls_aux_track (H : Wall E r) (J : Wall E t)
    (h : J.edges ⊆ H.edges) (ι : J.Vertex ↪ H.Vertex) : Prop :=
  ∀ e : J.edges,
    let a := Set.inclusion h e
    (ι (J.left e) = H.left a ∧ ι (J.right e) = H.right a) ∨
    (ι (J.left e) = H.right a ∧ ι (J.right e) = H.left a)

private theorem exactRationalWalls_aux_trans {H : Wall E r} {J : Wall E t} {K : Wall E m}
    (hj : H.Subwall J) (hk : J.Subwall K) : H.Subwall K := by
  obtain ⟨s, i, si⟩ := hj
  obtain ⟨u, j, uj⟩ := hk
  refine ⟨u.trans s, j.trans i, ?_⟩
  intro e
  have hi := si (Set.inclusion u e)
  have hj := uj e
  have comp (v) : (j.trans i) v = i (j v) := rfl
  simp only [comp, Set.inclusion] at hi hj ⊢
  rcases hj with ⟨l, p⟩ | ⟨l, p⟩ <;> rw [l, p] <;> tauto

private theorem exactRationalWalls_aux_map {H : Wall E r} {J : Wall E t}
    {h : J.edges ⊆ H.edges} {ι : J.Vertex ↪ H.Vertex}
    (sub : exactRationalWalls_aux_track H J h ι) (a : H.Vertex → 𝔽₂) :
    exactRationalWalls_aux_edge h (fun e ↦ a (H.left e) + a (H.right e)) =
      fun e ↦ a (ι (J.left e)) + a (ι (J.right e)) := by
  funext e
  change a (H.left (Set.inclusion h e)) + a (H.right (Set.inclusion h e)) = _
  rcases sub e with ⟨l,p⟩ | ⟨l,p⟩
  · rw [l, p]
  rw [l, p, add_comm]

private theorem exactRationalWalls_aux_cut {H : Wall E r} {J : Wall E t}
    {h : J.edges ⊆ H.edges} {ι : J.Vertex ↪ H.Vertex}
    (sub : exactRationalWalls_aux_track H J h ι) :
    H.cut.map (exactRationalWalls_aux_edge h) = J.cut := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a ∘ ι, (exactRationalWalls_aux_map sub a).symm⟩
  rintro _ ⟨b, rfl⟩
  let a := Function.extend ι b 0
  exact ⟨_, ⟨a, rfl⟩, (exactRationalWalls_aux_map sub a).trans
    (funext fun e ↦ by simp [a, ι.injective.extend_apply])⟩

private theorem exactRationalWalls_aux_independent {H : Wall E r} {J K : Wall E t}
    {h : J.edges ⊆ H.edges} {g : K.edges ⊆ H.edges}
    {ι : J.Vertex ↪ H.Vertex} {κ : K.Vertex ↪ H.Vertex}
    (sub : exactRationalWalls_aux_track H J h ι) (other : exactRationalWalls_aux_track H K g κ)
    (sep : ∀ u v, ι u ≠ κ v) {y : J.edges → 𝔽₂} (hy : y ∈ J.cut) :
    ∃ z ∈ H.cut, exactRationalWalls_aux_edge h z = y ∧ exactRationalWalls_aux_edge g z = 0 := by
  obtain ⟨b, rfl⟩ := hy
  let a := Function.extend ι b 0
  have off (v) : a (κ v) = 0 := by
    have out : ¬ ∃ u, ι u = κ v := fun ⟨u, eq⟩ ↦ sep u v eq
    simp [a, out]
  refine ⟨_, ⟨a, rfl⟩, (exactRationalWalls_aux_map sub a).trans ?_,
    (exactRationalWalls_aux_map other a).trans ?_⟩
  · funext e
    simp [a, ι.injective.extend_apply]
  · funext e
    simp [off]

/-- Restrict a subdivision to the consecutive pairs of columns starting at p. -/
private theorem exactRationalWalls_aux_block (H : Wall E r) (p : ℕ) (ht : 2 ≤ t) (fits : p + t ≤ r) :
    ∃ (J : Wall E t) (s : J.edges ⊆ H.edges) (ι : J.Vertex ↪ H.Vertex),
      exactRationalWalls_aux_track H J s ι ∧
      ∀ u,
        let z := Sum.elim (fun x : ↥(sites r) ↦ x.val.1.val)
          (fun e : (Σ e, Fin (H.d e)) ↦ e.1.val.1.val.1.val) (ι u)
        2*p ≤ z ∧ z < 2*(p+t) := by
  let f : Position t → Position r := fun x ↦
    (⟨2*p+x.1.val, by omega⟩,⟨x.2.val,by omega⟩)
  have inj : Injective f := by
    intro x y h
    simp only [f,Prod.mk.injEq,Fin.ext_iff] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h.2)
  have step (x y : Position t) (h : WallStep x y) : WallStep (f x) (f y) := by
    simp only [WallStep,f,Fin.ext_iff] at *
    omega
  let v : ↥(sites t) → ↥(sites r) := fun x ↦ ⟨f x.val,by
    change 2 ≤ {y | WallStep (f x.val) y ∨ WallStep y (f x.val)}.ncard
    apply x.property.trans
    refine Set.ncard_le_ncard_of_injOn f ?_ inj.injOn
    intro y hy
    exact Or.imp (step _ _) (step _ _) hy⟩
  have vi : Injective v := fun _ _ h ↦ Subtype.ext (inj (congrArg Subtype.val h))
  let g : WallEdge t → WallEdge r := fun e ↦
    ⟨(v e.val.1, v e.val.2),step _ _ e.property⟩
  have gi : Injective g := by
    intro e d h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (vi (congrArg Prod.fst he)) (vi (congrArg Prod.snd he)))
  let d := H.d ∘ g
  let inc (n : ℕ) (z : Σ e, Fin (d e + n)) : Σ e, Fin (H.d e + n) := ⟨g z.1,z.2⟩
  have one (n : ℕ) : Injective (inc n) := by
    rintro ⟨e,i⟩ ⟨a,j⟩ h
    have eg : e = a := gi (congrArg Sigma.fst h)
    subst a
    have ij : i = j := eq_of_heq (Sigma.mk.inj h).2
    rw [ij]
  let l := Subtype.val ∘ H.segment.symm ∘ inc 1
  let b := Equiv.ofInjective l (Subtype.val_injective.comp (H.segment.symm.injective.comp (one 1)))
  let J : Wall E t := ⟨ht,d,Set.range l,b.symm⟩
  have sub : J.edges ⊆ H.edges := by
    rintro _ ⟨z,rfl⟩
    exact (H.segment.symm (inc 1 z)).property
  let ι : J.Vertex ↪ H.Vertex := ⟨Sum.map v (inc 0),vi.sumMap (one 0)⟩
  refine ⟨J,sub,ι,?_,?_⟩
  · intro a
    obtain ⟨⟨e,i⟩,rfl⟩ := b.surjective a
    have hj : J.segment (b ⟨e,i⟩) = ⟨e,i⟩ := b.symm_apply_apply _
    have hh : H.segment (Set.inclusion sub (b ⟨e,i⟩)) = ⟨g e,i⟩ :=
      H.segment.apply_symm_apply (inc 1 ⟨e,i⟩)
    left
    unfold Wall.left Wall.right
    rw [hj,hh]
    dsimp only
    constructor
    · cases i using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ] <;> rfl
    · cases i using Fin.lastCases with
      | last => erw [Fin.lastCases_last, Fin.lastCases_last]; rfl
      | cast j => erw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; rfl
  rintro (x|⟨e,i⟩)
  · change 2*p ≤ 2*p+x.val.1.val ∧ 2*p+x.val.1.val < _
    omega
  change 2*p ≤ 2*p+e.val.1.val.1.val ∧ 2*p+e.val.1.val.1.val < _
  omega

private theorem exactRationalWalls_aux_sign [Fintype E] (H : Wall E t)
    (L : RationalSpace E) (cap : rho L ≤ 1) (eq : proj (bin L) H.edges = H.cut) :
    ∃ o, proj L H.edges = H.grad o := by
  let _ : Fintype H.Vertex := Fintype.ofFinite _
  obtain ⟨small, err⟩ := SignLift.read L (Subtype.val : H.edges → E) Subtype.val_injective
  have zero := err.trans (Nat.log_mono_right (b := 2) cap)
  rw [Nat.log_one_right] at zero
  have exactBin : modTwo (proj L H.edges) = H.cut :=
    ((distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero zero)).trans eq
  have tension : H.cut = Subdivision.tension 𝔽₂ H.left H.right := by
    unfold Wall.cut Subdivision.tension
    congr 1
    apply LinearMap.ext
    intro a
    funext e
    change a (H.left e) + a (H.right e) = a (H.right e) - a (H.left e)
    rw [CharTwo.sub_eq_add, add_comm]
  obtain ⟨s, hs⟩ := SignLift.graphic H.left H.right _ (small.trans cap) (exactBin.trans tension)
  refine ⟨fun e ↦ !(s e), ?_⟩
  change proj L H.edges = _ at hs
  rw [hs, Subdivision.tension, ← LinearMap.range_comp]
  unfold Wall.grad
  congr 1
  apply LinearMap.ext
  intro a
  funext e
  change (if s e then -(a (H.right e) - a (H.left e)) else a (H.right e) - a (H.left e)) =
    if !(s e) then a (H.right e) - a (H.left e) else a (H.left e) - a (H.right e)
  cases s e <;> simp

/-- A projection using more than half the cap has no binary rank loss.
Pinning that projection commutes with reduction modulo two. -/
private theorem exactRationalWalls_aux_half [Fintype E] (L : RationalSpace E) (S : Set E)
    (large : rho L < 2 * rho (project L S)) :
    modTwo (project L S) = project (modTwo L) S ∧
    modTwo (Detour.pinned L S) = Block.center (modTwo L) S ∧
    rho (project L S) * rho (Detour.pinned L S) ≤ rho L := by
  have red : project (modTwo L) S = modTwo (project L S) := by
    apply (project_modTwo_eq_iff L S).mpr
    rcases (finrank_project_modTwo_le L S).eq_or_lt with he|hlt
    · exact he
    have h := twice_rho_project_mul_section_le_of_rank_loss L Sᶜ (by
      rwa [compl_compl])
    have same (T : Set E) (eq : T = S) (i : Fintype T) :
        @rho _ i (project L T) = rho (project L S) := by
      subst T
      exact congrArg (fun j ↦ @rho _ j (project L S)) (Subsingleton.elim ..)
    rw [same _ (compl_compl S)] at h
    exact False.elim (large.not_ge ((Nat.le_mul_of_pos_right _ (rho_pos _)).trans h))
  refine ⟨red.symm,?_,?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq (CapPrune.pin_reduces L S)
    have rat : finrank ℚ (project L S) + finrank ℚ (Detour.pinned L S) = finrank ℚ L :=
      finrank_map_add_finrank_inf_ker L (restrictCoords ℚ S)
    have two : finrank 𝔽₂ (project (modTwo L) S) + finrank 𝔽₂ (Block.center (modTwo L) S) =
        finrank 𝔽₂ (modTwo L) := finrank_map_add_finrank_inf_ker (modTwo L) (restrictCoords 𝔽₂ S)
    rw [red,finrank_modTwo,finrank_modTwo] at two
    rw [finrank_modTwo]
    exact Nat.add_left_cancel (rat.trans two.symm)
  have pin : Detour.pinned L S = padded Sᶜ (sectionSpace L Sᶜ) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro x ⟨hx,hz⟩
      have zero := LinearMap.mem_ker.mp hz
      rw [padded,mem_cutSum,Submodule.mem_bot,compl_compl]
      exact ⟨mem_sectionSpace.mpr ⟨x,hx,by rw [compl_compl]; exact zero,rfl⟩,zero⟩
    rw [padded,finrank_cutSum,finrank_bot,add_zero,finrank_sectionSpace_eq_finrank_inf_ker,compl_compl]
    rfl
  rw [pin,(padded_eq _ _).1]
  exact rho_project_mul_section_compl_le L S

private theorem exactRationalWalls_aux_drop [Fintype E] (L : RationalSpace E)
    {n : ℕ} (big : 2 ≤ n) (bound : rho L < 2 * n)
    {H : Wall E r} (eq : proj (bin L) H.edges = H.cut)
    {J K : Wall E t} {h : J.edges ⊆ H.edges} {g : K.edges ⊆ H.edges}
    {ι : J.Vertex ↪ H.Vertex} {κ : K.Vertex ↪ H.Vertex}
    (hj : exactRationalWalls_aux_track H J h ι) (hk : exactRationalWalls_aux_track H K g κ)
    (sep : ∀ u v, ι u ≠ κ v) :
    rho (proj L J.edges) < n ∨ rho (proj L K.edges) < n := by
  by_contra! both
  obtain ⟨_,pin,small⟩ := exactRationalWalls_aux_half L K.edges (bound.trans_le (Nat.mul_le_mul_left 2 both.2))
  obtain ⟨red, _, _⟩ := exactRationalWalls_aux_half L J.edges (bound.trans_le (Nat.mul_le_mul_left 2 both.1))
  let M := Detour.pinned L K.edges
  have le : project M J.edges ≤ project L J.edges := Submodule.map_mono inf_le_left
  have rev : modTwo (project L J.edges) ≤ modTwo (project M J.edges) := by
    rw [red]
    apply le_trans _ (project_modTwo_le _ _)
    change proj (bin L) J.edges ≤ project (modTwo (Detour.pinned L K.edges)) J.edges
    rw [← exactRationalWalls_aux_proj (bin L) h, eq, exactRationalWalls_aux_cut hj, pin]
    intro y hy
    obtain ⟨z, hz, hzJ, hzK⟩ := exactRationalWalls_aux_independent hj hk sep hy
    obtain ⟨x, hx, rfl⟩ := (show z ∈ proj (bin L) H.edges from eq.ge hz)
    exact ⟨x, ⟨hx, LinearMap.mem_ker.mpr hzK⟩, hzJ⟩
  have dims := Submodule.finrank_mono rev
  rw [finrank_modTwo, finrank_modTwo] at dims
  have he := Submodule.eq_of_le_of_finrank_le le dims
  have high : 2 ≤ rho M := big.trans (both.1.trans (by
    rw [proj_eq, ← he]
    exact rho_project_le M _))
  exact bound.not_ge ((Nat.mul_comm 2 n).le.trans ((Nat.mul_le_mul both.2 high).trans small))

private def exactRationalWalls_aux_meets (H : Wall E r) (e : H.edges) (u v : H.Vertex) : Prop :=
  (u = H.left e ∧ v = H.right e) ∨ (u = H.right e ∧ v = H.left e)

variable {n : ℕ}

private def exactRationalWalls_aux_graph (H : Wall E r) (x : H.edges → (Fin n → 𝔽₂))
    (a : H.Vertex → (Fin n → 𝔽₂)) (T S : Set H.Vertex) : SimpleGraph H.Vertex where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ (u ∉ T ∨ v ∉ T) ∧
    ∃ e, exactRationalWalls_aux_meets H e u v ∧ x e = a u + a v
  symm := by
    constructor
    rintro u v ⟨ne, hu, hv, off, e, hit, cost⟩
    exact ⟨ne.symm, hv, hu, off.symm, e, by unfold exactRationalWalls_aux_meets at *; tauto,
      by rw [add_comm, cost]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem exactRationalWalls_aux_path (H : Wall E r) (x : H.edges → (Fin n → 𝔽₂))
    (a : H.Vertex → (Fin n → 𝔽₂)) (T S : Set H.Vertex) (u v : H.Vertex) (ne : u ≠ v)
    (term : ∀ w ∈ S, w ∈ T → w = u ∨ w = v)
    (link : (exactRationalWalls_aux_graph H x a T S).Reachable u v) :
    ∃ (d : ℕ) (p : ℕ → H.Vertex),
      p 0 = u ∧ p (d+1) = v ∧ Set.InjOn p {i | i ≤ d+1} ∧
      (∀ j : Fin d, p (j.val + 1) ∈ S ∧ p (j.val + 1) ∉ T) ∧
      ∀ j : Fin (d+1), (exactRationalWalls_aux_graph H x a T S).Adj (p j) (p (j.val+1)) := by
  apply link.elim_path
  rintro ⟨p, simple⟩
  have pos : p.length ≠ 0 := fun h ↦ ne (p.getVert_zero.symm.trans
    (p.getVert_of_length_le h.le))
  refine ⟨p.length-1, p.getVert, p.getVert_zero, ?_, ?_, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (by omega), p.getVert_length]
  · rw [Nat.sub_add_cancel (by omega)]
    exact simple.getVert_injOn
  · intro j
    have small : j.val+1 < p.length := by omega
    have mem := (p.adj_getVert_succ small).2.1
    refine ⟨mem, fun h ↦ ?_⟩
    rcases term _ mem h with left | right
    · have : j.val+1 = 0 := simple.getVert_injOn small.le (Nat.zero_le _)
        (left.trans p.getVert_zero.symm)
      omega
    have : j.val+1 = p.length := simple.getVert_injOn small.le (show p.length ≤ p.length from le_rfl)
      (right.trans p.getVert_length.symm)
    omega
  intro j
  exact p.adj_getVert_succ (by omega)

private theorem exactRationalWalls_aux_realize (H : Wall E r) (x : H.edges → (Fin n → 𝔽₂))
    (a : H.Vertex → (Fin n → 𝔽₂)) (ht : 2 ≤ t) (f : ↥(sites t) → H.Vertex) (inj : Injective f)
    (S : WallEdge t → Set H.Vertex) (P : H.Vertex → Prop)
    (base : ∀ u, P (f u)) (inside : ∀ e u, u ∈ S e → P u)
    (term : ∀ e u, f u ∈ S e → u = e.val.1 ∨ u = e.val.2)
    (apart : ∀ e e' u, u ∈ S e → u ∈ S e' → u ∉ Set.range f → e = e')
    (link : ∀ e, (exactRationalWalls_aux_graph H x a (Set.range f) (S e)).Reachable
        (f e.val.1) (f e.val.2)) :
    ∃ (J : Wall E t) (h : J.edges ⊆ H.edges) (ι : J.Vertex ↪ H.Vertex),
      exactRationalWalls_aux_track H J h ι ∧ (∀ u, P (ι u)) ∧
      ∀ i, exactRationalWalls_aux_edge h (fun e ↦ x e i) ∈ J.cut := by
  have ne (e : WallEdge t) : f e.val.1 ≠ f e.val.2 := by
    apply inj.ne
    intro eq
    have step := e.property
    rw [eq] at step
    rcases step with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have endpoints (e : WallEdge t) : ∀ u ∈ S e, u ∈ Set.range f →
      u = f e.val.1 ∨ u = f e.val.2 := by
    rintro _ hu ⟨i, rfl⟩
    exact (term e i hu).imp (congrArg f) (congrArg f)
  choose d p start final simple interior adj using fun e ↦
    exactRationalWalls_aux_path H x a _ _ _ _ (ne e) (endpoints e) (link e)
  let ι : Subdivision.Nodes ↥(sites t) d → H.Vertex :=
    Sum.elim f (fun z ↦ p z.1 (z.2.val+1))
  have one : Injective ι := by
    rintro (u | ⟨e,i⟩) (v | ⟨g,j⟩) eq
    · exact congrArg Sum.inl (inj eq)
    · exact ((interior g j).2 ⟨u,eq⟩).elim
    · exact ((interior e i).2 ⟨v,eq.symm⟩).elim
    change p e (i.val+1) = p g (j.val+1) at eq
    have same := apart e g _ (interior e i).1 (eq.symm ▸ (interior g j).1) (interior e i).2
    subst g
    have idx := simple e (show i.val+1 ≤ d e+1 by omega) (show j.val+1 ≤ d e+1 by omega) eq
    have : i = j := Fin.ext (Nat.succ.inj idx)
    subst j
    rfl
  choose label meet cost using fun e j ↦ (adj e j).2.2.2.2
  have unique {e g : WallEdge t} {i : Fin (d e+1)} {j : Fin (d g+1)}
      (he : label e i = label g j) : e = g := by
    have h := meet e i
    rw [he] at h
    have h' := meet g j
    have shared : ∀ u, u = p e i ∨ u = p e (i.val+1) → u = p g j ∨ u = p g (j.val+1) := by
      unfold exactRationalWalls_aux_meets at h h'
      grind
    obtain ⟨_, h₁, h₂, h₃, _⟩ := adj e i
    obtain ⟨_, g₁, g₂, _⟩ := adj g j
    rcases h₃ with off | off
    · exact apart e g _ h₁ ((shared _ (.inl rfl)).elim (fun h ↦ h.symm ▸ g₁)
        (fun h ↦ h.symm ▸ g₂)) off
    exact apart e g _ h₂ ((shared _ (.inr rfl)).elim (fun h ↦ h.symm ▸ g₁)
      (fun h ↦ h.symm ▸ g₂)) off
  let l : Subdivision.Steps d → E := fun z ↦ (label z.1 z.2).val
  have distinct : Injective l := by
    rintro ⟨e,i⟩ ⟨g,j⟩ eq
    have h : label e i = label g j := Subtype.ext eq
    have := unique h
    subst g
    have left := meet e i
    have right := meet e j
    unfold exactRationalWalls_aux_meets at left right
    rw [h] at left
    have ids (a b : ℕ) (ha : a ≤ d e+1) (hb : b ≤ d e+1) (he : p e a = p e b) :
        a = b := simple e ha hb he
    have idx : i.val = j.val := by
      have alt : p e i = p e j ∨ (p e i = p e (j.val+1) ∧ p e (i.val+1) = p e j) := by grind
      rcases alt with same | ⟨u,v⟩
      · exact ids _ _ i.isLt.le j.isLt.le same
      have := ids _ _ i.isLt.le j.isLt u
      have := ids _ _ i.isLt j.isLt.le v
      omega
    rw [Fin.ext idx]
  let b := Equiv.ofInjective l distinct
  let J : Wall E t := ⟨by omega, d, Set.range l, b.symm⟩
  have sub : J.edges ⊆ H.edges := by
    rintro _ ⟨z, rfl⟩
    exact (label z.1 z.2).property
  let emb : J.Vertex ↪ H.Vertex := ⟨ι, one⟩
  have compute (e : WallEdge t) (i : Fin (d e+1)) :
      emb (J.left (b ⟨e,i⟩)) = p e i ∧ emb (J.right (b ⟨e,i⟩)) = p e (i.val+1) := by
    have he : J.segment (b ⟨e,i⟩) = ⟨e,i⟩ := b.symm_apply_apply _
    change ι (Subdivision.source (fun e : WallEdge t ↦ e.val.1) d (J.segment (b ⟨e,i⟩))) = _ ∧
      ι (Subdivision.target (fun e : WallEdge t ↦ e.val.2) d (J.segment (b ⟨e,i⟩))) = _
    rw [he]
    unfold Subdivision.source Subdivision.target
    dsimp only
    constructor
    · cases i using Fin.cases with
      | zero => exact (start e).symm
      | succ i => rw [Fin.cases_succ]; rfl
    · cases i using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact (final e).symm
      | cast j => rw [Fin.lastCases_castSucc]; rfl
  refine ⟨J, sub, emb, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨⟨e,i⟩, rfl⟩ := b.surjective z
    dsimp only
    rw [(compute e i).1, (compute e i).2]
    exact meet e i
  · rintro (u | ⟨e,i⟩)
    · exact base u
    exact inside e _ (interior e i).1
  intro j
  refine ⟨fun u ↦ a (emb u) j, ?_⟩
  funext z
  obtain ⟨⟨e,i⟩, rfl⟩ := b.surjective z
  change a (emb (J.left (b ⟨e,i⟩))) j + a (emb (J.right (b ⟨e,i⟩))) j = x (label e i) j
  rw [(compute e i).1, (compute e i).2, cost, Pi.add_apply]

private abbrev exactRationalWalls_aux_pt := ℕ × ℕ

private def exactRationalWalls_aux_coord (u : ↥(sites r)) : exactRationalWalls_aux_pt := (u.val.1.val, u.val.2.val)

private theorem exactRationalWalls_aux_coord_inj : Injective (exactRationalWalls_aux_coord (r := r)) := by
  intro u v eq
  exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))

private def exactRationalWalls_aux_step (u v : exactRationalWalls_aux_pt) : Prop :=
  (u.1+1 = v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2+1 = v.2 ∧ (u.1+u.2)%2 = 1)

private theorem exactRationalWalls_aux_wallStep (u v : ↥(sites r)) :
    WallStep u.val v.val ↔ exactRationalWalls_aux_step (exactRationalWalls_aux_coord u) (exactRationalWalls_aux_coord v) := by
  simp [WallStep, exactRationalWalls_aux_step, exactRationalWalls_aux_coord, Fin.ext_iff]

private theorem exactRationalWalls_aux_site (w : exactRationalWalls_aux_pt) (lo : 0 < w.1) (hi : w.1+1 < 2*r) (row : w.2 < r) :
    ∃ u : ↥(sites r), exactRationalWalls_aux_coord u = w := by
  let p : Position r := (⟨w.1, by omega⟩, ⟨w.2,row⟩)
  let l : Position r := (⟨w.1-1, by omega⟩,p.2)
  let h : Position r := (⟨w.1+1, hi⟩,p.2)
  have ne : l ≠ h := fun e ↦ by
    have : w.1-1 = w.1+1 := congrArg (fun i : Position r ↦ i.1.val) e
    omega
  have left : WallStep l p := .inl ⟨Nat.sub_add_cancel lo, rfl⟩
  have right : WallStep p h := .inl ⟨rfl,rfl⟩
  have sub : ({l,h} : Set (Position r)) ⊆ {v | WallStep p v ∨ WallStep v p} := by
    rintro _ (rfl | h')
    · exact .inr left
    rw [Set.mem_singleton_iff] at h'
    subst_vars
    exact .inl right
  exact ⟨⟨p, (Set.ncard_pair ne).symm.trans_le (Set.ncard_le_ncard sub)⟩, rfl⟩

private def exactRationalWalls_aux_region (H : Wall E r) (P : exactRationalWalls_aux_pt → Prop) : Set H.Vertex :=
  {v | Sum.elim (fun u ↦ P (exactRationalWalls_aux_coord u))
    (fun z ↦ P (exactRationalWalls_aux_coord z.1.val.1) ∧ P (exactRationalWalls_aux_coord z.1.val.2)) v}

private def exactRationalWalls_aux_seg (H : Wall E r) (e : WallEdge r) (j : Fin (H.d e+1)) : H.edges :=
  H.segment.symm ⟨e,j⟩

private def exactRationalWalls_aux_walk (H : Wall E r) (e : WallEdge r) (i : ℕ) : H.Vertex :=
  if i = 0 then Sum.inl e.val.1 else
    if h : i-1 < H.d e then Sum.inr ⟨e, ⟨i-1,h⟩⟩ else Sum.inl e.val.2

private theorem exactRationalWalls_aux_seg_eq (H : Wall E r) (e : WallEdge r) (j : Fin (H.d e+1)) :
    H.left (exactRationalWalls_aux_seg H e j) = exactRationalWalls_aux_walk H e j.val ∧ H.right (exactRationalWalls_aux_seg H e j) = exactRationalWalls_aux_walk H e (j.val+1) := by
  change Subdivision.source (fun e : WallEdge r ↦ e.val.1) H.d
      (H.segment (H.segment.symm ⟨e,j⟩)) = _ ∧
    Subdivision.target (fun e : WallEdge r ↦ e.val.2) H.d
      (H.segment (H.segment.symm ⟨e,j⟩)) = _
  rw [Equiv.apply_symm_apply]
  unfold Subdivision.source Subdivision.target
  dsimp only
  constructor
  · cases j using Fin.cases with
    | zero => simp [exactRationalWalls_aux_walk]
    | succ j => simp [exactRationalWalls_aux_walk]
  · cases j using Fin.lastCases with
    | last => simp [exactRationalWalls_aux_walk]
    | cast j => simp [exactRationalWalls_aux_walk]

private def exactRationalWalls_aux_prefix (H : Wall E r) (x : H.edges → (Fin n → 𝔽₂)) (e : WallEdge r) (i : ℕ) : (Fin n → 𝔽₂) :=
  ∑ j ∈ Finset.range i, if h : j < H.d e+1 then x (exactRationalWalls_aux_seg H e ⟨j,h⟩) else 0

private def exactRationalWalls_aux_total (H : Wall E r) (x : H.edges → (Fin n → 𝔽₂)) (e : WallEdge r) :=
  exactRationalWalls_aux_prefix H x e (H.d e+1)

private def exactRationalWalls_aux_potential (H : Wall E r) (x : H.edges → (Fin n → 𝔽₂)) (A : exactRationalWalls_aux_pt → (Fin n → 𝔽₂)) : H.Vertex → (Fin n → 𝔽₂) :=
  Sum.elim (fun u ↦ A (exactRationalWalls_aux_coord u)) (fun z ↦ A (exactRationalWalls_aux_coord z.1.val.1) + exactRationalWalls_aux_prefix H x z.1 (z.2.val+1))

private theorem exactRationalWalls_aux_traverse [NeZero n] (H : Wall E r) (x : H.edges → (Fin n → 𝔽₂)) (A : exactRationalWalls_aux_pt → (Fin n → 𝔽₂))
    (P : exactRationalWalls_aux_pt → Prop) (T : Set H.Vertex) (e : WallEdge r)
    (left : P (exactRationalWalls_aux_coord e.val.1)) (right : P (exactRationalWalls_aux_coord e.val.2))
    (good : exactRationalWalls_aux_total H x e = A (exactRationalWalls_aux_coord e.val.1) + A (exactRationalWalls_aux_coord e.val.2))
    (off : ∀ z, Sum.inr z ∉ T)
    (gap : Sum.inl e.val.1 ∉ T ∨ Sum.inl e.val.2 ∉ T) :
    (exactRationalWalls_aux_graph H x (exactRationalWalls_aux_potential H x A) T (exactRationalWalls_aux_region H P)).Reachable
      (.inl e.val.1) (.inl e.val.2) := by
  let G := exactRationalWalls_aux_graph H x (exactRationalWalls_aux_potential H x A) T (exactRationalWalls_aux_region H P)
  let p := exactRationalWalls_aux_walk H e
  let a := exactRationalWalls_aux_potential H x A
  have along (i : ℕ) (hi : i ≤ H.d e+1) :
      a (p i) = A (exactRationalWalls_aux_coord e.val.1) + exactRationalWalls_aux_prefix H x e i := by
    by_cases h : i = 0
    · subst i
      simp [a, p, exactRationalWalls_aux_walk, exactRationalWalls_aux_potential, exactRationalWalls_aux_prefix]
    by_cases lt : i-1 < H.d e
    · simp [a, p, exactRationalWalls_aux_walk, exactRationalWalls_aux_potential, h, lt, Nat.sub_add_cancel (show 1 ≤ i by omega)]
    have last : i = H.d e+1 := by omega
    subst i
    change a (p _) = _ + exactRationalWalls_aux_total H x e
    rw [good, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp [a,p,exactRationalWalls_aux_walk,exactRationalWalls_aux_potential]
  have mem (i : ℕ) : p i ∈ exactRationalWalls_aux_region H P := by
    unfold p exactRationalWalls_aux_walk
    split_ifs
    · exact left
    · exact ⟨left,right⟩
    · exact right
  have steps (i : ℕ) (hi : i < H.d e+1) : G.Reachable (p i) (p (i+1)) := by
    by_cases same : p i = p (i+1)
    · rw [same]
    apply SimpleGraph.Adj.reachable
    refine ⟨same, mem _, mem _, ?_, exactRationalWalls_aux_seg H e ⟨i,hi⟩,
      .inl ⟨(exactRationalWalls_aux_seg_eq H e ⟨i,hi⟩).1.symm,
        (exactRationalWalls_aux_seg_eq H e ⟨i,hi⟩).2.symm⟩, ?_⟩
    · by_cases h : i < H.d e
      · exact .inr (by simpa [p,exactRationalWalls_aux_walk,h] using off ⟨e,⟨i,h⟩⟩)
      by_cases hz : i = 0
      · subst i
        simpa [p, exactRationalWalls_aux_walk, show H.d e = 0 by omega] using gap
      have hl : i-1 < H.d e := by omega
      exact .inl (by simpa [p,exactRationalWalls_aux_walk,hz,hl] using off ⟨e,⟨i-1,hl⟩⟩)
    change _ = a (p i) + a (p (i+1))
    rw [along i hi.le, along (i+1) hi]
    simp only [exactRationalWalls_aux_prefix, Finset.sum_range_succ, dite_eq_left hi, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  have path (i : ℕ) (hi : i ≤ H.d e+1) : G.Reachable (p 0) (p i) := by
    induction i with
    | zero => exact .rfl
    | succ i ih => exact (ih (by omega)).trans (steps i hi)
  simpa [p, exactRationalWalls_aux_walk] using path (H.d e+1) le_rfl

/-- Selected rows and column pairs. Each row is even, so a vertical
connection leaves a selected row on the right and enters on the left. -/
private structure exactRationalWalls_aux_mesh (t : ℕ) where
  c : Fin (2*t) → ℕ
  y : Fin t → ℕ
  cols : ∀ i j, i < j → c i + 2 ≤ c j
  rows : ∀ i j, i < j → y i + 2 ≤ y j
  even : ∀ i, y i % 2 = 0

private def exactRationalWalls_aux_at (M : exactRationalWalls_aux_mesh t) (u : ↥(sites t)) : exactRationalWalls_aux_pt :=
  (2 * M.c u.val.1 + (u.val.1.val + u.val.2.val)%2, M.y u.val.2)

private theorem exactRationalWalls_aux_separated (M : exactRationalWalls_aux_mesh t) (u v : ↥(sites t))
    (hx : (exactRationalWalls_aux_at M u).1 ≤ (exactRationalWalls_aux_at M v).1+1) (hx' : (exactRationalWalls_aux_at M v).1 ≤ (exactRationalWalls_aux_at M u).1+1)
    (hy : (exactRationalWalls_aux_at M u).2 ≤ (exactRationalWalls_aux_at M v).2+1) (hy' : (exactRationalWalls_aux_at M v).2 ≤ (exactRationalWalls_aux_at M u).2+1) : u = v := by
  unfold exactRationalWalls_aux_at at *
  dsimp only at hx hx' hy hy'
  apply Subtype.ext
  apply Prod.ext
  · rcases lt_trichotomy u.val.1 v.val.1 with h | h | h
    · have := M.cols _ _ h
      omega
    · exact h
    · have := M.cols _ _ h
      omega
  · rcases lt_trichotomy u.val.2 v.val.2 with h | h | h
    · have := M.rows _ _ h
      omega
    · exact h
    · have := M.rows _ _ h
      omega

private theorem exactRationalWalls_aux_gap (M : exactRationalWalls_aux_mesh t) (u v : ↥(sites t)) :
    ¬ exactRationalWalls_aux_step (exactRationalWalls_aux_at M u) (exactRationalWalls_aux_at M v) := by
  unfold exactRationalWalls_aux_step
  intro h
  have same := exactRationalWalls_aux_separated M u v (by omega) (by omega) (by omega) (by omega)
  subst v
  omega

private def exactRationalWalls_aux_core (M : exactRationalWalls_aux_mesh t) (e : WallEdge t) (w : exactRationalWalls_aux_pt) : Prop :=
  let u := e.val.1
  let v := e.val.2
  (u.val.1.val+1 = v.val.1.val ∧ u.val.2 = v.val.2 ∧
    (exactRationalWalls_aux_at M u).1 < w.1 ∧ w.1 < (exactRationalWalls_aux_at M v).1 ∧ w.2 = M.y u.val.2) ∨
  (u.val.1 = v.val.1 ∧ u.val.2.val+1 = v.val.2.val ∧ w.1/2 = M.c u.val.1 ∧
    M.y u.val.2 < w.2 ∧ w.2 < M.y v.val.2)

private def exactRationalWalls_aux_lane (M : exactRationalWalls_aux_mesh t) (e : WallEdge t) (w : exactRationalWalls_aux_pt) : Prop :=
  w = exactRationalWalls_aux_at M e.val.1 ∨ w = exactRationalWalls_aux_at M e.val.2 ∨ exactRationalWalls_aux_core M e w

private theorem exactRationalWalls_aux_ordered (M : exactRationalWalls_aux_mesh t) {u v : ↥(sites t)}
    (lt : u.val.1 < v.val.1) : (exactRationalWalls_aux_at M u).1 < (exactRationalWalls_aux_at M v).1 := by
  have := M.cols _ _ lt
  simp only [exactRationalWalls_aux_at]
  omega

private theorem exactRationalWalls_aux_miss (M : exactRationalWalls_aux_mesh t) {i j : Fin t} (next : i.val+1 = j.val) (k : Fin t)
    {y : ℕ} (low : M.y i < y) (hi : y < M.y j) : y ≠ M.y k := by
  rintro rfl
  have strict : StrictMono M.y := fun _ _ h ↦ lt_of_lt_of_le (by omega) (M.rows _ _ h)
  have := strict.lt_iff_lt.mp low
  have := strict.lt_iff_lt.mp hi
  omega

private theorem exactRationalWalls_aux_clear (M : exactRationalWalls_aux_mesh t) (e : WallEdge t) (u : ↥(sites t)) :
    ¬ exactRationalWalls_aux_core M e (exactRationalWalls_aux_at M u) := by
  intro h
  have strict : StrictMono M.y := fun _ _ h ↦ lt_of_lt_of_le (by omega) (M.rows _ _ h)
  rcases h with ⟨nx, sy, lo, hi, eq⟩ | ⟨_, ny, _, lo, hi⟩
  · change M.y u.val.2 = _ at eq
    have y := strict.injective eq
    by_cases h : u.val.1 < e.val.1.val.1
    · exact lo.not_ge (exactRationalWalls_aux_ordered M h).le
    by_cases h' : e.val.2.val.1 < u.val.1
    · exact hi.not_ge (exactRationalWalls_aux_ordered M h').le
    have same : u = e.val.1 ∨ u = e.val.2 := by
      rcases (show u.val.1 = e.val.1.val.1 ∨ u.val.1 = e.val.2.val.1 by omega) with a | a
      · exact .inl (Subtype.ext (Prod.ext a y))
      exact .inr (Subtype.ext (Prod.ext a (y.trans sy)))
    rcases same with rfl | rfl <;> omega
  exact exactRationalWalls_aux_miss M ny u.val.2 lo hi rfl

private theorem exactRationalWalls_aux_disjoint (M : exactRationalWalls_aux_mesh t) {e g : WallEdge t} {w : exactRationalWalls_aux_pt}
    (he : exactRationalWalls_aux_core M e w) (hg : exactRationalWalls_aux_core M g w) : e = g := by
  have ymono : StrictMono M.y := fun _ _ h ↦ lt_of_lt_of_le (by omega) (M.rows _ _ h)
  have cmono : StrictMono M.c := fun _ _ h ↦ lt_of_lt_of_le (by omega) (M.cols _ _ h)
  rcases he with ⟨nx,sy,l,h,y⟩ | ⟨sx,ny,c,l,h⟩ <;>
    rcases hg with ⟨nx',sy',l',h',y'⟩ | ⟨sx',ny',c',l',h'⟩
  · have yy := ymono.injective (y.symm.trans y')
    have xx : e.val.1.val.1 = g.val.1.val.1 := by
      rcases lt_trichotomy e.val.1.val.1 g.val.1.val.1 with a | a | a
      · have le : (exactRationalWalls_aux_at M e.val.2).1 ≤ (exactRationalWalls_aux_at M g.val.1).1 := by
          rcases (show e.val.2.val.1 ≤ g.val.1.val.1 by omega).eq_or_lt with eq | lt
          · rw [show e.val.2 = g.val.1 from Subtype.ext (Prod.ext eq (sy.symm.trans yy))]
          exact (exactRationalWalls_aux_ordered M lt).le
        omega
      · exact a
      have le : (exactRationalWalls_aux_at M g.val.2).1 ≤ (exactRationalWalls_aux_at M e.val.1).1 := by
        rcases (show g.val.2.val.1 ≤ e.val.1.val.1 by omega).eq_or_lt with eq | lt
        · rw [show g.val.2 = e.val.1 from Subtype.ext (Prod.ext eq (sy'.symm.trans yy.symm))]
        exact (exactRationalWalls_aux_ordered M lt).le
      omega
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext xx yy))
      (Subtype.ext (Prod.ext (by omega) (by rw [← sy, ← sy', yy]))))
  · exact (exactRationalWalls_aux_miss M ny' _ l' h' y).elim
  · exact (exactRationalWalls_aux_miss M ny _ l h y').elim
  · have xx := cmono.injective (c.symm.trans c')
    have p := ymono.lt_iff_lt.mp (l.trans h')
    have q := ymono.lt_iff_lt.mp (l'.trans h)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext xx (by omega)))
      (Subtype.ext (Prod.ext (by rw [← sx, ← sx', xx]) (by omega))))

private def exactRationalWalls_aux_up (c y : ℕ) : exactRationalWalls_aux_pt := (2*c+(y+1)%2, y)

private def exactRationalWalls_aux_down (c y : ℕ) : exactRationalWalls_aux_pt := (2*c+y%2, y)

/-- Integrate horizontally, then along the zigzags after subtracting those
horizontal gradients. The remaining potentials are constant across each pair. -/
private def exactRationalWalls_aux_row (w : exactRationalWalls_aux_pt → exactRationalWalls_aux_pt → (Fin n → 𝔽₂)) (u : exactRationalWalls_aux_pt) :=
  ∑ j ∈ Finset.range u.1, w (j,u.2) (j+1,u.2)

private def exactRationalWalls_aux_zig (w : exactRationalWalls_aux_pt → exactRationalWalls_aux_pt → (Fin n → 𝔽₂)) (c y : ℕ) :=
  ∑ j ∈ Finset.range y, (w (exactRationalWalls_aux_up c j) (exactRationalWalls_aux_down c (j+1)) +
    exactRationalWalls_aux_row w (exactRationalWalls_aux_up c j) + exactRationalWalls_aux_row w (exactRationalWalls_aux_down c (j+1)))

private theorem exactRationalWalls_aux_integrate [NeZero n] (M : exactRationalWalls_aux_mesh t) (w : exactRationalWalls_aux_pt → exactRationalWalls_aux_pt → (Fin n → 𝔽₂)) (b : (Fin n → 𝔽₂))
    (same : ∀ i j, exactRationalWalls_aux_zig w (M.c i) (M.y j) = b) :
    ∃ A : exactRationalWalls_aux_pt → (Fin n → 𝔽₂),
      (∀ x y : ℕ, (y ∈ Set.range M.y ∨ x%2 = 0) →
        w (x,y) (x+1,y) = A (x,y) + A (x+1,y)) ∧
      ∀ i y, w (exactRationalWalls_aux_up (M.c i) y) (exactRationalWalls_aux_down (M.c i) (y+1)) =
        A (exactRationalWalls_aux_up (M.c i) y) + A (exactRationalWalls_aux_down (M.c i) (y+1)) := by
  let B (c y : ℕ) := if y ∈ Set.range M.y then b else exactRationalWalls_aux_zig w c y
  let A (u : exactRationalWalls_aux_pt) := exactRationalWalls_aux_row w u + B (u.1/2) u.2
  refine ⟨A, ?_, ?_⟩
  · intro x y h
    have eq : B (x/2) y = B ((x+1)/2) y := by
      rcases h with h | h
      · simp only [B, ite_eq_left h]
      rw [show (x+1)/2 = x/2 by omega]
    have step : exactRationalWalls_aux_row w (x+1,y) = exactRationalWalls_aux_row w (x,y) + w (x,y) (x+1,y) :=
      Finset.sum_range_succ _ _
    simp only [A, step, eq]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  intro i y
  have col (z : ℕ) : B (M.c i) z = exactRationalWalls_aux_zig w (M.c i) z := by
    unfold B
    split
    · rename_i h
      obtain ⟨j, rfl⟩ := h
      exact (same i j).symm
    rfl
  have right : (exactRationalWalls_aux_up (M.c i) y).1 / 2 = M.c i := by simp only [exactRationalWalls_aux_up]; omega
  have left : (exactRationalWalls_aux_down (M.c i) (y+1)).1 / 2 = M.c i := by simp only [exactRationalWalls_aux_down]; omega
  unfold A
  rw [right, left, col, col]
  change _ = (_ + exactRationalWalls_aux_zig w (M.c i) y) + (_ + exactRationalWalls_aux_zig w (M.c i) (y+1))
  rw [exactRationalWalls_aux_zig, exactRationalWalls_aux_zig, Finset.sum_range_succ]
  funext j
  simp only [Pi.add_apply]
  exact (by decide : ∀ a b c d : 𝔽₂, a = b + d + (c + (d + (a + b + c)))) _ _ _ _

private theorem exactRationalWalls_aux_join (M : exactRationalWalls_aux_mesh t) (e : WallEdge t)
    (R : exactRationalWalls_aux_pt → exactRationalWalls_aux_pt → Prop) (refl : ∀ u, R u u) (sym : ∀ {u v}, R u v → R v u)
    (trans : ∀ {u v z}, R u v → R v z → R u z)
    (across : ∀ x y, exactRationalWalls_aux_lane M e (x,y) → exactRationalWalls_aux_lane M e (x+1,y) →
      (y ∈ Set.range M.y ∨ x%2 = 0) → R (x,y) (x+1,y))
    (up : ∀ i y, exactRationalWalls_aux_lane M e (exactRationalWalls_aux_up (M.c i) y) → exactRationalWalls_aux_lane M e (exactRationalWalls_aux_down (M.c i) (y+1)) →
      R (exactRationalWalls_aux_up (M.c i) y) (exactRationalWalls_aux_down (M.c i) (y+1))) :
    R (exactRationalWalls_aux_at M e.val.1) (exactRationalWalls_aux_at M e.val.2) := by
  let u := e.val.1
  let v := e.val.2
  rcases (show WallStep u.val v.val from e.property) with ⟨nx,sy⟩ | ⟨sx,ny,odd⟩
  · let a := (exactRationalWalls_aux_at M u).1
    let b := (exactRationalWalls_aux_at M v).1
    let y := M.y u.val.2
    have start : (a,y) = exactRationalWalls_aux_at M u := rfl
    have last : (b,y) = exactRationalWalls_aux_at M v := Prod.ext rfl (congrArg M.y sy)
    have loose (x : ℕ) (lo : a ≤ x) (hi : x ≤ b) : exactRationalWalls_aux_lane M e (x,y) := by
      rcases lo.eq_or_lt with eq | lo
      · exact .inl (eq ▸ start)
      rcases hi.eq_or_lt with eq | hi
      · exact .inr (.inl (eq.symm ▸ last))
      exact .inr (.inr (.inl ⟨nx,sy,lo,hi,rfl⟩))
    have path (x : ℕ) (lo : a ≤ x) (hi : x ≤ b) : R (a,y) (x,y) := by
      induction x, lo using Nat.le_induction with
      | base => exact refl _
      | succ j le ih =>
        exact trans (ih (by omega)) (across j y (loose _ le (by omega))
          (loose _ (by omega) hi) (.inl ⟨_, rfl⟩))
    rw [show e.val.2 = v from rfl, ← last]
    exact path b (exactRationalWalls_aux_ordered (u := u) (v := v) M (by omega)).le le_rfl
  let i := u.val.1
  let c := M.c i
  let a := M.y u.val.2
  let b := M.y v.val.2
  have inc : a+2 ≤ b := M.rows _ _ (show u.val.2 < v.val.2 by omega)
  have start : exactRationalWalls_aux_up c a = exactRationalWalls_aux_at M u := by
    have : a%2 = 0 := M.even _
    exact Prod.ext (show 2*M.c u.val.1+(a+1)%2 = 2*M.c u.val.1+_ by rw [odd]; omega) rfl
  have last : exactRationalWalls_aux_down c b = exactRationalWalls_aux_at M v := by
    have : b%2 = 0 := M.even _
    change (2*M.c u.val.1+b%2,b) = (2*M.c v.val.1+(v.val.1.val+v.val.2.val)%2,b)
    rw [sx]
    congr 1
    omega
  have mid (j x : ℕ) (lo : a < j) (hi : j < b) (hx : x/2 = c) : exactRationalWalls_aux_lane M e (x,j) :=
    .inr (.inr (.inr ⟨sx,ny,hx,lo,hi⟩))
  have rising (j : ℕ) (lo : a ≤ j) (hi : j < b) : exactRationalWalls_aux_lane M e (exactRationalWalls_aux_up c j) := by
    rcases lo.eq_or_lt with eq | lo
    · subst j
      exact .inl start
    exact mid j (2*c+(j+1)%2) lo hi (by omega)
  have falling (j : ℕ) (lo : a < j) (hi : j ≤ b) : exactRationalWalls_aux_lane M e (exactRationalWalls_aux_down c j) := by
    rcases hi.eq_or_lt with eq | hi
    · subst j
      exact .inr (.inl last)
    exact mid j (2*c+j%2) lo hi (by omega)
  have along (j : ℕ) (lo : a < j) (hi : j < b) : R (exactRationalWalls_aux_down c j) (exactRationalWalls_aux_up c j) := by
    have edge := across (2*c) j (mid j _ lo hi (by omega)) (mid j _ lo hi (by omega))
      (.inr (by omega))
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h | h
    · simpa [exactRationalWalls_aux_down, exactRationalWalls_aux_up, h, show (j+1)%2 = 1 by omega] using edge
    simpa [exactRationalWalls_aux_down, exactRationalWalls_aux_up, h, show (j+1)%2 = 0 by omega] using sym edge
  have path (j : ℕ) (lo : a ≤ j) (hi : j < b) :
      R (exactRationalWalls_aux_up c a) (exactRationalWalls_aux_down c (j+1)) := by
    induction j, lo using Nat.le_induction with
    | base => exact up i a (rising _ le_rfl hi) (falling _ (by omega) hi)
    | succ j le ih =>
      exact trans (trans (ih (by omega)) (along _ (by omega) hi))
        (up i _ (rising _ (by omega) hi) (falling _ (by omega) hi))
  have h := path (b-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (show 1 ≤ b by omega), start, last] at h

private theorem exactRationalWalls_aux_term (M : exactRationalWalls_aux_mesh t) {e : WallEdge t} {u : ↥(sites t)}
    (h : exactRationalWalls_aux_lane M e (exactRationalWalls_aux_at M u)) : u = e.val.1 ∨ u = e.val.2 := by
  have inj : Injective (exactRationalWalls_aux_at M) := by
    intro v w eq
    apply exactRationalWalls_aux_separated M v w <;> rw [eq] <;> omega
  rcases h with eq | eq | hc
  · exact .inl (inj eq)
  · exact .inr (inj eq)
  exact (exactRationalWalls_aux_clear M e u hc).elim

private theorem exactRationalWalls_aux_unique (M : exactRationalWalls_aux_mesh t) {e g : WallEdge t} {w : exactRationalWalls_aux_pt}
    (he : exactRationalWalls_aux_lane M e w) (hg : exactRationalWalls_aux_lane M g w) (diff : e ≠ g) : w ∈ Set.range (exactRationalWalls_aux_at M) := by
  rcases he with rfl | rfl | he
  · exact Set.mem_range_self _
  · exact Set.mem_range_self _
  rcases hg with rfl | rfl | hg
  · exact Set.mem_range_self _
  · exact Set.mem_range_self _
  exact (diff (exactRationalWalls_aux_disjoint M he hg)).elim

private def exactRationalWalls_aux_height (H : Wall E r) : H.Vertex → ℕ :=
  Sum.elim (fun u ↦ u.val.2.val) (fun z ↦ z.1.val.1.val.2.val)

private theorem exactRationalWalls_aux_limits (M : exactRationalWalls_aux_mesh t) (l h : ℕ)
    (cols : ∀ i, 1 ≤ M.c i ∧ M.c i+1 < r) (rows : ∀ j, l ≤ M.y j ∧ M.y j < h)
    (e : WallEdge t) {w : exactRationalWalls_aux_pt} (mem : exactRationalWalls_aux_lane M e w) :
    0 < w.1 ∧ w.1+1 < 2*r ∧ l ≤ w.2 ∧ w.2 < h := by
  have c := cols e.val.1.val.1
  have c' := cols e.val.2.val.1
  have y := rows e.val.1.val.2
  have y' := rows e.val.2.val.2
  rcases mem with rfl | rfl | ⟨_,_,a,b,d⟩ | ⟨_,_,a,b,d⟩
  all_goals try simp only [exactRationalWalls_aux_at] at *
  all_goals omega

private theorem exactRationalWalls_aux_place [NeZero n] (H : Wall E r) (x : H.edges → (Fin n → 𝔽₂)) (w : exactRationalWalls_aux_pt → exactRationalWalls_aux_pt → (Fin n → 𝔽₂))
    (cost : ∀ e : WallEdge r, w (exactRationalWalls_aux_coord e.val.1) (exactRationalWalls_aux_coord e.val.2) = exactRationalWalls_aux_total H x e)
    (ht : 2 ≤ t) (M : exactRationalWalls_aux_mesh t) (l h : ℕ) (hr : h ≤ r)
    (cols : ∀ i, 1 ≤ M.c i ∧ M.c i+1 < r) (rows : ∀ j, l ≤ M.y j ∧ M.y j < h)
    (b : (Fin n → 𝔽₂)) (same : ∀ i j, exactRationalWalls_aux_zig w (M.c i) (M.y j) = b) :
    ∃ (J : Wall E t) (s : J.edges ⊆ H.edges) (ι : J.Vertex ↪ H.Vertex),
      exactRationalWalls_aux_track H J s ι ∧ (∀ u, l ≤ exactRationalWalls_aux_height H (ι u) ∧ exactRationalWalls_aux_height H (ι u) < h) ∧
      ∀ i, exactRationalWalls_aux_edge s (fun e ↦ x e i) ∈ J.cut := by
  obtain ⟨A, horiz, vert⟩ := exactRationalWalls_aux_integrate M w b same
  have existsSite (z : exactRationalWalls_aux_pt) : ∃ u : ↥(sites r),
      0 < z.1 → z.1+1 < 2*r → z.2 < r → exactRationalWalls_aux_coord u = z := by
    have order := H.order
    obtain ⟨u, _⟩ := exactRationalWalls_aux_site (r := r) (1,0) (by decide) (by dsimp; omega) (by dsimp; omega)
    by_cases ok : 0 < z.1 ∧ z.1+1 < 2*r ∧ z.2 < r
    · obtain ⟨v, hv⟩ := exactRationalWalls_aux_site z ok.1 ok.2.1 ok.2.2
      exact ⟨v, fun _ _ _ ↦ hv⟩
    exact ⟨u, fun hx hy hz ↦ (ok ⟨hx,hy,hz⟩).elim⟩
  choose site valid using existsSite
  let f (u : ↥(sites t)) : H.Vertex := .inl (site (exactRationalWalls_aux_at M u))
  let S (e : WallEdge t) := exactRationalWalls_aux_region H (exactRationalWalls_aux_lane M e)
  have val (u : ↥(sites t)) : exactRationalWalls_aux_coord (site (exactRationalWalls_aux_at M u)) = exactRationalWalls_aux_at M u := by
    have := cols u.val.1
    have := rows u.val.2
    apply valid <;> simp only [exactRationalWalls_aux_at] <;> omega
  have read {e : WallEdge t} {z} (hz : exactRationalWalls_aux_lane M e z) : exactRationalWalls_aux_coord (site z) = z := by
    obtain ⟨x1,x2,_,y⟩ := exactRationalWalls_aux_limits M l h cols rows e hz
    exact valid z x1 x2 (y.trans_le hr)
  have inj : Injective f := by
    intro u v eq
    have he := congrArg exactRationalWalls_aux_coord (Sum.inl.inj eq)
    rw [val, val] at he
    apply exactRationalWalls_aux_separated M u v <;> rw [he] <;> omega
  have lift {z : ↥(sites r)} (hz : exactRationalWalls_aux_coord z ∈ Set.range (exactRationalWalls_aux_at M)) :
      Sum.inl z ∈ Set.range f := by
    obtain ⟨u, hu⟩ := hz
    exact ⟨u, congrArg Sum.inl (exactRationalWalls_aux_coord_inj ((val u).trans hu))⟩
  have gap {z z' : ↥(sites r)} (step : WallStep z.val z'.val)
      (mem : exactRationalWalls_aux_coord z ∈ Set.range (exactRationalWalls_aux_at M)) (mem' : exactRationalWalls_aux_coord z' ∈ Set.range (exactRationalWalls_aux_at M)) : False := by
    obtain ⟨u,hu⟩ := mem
    obtain ⟨v,hv⟩ := mem'
    exact exactRationalWalls_aux_gap M u v (by rw [hu,hv]; exact (exactRationalWalls_aux_wallStep _ _).mp step)
  refine exactRationalWalls_aux_realize H x (exactRationalWalls_aux_potential H x A) ht f inj S
    (fun z ↦ l ≤ exactRationalWalls_aux_height H z ∧ exactRationalWalls_aux_height H z < h)
    ?_ ?_ ?_ ?_ ?_
  · intro u
    change l ≤ (exactRationalWalls_aux_coord (site (exactRationalWalls_aux_at M u))).2 ∧ (exactRationalWalls_aux_coord (site (exactRationalWalls_aux_at M u))).2 < h
    rw [val]
    exact rows u.val.2
  · rintro e (u | ⟨z,i⟩) hz
    · exact (exactRationalWalls_aux_limits M l h cols rows e (w := exactRationalWalls_aux_coord u) hz).2.2
    · exact (exactRationalWalls_aux_limits M l h cols rows e (w := exactRationalWalls_aux_coord z.val.1) hz.1).2.2
  · intro e u hu
    change exactRationalWalls_aux_lane M e (exactRationalWalls_aux_coord (site (exactRationalWalls_aux_at M u))) at hu
    rw [val] at hu
    exact exactRationalWalls_aux_term M hu
  · rintro e g (u | ⟨z,i⟩) he hg off
    · by_contra ne
      exact off (lift (exactRationalWalls_aux_unique M (w := exactRationalWalls_aux_coord u) he hg ne))
    · by_contra ne
      exact gap z.property (exactRationalWalls_aux_unique M he.1 hg.1 ne) (exactRationalWalls_aux_unique M he.2 hg.2 ne)
  intro e
  let G := exactRationalWalls_aux_graph H x (exactRationalWalls_aux_potential H x A) (Set.range f) (S e)
  let R (u v : exactRationalWalls_aux_pt) := G.Reachable (.inl (site u)) (.inl (site v))
  have along {u v} (hu : exactRationalWalls_aux_lane M e u) (hv : exactRationalWalls_aux_lane M e v) (step : exactRationalWalls_aux_step u v)
      (correct : w u v = A u + A v) : R u v := by
    have rel : WallStep (site u).val (site v).val :=
      (exactRationalWalls_aux_wallStep _ _).mpr (by rw [read hu, read hv]; exact step)
    let z : WallEdge r := ⟨(site u, site v), rel⟩
    apply exactRationalWalls_aux_traverse H x A (exactRationalWalls_aux_lane M e) (Set.range f) z
    · change exactRationalWalls_aux_lane M e (exactRationalWalls_aux_coord (site u))
      rwa [read hu]
    · change exactRationalWalls_aux_lane M e (exactRationalWalls_aux_coord (site v))
      rwa [read hv]
    · rw [← cost]
      change w (exactRationalWalls_aux_coord (site u)) (exactRationalWalls_aux_coord (site v)) = A (exactRationalWalls_aux_coord (site u)) + A (exactRationalWalls_aux_coord (site v))
      rwa [read hu, read hv]
    · rintro z' ⟨i,hi⟩
      cases hi
    by_contra! bad
    obtain ⟨⟨i,hi⟩,j,hj⟩ := bad
    exact gap rel ⟨i, (val i).symm.trans (congrArg exactRationalWalls_aux_coord (Sum.inl.inj hi))⟩
      ⟨j, (val j).symm.trans (congrArg exactRationalWalls_aux_coord (Sum.inl.inj hj))⟩
  apply exactRationalWalls_aux_join M e R (fun _ ↦ .rfl) (fun h ↦ h.symm) (fun h g ↦ h.trans g)
  · exact fun x y hu hv ok ↦ along hu hv (.inl ⟨rfl,rfl⟩) (horiz x y ok)
  intro i y hu hv
  exact along hu hv (.inr ⟨rfl,rfl, by simp only [exactRationalWalls_aux_up]; omega⟩) (vert i y)

end

section

open Shared.Binary Shared.Cap Shared.Saturation

variable {E : Type} {r t h : ℕ}

private theorem exactRationalWalls_aux_rank [Fintype E] (U V : BinarySpace E) (near : distance U V ≤ h) :
    finrank 𝔽₂ (U.map V.mkQ) ≤ h := by
  have d := finrank_map_add_finrank_inf_ker U V.mkQ
  rw [Submodule.ker_mkQ] at d
  unfold distance at near
  omega

/-- Representatives of a basis modulo the cut space, padded to h words. -/
private theorem exactRationalWalls_aux_reps [Fintype E] (U V : BinarySpace E) (near : distance U V ≤ h) :
    ∃ x : Fin h → E → 𝔽₂, ∀ W : BinarySpace E, V ≤ W → (∀ i, x i ∈ W) → U ≤ W := by
  let T := U.map V.mkQ
  let B := Module.finBasis 𝔽₂ T
  let e := Fin.castLE (exactRationalWalls_aux_rank U V near)
  choose y hy using fun i ↦ V.mkQ_surjective (B i).val
  refine ⟨Function.extend e y 0,?_⟩
  intro W sub ok
  have le : T ≤ W.map V.mkQ := by
    have all : ⊤ ≤ (W.map V.mkQ).comap T.subtype := by
      rw [← B.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have mem := ok (e i)
      rw [show Function.extend e y 0 (e i) = y i from
        (Fin.castLE_injective _).extend_apply _ _ _] at mem
      exact ⟨y i,mem,hy i⟩
    exact fun a ha ↦ all (show (⟨a,ha⟩ : T) ∈ (⊤ : Submodule 𝔽₂ T) from trivial)
  intro z hz
  obtain ⟨w,hw,eq⟩ := le (show V.mkQ z ∈ T from ⟨z,hz,rfl⟩)
  have mem : z - w ∈ V := by
    rw [← Submodule.ker_mkQ V, LinearMap.mem_ker, map_sub,eq,sub_self]
  simpa only [sub_add_cancel] using W.add_mem (sub mem) hw

/-- The row and zigzag colors are vectors of all h errors. Select one
monochromatic mesh in each of h + 1 disjoint horizontal bands. -/
private theorem exactRationalWalls_aux_bands [NeZero h] (H : Wall E r) (ht : 2 ≤ t)
    (large : binaryWallOrder h t ≤ r) (x : Fin h → H.edges → 𝔽₂) :
    ∃ (J : Fin (h+1) → Wall E t) (s : ∀ i, (J i).edges ⊆ H.edges)
      (ι : ∀ i, (J i).Vertex ↪ H.Vertex),
      (∀ i, exactRationalWalls_aux_track H (J i) (s i) (ι i)) ∧
      (∀ i j, i ≠ j → ∀ u v, ι i u ≠ ι j v) ∧
      ∀ i a, exactRationalWalls_aux_edge (s i) (x a) ∈ (J i).cut := by
  let ν := 2^h
  let u := (h+1)*t
  let N := ν^(ν*t)*(2*t)
  let d := 2*(ν*t)
  have pos : 0 < ν := by unfold ν; positivity
  have size : 2*t ≤ u := Nat.mul_le_mul_right _ (by have := NeZero.ne h; omega)
  have lt : t ≤ u := by omega
  change 2 + ν*u + 2*u*ν^(ν*u) ≤ r at large
  have width : 2*N + 2 ≤ r := by
    have bound : 2*N ≤ 2*u*ν^(ν*u) := by
      unfold N
      rw [Nat.mul_comm (ν ^ _), ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 size)
        (Nat.pow_le_pow_right pos (Nat.mul_le_mul_left ν lt))
    omega
  have height : (h+1)*d ≤ r := by
    have power : ν ≤ ν^(ν*u) := by
      simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ ν*u from Nat.mul_pos pos (by omega))
    have bound := Nat.mul_le_mul_left (2*u) power
    have eq : (h+1)*d = 2*u*ν := by unfold d u; ring
    omega
  let key (e : WallEdge r) := (exactRationalWalls_aux_coord e.val.1, exactRationalWalls_aux_coord e.val.2)
  have inj : Injective key := by
    intro e g eq
    exact Subtype.ext (Prod.ext (exactRationalWalls_aux_coord_inj (Prod.mk.inj eq).1) (exactRationalWalls_aux_coord_inj (Prod.mk.inj eq).2))
  let X (e : H.edges) (i) := x i e
  let w : exactRationalWalls_aux_pt → exactRationalWalls_aux_pt → (Fin h → 𝔽₂) :=
    fun u v ↦ Function.extend key (exactRationalWalls_aux_total H X) 0 (u,v)
  have cost (e) : w (exactRationalWalls_aux_coord e.val.1) (exactRationalWalls_aux_coord e.val.2) = exactRationalWalls_aux_total H X e :=
    inj.extend_apply _ _ _
  have band (i : Fin (h+1)) :
      ∃ (J : Wall E t) (s : J.edges ⊆ H.edges) (ι : J.Vertex ↪ H.Vertex),
        exactRationalWalls_aux_track H J s ι ∧
        (∀ u, i.val*d ≤ exactRationalWalls_aux_height H (ι u) ∧ exactRationalWalls_aux_height H (ι u) < (i.val+1)*d) ∧
        ∀ a, exactRationalWalls_aux_edge s (x a) ∈ J.cut := by
    let color (j : Fin N) (a : Fin (ν*t)) := exactRationalWalls_aux_zig w (2*j.val+1) (i.val*d+2*a.val)
    obtain ⟨cols,b,same⟩ := wallsFromGrids_aux_select (m := 2*t) color (by
      simp [ZMod.card,N,ν])
    obtain ⟨rows,z,mono⟩ := wallsFromGrids_aux_select (m := t) b (by
      simp [ZMod.card,ν])
    let M : exactRationalWalls_aux_mesh t := {
      c := fun j ↦ 2*(cols j).val+1
      y := fun a ↦ i.val*d+2*(rows a).val
      cols := by intro a b lt; have := cols.strictMono lt; omega
      rows := by intro a b lt; have := rows.strictMono lt; omega
      even := by intro a; unfold d; rw [← Nat.mul_assoc,Nat.mul_comm i.val 2,Nat.mul_assoc]; omega }
    refine exactRationalWalls_aux_place H X w cost ht M (i.val*d) ((i.val+1)*d)
      ((Nat.mul_le_mul_right d i.isLt).trans height) ?_ ?_ z
      (fun j a ↦ (congrFun (same j) (rows a)).trans (mono a))
    · intro j
      change 1 ≤ 2*(cols j).val+1 ∧ 2*(cols j).val+1+1 < r
      omega
    intro a
    change i.val*d ≤ i.val*d+2*(rows a).val ∧ i.val*d+2*(rows a).val < _
    rw [Nat.add_mul,one_mul]
    unfold d
    omega
  choose J s ι track banded hit using band
  refine ⟨J,s,ι,track,?_,hit⟩
  intro i j ne a b eq
  have p := banded i a
  have q := banded j b
  rw [eq] at p
  rcases lt_or_gt_of_ne ne with lt|lt
  · have := Nat.mul_le_mul_right d (show i.val+1 ≤ j.val from lt)
    omega
  have := Nat.mul_le_mul_right d (show j.val+1 ≤ i.val from lt)
  omega

private theorem exactRationalWalls_aux_binary [Fintype E] (V : BinarySpace E) (H : Wall E r)
    (ht : 2 ≤ t) (large : binaryWallOrder h t ≤ r)
    (near : distance (proj V H.edges) H.cut ≤ h) :
    ∃ J : Wall E t, H.Subwall J ∧ proj V J.edges = J.cut := by
  by_cases zero : h = 0
  · subst h
    obtain ⟨J,s,ι,track,_⟩ := exactRationalWalls_aux_block H 0 ht (by simp [binaryWallOrder] at large; omega)
    have eq := (distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero near)
    exact ⟨J,⟨s,ι,track⟩,by rw [← exactRationalWalls_aux_proj V s,eq,exactRationalWalls_aux_cut track]⟩
  let _ : NeZero h := ⟨zero⟩
  let U := proj V H.edges
  obtain ⟨x,gen⟩ := exactRationalWalls_aux_reps U H.cut near
  obtain ⟨J,s,ι,track,apart,hit⟩ := exactRationalWalls_aux_bands H ht large x
  have le (i) : U.map (exactRationalWalls_aux_edge (s i)) ≤ (J i).cut := by
    apply Submodule.map_le_iff_le_comap.mpr
    exact gen _ (Submodule.map_le_iff_le_comap.mp (exactRationalWalls_aux_cut (track i)).le) (hit i)
  by_contra bad
  have miss (i) : ∃ y ∈ (J i).cut, y ∉ U.map (exactRationalWalls_aux_edge (s i)) := by
    apply Set.not_subset.mp
    intro rev
    apply bad
    refine ⟨J i,⟨s i,ι i,track i⟩,?_⟩
    rw [← exactRationalWalls_aux_proj V (s i)]
    exact le_antisymm (le i) rev
  have lift (i) : ∃ z ∈ H.cut, exactRationalWalls_aux_edge (s i) z ∉ U.map (exactRationalWalls_aux_edge (s i)) ∧
      ∀ j, i ≠ j → exactRationalWalls_aux_edge (s j) z = 0 := by
    obtain ⟨_,⟨a,rfl⟩,out⟩ := miss i
    let b := Function.extend (ι i) a 0
    refine ⟨_,⟨b,rfl⟩,?_,?_⟩
    · change exactRationalWalls_aux_edge (s i) (fun e ↦ b (H.left e) + b (H.right e)) ∉ _
      rw [exactRationalWalls_aux_map (track i) b]
      have eq : b ∘ ι i = a := funext fun u ↦ (ι i).injective.extend_apply _ _ _
      exact fun h ↦ out (by rw [← eq]; exact h)
    intro j ne
    have off (v) : b (ι j v) = 0 := by
      have out : ¬ ∃ u, ι i u = ι j v := fun ⟨u,e⟩ ↦ apart i j ne u v e
      simp [b,out]
    change exactRationalWalls_aux_edge (s j) (fun e ↦ b (H.left e) + b (H.right e)) = 0
    rw [exactRationalWalls_aux_map (track j) b]
    funext e
    simp [off]
  choose z mem missing off using lift
  let f (i) := U.mkQ (z i)
  have ind : LinearIndependent 𝔽₂ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have joint : (∑ j, a j • z j) ∈ U := by
      rw [← Submodule.ker_mkQ U,LinearMap.mem_ker,map_sum]
      simpa only [map_smul] using ha
    have val : exactRationalWalls_aux_edge (s i) (∑ j, a j • z j) ∈ U.map (exactRationalWalls_aux_edge (s i)) :=
      ⟨_,joint,rfl⟩
    rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_smul] at val
    · by_contra nz
      have one : a i = 1 := (by decide : ∀ x : 𝔽₂, x ≠ 0 → x = 1) _ nz
      rw [one,one_smul] at val
      exact missing i val
    intro j _ ne
    rw [map_smul,off j i ne,smul_zero]
  have incl : Submodule.span 𝔽₂ (Set.range f) ≤ H.cut.map U.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,mem i,rfl⟩
  have low := (Submodule.finrank_mono incl).trans (exactRationalWalls_aux_rank H.cut U
    ((distance_comm _ _).trans_le near))
  rw [finrank_span_eq_card ind,Fintype.card_fin] at low
  omega

private theorem exactRationalWalls_aux_order (h i : ℕ) : 2 ≤ wallDescentOrder h t i := by
  cases i <;> rw [wallDescentOrder,binaryWallOrder] <;> exact
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private theorem exactRationalWalls_aux_descent [Fintype E] (L : RationalSpace E) (H : Wall E r)
    (ht : 2 ≤ t) (i : ℕ) (hi : i ≤ h) (cap : rho L < 2^(i+1))
    (large : wallDescentOrder h t i ≤ r)
    (near : distance (proj (bin L) H.edges) H.cut ≤ h) :
    ∃ J : Wall E t, H.Subwall J ∧ ∃ o, proj L J.edges = J.grad o := by
  induction i generalizing r L with
  | zero =>
    rw [wallDescentOrder] at large
    obtain ⟨J,hj,eq⟩ := exactRationalWalls_aux_binary (bin L) H ht large near
    rw [pow_one] at cap
    exact ⟨J,hj,exactRationalWalls_aux_sign J L (by omega) eq⟩
  | succ i ih =>
    let n := wallDescentOrder h t i
    have nt : 2 ≤ n := exactRationalWalls_aux_order h i
    rw [wallDescentOrder] at large
    obtain ⟨A,ha,eq⟩ := exactRationalWalls_aux_binary (bin L) H (t := 2*n) (by omega) large near
    obtain ⟨J,s,ι,hj,left⟩ := exactRationalWalls_aux_block A 0 nt (by omega)
    obtain ⟨K,g,κ,hk,right⟩ := exactRationalWalls_aux_block A n nt (by omega)
    have apart : ∀ u v, ι u ≠ κ v := by
      intro u v same
      have low := (left u).2
      rw [same] at low
      exact (right v).1.not_gt (by simpa using low)
    have run (B : Wall E n) (s : B.edges ⊆ A.edges) (j : B.Vertex ↪ A.Vertex)
        (track : exactRationalWalls_aux_track A B s j) (drop : rho (proj L B.edges) < 2^(i+1)) :
        ∃ J : Wall E t, H.Subwall J ∧ ∃ o, proj L J.edges = J.grad o := by
      let M := padded B.edges (proj L B.edges)
      have capM : rho M = rho (proj L B.edges) := (padded_eq _ _).1
      have agree : project M B.edges = proj L B.edges := project_padded _ _
      have reduce : proj (bin M) B.edges = modTwo (proj L B.edges) := by
        have test := (project_of_rho_eq M B.edges (agree ▸ capM.symm)).1
        rwa [agree] at test
      have loss : distance (proj (bin M) B.edges) B.cut ≤ h := by
        have read := (SignLift.read L (Subtype.val : B.edges → E) Subtype.val_injective).2
        have hb : proj (bin L) B.edges = B.cut := by
          rw [← exactRationalWalls_aux_proj (bin L) s,eq,exactRationalWalls_aux_cut track]
        rw [reduce,← hb]
        exact read.trans (Nat.le_trans (Nat.le_of_lt_succ
          (Nat.log_lt_of_lt_pow (rho_pos L).ne' cap)) hi)
      obtain ⟨C,hc,o,ho⟩ := ih M B (by omega) (capM.trans_lt drop) le_rfl loss
      refine ⟨C,exactRationalWalls_aux_trans ha (exactRationalWalls_aux_trans ⟨s,j,track⟩ hc),o,?_⟩
      obtain ⟨sub,_⟩ := hc
      have same : proj M B.edges = proj L B.edges := agree
      rwa [← exactRationalWalls_aux_proj M sub,same,exactRationalWalls_aux_proj] at ho
    rw [pow_succ'] at cap
    have big : 2 ≤ 2^(i+1) := by
      rw [pow_succ]
      have : 0 < 2^i := by positivity
      omega
    rcases exactRationalWalls_aux_drop L big cap eq hj hk apart with a|a
    · exact run J s ι hj a
    · exact run K g κ hk a

end

/-- Theorem 7.16 (Exact rational walls). For bounded μ and binary error b,
a sufficiently large subdivided wall contains a subdivided wall of order t
with an orientation giving the exact rational projection. -/
theorem exactRationalWalls (D b t : ℕ) (hD : 1 ≤ D) (ht : 4 ≤ t) :
    let c := Nat.log 2 D
    let h := max b c
    let r₀ := wallDescentOrder h t c
    ∀ (E : Type) [Fintype E] (L : RationalSpace E) (r : ℕ) (H : Wall E r),
      μ L ≤ D → r₀ ≤ r → dist (proj (bin L) H.edges) H.cut ≤ b →
      ∃ H' : Wall E t, H.Subwall H' ∧ ∃ o, proj L H'.edges = H'.grad o := by
  intro c h r₀ E inst L r H cap large near
  exact exactRationalWalls_aux_descent L H (by omega) c (le_max_right _ _)
    (lt_of_le_of_lt cap (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D))
    large (near.trans (le_max_left _ _))

end GroupOptimization.DeltaModularIP
end
