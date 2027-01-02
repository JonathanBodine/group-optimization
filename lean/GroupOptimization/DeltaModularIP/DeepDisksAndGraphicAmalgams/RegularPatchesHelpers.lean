import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.Definitions
import GroupOptimization.DeltaModularIP.Shared.RationalWall.Local
import GroupOptimization.DeltaModularIP.Shared.WallGraph.Halve

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

open Shared.Subdivision (Nodes source target Steps diff)
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (col wallPoints wallSteps Mark owner)
open Shared

theorem regularSquare_aux_owners (H : Wall G r) {p q : Point r} {u : U}
    (hp : H.owns p u) (hq : H.owns q u) : p = q := by
  rcases hp with rfl | ⟨e,rfl,h⟩ <;> rcases hq with eq | ⟨f,rfl,k⟩
  · exact H.vertex.injective eq
  · exact (Set.disjoint_left.mp (H.fresh f) k ⟨p,rfl⟩).elim
  · exact (Set.disjoint_left.mp (H.fresh e) h ⟨q,eq.symm⟩).elim
  · by_cases he : e = f
    · rw [he]
    exact (Set.disjoint_left.mp (H.apart he) h k).elim

theorem regularSquare_aux_coords (H : Wall G r) (all : H.omitted = ∅) :
    ∃ (v : Site r ≃ Point r) (e : Link r ≃ ↥(H.omittedᶜ)),
      (∀ i, (v i).val = (col i,Shared.Tracks.row i)) ∧
      ∀ i, (e i).val.val = (v (lo r i), v (hi r i)) := by
  let f : Site r → Point r := fun p ↦ ⟨(col p,Shared.Tracks.row p),by
    obtain ⟨a,b,c,d,l,h⟩ := (wallPoints r).1 p
    simp only [Nat.even_iff]
    exact ⟨a,b,c,d,fun e ↦ l (Prod.mk.inj e),fun e ↦ h (Prod.mk.inj e).symm⟩⟩
  have bij : Bijective f := by
    refine ⟨fun i j h ↦ (wallPoints r).2.2 _ _ (Prod.mk.inj (congrArg Subtype.val h)).1
      (Prod.mk.inj (congrArg Subtype.val h)).2,fun p ↦ ?_⟩
    obtain ⟨a,b,c,d,h,k⟩ := p.property
    simp only [Nat.even_iff] at k
    obtain ⟨i,x,y⟩ := (wallPoints r).2.1 _ _
      ⟨a,b,c,d,fun e ↦ h (Prod.ext e.1 e.2),fun e ↦ k (Prod.ext e.2 e.1)⟩
    exact ⟨i,Subtype.ext (Prod.ext x y)⟩
  let g : Link r → ↥(H.omittedᶜ) := fun i ↦ ⟨⟨(f (lo r i), f (hi r i)),by
    rcases (wallSteps r _ _).mp ⟨i,rfl,rfl⟩ with ⟨a,b⟩ | ⟨a,b,c⟩
    · exact Or.inl (Prod.ext a.symm b.symm)
    · exact Or.inr ⟨Prod.ext a.symm b.symm,Nat.odd_iff.mpr c⟩⟩,by simp [all]⟩
  have bg : Bijective g := by
    constructor
    · intro i j eq
      have e : (f (lo r i),f (hi r i)) = (f (lo r j),f (hi r j)) :=
        congrArg (fun x : ↥(H.omittedᶜ) ↦ x.val.val) eq
      exact (Shared.WallGraph.simpleWall r).1.2 i j
        (.inl ⟨bij.1 (Prod.mk.inj e).1,bij.1 (Prod.mk.inj e).2⟩)
    intro e
    obtain ⟨i,hi⟩ := bij.2 e.val.val.1
    obtain ⟨j,hj⟩ := bij.2 e.val.val.2
    have adj := e.val.property
    dsimp only at adj
    rw [← hi,← hj] at adj
    have pair : ∃ k, lo r k = i ∧ Shared.Wall.hi r k = j := by
      apply (wallSteps r _ _).mpr
      rcases adj with h | ⟨h,o⟩
      · exact .inl ⟨(Prod.mk.inj h).1.symm,(Prod.mk.inj h).2.symm⟩
      exact .inr ⟨(Prod.mk.inj h).1.symm,(Prod.mk.inj h).2.symm,Nat.odd_iff.mp o⟩
    obtain ⟨k,rfl,rfl⟩ := pair
    exact ⟨k,Subtype.ext (Subtype.ext (Prod.ext hi hj))⟩
  exact ⟨Equiv.ofBijective f bij,Equiv.ofBijective g bg,fun _ ↦ rfl,fun _ ↦ rfl⟩

-- Enumerate a route from its first end to its last, including zero internal vertices.
private theorem regularSquare_aux_path (P : Path G) {x y : U} (ends : P.between x y)
    (hne : x ≠ y) (forward : ∀ i, G.tail (P.e i) = P.v i.castSucc) :
    ∃ (d : ℕ) (f : Fin d ↪ U) (g : Fin (d+1) ↪ E),
      Set.range f = P.internal ∧ Set.range g = Set.range P.e ∧
      ∀ j, G.tail (g j) = Fin.cases x f j ∧ G.head (g j) = Fin.lastCases y f j := by
  obtain ⟨_|d,v,e,step⟩ := P
  · exact (hne (ends.1.symm.trans ends.2)).elim
  let f : Fin d ↪ U := ⟨fun i ↦ v i.castSucc.succ,
    fun _ _ h ↦ Fin.castSucc_injective _ (Fin.succ_injective _ (v.injective h))⟩
  refine ⟨d,f,e,?_,rfl,?_⟩
  · ext u
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨⟨_,rfl⟩,?_⟩
      rintro (h | h) <;> have := congrArg Fin.val (v.injective h) <;> simp at this
      omega
    · rintro ⟨⟨i,rfl⟩,ni⟩
      cases i using Fin.lastCases
      · exact (ni (.inr rfl)).elim
      rename_i j
      cases j using Fin.cases
      · exact (ni (.inl rfl)).elim
      rename_i j
      exact ⟨j,rfl⟩
  intro j
  have h : G.tail (e j) = v j.castSucc := forward j
  have k : G.head (e j) = v j.succ := by
    rcases step j with s|s
    · exact s.2
    have := congrArg Fin.val (v.injective (h.symm.trans s.1))
    simp at this
  rw [h,k]
  constructor
  · cases j using Fin.cases
    · exact ends.1
    rfl
  · cases j using Fin.lastCases
    · rw [Fin.lastCases_last,Fin.succ_last]
      exact ends.2
    rw [Fin.lastCases_castSucc]
    rfl

theorem regularSquare_aux_labels (H : Wall G r) (whole : H.whole)
    (all : H.omitted = ∅) (forward : H.forward) :
    ∃ (d : Link r → ℕ) (s : Site r ≃ Point r) (v : Mark d ≃ U) (e : Subdivision.Steps d ≃ E),
      (∀ i, (s i).val = (col i,Shared.Tracks.row i)) ∧
      (∀ u, H.owns (s (owner d u)) (v u)) ∧
      (∀ i, v (.inl i) = H.vertex (s i)) ∧
      (∃ t : Link r ≃ ↥(H.omittedᶜ), ∀ i,
        (t i).val.val = (s (lo r i), s (hi r i)) ∧
        Set.range (fun j : Fin (d i) ↦ v (.inr ⟨i,j⟩)) = (H.route (t i)).internal ∧
        Set.range (fun j : Fin (d i+1) ↦ e ⟨i,j⟩) = Set.range (H.route (t i)).e) ∧
      ∀ i, G.tail (e i) = v (source (lo r) d i) ∧ G.head (e i) = v (target (hi r) d i) := by
  obtain ⟨s,t,coords,ends⟩ := regularSquare_aux_coords H all
  have path (i : Link r) := regularSquare_aux_path (H.route (t i))
    (x := H.vertex (s (lo r i))) (y := H.vertex (s (hi r i)))
    (by have h := H.ends (t i); unfold Path.between at h; rw [ends] at h; exact h)
    (fun eq ↦ (Shared.WallGraph.simpleWall r).1.1 i
      (s.injective (H.vertex.injective eq))) (forward (t i))
  choose d f g hf hg step using path
  let v : Mark d → U := Sum.elim (H.vertex ∘ s) fun z ↦ f z.1 z.2
  let e : Subdivision.Steps d → E := fun z ↦ g z.1 z.2
  have int (i : Link r) (j) : f i j ∈ (H.route (t i)).internal := by rw [← hf]; exact ⟨j,rfl⟩
  have edge (i : Link r) (j) : g i j ∈ Set.range (H.route (t i)).e := by rw [← hg]; exact ⟨j,rfl⟩
  have vb : Bijective v := by
    constructor
    · rintro (p|⟨i,j⟩) (q|⟨k,l⟩) h
      · exact congrArg Sum.inl (s.injective (H.vertex.injective h))
      · exact (Set.disjoint_left.mp (H.fresh _) (int k l) ⟨s p,h⟩).elim
      · exact (Set.disjoint_left.mp (H.fresh _) (int i j) ⟨s q,h.symm⟩).elim
      by_cases eq : i = k
      · subst k
        rw [show j = l from (f i).injective h]
      have mem := int i j
      rw [show f i j = f k l from h] at mem
      exact (Set.disjoint_left.mp (H.apart (t.injective.ne eq)) mem (int k l)).elim
    intro u
    have mem : u ∈ H.vertices := whole.1.symm ▸ Set.mem_univ _
    rcases mem with ⟨p,rfl⟩ | mem
    · exact ⟨.inl (s.symm p),congrArg H.vertex (s.apply_symm_apply _)⟩
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp mem
    obtain ⟨i,rfl⟩ := t.surjective a
    obtain ⟨j,hj⟩ : u ∈ Set.range (f i) := (hf i).symm ▸ ha
    exact ⟨.inr ⟨i,j⟩,hj⟩
  have eb : Bijective e := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ h
      by_cases eq : i = k
      · subst k
        rw [show j = l from (g i).injective h]
      have mem := edge i j
      rw [show g i j = g k l from h] at mem
      exact (Set.disjoint_left.mp (H.separate (t.injective.ne eq)) mem (edge k l)).elim
    intro x
    have mem : x ∈ H.steps := whole.2.1.symm ▸ Set.mem_univ _
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp mem
    obtain ⟨i,rfl⟩ := t.surjective a
    obtain ⟨j,hj⟩ : x ∈ Set.range (g i) := (hg i).symm ▸ ha
    exact ⟨⟨i,j⟩,hj⟩
  refine ⟨d,s,Equiv.ofBijective v vb,Equiv.ofBijective e eb,coords,?_,fun _ ↦ rfl,
    ⟨t,fun i ↦ ⟨ends i,hf i,hg i⟩⟩,?_⟩
  · rintro (p|⟨i,j⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨t i,congrArg Prod.fst (ends i),int i j⟩
  rintro ⟨i,j⟩
  change G.tail (g i j) = v _ ∧ G.head (g i j) = v _
  rw [(step i j).1,(step i j).2]
  constructor
  · cases j using Fin.cases <;> rfl
  cases j using Fin.lastCases <;> simp [v,target]

private theorem regularSquare_aux_readings {M : Type} [Fintype M] [Fintype U]
    (v : M ≃ U) (T : Relations.Rel F M)
    (faith : Relations.Faithful T) (even : Relations.EvenMarks T) :
    ∃ A : Readings (ZMod 2) U F,
      (∀ z : A.T, Sum.elim z.val (A.P z ∘ v) ∈ T) ∧
      ∀ t ∈ T, ∃ z : A.T, t = Sum.elim z.val (A.P z ∘ v) := by
  let g := (Relations.phys F M).comp T.subtype
  have inj : Injective g := fun a b h ↦ Subtype.ext (faith a.property b.property h)
  let e := LinearEquiv.ofInjective g inj
  let P := ((read (ZMod 2) v.symm).comp (Relations.marks F M)).comp
    (T.subtype.comp e.symm.toLinearMap)
  have he (z : LinearMap.range g) : ∑ i, P z i = 0 := by
    exact (Equiv.sum_comp v.symm (fun i ↦ (e.symm z).val (.inr i))).trans
      (even _ (e.symm z).property)
  let A : Readings (ZMod 2) U F := ⟨LinearMap.range g,P,he⟩
  have eq (z : A.T) : Sum.elim z.val (A.P z ∘ v) = (e.symm z).val := by
    funext i
    cases i with
    | inl j => exact congrFun (congrArg Subtype.val (e.apply_symm_apply z)).symm j
    | inr j =>
      change (e.symm z).val (.inr (v.symm (v j))) = _
      rw [v.symm_apply_apply]
  refine ⟨A,fun z ↦ (eq z).symm ▸ (e.symm z).property,fun t ht ↦ ⟨e ⟨t,ht⟩,?_⟩⟩
  rw [eq,e.symm_apply_apply]

variable {d : Link r → ℕ}

private theorem regularSquare_aux_parts [Fintype U] {Y : Type} (H : Wall G r)
    (s : Site r ≃ Point r) (v : Mark d ≃ U)
    (coords : ∀ i, (s i).val = (col i,Tracks.row i))
    (owns : ∀ u, H.owns (s (owner d u)) (v u))
    (T : Relations.Rel F (Mark d)) (A : Readings (ZMod 2) U F)
    (toT : ∀ z : A.T, Sum.elim z.val (A.P z ∘ v) ∈ T)
    (ofT : ∀ t ∈ T, ∃ z : A.T, t = Sum.elim z.val (A.P z ∘ v))
    (q : F → Y) (B : Set (Site r)) (k : ℕ) (loc : Perimeter.LocalParts d T q B k) :
    ∃ Q, Parts A.T Q ∧ localParts H A.P Q (s '' B) k := by
  let Q := {X : Set F | X.Nonempty ∧ ∃ j, X = q ⁻¹' {j}}
  have meet (j : Y) (p : Point r) (h : p ∈ active H A.P (q ⁻¹' {j}) ∅) :
      Perimeter.Active d T q j (s.symm p) := by
    obtain ⟨u,_,hu,z,hz,ne⟩ := h
    obtain ⟨w,rfl⟩ := v.surjective u
    refine ⟨w, (s.eq_symm_apply.mpr (regularSquare_aux_owners H (owns w) hu)),_,toT z,?_,ne⟩
    intro i hi
    exact Classical.byContradiction fun hn ↦ hi (hz hn)
  have central' (p : Point r) (h : p ∈ central r 1000) : s.symm p ∈ Perimeter.middle r := by
    left
    have c := coords (s.symm p)
    rw [s.apply_symm_apply] at c
    unfold central at h
    simp only [Set.mem_ofPred_eq,c,Nat.dist] at h
    change Tracks.inside _ _
    unfold Tracks.inside
    omega
  have off (p : Point r) (h : p ∉ s '' B) : s.symm p ∉ B :=
    fun hp ↦ h ⟨_,hp,s.apply_symm_apply _⟩
  refine ⟨Q,⟨fun _ h ↦ h.1, ?_, ?_⟩,?_⟩
  · intro i
    refine ⟨q ⁻¹' {q i},⟨⟨⟨i,rfl⟩,q i,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨⟨_,j,rfl⟩,hi⟩
    change q i = j at hi
    rw [hi]
  · rintro _ ⟨_,j,rfl⟩ z hz
    obtain ⟨t,ht,eq⟩ := loc.1 j _ (toT ⟨z,hz⟩)
    obtain ⟨w,rfl⟩ := ofT t ht
    exact (show w.val = (q ⁻¹' {j}).indicator z from eq) ▸ w.property
  rintro _ ⟨_,j,rfl⟩ ⟨x,⟨hx,bx⟩,cx⟩ p ⟨hp,bp⟩ u ⟨hu,bu⟩
  have h := loc.2 j ⟨_,central' x cx,off x bx,meet j x hx⟩
    _ _ (off p bp) (off u bu) (meet j p hp) (meet j u hu)
  have a := coords (s.symm p)
  have b := coords (s.symm u)
  rw [s.apply_symm_apply] at a b
  unfold Tracks.far Tracks.within Tracks.close at h
  simp only [wallDist,a,b,Nat.dist]
  omega

def regularSquare_aux_switch (F : Type) (e : Subdivision.Steps d ≃ E) :
    F ⊕ Subdivision.Steps d ≃ E ⊕ F :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr e (Equiv.refl _))

private theorem regularSquare_aux_grad (v : Mark d ≃ U) (e : Subdivision.Steps d ≃ E)
    (h : ∀ i, G.tail (e i) = v (source (lo r) d i) ∧ G.head (e i) = v (target (hi r) d i))
    (a : U → K) :
    diff K (source (lo r) d) (target (hi r) d) (a ∘ v) = (G.gradient K a) ∘ e := by
  funext i
  change _ = a (G.head (e i)) - a (G.tail (e i))
  rw [(h i).1,(h i).2]
  rfl

theorem regularSquare_aux_attached [Fintype U] [Fintype F]
    (connected : G.connected Set.univ Set.univ)
    (v : Mark d ≃ U) (e : Subdivision.Steps d ≃ E)
    (h : ∀ i, G.tail (e i) = v (source (lo r) d i) ∧ G.head (e i) = v (target (hi r) d i))
    (T : Relations.Rel F (Mark d)) (A : Readings (ZMod 2) U F)
    (toT : ∀ z : A.T, Sum.elim z.val (A.P z ∘ v) ∈ T)
    (ofT : ∀ t ∈ T, ∃ z : A.T, t = Sum.elim z.val (A.P z ∘ v)) :
    Attached G A (Replication.copies (Perimeter.wallSpace d T) (regularSquare_aux_switch F e).symm) := by
  refine ⟨connected,fun x ↦ ?_⟩
  let w := read (ZMod 2) Sum.inr x
  let y := read (ZMod 2) Sum.inl x
  let l := regularSquare_aux_switch F e
  have mem : x ∈ Replication.copies (Perimeter.wallSpace d T) l.symm ↔
      Sum.elim w (y ∘ e) ∈ Perimeter.wallSpace d T := by
    rw [show Sum.elim w (y ∘ e) = x ∘ l by ext (i|i) <;> rfl]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have eq : Replication.read (ZMod 2) l.symm u ∘ l = u :=
        funext fun i ↦ congrArg u (l.symm_apply_apply i)
      rwa [eq]
    intro hx
    exact ⟨_,hx,funext fun i ↦ congrArg x (l.apply_symm_apply i)⟩
  rw [mem,Perimeter.wallSpace,PotentialTable.equations]
  constructor
  · rintro ⟨b,hb,eq⟩
    let a := b ∘ v.symm
    have av : a ∘ v = b := funext fun i ↦ congrArg b (v.symm_apply_apply i)
    refine ⟨a,?_,fun z ↦ ?_⟩
    · have same := regularSquare_aux_grad v e h a
      rw [av,hb] at same
      exact funext fun i ↦ by
        obtain ⟨j,rfl⟩ := e.surjective i
        exact congrFun same j
    have t : z.val ⬝ᵥ w = (A.P z ∘ v) ⬝ᵥ b := eq _ (toT z)
    rw [← av,comp_equiv_dotProduct_comp_equiv] at t
    exact (dotProduct_comm _ _).trans (t.trans (dotProduct_comm _ _))
  rintro ⟨a,ha,eq⟩
  refine ⟨a ∘ v,?_,fun t ht ↦ ?_⟩
  · rw [regularSquare_aux_grad v e h,← ha]
  obtain ⟨z,rfl⟩ := ofT t ht
  change z.val ⬝ᵥ w = (A.P z ∘ v) ⬝ᵥ (a ∘ v)
  rw [comp_equiv_dotProduct_comp_equiv]
  exact (dotProduct_comm _ _).trans ((eq z).trans (dotProduct_comm _ _))

theorem regularSquare_aux_input [Fintype E] [Fintype F] {D p : ℕ}
    (v : Mark d ≃ U) (e : Subdivision.Steps d ≃ E)
    (h : ∀ i, G.tail (e i) = v (source (lo r) d i) ∧ G.head (e i) = v (target (hi r) d i))
    (L : RationalSpace (E ⊕ F)) (cap : μ L ≤ D)
    (grad : L.map (read ℚ Sum.inl) = LinearMap.range (G.gradient ℚ))
    (none : excludes (bin L) p) :
    RationalWall.Input D p d (Replication.copies L (regularSquare_aux_switch F e)) := by
  let l := regularSquare_aux_switch F e
  refine ⟨?_,?_,?_⟩
  · rw [Replication.rho_copies l.surjective]
    exact cap
  · have eq : Replication.copies (Replication.copies L l) Sum.inr =
        Replication.copies (L.map (read ℚ Sum.inl)) e := by
      rw [Replication.copies_comp]
      exact (Replication.copies_comp L Sum.inl e).symm
    rw [RationalWall.Exact,eq,grad]
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a ∘ v,regularSquare_aux_grad v e h a⟩
    rintro ⟨b,rfl⟩
    refine ⟨_,⟨b ∘ v.symm,rfl⟩,?_⟩
    have same := regularSquare_aux_grad v e h (b ∘ v.symm)
    rw [show (b ∘ v.symm) ∘ v = b from funext fun i ↦ congrArg b (v.symm_apply_apply i)] at same
    exact same.symm
  rw [Replication.modTwo_copies l.surjective]
  intro minor
  exact none (fun _ ↦ true) ((coordinateMinor_iff_hasMinor _ _).mpr
    ((Minor.refl.has.relabel l).trans minor))

theorem regularSquare_aux_local (D p : ℕ) :
    ∃ k b r₀ : ℕ, 1 ≤ k ∧ 1 ≤ b ∧ 10 ≤ r₀ ∧
    ∀ {U E F : Type} [Fintype U] [Fintype E] [Fintype F] {r : ℕ} {G : Graph U E},
      r₀ ≤ r → ∀ (H : Wall G r) (L : RationalSpace (E ⊕ F)),
      H.whole → H.omitted = ∅ → H.forward → μ L ≤ D →
      L.map (read ℚ Sum.inl) = LinearMap.range (G.gradient ℚ) → excludes (bin L) p →
      ∃ (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)) (Q : Set (Set F)) (X : Set (Point r)),
        patchData D p b H L A V ∧ Parts A.T Q ∧ X.ncard ≤ k ∧ localParts H A.P Q X k := by
  obtain ⟨k,b,r₀,hk,hb,hr,init⟩ := RationalWall.initial D p
  refine ⟨k,b,r₀,hk,hb,hr,?_⟩
  intro U E F _ _ _ r G tall H L whole all forward cap grad none
  obtain ⟨d,s,v,e,coords,owns,_,_,edges⟩ := regularSquare_aux_labels H whole all forward
  let l := regularSquare_aux_switch F e
  obtain ⟨Y,_,T,q,B,faith,even,few,cost,loc⟩ :=
    init r tall d _ (regularSquare_aux_input v e edges L cap grad none)
  obtain ⟨A,toT,ofT⟩ := regularSquare_aux_readings v T faith even
  obtain ⟨Q,parts,locality⟩ := regularSquare_aux_parts H s v coords owns T A toT ofT q B k loc
  have att := regularSquare_aux_attached whole.2.2 v e edges T A toT ofT
  refine ⟨A,_,Q,s '' B,⟨whole,all,forward,cap,grad,none,att,?_⟩,parts,
    (Set.ncard_image_le).trans few,locality⟩
  rw [Replication.modTwo_copies l.surjective] at cost
  have hc := (Binary.distance_map_le _ _ (Replication.read (ZMod 2) l.symm)).trans cost
  change Binary.distance (Replication.copies (Replication.copies (bin L) l) l.symm) _ ≤ b at hc
  rw [Replication.copies_leftInverse _ l.apply_symm_apply] at hc
  exact hc

theorem regularSquare_aux_preserve [Fintype U] (H : Wall G r) (A : Readings (ZMod 2) U F)
    {Q Q' : Set (Set F)} {X : Set (Point r)} {k : ℕ} {o : Point r}
    {P : A.T →ₗ[ZMod 2] Bits U}
    (loc : localParts H A.P Q X k)
    (refineQ : ∀ q' ∈ Q', ∃ q ∈ Q, q' ⊆ q)
    (edit : ∀ z u, P z u ≠ A.P z u → u = H.vertex o ∨ ∃ x ∈ X, H.owns x u) :
    localParts H P Q' (insert o X) (k+1) := by
  intro q' hq hit
  obtain ⟨q,hq,sub⟩ := refineQ q' hq
  have incl : active H P q' ∅ \ insert o X ⊆ active H A.P q ∅ \ X := by
    rintro p ⟨⟨u,hu,h,z,hz,nz⟩,out⟩
    refine ⟨⟨u,hu,h,z,hz.trans sub,fun e ↦ ?_⟩,fun i ↦ out (.inr i)⟩
    rcases edit z u (fun eq ↦ nz (eq.trans e)) with rfl | ⟨a,ha,own⟩
    · exact out (.inl (regularSquare_aux_owners H h (.inl rfl)))
    exact out (.inr ((regularSquare_aux_owners H h own).symm ▸ ha))
  obtain ⟨x,hx,cx⟩ := hit
  exact fun p hp y hy ↦ (loc q hq ⟨x,incl hx,cx⟩ p (incl hp) y (incl hy)).trans (Nat.le_succ _)

theorem regularSquare_aux_corner {o : Point r} (hr : 20 ≤ r)
    (near : ∃ c, corner c ∧ wallDist o c ≤ 5) : o ∉ central r 1000 := by
  obtain ⟨c,hc,dist⟩ := near
  intro h
  simp only [central,Set.mem_ofPred_eq,Nat.dist] at h
  rcases hc with eq|eq|eq|eq <;> simp only [wallDist,eq,Nat.dist] at dist <;> omega

private theorem regularSquare_aux_reverse (H : Wall G r) :
    ∃ rev : E → Bool, ∀ i j,
      (G.orient rev).tail ((H.route i).e j) = (H.route i).v j.castSucc := by
  let rev (e : E) := decide (∃ i j, (H.route i).e j = e ∧ G.tail e ≠ (H.route i).v j.castSucc)
  refine ⟨rev,fun i j ↦ ?_⟩
  simp only [Graph.orient,rev,decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨k,l,eq,ne⟩ := h
    have same : k = i := by
      by_contra ni
      exact Set.disjoint_left.mp (H.separate ni) ⟨l,eq⟩ ⟨j,rfl⟩
    subst k
    obtain rfl := (H.route i).e.injective eq
    exact (((H.route i).step l).resolve_left (fun h ↦ ne h.1)).2
  rename_i h
  exact Classical.byContradiction fun ne ↦ h ⟨i,j,rfl,ne⟩

private theorem regularSquare_aux_joins (rev : E → Bool) (e : E) (u v : U) :
    (G.orient rev).joins e u v ↔ G.joins e u v := by
  cases h : rev e <;> simp [Graph.joins,Graph.orient,h]
  tauto

def regularSquare_aux_wall (H : Wall G r) (rev : E → Bool) : Wall (G.orient rev) r where
  order := H.order
  vertex := H.vertex
  omitted := H.omitted
  route i := ⟨(H.route i).len,(H.route i).v,(H.route i).e,
    fun j ↦ (regularSquare_aux_joins rev _ _ _).mpr ((H.route i).step j)⟩
  ends := H.ends
  fresh := H.fresh
  apart := H.apart
  separate := H.separate

theorem regularSquare_aux_normalize [Fintype E] [Fintype F] (H : Wall G r) (whole : H.whole)
    (L : RationalSpace (E ⊕ F)) (grad : L.map (read ℚ Sum.inl) = LinearMap.range (G.gradient ℚ)) :
    ∃ (rev : E → Bool) (M : RationalSpace (E ⊕ F)),
      (regularSquare_aux_wall H rev).whole ∧ (regularSquare_aux_wall H rev).forward ∧
      μ M = μ L ∧ bin M = bin L ∧ M.map (read ℚ Sum.inl) = LinearMap.range ((G.orient rev).gradient ℚ) ∧
      (G.orient rev).gradient (ZMod 2) = G.gradient (ZMod 2) := by
  obtain ⟨s,hs⟩ := regularSquare_aux_reverse H
  let σ : E ⊕ F → Bool := Sum.elim s (fun _ ↦ false)
  obtain ⟨cap,red⟩ := RationalWall.reorient σ L
  refine ⟨s,L.map (RationalWall.turn σ),⟨whole.1,whole.2.1,?_⟩,hs,?_,red,?_,?_⟩
  · simpa only [Graph.connected,Graph.reaches,regularSquare_aux_joins] using whole.2.2
  · rw [μ_eq_rho,μ_eq_rho,Cap.rho,cap]
    rfl
  · have swap : (read ℚ (Sum.inl : E → E ⊕ F)).comp (RationalWall.turn σ) =
        (RationalWall.turn s).comp (read ℚ Sum.inl) := rfl
    rw [← Submodule.map_comp,swap,Submodule.map_comp,grad,← LinearMap.range_comp]
    congr 1
    ext a e
    cases h : s e <;> simp [RationalWall.turn,Graph.gradient,Graph.orient,h,read]
  ext a e
  cases h : s e <;> simp [Graph.gradient,Graph.orient,h,read,sub_eq_add_neg,CharTwo.neg_eq,add_comm]

open Shared.PathExchange

theorem regularPatches_aux_regular [Fintype E] [Fintype F]
    (e : E ≃ F) (V : BinarySpace F) (S : Set F) (h : Binary.Regular (Binary.project V S)) :
    Regular (proj (Replication.copies V e) (e ⁻¹' S)) := by
  let f : ↥(e ⁻¹' S) ≃ S := e.subtypeEquivOfSubtype (p := (· ∈ S))
  have g := (Binary.regular_copies_equiv_iff f (Binary.project V S)).mpr h
  rw [Binary.project,Replication.copies,← Submodule.map_comp] at g
  rw [proj,Replication.copies,← Submodule.map_comp]
  exact g

end
end GroupOptimization.DeltaModularIP.Disk
end
