import GroupOptimization.DeltaModularIP.Shared.Terminal.Block

/-! # Choosing a point omitted by two realized planes -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

namespace Five

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {B P R : Submodule (ZMod 2) K} {w a b : K} {X : Set K}

private theorem opposite (dim : rk B = 3) (sub : P ≤ B) (rank : rk P = 2)
    (aw : a ∈ B) (na : a ∉ P) (hw : w ∈ B) (nw : w ∉ P) (eq : a+b = w) : b ∈ P := by
  have full : P ⊔ lin {a} = B := by
    apply extend dim rank le_sup_left (sup_le sub
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr aw)))
    intro same
    exact na (same.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  rw [← full] at hw
  obtain ⟨x,hx,y,hy,sum⟩ := Submodule.mem_sup.mp hw
  rcases one_point hy with rfl | rfl
  · rw [add_zero] at sum
    exact (nw (sum ▸ hx)).elim
  have same := add_left_cancel ((add_comm y x).trans (sum.trans eq.symm))
  exact same ▸ hx

theorem choose (Q : Submodule (ZMod 2) K) (dim : rk B = 3) (hw : w ∈ B)
    (nw : w ≠ 0) (hp : Plane X B w P) (hr : Plane X B w R)
    (cardinal : ((P : Set K) ∪ (R : Set K)).ncard = 6)
    (ha : a ∈ B) (hb : b ∈ B) (eq : a+b = w)
    (out : a ∉ (P : Set K) ∪ (R : Set K))
    (away : b ∉ (P : Set K) ∪ (R : Set K)) (prefer : b ∈ Q → a ∈ Q) :
    Choice X Q B w a := by
  refine ⟨ha,fun z ↦ out (.inl (z.symm ▸ P.zero_mem)),
    fun z ↦ out (.inl (z.symm ▸ hp.2.2.1)),?_,?_⟩
  · intro L sub rank hit miss
    let C := (P : Set K) ∪ (R : Set K)
    have distinct : a ≠ b := fun h ↦ nw (eq.symm.trans (by rw [h,twice]))
    have inc : insert a (insert b C) ⊆ (B : Set K) :=
      Set.insert_subset ha (Set.insert_subset hb (Set.union_subset hp.1 hr.1))
    have all : insert a (insert b C) = (B : Set K) := by
      apply Set.eq_of_subset_of_ncard_le inc
      rw [card,dim,Set.ncard_insert_of_notMem
        (show a ∉ insert b C from fun h ↦ out (h.resolve_left distinct)),
        Set.ncard_insert_of_notMem away,cardinal]
      decide
    have no : b ∉ L := by
      intro mem
      rw [← eq] at hit
      exact miss ((L.add_mem_iff_left mem).mp hit)
    have cover : (L : Set K) ⊆ C := by
      intro x hx
      rcases all.ge (sub hx) with rfl | rfl | h
      · exact (miss hx).elim
      · exact (no hx).elim
      exact h
    rcases covered cover with l | r
    · have same := Submodule.eq_of_le_of_finrank_le l (hp.2.1.trans rank.symm).le
      rwa [same]
    have same := Submodule.eq_of_le_of_finrank_le r (hr.2.1.trans rank.symm).le
    rwa [same]
  intro L sub rank miss avoid le
  have aq := prefer (le (opposite dim sub rank ha avoid hw miss eq))
  have full : B ⊓ Q = B := by
    apply extend dim rank (le_inf sub le) inf_le_left
    intro same
    exact avoid (same.le ⟨ha,aq⟩)
  exact full.ge.trans inf_le_right

end Five

theorem chooseFive :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (X : Set K) (Q B : Submodule (ZMod 2) K) (w : K),
      rk B = 3 → w ∈ B → w ≠ 0 → Repeated X B w → ∃ d, Choice X Q B w d := by
  intro K _ _ _ X Q B w dim hw nw repeated
  obtain ⟨x,hx,nx,dx⟩ := Five.other B (by omega) w
  obtain ⟨P,hp,_⟩ := repeated x hx nx dx
  obtain ⟨y,hy,ny,dy⟩ := Five.other P hp.2.1.ge w
  obtain ⟨R,hr,miss⟩ := repeated y (hp.1 hy) ny dy
  have diff : P ≠ R := fun eq ↦ miss (eq ▸ hy)
  have count := Five.union_planes dim hp.1 hr.1 hp.2.1 hr.2.1 diff
  have room : ¬ (B : Set K) ⊆ (P : Set K) ∪ (R : Set K) := by
    intro inc
    have bad := Set.ncard_le_ncard inc
    rw [Five.card,dim,count] at bad
    contradiction
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp room
  have away : a+w ∉ (P : Set K) ∪ (R : Set K) := by
    rintro (h|h)
    · exact out (.inl ((P.add_mem_iff_left hp.2.2.1).mp h))
    exact out (.inr ((R.add_mem_iff_left hr.2.2.1).mp h))
  have eq : a+(a+w) = w := by rw [← add_assoc, twice, zero_add]
  by_cases h : a+w ∈ Q
  · exact ⟨_, Five.choose Q dim hw nw hp hr count (B.add_mem ha hw) ha
      ((add_comm _ _).trans eq) away out (fun _ ↦ h)⟩
  exact ⟨_, Five.choose Q dim hw nw hp hr count ha (B.add_mem ha hw)
    eq out away (fun hit ↦ (h hit).elim)⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Spanning sets among the five selected points -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open scoped Classical

theorem splitFive :
    open Finset Matrix Module Binary Function Clique Relations Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (B : Submodule (ZMod 2) K) (w d : K), rk B = 3 → w ∈ B → w ≠ 0 →
      d ∈ B → d ≠ 0 → d ≠ w →
      ∀ P R : Submodule (ZMod 2) K, P ≤ B → R ≤ B → P ≠ B → R ≠ B →
      five B w d ⊆ (P : Set K) ∪ (R : Set K) →
        rk P = 2 ∧ rk R = 2 ∧ w ∉ P ∧ w ∉ R ∧ d ∉ P ∧ d ∉ R := by
  intro K _ _ _ B w d dim _ _ _ _ _ P R ps rs pn rn cover
  let U := (P : Set K) ∪ (R : Set K)
  have sub : (B : Set K) ⊆ insert w (insert d U) := by
    intro x hx
    by_cases hw : x = w
    · exact .inl hw
    by_cases hd : x = d
    · exact .inr (.inl hd)
    refine .inr (.inr ?_)
    by_cases zero : x = 0
    · exact .inl (zero.symm ▸ P.zero_mem)
    exact cover ⟨hx,zero,hw,hd⟩
  have low : 8 ≤ (insert w (insert d U)).ncard := by
    have le := Set.ncard_le_ncard sub
    rw [Five.card,dim] at le
    exact le
  have upper := Set.ncard_insert_le d U
  have upper' := Set.ncard_insert_le w (insert d U)
  have six : 6 ≤ U.ncard := by omega
  have pd := Five.smaller dim ps pn
  have rd := Five.smaller dim rs rn
  have pc : (P : Set K).ncard ≤ 2^2 := by
    rw [Five.card]; exact Nat.pow_le_pow_right (by decide) pd
  have rc : (R : Set K).ncard ≤ 2^2 := by
    rw [Five.card]; exact Nat.pow_le_pow_right (by decide) rd
  have diff : P ≠ R := by
    intro eq
    have same : U = (R : Set K) := by simp [U,eq]
    rw [same] at six
    omega
  have inter := (Set.ncard_pos ((P : Set K) ∩ (R : Set K)).toFinite).mpr
    ⟨0, P.zero_mem, R.zero_mem⟩
  have count := Set.ncard_union_add_ncard_inter (P : Set K) (R : Set K)
  change U.ncard + _ = _ at count
  have planeP : rk P = 2 := by
    by_contra ne
    have le : (P : Set K).ncard ≤ 2^1 := by
      rw [Five.card]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have planeR : rk R = 2 := by
    by_contra ne
    have le : (R : Set K).ncard ≤ 2^1 := by
      rw [Five.card]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have card : U.ncard = 6 := Five.union_planes dim ps rs planeP planeR diff
  have awayW : w ∉ U := by
    intro hit
    rw [Set.insert_eq_of_mem (show w ∈ insert d U from .inr hit)] at low
    omega
  have awayD : d ∉ U := by
    intro hit
    rw [Set.insert_eq_of_mem hit] at upper' low
    omega
  exact ⟨planeP,planeR,fun h ↦ awayW (.inl h),fun h ↦ awayW (.inr h),
    fun h ↦ awayD (.inl h),fun h ↦ awayD (.inr h)⟩

theorem fourOfFive :
    open Finset Matrix Module Binary Function Clique Relations Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (B : Submodule (ZMod 2) K) (w d : K), rk B = 3 → w ∈ B → w ≠ 0 →
      d ∈ B → d ≠ 0 → d ≠ w →
        lin {x ∈ five B w d | x + d ∈ five B w d} = B := by
  intro K _ _ _ B w d dim _ _ hd _ _
  let P := lin {x ∈ five B w d | x + d ∈ five B w d}
  have le : P ≤ B := Submodule.span_le.mpr fun _ hx ↦ hx.1.1
  have sub : (B : Set K) ⊆ insert w (insert d (insert (w+d) (P : Set K))) := by
    intro x hx
    by_cases hw : x = w
    · exact .inl hw
    by_cases hxd : x = d
    · exact .inr (.inl hxd)
    by_cases hsum : x = w+d
    · exact .inr (.inr (.inl hsum))
    refine .inr (.inr (.inr ?_))
    by_cases zero : x = 0
    · exact zero.symm ▸ P.zero_mem
    apply Submodule.subset_span
    refine ⟨⟨hx,zero,hw,hxd⟩,B.add_mem hx hd,?_,?_,?_⟩
    · exact fun h ↦ hxd ((eq_neg_of_add_eq_zero_left h).trans (minus_eq _))
    · exact fun h ↦ hsum (by rw [← h,add_assoc,twice,add_zero])
    exact fun h ↦ zero (add_right_cancel (h.trans (zero_add _).symm))
  change P = B
  by_contra ne
  have lo := Set.ncard_le_ncard sub
  rw [Five.card,dim] at lo
  have bound : (P : Set K).ncard ≤ 2^2 := by
    rw [Five.card]
    exact Nat.pow_le_pow_right (by decide) (Five.smaller dim le ne)
  have a := Set.ncard_insert_le (w+d) (P : Set K)
  have b := Set.ncard_insert_le d (insert (w+d) (P : Set K))
  have c := Set.ncard_insert_le w (insert d (insert (w+d) (P : Set K)))
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Lifting the two shores of a projected cut

Take the full preimage of the first shore among the undeleted
columns. The second shore gets the pivot itself, which contributes
nothing to the projected span.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Lifting

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {S X Y U V : Set K} {Q H W : Submodule (ZMod 2) K}
    {p : K →ₗ[ZMod 2] K} {e : K}

theorem shores (pv : Pivot S Q H e p) (fail : Fails (drop S e p) Q U V) :
    ∃ X Y, X ⊆ S ∧ Y = S \ X ∧ e ∈ Y ∧
      (lin X).map p = lin U ∧ (whole Y Q).map p = whole V Q := by
  let X := (S \ {e}) ∩ p ⁻¹' U
  let Y := S \ X
  have xs : X ⊆ S := fun _ h ↦ h.1.1
  have ey : e ∈ Y := ⟨pv.mem.1,fun h ↦ h.1.2 rfl⟩
  have image : p '' X = U := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    intro y hy
    obtain ⟨x,hx,rfl⟩ := fail.sub hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have right : lin (p '' Y) = lin V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      by_cases eq : x = e
      · rw [eq,pv.zero]
        exact Submodule.zero_mem _
      have rem : x ∈ S \ {e} := ⟨hx.1,eq⟩
      apply Submodule.subset_span
      rw [fail.rest]
      exact ⟨⟨x,rem,rfl⟩,fun hu ↦ hx.2 ⟨rem,hu⟩⟩
    apply Submodule.span_mono
    rw [fail.rest]
    rintro _ ⟨⟨x,hx,rfl⟩,out⟩
    exact ⟨x,⟨hx.1,fun hit ↦ out hit.2⟩,rfl⟩
  refine ⟨X,Y,xs,rfl,ey,?_,?_⟩
  · rw [lin,Submodule.map_span,image]
  rw [whole,Submodule.map_sup,pv.fixed,lin,Submodule.map_span]
  exact congrArg (Q ⊔ ·) right

theorem outside_image (pv : Pivot S Q H e p) (sub : W ≤ whole S Q)
    (mem : e ∈ W) : p '' outside S W = outside (drop S e p) (W.map p) := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,out⟩,rfl⟩
    have ne : x ≠ e := fun eq ↦ out (eq.symm ▸ mem)
    refine ⟨⟨x,⟨hx,ne⟩,rfl⟩,?_⟩
    exact mt (pv.saturate sub mem (Near.member hx)).mp out
  rintro ⟨⟨x,hx,rfl⟩,out⟩
  exact ⟨x,⟨hx.1,fun h ↦ out ⟨x,h,rfl⟩⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal.Lifting

/-! # Both shores must gain a rank when the cut lifts

The quotient loses one rank overall. Since the lifted boundary must
have rank at least three, equality holds in both one-rank estimates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Binary

namespace Lifting

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S : Set K} {Q H W : Submodule (ZMod 2) K}
    {p : K →ₗ[ZMod 2] K} {e : K}

theorem growth (pv : Pivot S Q H e p) (sub : W ≤ whole S Q) :
    rk W ≤ rk (W.map p) + 1 ∧ (rk W = rk (W.map p) + 1 → e ∈ W) := by
  have ker : W ⊓ LinearMap.ker p ≤ lin {e} := by
    rw [← pv.ker]
    exact inf_le_inf_right _ sub
  have upper : rk (W ⊓ LinearMap.ker p) ≤ rk (lin {e}) := Submodule.finrank_mono ker
  have dim : rk (W.map p) + rk (W ⊓ LinearMap.ker p) = rk W :=
    finrank_map_add_finrank_inf_ker W p
  have le := Deletion.singleton e
  refine ⟨by omega,fun eq ↦ ?_⟩
  have rev : rk (lin {e}) ≤ rk (W ⊓ LinearMap.ker p) := by omega
  have same := Submodule.eq_of_le_of_finrank_le ker rev
  exact (show e ∈ W ⊓ LinearMap.ker p by rw [same]; exact Submodule.mem_span_singleton_self _).1

end Lifting

theorem liftFailure :
    open Finset Matrix Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K) (U V : Set K),
      Pivot S Q H e p → 3 ≤ rk Q → Strong S Q → Fails (drop S e p) Q U V →
      ∃ X Y B, Split S X Y Q B ∧ e ∈ B ∧ rk (boundary U V Q) = 2 ∧
        rk (lin X) = rk (lin U) + 1 ∧ p '' outside S (whole Y Q) = outside (drop S e p) (whole V Q) := by
  intro K _ _ _ S Q H e p U V pv pub str fail
  obtain ⟨X,Y,sub,rest,ey,left,right⟩ := Lifting.shores pv fail
  have total := projectSpan S Q H e p pv
  have rne : whole Y Q ≠ whole S Q := by
    intro eq
    rw [eq,pv.onto] at right
    exact fail.gap (right.symm.trans total.symm)
  have le : lin X ≤ whole S Q := (Submodule.span_mono sub).trans le_sup_right
  have re : whole Y Q ≤ whole S Q :=
    sup_le_sup le_rfl (Submodule.span_mono (show Y ⊆ S by rw [rest]; exact Set.sdiff_subset))
  have em : e ∈ whole Y Q := Near.member ey
  have out := Lifting.outside_image pv re em
  rw [right] at out
  obtain ⟨lx,hit⟩ := Lifting.growth pv le
  have ly := (Lifting.growth pv re).1
  rw [left] at lx hit
  rw [right] at ly
  have cut := Deletion.cut Q sub rest
  have small := Deletion.cut Q fail.sub fail.rest
  rw [total] at small
  have dims := pv.hyper
  have lower : 3 ≤ rk (boundary X Y Q) := by
    rw [rest] at rne ⊢
    exact str X sub rne
  have floor : rk Q ≤ rk (whole V Q) :=
    Submodule.finrank_mono (show Q ≤ whole V Q from le_sup_left)
  have low := fail.low
  have lx' : rk (lin X) = rk (lin U) + 1 := by omega
  have lne : lin X ≠ whole S Q := fun eq ↦ by
    have := congrArg rk eq
    omega
  have rank : rk (boundary X Y Q) = 3 := by omega
  exact ⟨X,Y,boundary X Y Q,⟨sub,rest,rfl,rank,lne,rne⟩,⟨hit lx',em⟩,by omega,lx',out⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Rank estimates for restoring three outside points -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.TriangleWeak

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {S U V : Set K} {Q H A : Submodule (ZMod 2) K}

theorem total (tr : Triple S Q H) : whole (replaceThree S H) Q = H := by
  refine le_antisymm (sup_le tr.public_le (Submodule.span_le.mpr ?_)) ?_
  · rintro _ (h | h) <;> exact h.2
  exact tr.span.ge.trans (sup_le_sup le_rfl (Submodule.span_mono Set.subset_union_left))

theorem side (fail : Fails (replaceThree S H) Q U V) :
    rim S H ≤ lin U ∨ rim S H ≤ whole V Q := by
  have cover (x) (hx : x ∈ rim S H) : x ∈ lin U ∨ x ∈ whole V Q := by
    by_cases hu : x ∈ U
    · exact .inl (Submodule.subset_span hu)
    have hv : x ∈ V := by rw [fail.rest]; exact ⟨.inr hx, hu⟩
    exact .inr (Submodule.mem_sup_right (Submodule.subset_span hv))
  by_cases left : rim S H ≤ lin U
  · exact .inl left
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (rim S H : Set K) ⊆ (lin U : Set K) from left)
  have vx := (cover x hx).resolve_left nx
  right
  intro y hy
  rcases cover y hy with uy | vy
  · rcases cover _ ((rim S H).add_mem hx hy) with uxy | vxy
    · exact (nx (((lin U).add_mem_iff_left uy).mp uxy)).elim
    exact ((whole V Q).add_mem_iff_right vx).mp vxy
  exact vy

theorem restrict {x : K} (incl : rim S H ≤ A) (le : A ≤ H)
    (hx : x ∈ H) (mem : x ∈ lin (outside S H) ⊔ A) : x ∈ A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp mem
  exact A.add_mem (incl ⟨ha,(H.add_mem_iff_left (le hb)).mp hx⟩) hb

variable [Fintype K]

theorem mono {B : Submodule (ZMod 2) K} (h : A ≤ B) : rk A ≤ rk B :=
  Submodule.finrank_mono h

theorem extra (tr : Triple S Q H) (incl : rim S H ≤ A) :
    rk (lin (outside S H) ⊔ A) ≤ rk A + 1 := by
  have sub : rim S H ≤ lin (outside S H) ⊓ A := le_inf inf_le_left incl
  have bound := mono sub
  have plane := tr.plane
  have rank := tr.rank
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (lin (outside S H)) A
  unfold rk at *
  omega

theorem gap (tr : Triple S Q H) (fail : Fails (replaceThree S H) Q U V) :
    whole V Q ≤ H ∧ rk (whole V Q) < rk H := by
  have sub : V ⊆ replaceThree S H := by rw [fail.rest]; exact Set.sdiff_subset
  have le : whole V Q ≤ H := (show whole V Q ≤ whole (replaceThree S H) Q from
    sup_le_sup le_rfl (Submodule.span_mono sub)).trans (total tr).le
  refine ⟨le, lt_of_not_ge fun h ↦ fail.gap ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le le h).trans (total tr).symm

end GroupOptimization.DeltaModularIP.Shared.Terminal.TriangleWeak

/-! # Preservation of weak connectivity under triangle replacement -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

namespace TriangleWeak

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S U V X Y : Set K} {Q H : Submodule (ZMod 2) K}

/-- Both bounds on the restored ranks must be tight. Weakness then
determines the ranks on the old side of the cut. -/
theorem restore (tr : Triple S Q H) (weak : Weak S Q)
    (fail : Fails (replaceThree S H) Q U V) (sub : X ⊆ S) (rest : Y = S \ X)
    (cost : rk (lin X) + rk (whole Y Q) ≤ rk (lin U) + rk (whole V Q) + 1)
    (small : rk (whole Y Q) ≤ rk H) :
    rk (whole Y Q) = rk H ∧ ProperTriple S Q X Y ∧ rk (boundary U V Q) = 2 := by
  have old := Deletion.cut Q sub rest
  have new := Deletion.cut Q fail.sub fail.rest
  rw [total tr] at new
  have low := fail.low
  have hyper := tr.hyper
  have proper : whole Y Q ≠ whole S Q := fun eq ↦
    (show rk (whole Y Q) < rk (whole S Q) by omega).ne (congrArg rk eq)
  have h := weak X Y ⟨sub, rest, proper, by omega⟩
  have order := h.1
  have dim := h.2.1
  exact ⟨by omega, h, by omega⟩

theorem impossible (tr : Triple S Q H) (weak : Weak S Q)
    (fail : Fails (replaceThree S H) Q U V) (left : rim S H ≤ lin U) : False := by
  let X := S \ V
  let Y := S \ X
  have lx : lin X ≤ lin (outside S H) ⊔ lin U := by
    apply Submodule.span_le.mpr
    intro x hx
    by_cases hh : x ∈ H
    · have hu : x ∈ U := by
        by_contra h
        apply hx.2
        rw [fail.rest]
        exact ⟨.inl ⟨hx.1, hh⟩, h⟩
      exact Submodule.mem_sup_right (Submodule.subset_span hu)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨hx.1, hh⟩)
  have sy : Y ⊆ V := fun _ h ↦ by_contra fun hv ↦ h.2 ⟨h.1,hv⟩
  have ry : whole Y Q ≤ whole V Q := sup_le_sup le_rfl (Submodule.span_mono sy)
  have a := (mono lx).trans (extra tr left)
  have b := mono ry
  have c := (gap tr fail).2
  have res := restore tr weak fail (show X ⊆ S from Set.sdiff_subset)
    (show Y = S \ X from rfl) (by omega) (by omega)
  exact (b.trans_lt c).ne res.1

theorem terminal_side (tr : Triple S Q H) (weak : Weak S Q)
    (fail : Fails (replaceThree S H) Q U V) (right : rim S H ≤ whole V Q) :
    ProperTriple (replaceThree S H) Q U V := by
  let X := (S ∩ (H : Set K)) \ (whole V Q : Set K)
  let Y := S \ X
  have sub : X ⊆ S := fun _ hx ↦ hx.1.1
  have xu : X ⊆ U := by
    intro x hx
    by_contra hu
    have hv : x ∈ V := by rw [fail.rest]; exact ⟨.inl hx.1, hu⟩
    exact hx.2 (Submodule.mem_sup_right (Submodule.subset_span hv))
  have ry : whole Y Q ≤ lin (outside S H) ⊔ whole V Q := by
    refine sup_le (le_sup_left.trans le_sup_right) (Submodule.span_le.mpr ?_)
    intro x hx
    by_cases hh : x ∈ H
    · exact Submodule.mem_sup_right (by_contra fun hv ↦ hx.2 ⟨⟨hx.1,hh⟩,hv⟩)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨hx.1,hh⟩)
  have a := mono (show lin X ≤ lin U from Submodule.span_mono xu)
  have b := (mono ry).trans (extra tr right)
  obtain ⟨incl, dim⟩ := gap tr fail
  obtain ⟨_, old, order⟩ := restore tr weak fail sub (show Y = S \ X from rfl)
    (by omega) (by omega)
  have outside_old : outside S (whole Y Q) = X := by
    ext x
    constructor
    · rintro ⟨hs, h⟩
      by_contra hx
      have hy : x ∈ Y := ⟨hs,hx⟩
      exact h (Submodule.mem_sup_right (Submodule.subset_span hy))
    exact fun hx ↦ ⟨sub hx, fun h ↦ hx.2 (restrict right incl hx.1.2 (ry h))⟩
  have outside_new : outside (replaceThree S H) (whole V Q) = X := by
    ext x
    constructor
    · rintro ⟨h, hv⟩
      exact ⟨h.resolve_right (fun hr ↦ hv (right hr)), hv⟩
    exact fun hx ↦ ⟨.inl hx.1, hx.2⟩
  have old_dim := old.2.1
  have new := Deletion.cut Q fail.sub fail.rest
  rw [total tr] at new
  refine ⟨order, by omega, ?_⟩
  rw [outside_new, ← outside_old]
  exact old.2.2

end TriangleWeak

theorem triangleWeak :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q : Submodule (ZMod 2) K) (H : Submodule (ZMod 2) K),
      Triple S Q H → Weak S Q → Weak (replaceThree S H) Q := by
  intro K _ _ _ S Q H tr weak U V fail
  rcases TriangleWeak.side fail with left | right
  · exact (TriangleWeak.impossible tr weak fail left).elim
  exact TriangleWeak.terminal_side tr weak fail right

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Moving all boundary columns onto the separated side -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module

theorem closeCut :
    open Finset Matrix Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S X Y : Set K) (Q B : Submodule (ZMod 2) K), Split S X Y Q B → Strong S Q →
      ∃ X' Y', Split S X' Y' Q B ∧ lin X' = lin X ∧ whole Y' Q = whole Y Q ∧
        ∀ x ∈ S, x ∈ B → x ∈ X' := by
  intro K _ _ _ S X Y Q B cut strong
  let L := X ∪ (S ∩ (B : Set K))
  let R := S \ L
  have sub : L ⊆ S := Set.union_subset cut.sub Set.inter_subset_left
  have rest : R ⊆ Y := by
    rw [cut.rest]
    exact fun _ h ↦ ⟨h.1, fun hx ↦ h.2 (.inl hx)⟩
  have left : lin L = lin X := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono Set.subset_union_left)
    rintro x (hx | hx)
    · exact Submodule.subset_span hx
    exact (show B ≤ lin X from cut.meet.le.trans inf_le_left) hx.2
  have le : whole R Q ≤ whole Y Q := sup_le_sup le_rfl (Submodule.span_mono rest)
  have top : whole Y Q ≤ whole S Q := by
    rw [cut.rest]
    exact sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset)
  have proper : whole R Q ≠ whole S Q := fun eq ↦
    cut.right (le_antisymm top (eq.ge.trans le))
  have meet : B = boundary L R Q := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [cut.meet]
      exact inf_le_inf left.le le
    rw [cut.rank]
    exact strong L sub proper
  have right : whole R Q = whole Y Q := by
    have inc : B ≤ whole R Q := meet.le.trans inf_le_right
    refine le_antisymm le (sup_le le_sup_left (Submodule.span_le.mpr ?_))
    intro y hy
    rw [cut.rest] at hy
    by_cases h : y ∈ L
    · exact inc ((show y ∈ X ∨ y ∈ S ∩ (B : Set K) from h).resolve_left hy.2).2
    exact Submodule.mem_sup_right (Submodule.subset_span (show y ∈ R from ⟨hy.1, h⟩))
  exact ⟨L, R, ⟨sub, rfl, meet, cut.rank, left ▸ cut.left, proper⟩, left, right,
    fun _ hs hb ↦ .inr ⟨hs,hb⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Spokes of the boundary interface are spokes of the original column set -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module

theorem smallCut_of_fourSpokes (four : (
    open Finset Matrix Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (X : Set K) (B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Interface X B t → finrank (ZMod 2) B = 3 → B ≤ lin X → finrank (ZMod 2) (lin X) = 4 →
        (outside X B).ncard = 4 ∧ lin (outside X B) = lin X ∧
          ∀ z ∈ B, Simple (t z) → Sums (outside X B) z)) :
    open Finset Matrix Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
      finrank (ZMod 2) (lin X) = 4 → Spokes S Q (whole Y Q) := by
  intro K _ _ _ M _ S X Y Q B t pub tr strong cut rank
  obtain ⟨L, R, split, left, right, closed⟩ := closeCut S X Y Q B cut strong
  obtain ⟨N, inst, v, intf⟩ := cutInterface S L R Q B t pub tr strong split
  have low : B ≤ lin L := split.meet.le.trans inf_le_left
  have high : B ≤ whole R Q := split.meet.le.trans inf_le_right
  have dim : finrank (ZMod 2) (lin L) = 4 := by rw [left, rank]
  obtain ⟨card, span, pairs⟩ := four L B v intf split.rank low dim
  have rest : R ⊆ S := by rw [split.rest]; exact Set.sdiff_subset
  have sub : whole R Q ≤ whole S Q := sup_le_sup le_rfl (Submodule.span_mono rest)
  have total : lin L ⊔ whole R Q = whole S Q := by
    refine le_antisymm (sup_le ((Submodule.span_mono split.sub).trans le_sup_right) sub)
      (sup_le (le_sup_left.trans le_sup_right) (Submodule.span_le.mpr ?_))
    intro x hx
    by_cases mem : x ∈ L
    · exact Submodule.mem_sup_left (Submodule.subset_span mem)
    have hr : x ∈ R := by rw [split.rest]; exact ⟨hx, mem⟩
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span hr))
  have out : outside S (whole R Q) = outside L B := by
    ext x
    constructor
    · rintro ⟨hs, hn⟩
      refine ⟨?_, fun hb ↦ hn (high hb)⟩
      by_contra notin
      have hr : x ∈ R := by rw [split.rest]; exact ⟨hs, notin⟩
      exact hn (Submodule.mem_sup_right (Submodule.subset_span hr))
    rintro ⟨hl, hn⟩
    exact ⟨split.sub hl, fun h ↦ hn (split.meet.ge ⟨Submodule.subset_span hl, h⟩)⟩
  rw [← right]
  refine ⟨le_sup_left, sub, ?_, out ▸ card, ?_, ?_⟩
  · have eq := Submodule.finrank_sup_add_finrank_inf_eq (lin L) (whole R Q)
    have meet : lin L ⊓ whole R Q = B := split.meet.symm
    rw [total, meet, split.rank, dim] at eq
    omega
  · rw [out, span, dim]
  rw [out, span]
  intro x hs hr hl
  have hb : x ∈ B := split.meet.ge ⟨hl, hr⟩
  exact pairs x hb (intf.traces.single intf.pub (closed x hs hb) hb)

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # A rank-four separated side gives four independent spokes -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

theorem smallCut :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
      finrank (ZMod 2) (lin X) = 4 → Spokes S Q (whole Y Q) := smallCut_of_fourSpokes fourSpokes

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Realizing a marker word by local elementary words

Each component has trace rank at most two. Replace the load of all
selected markers in that component by an elementary word with the
same trace, taking zero for a zero trace.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.LocalLift

open Finset Function Clique Relations
open scoped Classical

variable {E J C R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R}

def part (c : E → J) (x : Bits E) (j : J) := (c ⁻¹' {j}).indicator x

theorem at_label (c : E → J) (x : Bits E) (i : E) :
    part c x (c i) i = x i := Set.indicator_of_mem rfl _

theorem reconstruct [Fintype J] (c : E → J) (x : Bits E) :
    ∑ j, part c x j = x := sum_pieces c x

theorem assemble {y : J → Bits E} (inside : ∀ j, y j ∈ piece X c j) (j : J) :
    part c (fun i ↦ y (c i) i) j = y j := by
  funext i
  by_cases eq : c i = j
  · rw [part,Set.indicator_of_mem (show i ∈ c ⁻¹' {j} from eq),eq]
  rw [part,Set.indicator_of_notMem (show i ∉ c ⁻¹' {j} from eq)]
  exact Eq.symm (by_contra fun nz ↦ eq ((mem_piece.mp (inside j)).2 nz))

abbrev tag (X : Space E) (c : E → J) : Marker X c → J := Sigma.fst

def Reduced (X : Space E) (c : E → J) (g : Bits E →ₗ[ZMod 2] Bits R) (x : Bits E) :=
  ∀ j, part c x j ≠ 0 →
    Pair.Elementary (piece X c j) (part c x j) ∧ g (part c x j) ≠ 0

variable [Fintype E] [Fintype J]

theorem load_part (w : Bits (Marker X c)) (j : J) :
    load X c (part (tag X c) w j) ∈ piece X c j := by
  rw [load_apply]
  apply Submodule.sum_mem
  intro a _
  by_cases eq : a.1 = j
  · subst j
    exact Submodule.smul_mem _ _ a.2.property
  rw [part,Set.indicator_of_notMem (show a ∉ tag X c ⁻¹' {j} from eq),zero_smul]
  exact Submodule.zero_mem _

def Matches (g : Bits E →ₗ[ZMod 2] Bits R) (w : Bits (Marker X c)) (x : Bits E) :=
  ∀ j, g (part c x j) = g (load X c (part (tag X c) w j))

theorem Matches.total {x : Bits E} {w : Bits (Marker X c)} (m : Matches g w x) :
    g x = g (load X c w) := by
  rw [← reconstruct c x,← reconstruct (tag X c) w,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun j _ ↦ m j

theorem realize [Fintype R] (stage : Stage A p g X c)
    (comp : ∀ i, Component X (c ⁻¹' {c i})) (w : Bits (Marker X c)) :
    ∃ x, Matches g w x ∧ Reduced X c g x := by
  have local_word (j : J) : ∃ y ∈ piece X c j,
      g y = g (load X c (part (tag X c) w j)) ∧
      (y ≠ 0 → Pair.Elementary (piece X c j) y ∧ g y ≠ 0) := by
    let z := load X c (part (tag X c) w j)
    have hz : z ∈ piece X c j := load_part w j
    by_cases zero : g z = 0
    · exact ⟨0,Submodule.zero_mem _,(map_zero g).trans zero.symm,fun ne ↦ (ne rfl).elim⟩
    have nz : z ≠ 0 := fun e ↦ zero (by rw [e,map_zero])
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    have eq : c i = j := (mem_piece.mp hz).2 hi
    have component : Component X (c ⁻¹' {j}) := eq ▸ comp i
    obtain ⟨y,elem,same⟩ := exactTrace X _ component g (stage.small j) (g z) ⟨z,hz,rfl⟩ zero
    exact ⟨y,elem.1,same,fun _ ↦ ⟨elem,same.trans_ne zero⟩⟩
  choose y mem same small using local_word
  refine ⟨fun i ↦ y (c i) i,?_,?_⟩
  · intro j
    rw [assemble mem]
    exact same j
  intro j
  rw [assemble mem]
  exact small j

end GroupOptimization.DeltaModularIP.Shared.Terminal.LocalLift

end

/-! # Transferring subwords to marker coordinates

Each nonzero part of a supported subword must equal the entire chosen
elementary part. Retaining markers of precisely these parts preserves
the local traces of the subword.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.LocalLift

open Function Clique Relations
open scoped Classical

variable {E J C R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {x u : Bits E}

theorem full_part (stage : Stage A p g X c) (red : Reduced X c g x)
    (mem : u ∈ A) (sub : support u ⊆ support x) (j : J) (nz : part c u j ≠ 0) :
    part c u j = part c x j ∧ g (part c u j) ≠ 0 := by
  have inside : part c u j ∈ piece X c j :=
    mem_piece.mpr ⟨stage.split _ _ (stage.contains mem),Set.support_indicator_subset ..⟩
  have le : support (part c u j) ⊆ support (part c x j) := by
    intro i hi
    have hit : i ∈ c ⁻¹' {j} := (mem_piece.mp inside).2 hi
    exact (Set.indicator_of_mem hit x).trans_ne
      (sub (show i ∈ support u from (Set.indicator_of_mem hit u).symm.trans_ne hi))
  have nx : part c x j ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact fun eq ↦ le hi (congrFun eq i)
  obtain ⟨elem,nonzero⟩ := red j nx
  have eq := bits_equal (Set.Subset.antisymm le (elem.2.2 _ inside nz le))
  exact ⟨eq,eq.symm ▸ nonzero⟩

variable [Fintype E] [Fintype J] {w : Bits (Marker X c)}

theorem restrict_word (stage : Stage A p g X c)
    (match_x : Matches g w x) (red : Reduced X c g x)
    (mem : u ∈ A) (sub : support u ⊆ support x) :
    ∃ t, support t ⊆ support w ∧ Matches g t u := by
  let t : Bits (Marker X c) := fun a ↦ if part c u a.1 = 0 then 0 else w a
  have local_eq (j : J) : part (tag X c) t j =
      if part c u j = 0 then 0 else part (tag X c) w j := by
    funext a
    by_cases hit : a.1 = j
    · subst j
      have ha : a ∈ tag X c ⁻¹' {a.1} := rfl
      split <;> simp only [part,Set.indicator_of_mem ha,Pi.zero_apply] <;> simp_all only [t,ite_true,ite_false]
    have off : a ∉ tag X c ⁻¹' {j} := hit
    split <;> simp only [part,Set.indicator_of_notMem off,Pi.zero_apply]
  refine ⟨t,?_,?_⟩
  · intro a ha zero
    apply ha
    simp [t,zero]
  intro j
  rw [local_eq]
  split
  · next h => rw [h,map_zero,map_zero,map_zero]
  · next h => rw [(full_part stage red mem sub j h).1,match_x j]

theorem recover (stage : Stage A p g X c)
    (match_x : Matches g w x) (red : Reduced X c g x)
    (mem : u ∈ A) (sub : support u ⊆ support x) (nz : u ≠ 0)
    {t : Bits (Marker X c)} (match_u : Matches g t u) :
    t ≠ 0 ∧ (t = w → u = x) := by
  constructor
  · intro zero
    obtain ⟨i,ne⟩ := Function.ne_iff.mp nz
    have hit : part c u (c i) ≠ 0 := fun h ↦ ne ((at_label c u i).symm.trans (congrFun h i))
    apply (full_part stage red mem sub _ hit).2
    rw [match_u _,zero]
    simp [part]
  intro eq
  funext i
  rw [← at_label c u i,← at_label c x i]
  by_cases zero : part c u (c i) = 0
  · have vanish : part c x (c i) = 0 := by
      by_contra ne
      apply (red _ ne).2
      rw [match_x _,← eq,← match_u _,zero,map_zero]
    rw [zero,vanish]
  rw [(full_part stage red mem sub _ zero).1]

end GroupOptimization.DeltaModularIP.Shared.Terminal.LocalLift

end

/-! # The pair condition for marker words

The local realization of an elementary marker word is elementary
whenever its public reading is nonzero. Equal traces differ by an
element of the original space with zero public reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Function Clique Relations

namespace LocalLift

variable {E J C R M : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem transfer (ker : LinearMap.ker g = A ⊓ LinearMap.ker f)
    {x y : Bits E} (hy : y ∈ A) (same : g x = g y) : x ∈ A ∧ f x = f y := by
  have mem : x - y ∈ LinearMap.ker g :=
    LinearMap.mem_ker.mpr (by rw [map_sub,same,sub_self])
  rw [ker] at mem
  exact ⟨(A.sub_mem_iff_left hy).mp mem.1,
    sub_eq_zero.mp ((map_sub f x y).symm.trans (LinearMap.mem_ker.mp mem.2))⟩

theorem elementary [Fintype E] [Fintype J]
    (stage : Stage A p g X c) (ker : LinearMap.ker g = A ⊓ LinearMap.ker f)
    {w : Bits (Marker X c)} (hw : Pair.Elementary (A.comap (load X c)) w)
    {x : Bits E} (match_x : Matches g w x) (red : Reduced X c g x)
    (nz : x ≠ 0) : Pair.Elementary A x := by
  have mem : load X c w ∈ A := hw.1
  refine ⟨(transfer ker mem match_x.total).1,nz,?_⟩
  intro u hu nu sub
  obtain ⟨t,le,match_u⟩ := restrict_word stage match_x red hu sub
  obtain ⟨nt,back⟩ := recover stage match_x red hu sub nu match_u
  have ht : load X c t ∈ A := (transfer ker hu match_u.total.symm).1
  have same : t = w := bits_equal (Set.Subset.antisymm le (hw.2.2 _ ht nt le))
  exact (back same).symm ▸ Set.Subset.rfl

end LocalLift

theorem markerPairs :
    open Finset Matrix Module Binary Block in
    open scoped Classical in
    ∀ {E C J M R : Type} [Fintype E] [Fintype C] [Fintype J] [Fintype M] [Fintype R]
      (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R) (X : Space E) (c : E → J)
      (f : Bits E →ₗ[ZMod 2] Bits M), Stage A p g X c →
      (∀ i, Component X (c ⁻¹' {c i})) → LinearMap.ker g = A ⊓ LinearMap.ker f →
      Pair.Mapping A f → Pair.Mapping (A.comap (load X c)) (f.comp (load X c)) := by
  intro E C J M R _ _ _ _ _ A p g X c f stage comp ker mapping
  refine ⟨fun w hw ↦ mapping.1 _ hw,?_⟩
  intro w hw
  obtain ⟨x,match_x,red⟩ := LocalLift.realize stage comp w
  have eq : f x = f (load X c w) :=
    (LocalLift.transfer ker (show load X c w ∈ A from hw.1) match_x.total).2
  rw [LinearMap.comp_apply,← eq]
  by_cases nz : x = 0
  · simp [nz]
  exact mapping.2 _ (LocalLift.elementary stage ker hw match_x red nz)

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Preserving traces when three outside columns are replaced by a triangle

Every subspace of the rim is the intersection with the hyperplane
of a span of outside columns. In the line case the two columns whose
sum generates the line suffice.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module

namespace RimTrace

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {S : Set K} {Q H U V Z : Submodule (ZMod 2) K} {a b : K}

theorem two (ha : a ∉ H) (hb : b ∉ H) (sum : a + b ∈ H) :
    lin ({a} ∪ {b}) ⊓ H = lin {a+b} := by
  apply le_antisymm
  · rintro x ⟨hx,mem⟩
    rw [lin,Submodule.span_union] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rcases one_point hu with rfl|rfl <;> rcases one_point hv with rfl|rfl
    · rw [zero_add]
      exact Submodule.zero_mem _
    · rw [zero_add] at mem
      exact (hb mem).elim
    · rw [add_zero] at mem
      exact (ha mem).elim
    exact Submodule.mem_span_singleton_self _
  apply Submodule.span_le.mpr
  exact Set.singleton_subset_iff.mpr ⟨Submodule.add_mem _ (Submodule.subset_span (.inl rfl))
    (Submodule.subset_span (.inr rfl)),sum⟩

theorem realize [Fintype K] (triple : Triple S Q H) (sub : Z ≤ rim S H) :
    ∃ T ⊆ outside S H, lin T ⊓ H = Z := by
  by_cases bot : Z = ⊥
  · exact ⟨∅,Set.empty_subset _,by rw [lin,Submodule.span_empty,bot_inf_eq,bot]⟩
  by_cases large : 2 ≤ rk Z
  · have eq := Submodule.eq_of_le_of_finrank_le sub (triple.plane.trans_le large)
    exact ⟨outside S H,Set.Subset.rfl,eq.symm⟩
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have le : lin {x} ≤ Z := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have dim : rk (lin {x}) = 1 := finrank_span_singleton nx
  have rev : rk Z ≤ rk (lin {x}) := by omega
  have eq := Submodule.eq_of_le_of_finrank_le le rev
  obtain ⟨a,ha,b,hb,rfl⟩ := triple.pairs x (sub hx)
  exact ⟨{a} ∪ {b},Set.union_subset (Set.singleton_subset_iff.mpr ha)
    (Set.singleton_subset_iff.mpr hb),(two ha.2 hb.2 (sub hx).2).trans eq⟩

theorem trim (small : U ≤ H) (pub : Q ≤ H) :
    (U ⊔ V) ⊓ Q = (U ⊔ (V ⊓ H)) ⊓ Q := by
  refine le_antisymm ?_ (inf_le_inf_right _ (sup_le_sup_left inf_le_left _))
  rintro x ⟨hx,mem⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨Submodule.mem_sup.mpr ⟨u,hu,v,⟨hv,(H.add_mem_iff_right (small hu)).mp
    (pub mem)⟩,rfl⟩,mem⟩

end RimTrace

theorem triangleTraces :
    open Finset Matrix Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Triple S Q H → Traces S Q t → Traces (replaceThree S H) Q t := by
  intro K _ _ _ M _ S Q H t triple tr D sub
  let U := D ∩ (S ∩ (H : Set K))
  let V := D ∩ (rim S H : Set K)
  have split : D = U ∪ V := by
    exact Set.Subset.antisymm (fun _ h ↦ (sub h).elim (fun k ↦ .inl ⟨h,k⟩)
      (fun k ↦ .inr ⟨h,k⟩)) (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have small : lin U ≤ H := Submodule.span_le.mpr fun _ h ↦ h.2.2
  have inside : lin V ≤ rim S H := Submodule.span_le.mpr Set.inter_subset_right
  obtain ⟨T,ht,eq⟩ := RimTrace.realize triple inside
  have same : lin D ⊓ Q = lin (U ∪ T) ⊓ Q := by
    rw [split,lin,Submodule.span_union,lin,Submodule.span_union]
    exact (congrArg (fun W ↦ (lin U ⊔ W) ⊓ Q) eq.symm).trans
      (RimTrace.trim small triple.public_le).symm
  rw [same]
  exact tr _ (Set.union_subset (fun _ h ↦ h.2.1) (ht.trans Set.sdiff_subset))

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Traces along an added line and internal edges on a four-point support -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Function Clique Relations
open scoped Classical

/-- Replace the selected point by the columns realizing its line inside the interface. -/
theorem traceLine :
    open Finset Matrix Module Binary Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S A : Set K) (Q H : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (x : K),
      Traces S Q t → A ⊆ S → lin A ≤ H → Q ≤ H → IsLine S H x → Traces (insert x A) Q t := by
  rintro K _ _ _ M _ S A Q H t x tr sub small pub ⟨D,hd,line⟩ R hr
  by_cases hx : x ∈ R
  · let U := R ∩ A
    have split : R = U ∪ {x} := by
      refine Set.Subset.antisymm ?_ (Set.union_subset Set.inter_subset_left
        (Set.singleton_subset_iff.mpr hx))
      intro y hy
      exact (hr hy).elim (fun eq ↦ .inr eq) (fun ha ↦ .inl ⟨hy,ha⟩)
    have inside : lin U ≤ H := (Submodule.span_mono Set.inter_subset_right).trans small
    have same : lin R ⊓ Q = lin (U ∪ D) ⊓ Q := by
      rw [split,lin,Submodule.span_union,lin,Submodule.span_union]
      exact (congrArg (fun W ↦ (lin U ⊔ W) ⊓ Q) line.symm).trans
        (RimTrace.trim inside pub).symm
    rw [same]
    exact tr _ (Set.union_subset (Set.inter_subset_right.trans sub) hd)
  exact tr R fun y hy ↦ sub ((hr hy).resolve_left (fun eq ↦ hx (eq ▸ hy)))

/-- A nonzero internal edge inside a four-point support would cancel two bits
without changing the collapsed word. -/
theorem avoidFour :
    open Finset Matrix Module Binary Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → ∀ x ∈ whole S Q, wt (h x) = 4 →
      ∀ g : M ⊕ V → M ⊕ V, Inner S h x g →
      ∀ y ∈ internal S h g, h y ≠ 0 → ¬ support (h y) ⊆ support (h x) := by
  intro K _ _ _ M V _ _ S Q t h sk x _ four g inner y hy nz sub
  have two : (support (h y)).ncard = 2 := by
    obtain ⟨a,b,eq⟩ := (sk.edges y hy.1).resolve_left nz
    have ne : a ≠ b := fun he ↦ nz (eq.trans (he ▸ self_pair b))
    exact Set.ncard_eq_two.mpr ⟨a,b,ne,by rw [eq,support_pair ne]⟩
  have rem : support (h x + h y) ⊆ support (h x) \ support (h y) := by
    intro i hi
    change h x i + h y i ≠ 0 at hi
    have off : i ∉ support (h y) := fun hit ↦ hi (sum_zero.mpr
      ((nz_one (sub hit)).trans (nz_one hit).symm))
    have zero : h y i = 0 := not_ne_iff.mp off
    exact ⟨fun bad ↦ hi (sum_zero.mpr (bad.trans zero.symm)),off⟩
  have bound := (collapse_wt g (h x + h y)).trans (Set.ncard_le_ncard rem)
  rw [map_add,hy.2,add_zero] at bound
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (support (h x)) (support (h y))
  rw [Set.inter_eq_self_of_subset_right sub,two] at count
  unfold wt at four
  have low := inner.2.trans bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Induction for lists with only triple violations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem weakDraw :
    ∀ n, DrawThrough n →
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M), rk (whole S Q) ≤ n →
      Public Q t → Traces S Q t → Weak S Q → Drawing S Q t := by
  intro n assumed K _ _ _ M _ S Q t cap pub tr weak
  suffices go : ∀ r, ∀ X : Set K, rk (whole X Q) ≤ r → r ≤ n →
      Traces X Q t → Weak X Q → Drawing X Q t from
    go n S cap le_rfl tr weak
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro X le lim traces weakX
    by_cases st : Strong X Q
    · exact assumed X Q t (le.trans lim) pub traces st
    unfold Strong at st
    push Not at st
    obtain ⟨U,sub,gap,low⟩ := st
    have fail : Fails X Q U (X \ U) := ⟨sub,rfl,gap,Nat.le_of_lt_succ low⟩
    have triple := findTriple X Q U _ weakX fail
    have less : rk (whole (X \ U) Q) < r := Nat.lt_of_succ_le (triple.hyper.symm.le.trans le)
    refine triangleDraw X Q _ t triple (ih _ less _ ?_ (less.le.trans lim)
      (triangleTraces X Q _ t triple traces) (triangleWeak X Q _ triple weakX))
    rw [TriangleWeak.total triple]

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Projecting two spokes to a common point -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Binary
open scoped Classical

theorem collapseSpokes :
    open Finset Matrix Function Clique Relations Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K) (R : Submodule (ZMod 2) K),
      Pivot S Q H e p → Spokes S Q R → e ∈ R → e ∈ lin (outside S R) →
        (p '' outside S R).ncard = 3 ∧ TwoSum S H := by
  intro K _ _ _ S Q H e p R piv sp er el
  let T := outside S R
  obtain ⟨a, ha, b, hb, eq⟩ := sp.pairs e piv.mem.1 er el
  have ne : e ≠ 0 := fun h ↦ piv.mem.2 (h.symm ▸ H.zero_mem)
  have distinct : b ≠ a := by
    rintro rfl
    exact ne (eq.trans (twice _))
  constructor
  · have same : p a = p b := by
      have zero := (piv.shifts e piv.mem).trans (twice e)
      rw [eq, map_add] at zero
      exact (eq_neg_of_add_eq_zero_left zero).trans (minus_eq _)
    have keep : p '' T ⊆ p '' (T \ {a}) := by
      rintro _ ⟨x,hx,rfl⟩
      by_cases h : x = a
      · exact ⟨b, ⟨hb, distinct⟩, same.symm.trans (congrArg p h.symm)⟩
      exact ⟨x, ⟨hx,h⟩, rfl⟩
    have upper : (p '' T).ncard < 4 := by
      rw [← sp.card]
      exact lt_of_le_of_lt ((Set.ncard_le_ncard keep).trans Set.ncard_image_le)
        (Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun le ↦ (le ha).2 rfl⟩)
    have sub : lin T ≤ whole S Q :=
      (Submodule.span_mono Set.sdiff_subset).trans le_sup_right
    have ker : lin T ⊓ LinearMap.ker p ≤ lin {e} :=
      (inf_le_inf sub le_rfl).trans piv.ker.le
    have dim := Submodule.finrank_mono ker
    rw [show finrank (ZMod 2) (lin {e}) = 1 from finrank_span_singleton ne] at dim
    have rank := finrank_map_add_finrank_inf_ker (lin T) p
    have image : (lin T).map p = lin (p '' T) := by rw [lin, Submodule.map_span]
    rw [show finrank (ZMod 2) (lin T) = 4 from sp.rank, image] at rank
    have lower : finrank (ZMod 2) (lin (p '' T)) ≤ (p '' T).ncard :=
      finrank_span_le_ncard _ (Set.toFinite _)
    change (p '' T).ncard = 3
    omega
  by_cases ah : a ∈ H
  · have bh : b ∉ H := fun h ↦ piv.mem.2 (eq.symm ▸ H.add_mem ah h)
    exact ⟨a, ha.1, fun h ↦ ha.2 (h.symm ▸ R.zero_mem), e, piv.mem, b, ⟨hb.1,bh⟩,
      by rw [eq, add_assoc, twice, add_zero]⟩
  exact ⟨b, hb.1, fun h ↦ hb.2 (h.symm ▸ R.zero_mem), a, ⟨ha.1,ah⟩, e, piv.mem,
    by rw [eq, ← add_assoc, twice, zero_add]⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The only possible failures after a pivot

Each failed cut lifts to four spokes. The pivot belongs to their
span, hence identifies two spokes. The projected cut has exactly
three outside points and witnesses a two-sum before projection.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Module

theorem Public.lower {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M : Type} [Fintype M] {Q : Submodule (ZMod 2) K} {t : K →ₗ[ZMod 2] Bits M}
    (pub : Public Q t) : 3 ≤ rk Q := by
  have large := pub.large
  have : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have size := finrank_even M
  have le := Submodule.finrank_map_le t Q
  rw [pub.full] at le
  unfold rk
  omega

theorem pivotWeak :
    open Finset Matrix Binary Function Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K) (p : K →ₗ[ZMod 2] K)
      (t : K →ₗ[ZMod 2] Bits M), Public Q t → Traces S Q t → Strong S Q → Short S Q →
      Pivot S Q H e p → Weak (drop S e p) Q ∧ (¬ TwoSum S H → Strong (drop S e p) Q) := by
  intro K _ _ _ M _ S Q H e p t pub tr strong short pv
  have failure (U V) (fail : Fails (drop S e p) Q U V) :
      ProperTriple (drop S e p) Q U V ∧ TwoSum S H := by
    obtain ⟨X,Y,B,cut,hit,low,growth,image⟩ := liftFailure S Q H e p U V pv pub.lower strong fail
    have rank := short X Y B cut
    have spokes := smallCut S X Y Q B t pub tr strong cut rank
    have sub : outside S (whole Y Q) ⊆ X := by
      intro a ha
      by_contra out
      apply ha.2
      apply Near.member
      rw [cut.rest]
      exact ⟨ha.1,out⟩
    have eq : lin (outside S (whole Y Q)) = lin X :=
      Submodule.eq_of_le_of_finrank_le (Submodule.span_mono sub) (rank.trans spokes.rank.symm).le
    rw [cut.meet] at hit
    obtain ⟨count,pair⟩ := collapseSpokes S Q H e p _ pv spokes hit.2 (eq.symm ▸ hit.1)
    rw [image] at count
    exact ⟨⟨low,by omega,count⟩,pair⟩
  refine ⟨fun U V bad ↦ (failure U V bad).1,?_⟩
  intro no U sub gap
  by_contra! low
  exact no (failure U _ ⟨sub,rfl,gap,Nat.le_of_lt_succ low⟩).2

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Reducing the small-side induction step to the crossing case

A failed deletion produces a rank-four shore and hence a fan. Projecting
one spoke gives a weakly connected configuration one rank lower. When the
projected spokes have a common end, splitting that end restores the fan.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

theorem crossStep_of_fan (choose : (
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q H : Submodule (ZMod 2) K),
      Spokes S Q H → ∃ e p, Fan S Q H e p)) (casesFan : (
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
      (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
      (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Fan S Q H e p → Sketch (drop S e p) Q t h →
        Centered S H e h ∨ ∃ a b c, Crossing S H e h a b c)) :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    CrossDraw → SmallSides := by
  intro draw K _ _ _ M _ S Q t pub tr strong dis large ih short stuck
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · apply nearBase ∅ Q t pub tr strong
    rw [whole,lin,Submodule.span_empty,sup_bot_eq]
    exact Nat.le_succ _
  obtain ⟨X,Y,B,split⟩ := deleteSplit S Q x strong pub.lower large hx (stuck x hx)
  have spokes := smallCut S X Y Q B t pub tr strong split (short X Y B split)
  let H := whole Y Q
  obtain ⟨e,p,fan⟩ := choose S Q H spokes
  have pv := fan.pivot
  have span := projectSpan S Q H e p pv
  have cap : rk (whole (drop S e p) Q) ≤ rk (whole S Q) - 1 := by
    rw [span,pv.hyper,Nat.add_sub_cancel]
  have weak := (pivotWeak S Q H e p t pub tr strong short pv).1
  obtain ⟨V,inst,h,inj,acts,edges⟩ := weakDraw _ ih _ Q t cap pub
    (pivotTraces S Q H e p t pv tr) weak
  have sk : Sketch (drop S e p) Q t h := ⟨inj,acts,edges⟩
  rcases casesFan S Q H e p t h fan sk with center|⟨a,b,c,crossing⟩
  · rw [span] at inj
    refine branch S Q H e t h pv.toHyper pv.mem inj acts ?_ center
    intro y hy inside
    exact edges y ⟨y,⟨hy,fun eq ↦ pv.mem.2 ((show y = e from eq) ▸ inside)⟩,pv.fixes y inside⟩
  exact draw S Q H e p t h pub tr strong dis large ih short fan sk a b c crossing

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The induction step for short shores -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

theorem crossStep :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    CrossDraw → SmallSides := crossStep_of_fan chooseFan fanOrCross

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Induction on rank, then on the number of nonpublic columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations

private theorem off_public (large : LargeSide) (small : SmallSides)
    {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M : Type} [Fintype M] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (pub : Public Q t) (tr : Traces S Q t)
    (strong : Strong S Q) (off : Disjoint S (Q : Set K))
    (rank : 5 ≤ rk (whole S Q)) (draw : DrawThrough (rk (whole S Q) - 1)) :
    Drawing S Q t := by
  induction S using WellFounded.induction (measure (fun S : Set K ↦ S.ncard)).wf with
  | h S ih =>
    by_cases short : Short S Q
    · by_cases stuck : Stuck S Q
      · exact small S Q t pub tr strong off rank draw short stuck
      unfold Stuck at stuck
      push Not at stuck
      obtain ⟨x, hx, smaller⟩ := stuck
      have same := deleteRank S Q x strong hx
      apply oneLess S Q t x pub tr strong hx smaller
      have less : (S \ {x}).ncard < S.ncard :=
        Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h ↦ (h hx).2 rfl⟩
      exact ih _ less (tr.mono Set.sdiff_subset) smaller (off.mono_left Set.sdiff_subset)
        (by rwa [same]) (by rwa [same])
    exact large S Q t pub tr strong off rank draw short

private theorem through_rank (large : LargeSide) (small : SmallSides) (n : ℕ) :
    DrawThrough n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ M _ S Q t bound pub tr strong
    by_cases low : rk (whole S Q) ≤ rk Q + 1
    · exact nearBase S Q t pub tr strong low
    have lower := pub.lower
    have high : 5 ≤ rk (whole S Q) := by omega
    obtain ⟨st, same, restore⟩ := strip S Q t strong
    apply restore pub tr
    apply off_public large small (outside S Q) Q t pub (tr.mono Set.sdiff_subset) st
      (Set.disjoint_left.mpr fun _ hx hq ↦ hx.2 hq)
    · rwa [same]
    rw [same]
    exact ih _ (by omega)

theorem induction :
    open Finset Matrix Module Binary Function Clique Block in
    open scoped Classical in
    LargeSide → SmallSides → Ambient := by
  intro large small K _ _ _ M _ S Q t
  exact through_rank large small (rk (whole S Q)) S Q t le_rfl

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The cells that lose a marker lie entirely in the other span -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C M V J R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}
variable [Fintype E] [Fintype J] {Y : Space E} {x : Bits E} {j : J}
    {S : Set (Marker X c)}

theorem marker_piece (miss : ¬piece X c j ≤ A ⊔ (only S).map (load X c)) :
    piece X c j ≤ (only Sᶜ).map (load X c) := by
  let Y := A ⊔ (only S).map (load X c)
  let W := (only Sᶜ).map (load X c)
  have raw (z) (hz : z ∈ piece X c j) (no : z ∉ Y) : z ∈ W := by
    let a : Marker X c := ⟨j,z,hz⟩
    have place (T : Set (Marker X c)) (hit : a ∈ T) :
        z ∈ (only T).map (load X c) := by
      refine ⟨_,Pair.mem_onSet.mpr ⟨Submodule.mem_top,?_⟩,load_single X c a⟩
      intro b hb
      by_cases eq : b = a
      · rwa [eq]
      exact (hb (Pi.single_eq_of_ne eq _)).elim
    exact place Sᶜ (fun ha ↦ no ((show (only S).map (load X c) ≤ Y from le_sup_right)
      (place S ha)))
  intro z hz
  by_cases hy : z ∈ Y
  · obtain ⟨u,hu,out⟩ := Set.not_subset.mp (show ¬(piece X c j : Set (Bits E)) ⊆ Y from miss)
    have m := raw (z+u) ((piece X c j).add_mem hz hu)
      (fun h ↦ out ((Y.add_mem_iff_right hy).mp h))
    exact (W.add_mem_iff_left (raw u hu out)).mp m
  exact raw z hz hy

theorem marker_small (split : Clique.Independent X c)
    (hx : x ∈ X) (away : ∀ i ∈ support x, ¬piece X c (c i) ≤ A ⊔ (only S).map (load X c)) :
    x ∈ (only Sᶜ).map (load X c) := by
  rw [← sum_pieces c x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hit : ∃ i ∈ support x, c i = j
  · obtain ⟨i,hi,rfl⟩ := hit
    exact marker_piece (away i hi) (mem_piece.mpr ⟨split _ _ hx,Set.support_indicator_subset ..⟩)
  have eq : (c ⁻¹' {j}).indicator x = 0 := by
    funext i
    by_cases h : i ∈ c ⁻¹' {j}
    · rw [Set.indicator_of_mem h]
      exact by_contra fun n ↦ hit ⟨i,n,h⟩
    exact Set.indicator_of_notMem h _
  rw [eq]
  exact Submodule.zero_mem _

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Reading the order of a cut of the marker list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C M V J R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}
variable [Fintype E] [Fintype J] {Y : Space E} {x : Bits E} {j : J}
    {S : Set (Marker X c)}

theorem in_markers {w : Bits (Marker X c)} :
    w ∈ A.comap (load X c) ⊔ only S ↔ load X c w ∈ A ⊔ (only S).map (load X c) := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨_,hx,_,⟨y,hy,rfl⟩,(map_add _ _ _).symm⟩
  intro h
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,eq⟩ := Submodule.mem_sup.mp h
  refine Submodule.mem_sup.mpr ⟨w-y,Submodule.mem_comap.mpr ?_,y,hy,sub_add_cancel ..⟩
  rwa [map_sub,← eq,add_sub_cancel_right]

theorem marker_image (g : Bits E →ₗ[ZMod 2] Bits R) :
    ((A ⊔ (only S).map (load X c)) ⊓ (only Sᶜ).map (load X c)).map g =
      ((A.comap (load X c) ⊔ only S) ⊓ only Sᶜ).map (g.comp (load X c)) := by
  ext v
  constructor
  · rintro ⟨_,⟨hx,w,hw,rfl⟩,rfl⟩
    exact ⟨w,⟨in_markers.mpr hx,hw⟩,rfl⟩
  rintro ⟨w,⟨hw,h⟩,rfl⟩
  exact ⟨_,⟨in_markers.mp hw,w,h,rfl⟩,rfl⟩

theorem marker_below (stage : Stage A p g X c) :
    A ⊔ (only S).map (load X c) ≤ X := by
  apply sup_le stage.contains
  rintro _ ⟨x,_,rfl⟩
  exact (load_range stage.split).le ⟨x,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Stability under adding the span of a selection of markers -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations
open scoped Classical

variable {E C J R : Type} [Fintype E] [Fintype J]
    {A X : Space E} {p : E → C} {c : E → J} {g : Bits E →ₗ[ZMod 2] Bits R}

theorem Stage.stable (stage : Stage A p g X c) (ind : Clique.Independent A p)
    (S : Set (Marker X c)) : Clique.Independent (A ⊔ (only S).map (load X c)) p := by
  intro T x hx
  obtain ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  let D : Set (Marker X c) := {a | ∃ i, c i = a.1 ∧ p i ∈ T}
  have hd : D.indicator w ∈ only S := by
    refine ⟨Submodule.mem_top, LinearMap.mem_ker.mpr ?_⟩
    funext a
    change D.indicator w a.val = 0
    by_cases ha : a.val ∈ D
    · rw [Set.indicator_of_mem ha]
      exact congrFun (LinearMap.mem_ker.mp hw.2) a
    exact Set.indicator_of_notMem ha _
  have at_coord (a : Marker X c) (i : E) (hi : a.2.val i ≠ 0) :
      a ∈ D ↔ i ∈ p ⁻¹' T := by
    have ci : c i = a.1 := (mem_piece.mp a.2.property).2 hi
    refine ⟨?_, fun hit ↦ ⟨i, ci, hit⟩⟩
    rintro ⟨j, cj, hj⟩
    exact (show p i ∈ T from (stage.refines j i (cj.trans ci.symm)) ▸ hj)
  refine Submodule.mem_sup.mpr ⟨_, ind T u hu, _, ⟨_, hd, rfl⟩, ?_⟩
  funext i
  rw [load_apply, load_apply]
  by_cases hi : i ∈ p ⁻¹' T
  · rw [Set.indicator_of_mem hi, Pi.add_apply, Pi.add_apply, Set.indicator_of_mem hi,
      Finset.sum_apply, Finset.sum_apply]
    apply congrArg (u i + ·)
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.2.val i = 0
    · simp [ha]
    rw [Set.indicator_of_mem ((at_coord a i ha).mpr hi)]
  rw [Set.indicator_of_notMem hi, Pi.add_apply, Set.indicator_of_notMem hi, zero_add,
    Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a.2.val i = 0
  · simp [ha]
  rw [Set.indicator_of_notMem (mt (at_coord a i ha).mp hi), zero_smul, Pi.zero_apply]

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Retaining whole pieces and grouping the remaining coordinates by parent -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Clique Relations
open scoped Classical

variable {E C J : Type} {X Y : Space E} {c : E → J} {p : E → C}

def retag (X Y : Space E) (c : E → J) (p : E → C) (i : E) : J ⊕ C :=
  if piece X c (c i) ≤ Y then .inl (c i) else .inr (p i)

theorem retag_refines (h : Refines c p) : Refines (retag X Y c p) p := by
  intro i j eq
  unfold retag at eq
  split_ifs at eq <;> simp only [Sum.inl.injEq, Sum.inr.injEq] at eq
  · exact h i j eq
  · exact eq

private theorem keep [Fintype J] (split : Clique.Independent X c) (le : Y ≤ X)
    (S : Set J) (hs : ∀ j ∈ S, piece X c j ≤ Y) (x : Bits E) (hx : x ∈ Y) :
    (c ⁻¹' S).indicator x ∈ Y := by
  have eq : c ⁻¹' S = Block.region c S.toFinset := by simp [Block.region]
  rw [eq]
  apply Block.Table.on_union
  intro j
  exact hs j.val (Set.mem_toFinset.mp j.property) (mem_piece.mpr
    ⟨split {j.val} x (le hx), Set.support_indicator_subset ..⟩)

theorem retag_split [Fintype J] (split : Clique.Independent X c) (le : Y ≤ X)
    (stable : Clique.Independent Y p) : Clique.Independent Y (retag X Y c p) := by
  intro S x hx
  let K := {j | piece X c j ≤ Y}
  let L := K ∩ (Sum.inl ⁻¹' S)
  let v := (p ⁻¹' (Sum.inr ⁻¹' S)).indicator x
  have hv : v ∈ Y := stable _ x hx
  have eq : (retag X Y c p ⁻¹' S).indicator x =
      (c ⁻¹' L).indicator x + (v - (c ⁻¹' K).indicator v) := by
    funext i
    by_cases hi : piece X c (c i) ≤ Y <;>
      simp [Set.indicator, retag, hi, K, L, v]
  rw [eq]
  exact Y.add_mem (keep split le L (fun _ h ↦ h.1) x hx)
    (Y.sub_mem hv (keep split le K (fun _ h ↦ h) v hv))

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # A smaller stage would result from a low-order cut with a nonspanning terminal side -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C M V J R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}
variable [Fintype E] [Fintype J] {Y : Space E} {x : Bits E} {j : J}
    {S : Set (Marker X c)}

omit [Fintype E] [Fintype J] in
theorem retained (le : Y ≤ X) (p : E → C) :
    piece Y (retag X Y c p) (.inl j) ≤ piece X c j := by
  intro z hz
  obtain ⟨hy,sub⟩ := mem_piece.mp hz
  refine mem_piece.mpr ⟨le hy,fun i hi ↦ ?_⟩
  have h : retag X Y c p i = .inl j := sub hi
  unfold retag at h
  split at h
  · exact Sum.inl.inj h
  contradiction

theorem combined (stage : Stage A p g X c)
    (eq : Y = A ⊔ (only S).map (load X c)) (u : C) :
    piece Y (retag X Y c p) (.inr u) ≤ Y ⊓ (only Sᶜ).map (load X c) := by
  intro z hz
  obtain ⟨hy,sub⟩ := mem_piece.mp hz
  refine ⟨hy,marker_small (A := A) stage.split ((eq.le.trans (marker_below stage)) hy) ?_⟩
  intro i hi
  have h : retag X Y c p i = .inr u := sub hi
  unfold retag at h
  rw [← eq]
  split at h
  · contradiction
  assumption

theorem thinBoundary :
    ∀ {E C J R : Type} [Fintype E] [Fintype C] [Fintype J] [Fintype R]
      (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R) (X : Space E) (c : E → J),
      Stage A p g X c → Least A p g X → Clique.Independent A p →
        Rigid (A.comap (load X c)) (g.comp (load X c)) := by
  intro E C J R _ _ _ _ A p g X c stage least ind S non
  by_contra! low
  rw [← marker_image] at low
  let Y := A ⊔ (only S).map (load X c)
  have le : Y ≤ X := marker_below stage
  have smaller : Stage A p g Y (retag X Y c p) := by
    refine ⟨le_sup_left,retag_refines stage.refines,
      retag_split stage.split le (stage.stable ind S),?_⟩
    rintro (j|u)
    · exact (Submodule.finrank_mono (Submodule.map_mono (retained le p))).trans (stage.small j)
    exact (Submodule.finrank_mono (Submodule.map_mono
      (combined (S := S) stage (Y := Y) rfl u))).trans (Nat.le_of_lt_succ low)
  have full := least _ _ smaller le
  apply non
  apply eq_top_iff.mpr
  intro x _
  exact in_markers.mpr (full ((load_range stage.split).le ⟨x,rfl⟩))

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # A maximal large cut and the effect of the five added edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}
    {N W : Type} {v : K →ₗ[ZMod 2] Bits N} {w d : K}

structure MaxCut [Fintype K] (S X Y : Set K) (Q B : Submodule (ZMod 2) K) : Prop
    extends Split S X Y Q B where
  large : 5 ≤ rk (lin X)
  maximal : ∀ X' Y' B', Split S X' Y' Q B' → X ⊆ X' → X' ⊆ X

def FiveStrong : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (w d : K),
    3 ≤ rk Q → Strong S Q → MaxCut S X Y Q B → w ∈ B → w ≠ 0 →
    Choice X Q B w d → Strong (Y ∪ five B w d) Q

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Choosing a maximal large side and bookkeeping for restoring it -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module
open scoped Classical

theorem findMax :
    open Finset Matrix Binary Function Clique Relations Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q : Submodule (ZMod 2) K), ¬ Short S Q → ∃ X Y B, MaxCut S X Y Q B := by
  intro K _ _ _ S Q fail
  unfold Short at fail
  push Not at fail
  obtain ⟨X,Y,B,cut,ne⟩ := fail
  have large : 5 ≤ rk (lin X) := by
    by_contra! low
    exact cut.outside (Submodule.eq_of_le_of_finrank_le
      (show B ≤ lin X from cut.meet.le.trans inf_le_left)
      (show rk (lin X) ≤ rk B by rw [show rk B = 3 from cut.rank]; omega)).ge
  let F := {U : Set K | ∃ V R, Split S U V Q R ∧ 5 ≤ rk (lin U)}
  obtain ⟨U,⟨V,R,h,size⟩,best⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨X,Y,B,cut,large⟩
  refine ⟨U,V,R,h,size,?_⟩
  intro A D P other sub
  have big : 5 ≤ rk (lin A) := size.trans (Submodule.finrank_mono (Submodule.span_mono sub))
  exact (Set.eq_of_subset_of_ncard_le sub (best A ⟨D,P,other,big⟩)).ge

namespace Maximal

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S X Y : Set K} {Q B P R : Submodule (ZMod 2) K}

theorem mono (le : P ≤ R) : rk P ≤ rk R := Submodule.finrank_mono le

theorem balance (cut : MaxCut S X Y Q B) :
    rk (whole S Q) + 3 = rk (lin X) + rk (whole Y Q) := by
  have h := Deletion.cut Q cut.sub cut.rest
  rw [← cut.meet, show rk B = 3 from cut.rank] at h
  exact h

theorem join (cut : MaxCut S X Y Q B) (P : Submodule (ZMod 2) K) :
    rk (lin X ⊔ P) + rk (P ⊓ B) ≤ rk (lin X) + rk P := by
  have h : rk (lin X ⊔ P) + rk (lin X ⊓ P) = rk (lin X) + rk P :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  rw [← h, inf_comm P B]
  exact Nat.add_le_add_left (mono (inf_le_inf_right _ (cut.meet.le.trans inf_le_left))) _

theorem restore_right (st : Strong S Q) (cut : MaxCut S X Y Q B)
    (sub : Q ≤ R) (cover : ∀ x ∈ Y, x ∈ P ∨ x ∈ R)
    (small : rk P + rk R ≤ rk (whole Y Q) + 2) (proper : rk R < rk (whole Y Q)) :
    R ⊓ B ≠ B := by
  intro full
  let L := Y \ (R : Set K)
  have ls : L ⊆ S := Set.sdiff_subset.trans (by rw [cut.rest]; exact Set.sdiff_subset)
  have left : lin L ≤ P :=
    Submodule.span_le.mpr fun _ h ↦ (cover _ h.1).resolve_right h.2
  have right : whole (S \ L) Q ≤ lin X ⊔ R := by
    refine sup_le (sub.trans le_sup_right) (Submodule.span_le.mpr ?_)
    intro x hx
    by_cases h : x ∈ X
    · exact Submodule.mem_sup_left (Submodule.subset_span h)
    have hy : x ∈ Y := by rw [cut.rest]; exact ⟨hx.1,h⟩
    exact Submodule.mem_sup_right (by_contra fun no ↦ hx.2 ⟨hy,no⟩)
  have bound := join cut R
  rw [full, show rk B = 3 from cut.rank] at bound
  have total := balance cut
  have a := mono left
  have b := mono right
  have gap : whole (S \ L) Q ≠ whole S Q :=
    fun eq ↦ (show rk (whole (S \ L) Q) < rk (whole S Q) by omega).ne (congrArg rk eq)
  have low : 3 ≤ rk (boundary L (S \ L) Q) := st L ls gap
  have h := Deletion.cut Q ls (show S \ L = _ from rfl)
  omega

end Maximal
end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Adding five boundary points preserves the order condition

If two boundary dimensions occur on the left, restoring the maximal
side gives a cut of order at most three. Its left side must span by
maximality. The remaining right space then equals the public space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

namespace Maximal

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S X Y : Set K} {Q B P R : Submodule (ZMod 2) K}

theorem restore_left (st : Strong S Q) (cut : MaxCut S X Y Q B)
    (sub : Q ≤ R) (cover : ∀ x ∈ Y, x ∈ P ∨ x ∈ R)
    (small : rk P + rk R ≤ rk (whole Y Q) + 2) (proper : rk R < rk (whole Y Q))
    (two : 2 ≤ rk (P ⊓ B)) : rk R + rk (P ⊓ B) ≤ 5 := by
  let L := X ∪ (Y \ (R : Set K))
  have ys : Y ⊆ S := by rw [cut.rest]; exact Set.sdiff_subset
  have ls : L ⊆ S := Set.union_subset cut.sub (Set.sdiff_subset.trans ys)
  have left : lin L ≤ lin X ⊔ P := by
    apply Submodule.span_le.mpr
    rintro x (hx | hx)
    · exact Submodule.mem_sup_left (Submodule.subset_span hx)
    exact Submodule.mem_sup_right ((cover _ hx.1).resolve_right hx.2)
  have right : whole (S \ L) Q ≤ R := by
    refine sup_le sub (Submodule.span_le.mpr ?_)
    intro x hx
    have hy : x ∈ Y := by
      rw [cut.rest]
      exact ⟨hx.1, fun h ↦ hx.2 (.inl h)⟩
    exact by_contra fun no ↦ hx.2 (.inr ⟨hy,no⟩)
  have bound := join cut P
  have total := balance cut
  have a := mono left
  have b := mono right
  have c := mono (show whole Y Q ≤ whole S Q from sup_le_sup le_rfl (Submodule.span_mono ys))
  have full : lin L = whole S Q := by
    by_contra no
    have gap : whole (S \ L) Q ≠ whole S Q :=
      fun eq ↦ (show rk (whole (S \ L) Q) < rk (whole S Q) by omega).ne (congrArg rk eq)
    have low : 3 ≤ rk (boundary L (S \ L) Q) := st L ls gap
    have h := Deletion.cut Q ls (show S \ L = _ from rfl)
    have split : Split S L (S \ L) Q (boundary L (S \ L) Q) :=
      ⟨ls,rfl,rfl,show rk (boundary L (S \ L) Q) = 3 by omega,no,gap⟩
    have back := cut.maximal _ _ _ split Set.subset_union_left
    apply proper.not_ge
    refine mono (sup_le sub (Submodule.span_le.mpr ?_))
    intro y hy
    by_contra out
    have hx := back (.inr ⟨hy,out⟩)
    rw [cut.rest] at hy
    exact hy.2 hx
  rw [full] at a
  omega

end Maximal

theorem fiveStrong : FiveStrong := by
  intro K _ _ _ S X Y Q B w d floor st cut hw nw choice U sub gap
  by_contra! low
  let V := (Y ∪ five B w d) \ U
  let P := lin U
  let R := whole V Q
  have total : whole (Y ∪ five B w d) Q = whole Y Q := by
    refine le_antisymm (sup_le le_sup_left (Submodule.span_le.mpr ?_))
      (sup_le_sup le_rfl (Submodule.span_mono Set.subset_union_left))
    rintro x (hx | hx)
    · exact Near.member hx
    exact (show B ≤ whole Y Q from cut.meet.le.trans inf_le_right) hx.1
  have qr : Q ≤ R := le_sup_left
  have rle : R ≤ whole Y Q :=
    (show R ≤ whole (Y ∪ five B w d) Q from
      sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset)).trans total.le
  have proper : rk R < rk (whole Y Q) := by
    by_contra! ge
    exact gap ((Submodule.eq_of_le_of_finrank_le rle ge).trans total.symm)
  have cover (x) (hx : x ∈ Y ∪ five B w d) : x ∈ P ∨ x ∈ R := by
    by_cases hit : x ∈ U
    · exact .inl (Submodule.subset_span hit)
    exact .inr (Near.member (show x ∈ V from ⟨hx,hit⟩))
  have cy (x) (hx : x ∈ Y) := cover x (.inl hx)
  have small : rk P + rk R ≤ rk (whole Y Q) + 2 := by
    have h := Deletion.cut Q sub (show V = _ from rfl)
    rw [total] at h
    change rk (boundary U V Q) < 3 at low
    change rk (lin U) + rk (whole V Q) ≤ _
    omega
  have bounds := Maximal.restore_left st cut qr cy small proper
  have high := floor.trans (Maximal.mono qr)
  have pn : P ⊓ B ≠ B := by
    intro eq
    rw [eq, show rk B = 3 from cut.rank] at bounds
    omega
  have rn := Maximal.restore_right st cut qr cy small proper
  have fiveCover : five B w d ⊆ (↑(P ⊓ B) : Set K) ∪ (↑(R ⊓ B) : Set K) := by
    intro x hx
    exact (cover x (.inr hx)).imp (fun h ↦ ⟨h,hx.1⟩) (fun h ↦ ⟨h,hx.1⟩)
  obtain ⟨pr,rr,_,wr,_,dr⟩ := splitFive B w d cut.rank hw nw
    choice.1 choice.2.1 choice.2.2.1 _ _ inf_le_right inf_le_right pn rn fiveCover
  have rlow := bounds pr.ge
  have eq : Q = R := Submodule.eq_of_le_of_finrank_le qr (show rk R ≤ rk Q by omega)
  have bq := choice.2.2.2.2 (R ⊓ B) inf_le_right rr wr dr (inf_le_left.trans eq.ge)
  exact rn (inf_eq_right.mpr (bq.trans qr))

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # At least two used nonterminals on a side of rank at least five -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem count_roots (N W : Type) [Fintype N] [Fintype W] :
    (roots N W).ncard = Fintype.card N := by
  rw [roots,← Set.image_univ,Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_univ,Nat.card_eq_fintype_card]

theorem freeRank :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {N W : Type} [Fintype N] [Fintype W] (X : Set K) (B : Submodule (ZMod 2) K)
      (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits (N ⊕ W)),
      Interface X B v → Sketch X B v h → 5 ≤ rk (lin X) →
        2 ≤ (free X h).ncard := by
  intro K _ _ _ N W _ _ X B v h int d lower
  have sub : lin X ≤ whole X B := le_sup_right
  have inj : Injective (h.domRestrict (lin X)) :=
    fun x y eq ↦ Subtype.ext (d.inj (sub x.property) (sub y.property) eq)
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at dim
  have big : 5 ≤ finrank (ZMod 2) ((lin X).map h) := by rw [dim]; exact lower
  have incl : Pair.Supported ((lin X).map h) (free X h ∪ roots N W) := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    by_cases mem : i ∈ roots N W
    · exact .inr mem
    exact .inl ⟨support_lin hx hi,mem⟩
  have upper := incl.finrank_even_le (by
    rintro _ ⟨x,hx,rfl⟩
    have hz : parity Set.univ (h x) = 0 := LinearMap.mem_ker.mp (d.parity int.pub (sub hx))
    simpa [parity] using hz)
  have bound := Set.ncard_union_le (free X h) (roots N W)
  rw [count_roots,int.card] at bound
  rw [Nat.card_coe_set_eq] at upper
  have := big.trans upper
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Separating two pairs would contradict the four-neighbor condition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem unblocked :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {N W : Type} [Fintype N] [Fintype W] (X : Set K) (B : Submodule (ZMod 2) K)
      (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits (N ⊕ W)),
      Interface X B v → Sketch X B v h → 5 ≤ rk (lin X) →
      ∀ D ⊆ roots N W, D.ncard = 2 → ¬ Blocked X h D (roots N W \ D) := by
  intro K _ _ _ N W _ _ X B v h int d large D sub size block
  obtain ⟨A,freeA,ne,less⟩ := block
  let T := roots N W
  let Z := gate X h A
  have few : Z.ncard ≤ 1 := by
    have le : (D ∩ (A ∪ Z)).ncard ≤ D.ncard := Set.ncard_le_ncard Set.inter_subset_left
    exact Nat.le_of_lt_succ (less.trans_le (le.trans_eq size))
  have bound := neighbors X B v h d int.strong
  have rootsA : A ⊆ T := by
    by_contra fail
    obtain ⟨u,hu,no⟩ := Set.not_subset.mp fail
    have incl : A \ T ⊆ free X h := fun _ hx ↦ ⟨(freeA hx.1).1,hx.2⟩
    have low := bound _ incl ⟨u,hu,no⟩
    have cover : gate X h (A \ T) ⊆ D ∪ Z := by
      rintro i ⟨⟨x,⟨hx,j,hj,hit⟩,hi⟩,out⟩
      by_cases mem : i ∈ A
      · have term : i ∈ T := by_contra fun n ↦ out ⟨mem,n⟩
        exact .inl (by_contra fun miss ↦ (freeA mem).2 ⟨term,miss⟩)
      exact .inr ⟨⟨x,⟨hx,j,hj.1,hit⟩,hi⟩,mem⟩
    have high := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le ..)
    omega
  let L := free X h \ Z
  have hn : L.Nonempty := by
    suffices ¬ free X h ⊆ Z by
      obtain ⟨u,hu,miss⟩ := Set.not_subset.mp this
      exact ⟨u,hu,miss⟩
    intro inc
    have le := (freeRank X B v h int d large).trans ((Set.ncard_le_ncard inc).trans few)
    omega
  have low := bound _ Set.sdiff_subset hn
  have mark : (D ∩ (A ∪ Z)).ncard ≤ A.ncard + (Z ∩ T).ncard := by
    refine (Set.ncard_le_ncard ?_).trans (Set.ncard_union_le A (Z ∩ T))
    exact fun _ hit ↦ hit.2.imp_right fun hz ↦ ⟨hz,sub hit.1⟩
  have cover : gate X h L ⊆ (T \ A) ∪ (Z \ T) := by
    rintro i ⟨⟨x,⟨hx,j,hj,hit⟩,hi⟩,out⟩
    by_cases root : i ∈ T
    · refine .inl ⟨root,fun ha ↦ hj.2 ⟨⟨x,⟨hx,i,ha,hi⟩,hit⟩,?_⟩⟩
      exact fun mem ↦ hj.1.2 (rootsA mem)
    exact .inr ⟨by_contra (fun miss ↦ out ⟨⟨⟨x,hx,hi⟩,root⟩,miss⟩),root⟩
  have high := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le ..)
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard Z T
  have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard T A
  rw [Set.inter_eq_self_of_subset_right rootsA] at total
  have count : T.ncard = 4 := (count_roots N W).trans int.card
  change Z.ncard < (D ∩ (A ∪ Z)).ncard at less
  change 4 ≤ (gate X h L).ncard at low
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # A linear space of pair words uses at most three vertices

Fix a nonzero pair with ends a and b. A word vanishing at both ends
must vanish everywhere, since adding it to the pair still has weight
at most two. Thus the words vanishing at a have at most one nonzero
member, and this member uses b.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function
open scoped Classical

variable {V : Type} [Fintype V]

omit [Fintype V] in
private theorem small {z : Bits V} (h : Simple z) : (support z).ncard ≤ 2 := by
  rcases h with rfl|⟨a,b,rfl⟩
  · simp
  by_cases ne : a = b
  · simp [ne,self_pair]
  rw [support_pair ne,Set.ncard_pair ne]

theorem simple_support (U : Space V) (h : ∀ x ∈ U, Simple x) :
    ∃ W : Set V, Nat.card W ≤ 3 ∧ ∀ x ∈ U, support x ⊆ W := by
  by_cases bot : U = ⊥
  · exact ⟨∅,by simp,by simp [bot]⟩
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  obtain ⟨a,b,rfl⟩ := (h x hx).resolve_left nz
  have ne : a ≠ b := by rintro rfl; exact nz (self_pair _)
  have kill (z : Bits V) (hz : z ∈ U) (ha : z a = 0) (hb : z b = 0) : z = 0 := by
    have sub : support (pair a b) ⊆ support (z + pair a b) := by
      rw [support_pair ne]
      rintro i (rfl|rfl)
      · simp [mem_support,ha,pair,ne]
      · simp [mem_support,hb,pair,ne.symm]
    have le := small (h _ (U.add_mem hz hx))
    have eq : support (pair a b) = support (z + pair a b) :=
      Set.eq_of_subset_of_ncard_le sub (by rwa [support_pair ne,Set.ncard_pair ne])
    exact add_right_cancel ((bits_equal eq).symm.trans (zero_add _).symm)
  have aux : ∃ W : Set V, W.ncard ≤ 2 ∧ b ∈ W ∧
      ∀ z ∈ U, z a = 0 → support z ⊆ W := by
    by_cases ex : ∃ y ∈ U, y a = 0 ∧ y b ≠ 0
    · obtain ⟨y,hy,ya,yb⟩ := ex
      refine ⟨support y,small (h _ hy),yb,?_⟩
      intro z hz za
      by_cases zb : z b = 0
      · simp [kill z hz za zb]
      have eq : z = y := sub_eq_zero.mp (kill _ (U.sub_mem hz hy)
        (by simp [za,ya]) (by simp [nz_one zb,nz_one yb]))
      rw [eq]
    refine ⟨{b},by simp,Set.mem_singleton _,?_⟩
    intro z hz za
    have zb := not_ne_iff.mp fun nz ↦ ex ⟨z,hz,za,nz⟩
    simp [kill z hz za zb]
  obtain ⟨W,bound,bw,sub⟩ := aux
  refine ⟨insert a W,?_,?_⟩
  · rw [Nat.card_coe_set_eq]
    exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right bound 1)
  intro z hz
  have supported := sub _ (U.sub_mem hz (U.smul_mem (z a) hx))
    (by simp [pair,ne])
  intro i hi
  by_contra miss
  have ia : i ≠ a := fun e ↦ miss (.inl e)
  have ib : i ≠ b := fun e ↦ miss (.inr (e.symm ▸ bw))
  apply miss
  apply Or.inr
  apply supported
  simpa [mem_support,pair,ia,ib] using hi

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Descending the marker representation to the original labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function
open scoped Classical

private theorem factor {A E N : Type}
    (r : Bits A →ₗ[ZMod 2] Bits E) (h : Bits A →ₗ[ZMod 2] Bits N)
    (kill : ∀ x, r x = 0 → h x = 0) :
    ∃ u : Bits E →ₗ[ZMod 2] Bits N, ∀ x, u (r x) = h x := by
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  refine ⟨h.comp q,fun x ↦ ?_⟩
  have eq : r (q (r x)) = r x := by
    rw [show q (r x) = p (r.rangeRestrict x) from DFunLike.congr_fun hq (r.rangeRestrict x)]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict x))
  have zero := kill (q (r x) - x) (by rw [map_sub,eq,sub_self])
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

private theorem simple_even {N : Type} [Fintype N] {x : Bits N} (h : Simple x) :
    parity Set.univ x = 0 := by
  rcases h with rfl|⟨a,b,rfl⟩
  · exact map_zero _
  exact parity_pair_zero.mpr (by simp)

theorem markerCells :
    open Finset Matrix Module Binary Clique Block in
    ∀ {E C J M R : Type} [Fintype E] [Fintype C] [Fintype J] [Fintype M] [Fintype R]
      (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R) (X : Space E) (c : E → J)
      (f : Bits E →ₗ[ZMod 2] Bits M), Stage A p g X c →
      ∀ {V : Type} [Fintype V] (h : Bits (Marker X c) →ₗ[ZMod 2] Bits (M ⊕ V)),
      Renders (A.comap (load X c)) (f.comp (load X c)) h →
      (∀ e, Simple (h (Pi.single e 1))) →
      ∃ u : Bits E →ₗ[ZMod 2] Bits (M ⊕ V),
        (∀ x z, x ∈ X ∧ u x = terminal M V z ↔ x ∈ A ∧ f x = z) ∧ Pair.Cells X c u := by
  intro E C J M R _ _ _ _ _ A p g X c f stage V _ h renders simple
  have zero (w) : h w = 0 ↔ load X c w ∈ A ∧ f (load X c w) = 0 := by
    simpa only [map_zero,Submodule.mem_comap,LinearMap.comp_apply] using renders w 0
  obtain ⟨u,hu⟩ := factor (load X c) h fun w hw ↦ (zero w).mpr (by simp [hw])
  have piece_simple (j) (x) (hx : x ∈ piece X c j) : Simple (u x) := by
    let a : Marker X c := ⟨j,x,hx⟩
    have eq : load X c (Pi.single a 1) = x := load_single X c a
    rw [← eq,hu]
    exact simple a
  refine ⟨u,?_,stage.split,?_,?_⟩
  · intro x z
    have eq (hx : x ∈ X) : u x = terminal M V z ↔ x ∈ A ∧ f x = z := by
      rw [← load_range stage.split] at hx
      obtain ⟨w,rfl⟩ := hx
      rw [hu,renders]
      rfl
    exact ⟨fun a ↦ (eq a.1).mp a.2,fun a ↦
      ⟨stage.contains a.1,(eq (stage.contains a.1)).mpr a⟩⟩
  · intro x hx
    suffices parity Set.univ (u x) = 0 by simpa [parity] using this
    rw [← sum_pieces c x,map_sum,map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ simple_even (piece_simple j _ (mem_piece.mpr
      ⟨stage.split {j} x hx,Set.support_indicator_subset ..⟩))
  intro j
  have small : ∀ z ∈ (piece X c j).map u, Simple z := by
    rintro _ ⟨x,hx,rfl⟩
    exact piece_simple j x hx
  obtain ⟨W,bound,sub⟩ := simple_support _ small
  exact ⟨W,bound,fun x hx hs ↦ sub _ ⟨x,mem_piece.mpr ⟨hx,hs⟩,rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Sublist traces after adjoining five of the boundary edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def RestoreSix : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M N : Type} [Fintype M] [Fintype N] (S X Y : Set K) (Q B : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (v : K →ₗ[ZMod 2] Bits N) (w d : K),
    Public Q t → Traces S Q t → Split S X Y Q B → Interface X B v →
    special B v w → Choice X Q B w d → Strong (Y ∪ five B w d) Q →
    ∀ {V : Type} [Fintype V] (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch (Y ∪ five B w d) Q t h → ∀ x ∈ B, Simple (v x) → Simple (h x)

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Realizing individual vectors of a selected boundary span

A proper span through the exceptional point has at most four points. It
contains zero, the exceptional point, and at least two selected generators.
Those exhaust the plane, so the omitted point is outside it.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.FiveTraces

open Relations

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {N : Type} [Fintype N] {S X Y C : Set K} {Q B : Submodule (ZMod 2) K}
    {v : K →ₗ[ZMod 2] Bits N} {w d z : K}

theorem plane (dim : rk B = 3) (nw : w ≠ 0) (choice : Choice X Q B w d)
    (sub : C ⊆ five B w d) (proper : lin C ≠ B) (hw : w ∈ lin C) :
    Plane X B w (lin C) := by
  have le : lin C ≤ B := Submodule.span_le.mpr fun _ hx ↦ (sub hx).1
  have bound := Five.smaller dim le proper
  have ne : C.Nonempty := by
    by_contra no
    rw [Set.not_nonempty_iff_eq_empty.mp no,lin,Submodule.span_empty,Submodule.mem_bot] at hw
    exact nw hw
  obtain ⟨x,hx⟩ := ne
  have many : 2 ≤ C.ncard := by
    by_contra! low
    have only := Set.ncard_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ low)
    have inc : C ⊆ {x} := fun _ hy ↦ only hy hx
    exact (one_point (Submodule.span_mono inc hw)).elim nw (sub hx).2.2.1.symm
  let D := insert w (insert (0 : K) C)
  have size : 4 ≤ D.ncard := by
    have off : w ∉ insert 0 C := fun h ↦ (sub (h.resolve_left nw)).2.2.1 rfl
    unfold D
    rw [Set.ncard_insert_of_notMem off,
      Set.ncard_insert_of_notMem (show (0 : K) ∉ C from fun h ↦ (sub h).2.1 rfl)]
    omega
  have inc : D ⊆ (lin C : Set K) :=
    Set.insert_subset hw (Set.insert_subset (Submodule.zero_mem _) Submodule.subset_span)
  have top : (lin C : Set K).ncard ≤ 4 := by
    rw [Five.card]
    exact Nat.pow_le_pow_right (n := 2) (by decide) bound
  have all := Set.eq_of_subset_of_ncard_le inc (top.trans size)
  have rank : rk (lin C) = 2 := by
    have low := size.trans (Set.ncard_le_ncard inc)
    rw [Five.card] at low
    have rev : 2 ≤ rk (lin C) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp low
    exact le_antisymm bound rev
  apply choice.2.2.2.1 _ le rank hw
  intro hit
  have mem : d ∈ D := all.ge hit
  exact (sub ((mem.resolve_left choice.2.2.1).resolve_left choice.2.1)).2.2.2 rfl

theorem select (cut : Split S X Y Q B) (interface : Interface X B v)
    (sp : special B v w) (choice : Choice X Q B w d) (sub : C ⊆ five B w d)
    (hz : z ∈ lin C) : ∃ D ⊆ X, z ∈ lin D ⊓ B ∧ lin D ⊓ B ≤ lin C := by
  have le : lin C ≤ B := Submodule.span_le.mpr fun _ hx ↦ (sub hx).1
  by_cases eq : z = w
  · by_cases full : lin C = B
    · have incl : B ≤ lin X := cut.meet.le.trans inf_le_left
      rw [full]
      exact ⟨X,Set.Subset.rfl,⟨incl (le hz),le hz⟩,inf_le_right⟩
    obtain ⟨D,hd,realize⟩ := (plane cut.rank sp.2.1 choice sub full (eq ▸ hz)).2.2.2
    exact ⟨D,hd,realize.ge hz,realize.le⟩
  obtain ⟨D,hd,line⟩ := interface.lines z (le hz) ((sp.2.2.2 _ (le hz)).mpr eq)
  exact ⟨D,hd,line.ge (Submodule.mem_span_singleton_self z),
    line.le.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz))⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal.FiveTraces

/-! # Traces after adjoining five boundary edges

Each public word has a contribution from the selected boundary edges.
Realize that contribution using original columns whose entire boundary
lies in the selected span. The original trace then generates the word
by light vectors still in the new trace.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations

theorem fiveTraces :
    open Finset Matrix Module Binary Function Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M N : Type} [Fintype M] [Fintype N] (S X Y : Set K) (Q B : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (v : K →ₗ[ZMod 2] Bits N) (w d : K),
      Traces S Q t → Split S X Y Q B → Interface X B v →
      special B v w → Choice X Q B w d → Traces (Y ∪ five B w d) Q t := by
  intro K _ _ _ M N _ _ S X Y Q B t v w d tr cut interface sp choice R sub
  let A := R ∩ Y
  let C := R ∩ five B w d
  have split : R = A ∪ C := by
    exact Set.Subset.antisymm (fun _ h ↦ (sub h).elim (fun k ↦ .inl ⟨h,k⟩)
      (fun k ↦ .inr ⟨h,k⟩)) (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have small : lin A ≤ whole Y Q := (Submodule.span_mono Set.inter_subset_right).trans le_sup_right
  have ys : Y ⊆ S := cut.rest ▸ Set.sdiff_subset
  rw [split,lin,Submodule.span_union]
  rintro _ ⟨x,⟨hx,hq⟩,rfl⟩
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨D,hd,hit,le⟩ := FiveTraces.select cut interface sp choice
    (show C ⊆ five B w d from Set.inter_subset_right) hz
  have gen := tr (A ∪ D) (Set.union_subset (Set.inter_subset_right.trans ys) (hd.trans cut.sub))
  have span : lin (A ∪ D) = lin A ⊔ lin D := Submodule.span_union _ _
  have meet : lin D ⊓ whole Y Q = lin D ⊓ B := by
    rw [cut.meet,boundary,← inf_assoc,inf_eq_left.mpr (Submodule.span_mono hd)]
  have incl : lin (A ∪ D) ⊓ Q ≤ (lin A ⊔ lin C) ⊓ Q := by
    rw [span,RimTrace.trim small (show Q ≤ whole Y Q from le_sup_left),meet]
    exact inf_le_inf_right _ (sup_le_sup_left le _)
  have mem : u+z ∈ lin (A ∪ D) ⊓ Q := by
    rw [span]
    exact ⟨Submodule.mem_sup.mpr ⟨u,hu,z,hit.1,rfl⟩,hq⟩
  apply Submodule.span_mono _ (gen (show t (u+z) ∈ (lin (A ∪ D) ⊓ Q).map t from ⟨_,mem,rfl⟩))
  exact fun _ hy ↦ ⟨Submodule.map_mono incl hy.1,hy.2⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The four ends of a missing boundary edge

If the omitted word is not simple, each decomposition into two visible
edges must have disjoint ends. The visible edges in these decompositions
span the boundary, so the same four ends support every boundary word.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Restoring

open Relations Function

private theorem ends {M : Type} [Fintype M] {x y : Bits M}
    (sx : Simple x) (sy : Simple y) (bad : ¬ Simple (x+y)) :
    wt (x+y) = 4 ∧ support x ⊆ support (x+y) := by
  have dis : Disjoint (support x) (support y) := by
    apply Set.disjoint_left.mpr
    intro i hx hy
    obtain ⟨a,ha⟩ := Star.end_at sx hx
    obtain ⟨b,hb⟩ := Star.end_at sy hy
    exact bad (.inr ⟨a,b,by rw [ha,hb,show pair b i = pair i b from add_comm ..,pair_chain]⟩)
  have union : support (x+y) = support x ∪ support y := by
    ext i
    by_cases zero : x i = 0
    · simp [mem_support,zero]
    have off : y i = 0 := not_ne_iff.mp (Set.disjoint_left.mp dis
      (show i ∈ support x from zero))
    simp [mem_support,off]
  have nx : x ≠ 0 := by rintro rfl; exact bad (by rwa [zero_add])
  have ny : y ≠ 0 := by rintro rfl; exact bad (by rwa [add_zero])
  rw [wt,union,Set.ncard_union_eq dis]
  exact ⟨congrArg₂ (· + ·) (sx.two nx) (sy.two ny),Set.subset_union_left⟩

theorem support_bound {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {V : Type} [Fintype V] {B : Submodule (ZMod 2) K} {w d : K}
    {h : K →ₗ[ZMod 2] Bits V}
    (span : lin {x ∈ five B w d | x+d ∈ five B w d} = B)
    (hd : d ∈ B) (simple : ∀ x ∈ five B w d, Simple (h x)) (bad : ¬ Simple (h d)) :
    wt (h d) = 4 ∧ ∀ x ∈ B, support (h x) ⊆ support (h d) := by
  let F := {x ∈ five B w d | x+d ∈ five B w d}
  have eq : lin F = B := span
  have bound (x) (hx : x ∈ F) : wt (h d) = 4 ∧ support (h x) ⊆ support (h d) := by
    have sum : h x + h (x+d) = h d := by rw [← map_add,← add_assoc,twice,zero_add]
    exact sum ▸ ends (simple x hx.1) (simple _ hx.2) (sum.symm ▸ bad)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show h d ≠ 0 from fun z ↦ bad (.inl z))
  obtain ⟨r,hr,_⟩ := support_lin (f := h) (eq.ge hd) (show i ∈ support (h d) from hi)
  refine ⟨(bound r hr).1,?_⟩
  intro x hx i hit
  obtain ⟨a,ha,mem⟩ := support_lin (f := h) (eq.ge hx) hit
  exact (bound a ha).2 mem

end GroupOptimization.DeltaModularIP.Shared.Terminal.Restoring

/-! # Recovering the sixth edge of a boundary clique

A nonsimple reading would yield a rooted assignment with at least three
odd roots. No added column could be internal to that assignment. The
remaining internal columns lie in the original list, where the omitted
edge can be realized as a line, contradicting the assignment obstruction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations

theorem restoreSix : RestoreSix := by
  intro K _ _ _ M N _ _ S X Y Q B t v w d pub tr cut interface sp choice strong
    V _ h sk x hx simple
  by_cases zero : x = 0
  · exact .inl (by rw [zero,map_zero])
  have nw := (sp.2.2.2 x hx).mp simple
  by_cases eq : x = d
  · subst x
    by_contra bad
    let T := Y ∪ five B w d
    have inside : B ≤ whole Y Q := cut.meet.le.trans inf_le_right
    have hd : d ∈ whole T Q :=
      (show whole Y Q ≤ whole T Q from
        sup_le_sup le_rfl (Submodule.span_mono Set.subset_union_left)) (inside hx)
    have span := fourOfFive B w d cut.rank sp.1 sp.2.1 hx zero nw
    obtain ⟨four,bound⟩ := Restoring.support_bound span hx
      (fun y hy ↦ sk.edges y (.inr hy)) bad
    obtain ⟨g,root,many⟩ := parityMove T Q t h sk strong d hd (by omega)
    have inner : Inner T h d g := ⟨root.restrictTo sk hd,many⟩
    have miss := avoidFour T Q t h sk d hd four g inner
    have sub : internal T h g ⊆ Y := by
      intro y hy
      rcases hy.1 with old|added
      · exact old
      have nz : h y ≠ 0 := fun eq ↦ added.2.1 (sk.inj
        (Submodule.mem_sup_right (Submodule.subset_span hy.1))
        (Submodule.zero_mem (whole T Q)) (eq.trans (map_zero _).symm))
      exact (miss y hy nz (bound y added.1)).elim
    have line : IsLine S (whole Y Q) d := by
      obtain ⟨D,ds,read⟩ := interface.lines d hx simple
      refine ⟨D,ds.trans cut.sub,?_⟩
      rw [cut.meet,boundary,← inf_assoc,inf_eq_left.mpr (Submodule.span_mono ds)] at read
      exact read
    have ys : Y ⊆ S := cut.rest ▸ Set.sdiff_subset
    exact obstruct T Q t h sk pub d hd g inner
      (traceLine S _ Q (whole Y Q) t d tr (sub.trans ys)
        ((Submodule.span_mono sub).trans le_sup_right) le_sup_left line)
  exact sk.edges x (.inr ⟨hx,zero,nw,eq⟩)

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Restoring a maximal large separation via two smaller drawings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def TwoSides : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
    5 ≤ rk (lin X) → DrawThrough (rk (whole S Q) - 1) →
    ∃ (N : Type) (_ : Fintype N) (v : K →ₗ[ZMod 2] Bits N) (w d : K),
      Interface X B v ∧ special B v w ∧ Choice X Q B w d ∧ Drawing X B v ∧
      Traces (Y ∪ five B w d) Q t ∧ rk (whole (Y ∪ five B w d) Q) < rk (whole S Q)

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Matching sources to neighbors outside the prescribed starts

Since each source is its own neighbor, the closed neighborhood contains
the source set. If no set separates, the number of further neighbors pays
for all prescribed starts removed from the closed neighborhood.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset
open scoped Classical

theorem matchAll :
    open Matrix Module Binary Function Clique Relations Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V), (∀ X ⊆ U, X.ncard ≤ (hood N X).ncard) →
      ∃ p, Choices U N p := by
  intro V _ U N lower
  let F := fun u : U ↦ (N u.val).toFinset
  have hall (S : Finset U) : S.card ≤ (S.biUnion F).card := by
    let X := Subtype.val '' (S : Set U)
    have sub : X ⊆ U := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    have incl : hood N X ⊆ (S.biUnion F : Set V) := by
      rintro y ⟨_,⟨x,hx,rfl⟩,hit⟩
      exact mem_biUnion.mpr ⟨x,hx,Set.mem_toFinset.mpr hit⟩
    have bound := (lower X sub).trans (Set.ncard_le_ncard incl)
    unfold X at bound
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_coe_finset,Set.ncard_coe_finset] at bound
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp hall
  let p (x : V) := if h : x ∈ U then f ⟨x,h⟩ else x
  have val (x) (hx : x ∈ U) : p x = f ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨p,?_,fun x hx ↦ by rw [val _ hx]; exact Set.mem_toFinset.mp (hit ⟨x,hx⟩)⟩
  intro x hx y hy eq
  rw [val _ hx,val _ hy] at eq
  exact congrArg Subtype.val (inj eq)

theorem linkOrSeparate :
    open Matrix Module Binary Function Clique Relations Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T D : Set V),
      Disjoint U T → D ⊆ U ∪ T → (∀ u ∈ U, u ∈ N u) → (∀ u ∈ U, N u ⊆ U ∪ T) →
      Separate U D N ∨
      ∃ g : V → V, (∀ x ∈ T, g x = x) ∧ (∀ x ∈ D, g x ∈ T) ∧ Set.InjOn g D ∧
        ∀ x ∈ D, pair x (g x) ∈ Bonds U N g := by
  intro V _ U N T D apart sub loop target
  by_cases sep : Separate U D N
  · exact .inl sep
  let L := fun x ↦ N x \ D
  have hall (X) (xs : X ⊆ U) : X.ncard ≤ (hood L X).ncard := by
    rcases X.eq_empty_or_nonempty with rfl|ne
    · simp
    have incl : X ⊆ hood N X := fun x hx ↦ ⟨x,hx,loop x (xs hx)⟩
    have size : (hood N X \ X).ncard + X.ncard = (hood N X).ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_left,Set.sdiff_union_of_subset incl]
    have low : (D ∩ (X ∪ hood N X)).ncard ≤ (hood N X \ X).ncard :=
      le_of_not_gt fun lt ↦ sep ⟨X,xs,ne,lt⟩
    have cover : hood N X ⊆ hood L X ∪ (D ∩ (X ∪ hood N X)) := by
      intro y hy
      by_cases hyD : y ∈ D
      · exact .inr ⟨hyD,.inr hy⟩
      obtain ⟨x,hx,hit⟩ := hy
      exact .inl ⟨x,hx,hit,hyD⟩
    have high := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    omega
  obtain ⟨p,inj,hit⟩ := matchAll U L hall
  exact .inr (follow U N T D p apart sub ⟨inj,fun x hx ↦ (hit x hx).1⟩
    (fun x hx ↦ ⟨target x hx (hit x hx).1,(hit x hx).2⟩))

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Disjoint terminal paths and the four-bit case -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

theorem pathsOrBlock :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {V : Type} [Fintype V] (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (D T : Set V),
      (∀ x ∈ S, Simple (f x)) → D ⊆ covered S f ∪ T →
      Blocked S f D T ∨ ∃ g, Sends S f D T g ∧ Set.InjOn g D :=
  Connections.paths_of_link linkOrSeparate

theorem fourPaths :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → ∀ x ∈ whole S Q, wt (h x) = 4 →
      Blocked S h (support (h x)) (roots M V) ∨ ∃ g, Inner S h x g := Connections.four_of_paths pathsOrBlock

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Linking the four ends is impossible without the last edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}
variable [Fintype K]

theorem Fan.active (fan : Fan S Q H e p) (d : Sketch (drop S e p) Q t h)
    (hx : x ∈ outside S H \ {e}) : h (p x) ≠ 0 := by
  intro zero
  have eq : p x = 0 := d.inj (Near.member (fan.in_drop hx))
    (Submodule.zero_mem (whole (drop S e p) Q)) (zero.trans (map_zero _).symm)
  rw [fan.pivot.shifts x hx.1] at eq
  exact hx.2 ((eq_neg_of_add_eq_zero_left eq).trans (minus_eq _))

theorem blockCross :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
      (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
      (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Public Q t → Traces S Q t → Fan S Q H e p → Sketch (drop S e p) Q t h →
      ∀ a b c, Crossing S H e h a b c →
        Blocked (window S H p a b) h (support (h (a+b))) (roots M V) := by
  intro K _ _ _ M V _ _ S Q H e p t h pub tr fan d a b c cross
  let W := window S H p a b
  have sketch : Sketch W Q t h := d.restrict (fan.window_sub cross)
  have hx : a+b ∈ whole W Q := Submodule.mem_sup_right (fan.only_window cross)
  rcases fourPaths W Q t h sketch _ hx cross.four with bad|⟨g,inner⟩
  · exact bad
  have miss := avoidFour W Q t h sketch _ hx cross.four g inner
  have ends := fan.supports cross d
  have sub : internal W h g ⊆ S ∩ (H : Set K) := by
    intro y hy
    rcases hy.1 with stay|eq|eq
    · exact stay
    · subst y
      exact (miss _ hy (fan.active d cross.on.1) (by rw [ends]; exact Set.subset_union_left)).elim
    change y = p b at eq
    subst y
    exact (miss _ hy (fan.active d cross.on.2.1) (by rw [ends]; exact Set.subset_union_right)).elim
  have line : IsLine S H (a+b) := by
    obtain ⟨ha,hb,_⟩ := cross.on
    exact ⟨{a} ∪ {b},Set.union_subset (Set.singleton_subset_iff.mpr ha.1.1)
      (Set.singleton_subset_iff.mpr hb.1.1),
      RimTrace.two ha.1.2 hb.1.2 (fan.pivot.toHyper.cross hb.1 ha.1)⟩
  exact (obstruct W Q t h sketch pub _ hx g inner
    (traceLine S _ Q H t _ tr (sub.trans Set.inter_subset_left)
      (Submodule.span_le.mpr (sub.trans Set.inter_subset_right)) fan.pivot.public_le line)).elim

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Enclosing the four spokes and the columns meeting a blocked set -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Function

theorem enclose :
    open Finset Matrix Module Binary Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
      (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
      (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Fan S Q H e p → Sketch (drop S e p) Q t h →
      ∀ a b c, Crossing S H e h a b c →
      ∀ U Z, Corner S H p h a b c U Z →
        ∃ X, Encloses S H p h X U Z c := by
  intro K _ _ _ M V _ _ S Q H e p t h fan sk a b c cross U Z corner
  let X := outside S H ∪ incident (S ∩ (H : Set K)) h U
  have ends := corner.ends
  rw [fan.supports cross sk] at ends
  refine ⟨X,Set.union_subset Set.sdiff_subset (fun _ hx ↦ hx.1.1),
    Set.subset_union_left,.inl cross.on.2.2.1,corner.small,?_,corner.extra,?_,?_⟩
  · rintro x (hx|⟨mem,hit⟩) ne
    · by_cases eq : x = e
      · rw [eq,fan.pivot.zero,map_zero]
        exact fun _ hv ↦ (hv rfl).elim
      have only : x ∈ outside S H \ {e} := ⟨hx,eq⟩
      rw [cross.triple] at only
      rcases only with rfl|rfl|rfl
      · exact Set.subset_union_left.trans ends
      · exact Set.subset_union_right.trans ends
      exact (ne rfl).elim
    rw [fan.pivot.fixes _ mem.2]
    intro v hv
    by_cases inside : v ∈ U
    · exact .inl inside
    exact .inr (corner.gate_le ⟨⟨x,⟨.inl mem,hit⟩,hv⟩,inside⟩)
  · obtain ⟨v,hv⟩ := corner.some
    obtain ⟨x,mem,hit⟩ := corner.used hv
    rcases mem with mem|rfl|rfl
    · exact ⟨x,.inr ⟨mem,v,hv,hit⟩,v,hv,by rwa [fan.pivot.fixes _ mem.2]⟩
    · exact ⟨a,.inl cross.on.1.1,v,hv,hit⟩
    exact ⟨b,.inl cross.on.2.1.1,v,hv,hit⟩
  intro x hx
  have inside : x ∈ H := by_contra fun out ↦ hx.2 (.inl ⟨hx.1,out⟩)
  exact Set.disjoint_left.mpr fun v hit hv ↦ hx.2 (.inr ⟨⟨hx.1,inside⟩,v,hv,hit⟩)

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The terminal bit supported on a single remaining spoke -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

theorem Public.active [Fintype M] (pub : Public Q t) (m : M) :
    ∃ y ∈ Q, t y m ≠ 0 := by
  obtain ⟨n,ne⟩ : ∃ n : M, n ≠ m := by
    by_contra! unique
    have sub : (Set.univ : Set M) ⊆ {m} := fun x _ ↦ unique x
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Set.ncard_singleton] at le
    exact (by decide : ¬ 4 ≤ (1 : ℕ)) (pub.large.trans le)
  have hit : pair n m ∈ Q.map t := by
    rw [pub.full]
    exact Simple.mem_even (.inr ⟨n,m,rfl⟩)
  obtain ⟨y,hy,eq⟩ := hit
  exact ⟨y,hy,by rw [eq]; exact mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩

theorem Public.free_terminal [Fintype M] [Fintype V] (pub : Public Q t)
    (Z : Set (M ⊕ V)) (size : Z.ncard ≤ 3) : ∃ m, Sum.inl m ∉ Z := by
  by_contra! all
  have sub : Sum.inl '' (Set.univ : Set M) ⊆ Z := by
    rintro _ ⟨i,_,rfl⟩; exact all i
  have low := (Set.ncard_le_ncard sub).trans size
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,Set.ncard_univ,
    Nat.card_eq_fintype_card] at low
  exact (by decide : ¬ 4 ≤ (3 : ℕ)) (pub.large.trans low)

theorem from_group [Fintype K] [Fintype M] [Fintype V]
    {U Z : Set (M ⊕ V)} (pub : Public Q t) (clean : Disjoint S (Q : Set K))
    (fan : Fan S Q H e p) (d : Sketch (drop S e p) Q t h)
    (gr : Encloses S H p h X U Z c) (apart : Disjoint U (roots M V))
    (full : lin X = whole S Q) (dim : rk (whole (S \ X) Q) = 3) :
    ∃ m χ, Tip S Q t c m χ := by
  have bottom : whole (S \ X) Q = Q :=
    (Submodule.eq_of_le_of_finrank_le (show Q ≤ whole (S \ X) Q from le_sup_left)
      (dim.trans_le pub.lower)).symm
  have all : S ⊆ X := by
    intro x hx
    by_contra miss
    have hit : x ∈ whole (S \ X) Q := Near.member ⟨hx,miss⟩
    rw [bottom] at hit
    exact Set.disjoint_left.mp clean hx hit
  obtain ⟨m,avoid⟩ := pub.free_terminal Z gr.size
  let χ := (LinearMap.proj (Sum.inl m) : Bits (M ⊕ V) →ₗ[ZMod 2] ZMod 2).comp (h.comp p)
  have reads (x) (hx : x ∈ Q) : χ x = t x m := by
    change h (p x) (.inl m) = _
    rw [fan.pivot.fixes _ (fan.pivot.public_le hx),d.acts x hx]
    rfl
  have kills : ∀ x ∈ S \ {c}, χ x = 0 := by
    intro x hx
    by_contra nz
    have hit := gr.ends x (all hx.1) hx.2 (show Sum.inl m ∈ support (h (p x)) from nz)
    exact Set.disjoint_left.mp apart (hit.resolve_right avoid) ⟨m,rfl⟩
  have hc := gr.sub gr.last
  refine ⟨m,χ,⟨hc,Set.disjoint_left.mp clean hc⟩,reads,nz_one ?_,kills⟩
  intro zero
  have sub : lin X ≤ LinearMap.ker χ := by
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.mem_ker.mpr
    by_cases eq : x = c
    · rwa [eq]
    exact kills x ⟨gr.sub hx,eq⟩
  obtain ⟨y,hy,hit⟩ := pub.active m
  rw [full] at sub
  exact hit ((reads y hy).symm.trans (LinearMap.mem_ker.mp (sub (Submodule.mem_sup_left hy))))

end GroupOptimization.DeltaModularIP.Shared.Terminal

end
