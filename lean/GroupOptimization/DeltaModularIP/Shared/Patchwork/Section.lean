import GroupOptimization.DeltaModularIP.Shared.Patchwork.Row
import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableRecovery
import GroupOptimization.DeltaModularIP.Shared.Subdivision.PathSum

/-! # Grounding the complement of a horizontal row of squares -/

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Relations Subdivision Tracks Wall Perimeter PortCut

variable {r : ℕ} {o : Site r}

/-- A clear strip of four columns reaches the ground through the first row. -/
private theorem clearStrip (size : 10 ≤ r) (ground : remote o)
    (w : Bits (Site r)) (zero : w o = 0) (S : Set (Site r))
    (step : ∀ e, lo r e ∈ S → w (lo r e) = w (hi r e))
    (bottom : ∀ Q : Site r, row Q = 1 → Q ∈ S)
    (l : ℕ) (hl : 1 ≤ l) (ul : l+3 ≤ 2*r)
    (clear : ∀ Q : Site r, l ≤ col Q → col Q ≤ l+3 → Q ∈ S)
    (P : Site r) (left : l ≤ col P) (right : col P ≤ l+3) :
    w P = 0 := by
  have valid : Point r (l+1) 1 := by unfold Point; omega
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ valid
  have rowOne := wallLine r Q o S w (qy.trans ground.2.1.symm)
    (fun T ht _ _ ↦ bottom T (ht.trans qy)) (fun e he _ ↦ step e he)
  obtain ⟨_,_,ly,uy,_⟩ := (wallPoints r).1 P
  have strip := rectTied r l (l+3) 1 r hl le_rfl ul le_rfl (by omega) le_rfl w
    (fun e he _ ↦ step e (clear _ he.1 he.2.1))
    P ⟨left,right,ly,uy⟩ Q ⟨by omega,by omega,qy.ge,by omega⟩
  exact strip.trans (rowOne.trans zero)

private theorem exteriorSites {I : Type} {x : I → ℕ} {k y n : ℕ}
    (size : 10 ≤ r) (ground : remote o) (place : ∀ i, room r (x i) y n)
    (w : Bits (Site r)) (zero : w o = 0)
    (step : ∀ e, (∀ i, lo r e ∉ square r (x i) y n) → w (lo r e) = w (hi r e))
    (P : Site r) (outside : ∀ i, P ∉ hood r (x i) y n k) : w P = 0 := by
  let S := {Q : Site r | ∀ i, Q ∉ square r (x i) y n}
  have bottom (Q : Site r) (h : row Q = 1) : Q ∈ S := by
    intro i hit
    have := (place i).2.2.1
    have := hit.2.2.1
    omega
  have strip := clearStrip size ground w zero S step bottom
  obtain ⟨lx,ux,ly,uy,_⟩ := (wallPoints r).1 P
  by_cases level : y ≤ row P ∧ row P < y + n
  · let l := min (col P) (2*r-3)
    have low : 1 ≤ l := by unfold l; omega
    have high : l+3 ≤ 2*r := by unfold l; omega
    have left : l ≤ col P := min_le_left _ _
    have right : col P ≤ l+3 := by unfold l; omega
    refine strip l low high ?_ P left right
    intro Q lq uq i hit
    apply outside i
    simp only [square,hood,Set.mem_ofPred_eq] at hit ⊢
    omega
  have valid : Point r 2 (row P) := by
    unfold Point
    split_ifs <;> omega
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ valid
  have clear (T : Site r) (h : row T = row P) : T ∈ S := by
    intro i hit
    exact level (h ▸ hit.2.2)
  have line := wallLine r P Q S w qy.symm (fun T ht _ _ ↦ clear T ht)
    (fun e he _ ↦ step e he)
  refine line.trans (strip 1 le_rfl (by omega) ?_ Q (by omega) (by omega))
  intro T _ ht i hit
  have := (place i).1
  have := hit.1
  omega

private theorem interiorValue {D : Link r → ℕ} (u : Bits (Mark D)) (e : Link r)
    (step : ∀ j, diff (ZMod 2) (source (lo r) D) (target (hi r) D) u ⟨e,j⟩ = 0)
    (j : Fin (D e)) : u (.inr ⟨e,j⟩) = u (.inl (lo r e)) := by
  have equal (i : Fin (D e + 1)) :
      u (target (hi r) D ⟨e,i⟩) = u (source (lo r) D ⟨e,i⟩) :=
    sub_eq_zero.mp (step i)
  have follow (i : Fin (D e + 1)) :
      u (source (lo r) D ⟨e,i⟩) = u (.inl (lo r e)) := by
    induction i using Fin.induction with
    | zero => simp [source]
    | succ i ih =>
      have h := (equal i.castSucc).trans ih
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using h
  simpa only [source,Fin.cases_succ] using follow j.succ

theorem exterior :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open PotentialTable TableRegion in
    ∀ {I : Type} (r k y n : ℕ) (D : Link r → ℕ) (x : I → ℕ) (o : Site r),
      10 ≤ r → remote o → (∀ i, room r (x i) y n) →
      ∀ u : Bits (Mark D), u (.inl o) = 0 →
      (∀ e, e ∉ ⋃ i, pathsAt D (square r (x i) y n) →
        diff (ZMod 2) (source (lo r) D) (target (hi r) D) u e = 0) →
      ∀ v, v ∉ ⋃ i, owner D ⁻¹' hood r (x i) y n k → u v = 0 := by
  intro I r k y n D x o size ground place u zero flat v away
  have step (e : Link r) (out : ∀ i, lo r e ∉ square r (x i) y n) (j : Fin (D e + 1)) :
      diff (ZMod 2) (source (lo r) D) (target (hi r) D) u ⟨e,j⟩ = 0 := by
    apply flat
    intro hit
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp hit
    exact out i h
  have out (i : I) : owner D v ∉ hood r (x i) y n k :=
    fun h ↦ away (Set.mem_iUnion.mpr ⟨i,h⟩)
  have atSite : u (.inl (owner D v)) = 0 := by
    refine exteriorSites size ground place (u ∘ Sum.inl) zero ?_ (owner D v) out
    intro e off
    apply Eq.symm
    apply sub_eq_zero.mp
    change u (.inl (hi r e)) - u (.inl (lo r e)) = 0
    rw [← pathSum (lo r) (hi r) D u e]
    exact Finset.sum_eq_zero fun j _ ↦ step e off j
  rcases v with P | ⟨e,j⟩
  · exact atSite
  refine (interiorValue u e (step e ?_) j).trans atSite
  intro i hit
  apply out i
  simp only [square,hood,Set.mem_ofPred_eq,owner,Sum.elim_inr] at hit ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.Patchwork

/-! # Pasting solutions across physical summands and grounding potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Binary Relations PotentialTable TableRegion Subdivision Finset
open scoped Classical

/-- Faithfulness makes the restrictions to individual physical summands add
back to the original equation, including all of its mark coefficients. -/
theorem paste :
    open Matrix Module Function Cap Saturation in
    ∀ {F V H : Type} [Fintype F] [Fintype V] [Fintype H] (T : Relations.Rel F V) (q : F → H),
      Faithful T → Supports T q →
      ∀ (w : Bits F) (u : Bits V),
      (∀ h, ∃ x ∈ dual T, (∀ e, q e = h → x (.inl e) = w e) ∧
        (∀ v, meets T q h v → x (.inr v) = u v)) →
        Sum.elim w u ∈ dual T := by
  intro F V H _ _ _ T q faith parts w u localSol
  apply mem_dual.mpr
  intro t ht
  choose y mem physEq using fun h ↦ parts h t ht
  have off (h : H) (e : F) (ne : q e ≠ h) : y h (.inl e) = 0 :=
    (congrFun (physEq h) e).trans (Set.indicator_of_notMem
      (show e ∉ q ⁻¹' {h} from ne) _)
  have recover : ∑ h, y h = t := by
    apply faith (T.sum_mem fun h _ ↦ mem h) ht
    funext e
    change (∑ h, (y h : F ⊕ V → ZMod 2)) (.inl e) = t (.inl e)
    rw [Finset.sum_apply,sum_eq_single_of_mem (q e) (mem_univ _)]
    · exact (congrFun (physEq (q e)) e).trans
        (Set.indicator_of_mem (show e ∈ q ⁻¹' {q e} from rfl) _)
    exact fun h _ ne ↦ off h e ne.symm
  rw [← recover,sum_dotProduct]
  refine sum_eq_zero fun h _ ↦ ?_
  obtain ⟨x,hx,left,right⟩ := localSol h
  refine Eq.trans ?_ (mem_dual.mp hx (y h) (mem h))
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases nz : y h j = 0
  · simp [nz]
  congr 1
  rcases j with e|v
  · exact (left e (by_contra fun ne ↦ nz (off h e ne))).symm
  exact (right v ⟨y h,mem h,off h,nz⟩).symm

/-- Even mark sums allow a constant translation of the potential that
fixes its value at the specified vertex without changing any differences. -/
theorem ground :
    open Matrix Module Function Cap Saturation in
    ∀ {F V E : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V) (a z : E → V) (o : V),
      EvenMarks T → ∀ x ∈ display a z T,
        ∃ u : Bits V, u o = 0 ∧ Sum.elim (phys F E x) u ∈ dual T ∧
          diff (ZMod 2) a z u = marks F E x := by
  rintro F V E _ _ T a z o even _ ⟨y,hy,rfl⟩
  let p := marks F V y
  let c : Bits V := fun _ ↦ p o
  refine ⟨p - c,sub_self _,?_,?_⟩
  · have orig : Sum.elim (phys F V y) p ∈ dual T := by
      rwa [show Sum.elim (phys F V y) p = y from funext fun i ↦ by cases i <;> rfl]
    apply elim_dual.mpr
    intro t ht
    change phys F V t ⬝ᵥ phys F V y = marks F V t ⬝ᵥ (p - c)
    have zero : marks F V t ⬝ᵥ c = 0 := by
      change ∑ v, t (.inr v) * p o = 0
      rw [← sum_mul,even t ht,zero_mul]
    rw [dotProduct_sub,zero,sub_zero]
    exact elim_dual.mp orig t ht
  funext i
  change p (z i) - p o - (p (a i) - p o) = p (z i) - p (a i)
  abel

end GroupOptimization.DeltaModularIP.Shared.Patchwork

/-! # Restricting a supported display word to one neighborhood -/

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Binary Relations TableRegion Subdivision PotentialTable

variable {E I F V H : Type} {a z : E → V} {T : Relations.Rel F V}
    {q : F → H} {o : V} {N : I → Set V} {M : I → Set H} {L : I → Set E}

/-- A summand that contributes to the retained neighborhood may use the
original solution. The remaining summands may use zero. -/
private theorem mask_solution [Fintype F] [Fintype V] [Fintype H]
    (faith : Faithful T) (parts : Supports T q) (home : Home T q o N M)
    (i : I) (w : Bits F) (u : Bits V) (sol : Sum.elim w u ∈ dual T)
    (zero : u o = 0) (away : ∀ v, v ∉ ⋃ j, N j → u v = 0)
    (off : ∀ e, (∀ j, q e ∉ M j) → w e = 0) :
    Sum.elim ((q ⁻¹' M i).indicator w) ((N i).indicator u) ∈ dual T := by
  apply paste T q faith parts
  intro h
  by_cases keep : h ∈ M i ∨ ∃ v ∈ N i, v ≠ o ∧ meets T q h v
  · refine ⟨_,sol,?_,?_⟩
    · rintro e rfl
      change w e = _
      by_cases hit : q e ∈ M i
      · exact (Set.indicator_of_mem (show e ∈ q ⁻¹' M i from hit) w).symm
      rw [Set.indicator_of_notMem (show e ∉ q ⁻¹' M i from hit)]
      refine off e fun j hj ↦ ?_
      obtain ⟨v,hv,ne,contact⟩ := keep.resolve_left hit
      have eq := home.2 i j _ v v hv (home.1 j _ hj v ne contact) ne ne contact contact
      exact hit (eq.symm ▸ hj)
    intro v contact
    change u v = _
    by_cases hit : v ∈ N i
    · exact (Set.indicator_of_mem hit u).symm
    rw [Set.indicator_of_notMem hit]
    by_cases ne : v = o
    · exact ne.symm ▸ zero
    apply away
    intro mem
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
    rcases keep with hh | ⟨s,hs,diff,touch⟩
    · exact hit (home.1 i h hh v ne contact)
    exact hit ((home.2 i j h s v hs hj diff ne touch contact).symm ▸ hj)
  refine ⟨0,(dual T).zero_mem,?_,?_⟩
  · rintro e rfl
    exact (Set.indicator_of_notMem
      (show e ∉ q ⁻¹' M i from fun h ↦ keep (.inl h)) w).symm
  intro v contact
  by_cases hit : v ∈ N i
  · have eq : v = o := by_contra fun ne ↦ keep (.inr ⟨v,hit,ne,contact⟩)
    exact ((Set.indicator_of_mem hit u).trans (eq.symm ▸ zero)).symm
  exact (Set.indicator_of_notMem hit u).symm

/-- On an edge touching the retained neighborhood both endpoint potentials
are unchanged. Edges outside the listed sets have zero original difference. -/
private theorem mask_diff (edges : Edges a z N L) (i : I) (u : Bits V)
    (away : ∀ v, v ∉ ⋃ j, N j → u v = 0)
    (off : ∀ e, e ∉ ⋃ j, L j → diff (ZMod 2) a z u e = 0) :
    diff (ZMod 2) a z ((N i).indicator u) = (L i).indicator (diff (ZMod 2) a z u) := by
  funext e
  by_cases touch : a e ∈ N i ∨ z e ∈ N i
  · have fix (v : V) (unique : ∀ j, v ∈ N j → i = j) : (N i).indicator u v = u v := by
      by_cases hv : v ∈ N i
      · exact Set.indicator_of_mem hv _
      rw [Set.indicator_of_notMem hv]
      exact (away v (fun h ↦ by
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        exact hv ((unique j hj).symm ▸ hj))).symm
    have left : (N i).indicator u (a e) = u (a e) := by
      rcases touch with h|h
      · exact Set.indicator_of_mem h _
      exact fix _ fun j hj ↦ (edges.2 j i e hj h).symm
    have right : (N i).indicator u (z e) = u (z e) := by
      rcases touch with h|h
      · exact fix _ fun j hj ↦ edges.2 i j e h hj
      exact Set.indicator_of_mem h _
    change (N i).indicator u (z e) - (N i).indicator u (a e) = _
    rw [left,right]
    by_cases hit : e ∈ L i
    · rw [Set.indicator_of_mem hit]; rfl
    rw [Set.indicator_of_notMem hit]
    apply off
    intro mem
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
    obtain ⟨l,r⟩ := edges.1 j e hj
    have eq : i = j := touch.elim (fun h ↦ edges.2 i j e h r) (fun h ↦ (edges.2 j i e l h).symm)
    exact hit (eq.symm ▸ hj)
  push Not at touch
  have out : e ∉ L i := fun he ↦ touch.1 (edges.1 i e he).1
  change (N i).indicator u (z e) - (N i).indicator u (a e) = _
  rw [Set.indicator_of_notMem touch.2,Set.indicator_of_notMem touch.1,
    Set.indicator_of_notMem out,sub_self]

theorem splitSections :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    ∀ {E I F V H : Type} [Fintype F] [Fintype V] [Fintype H]
      (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
      (N : I → Set V) (M : I → Set H) (L : I → Set E),
      Faithful T → EvenMarks T → Supports T q →
      Pairwise (fun i j ↦ Disjoint (N i) (N j)) →
      Pairwise (fun i j ↦ Disjoint (M i) (M j)) →
      Home T q o N M → Edges a z N L →
      (∀ u : Bits V, u o = 0 → (∀ e, e ∉ ⋃ i, L i → diff (ZMod 2) a z u e = 0) →
        ∀ v, v ∉ ⋃ i, N i → u v = 0) →
        IndependentSections (display a z T) (labels q M L) := by
  intro E I F V H _ _ _ a z T q o N M L faith even parts _ _ home edges exterior i x hx off
  obtain ⟨u,zero,sol,eq⟩ := ground T a z o even x hx
  have outside (e : E) (h : e ∉ ⋃ j, L j) : diff (ZMod 2) a z u e = 0 := by
    rw [eq]
    refine off (.inr e) ?_
    simpa [labels] using h
  have vanish (e : F) (h : ∀ j, q e ∉ M j) : phys F E x e = 0 := by
    refine off (.inl e) ?_
    simpa [labels] using h
  have away := exterior u zero outside
  have masked := mask_solution faith parts home i _ u sol zero away vanish
  refine ⟨_,masked,?_⟩
  have diffEq := (mask_diff edges i u away outside).trans (congrArg (L i).indicator eq)
  funext e
  rcases e with e|e
  · change (q ⁻¹' M i).indicator (phys F E x) e = _
    by_cases h : q e ∈ M i <;> simp [labels,Set.indicator,h]
    rfl
  change diff (ZMod 2) a z ((N i).indicator u) e = _
  rw [diffEq]
  by_cases h : e ∈ L i <;> simp [labels,Set.indicator,h]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Patchwork

/-! # Independent projections on disjoint neighborhoods -/

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Binary Relations PotentialTable Subdivision
open scoped Classical

theorem splitProjections :
    open Finset Matrix Module Function Cap Saturation in
    open TableRegion in
    ∀ {E I F V H : Type} [Fintype F] [Fintype V] [Fintype H]
      (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
      (N : I → Set V) (M : I → Set H) (L : I → Set E),
      Faithful T → EvenMarks T → Supports T q →
      Pairwise (fun i j ↦ Disjoint (N i) (N j)) →
      Pairwise (fun i j ↦ Disjoint (M i) (M j)) →
      Home T q o N M → Edges a z N L →
        IndependentProjections (display a z T) (labels q M L) := by
  intro E I F V H _ _ _ a z T q o N M L faith even parts dn dm home edges i x hx
  obtain ⟨u,zero,sol,difference⟩ := ground T a z o even x hx
  let v := (N i).indicator u
  have full : v ∈ (dual T).map (marks F V) := by
    rw [(faithful_iff_full T).mp faith]
    exact Submodule.mem_top
  obtain ⟨y,hy,read⟩ := full
  -- Keep the original physical word in the selected part, erase the other
  -- designated parts, and use a lift of the new potential everywhere else.
  let w : Bits F := fun e ↦ if q e ∈ M i then x (.inl e) else
    if q e ∈ ⋃ j, M j then 0 else y (.inl e)
  have same (e) (he : q e ∈ M i) : w e = x (.inl e) := by simp [w,he]
  have off (j) (ne : j ≠ i) (e) (he : q e ∈ M j) : w e = 0 := by
    have out := Set.disjoint_left.mp (dm ne) he
    have hit : q e ∈ ⋃ j, M j := Set.mem_iUnion.mpr ⟨j,he⟩
    simp only [w,ite_eq_right out,ite_eq_left hit]
  have grounded : v o = 0 := by simp [v,Set.indicator,zero]
  have valid : Sum.elim w v ∈ dual T := by
    apply paste T q faith parts
    intro h
    by_cases selected : h ∈ M i
    · refine ⟨_,sol,fun e eq ↦ (same e (eq.symm ▸ selected)).symm,?_⟩
      intro t hit
      change u t = v t
      by_cases atO : t = o
      · rw [atO,zero,grounded]
      exact (Set.indicator_of_mem (home.1 i h selected t atO hit) u).symm
    by_cases tagged : h ∈ ⋃ j, M j
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp tagged
      have ne : j ≠ i := by rintro rfl; contradiction
      refine ⟨0,(dual T).zero_mem,fun e eq ↦ (off j ne e (eq.symm ▸ hj)).symm,?_⟩
      intro t hit
      by_cases atO : t = o
      · exact atO.symm ▸ grounded.symm
      exact (Set.indicator_of_notMem
        (Set.disjoint_left.mp (dn ne) (home.1 j h hj t atO hit)) u).symm
    exact ⟨y,hy,fun e eq ↦ by simp only [w,eq,ite_eq_right selected,ite_eq_right tagged],
      fun t _ ↦ congrFun read t⟩
  refine ⟨_,⟨_,valid,rfl⟩,?_⟩
  intro j d hd
  by_cases ne : j = i
  · subst j
    rw [Set.indicator_of_mem hd]
    rcases hd with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact same e he
    obtain ⟨left,right⟩ := edges.1 i e he
    change v (z e) - v (a e) = _
    rw [show v (z e) = u (z e) from Set.indicator_of_mem right u,
      show v (a e) = u (a e) from Set.indicator_of_mem left u]
    exact congrFun difference e
  rcases hd with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · have out : Sum.inl e ∉ labels q M L i := by
      rintro (⟨d,hd,eq⟩|⟨_,_,eq⟩)
      · obtain rfl := Sum.inl.inj eq
        exact Set.disjoint_left.mp (dm ne) he hd
      exact Sum.inr_ne_inl eq
    rw [Set.indicator_of_notMem out]
    exact off j ne e he
  obtain ⟨left,right⟩ := edges.1 j e he
  have out : Sum.inr e ∉ labels q M L i := by
    rintro (⟨_,_,eq⟩|⟨d,hd,eq⟩)
    · exact Sum.inl_ne_inr eq
    obtain rfl := Sum.inr.inj eq
    exact Set.disjoint_left.mp (dn ne) left (edges.1 i d hd).1
  rw [Set.indicator_of_notMem out]
  change v (z e) - v (a e) = 0
  rw [show v (z e) = 0 from Set.indicator_of_notMem (Set.disjoint_left.mp (dn ne) right) u,
    show v (a e) = 0 from Set.indicator_of_notMem (Set.disjoint_left.mp (dn ne) left) u,
    sub_zero]

end GroupOptimization.DeltaModularIP.Shared.Patchwork

/-! # Counting exceptional projections and sections on two flags -/

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Binary Relations Finset GroupOptimization.DeltaModularIP.Shared.Flag
open scoped Classical

variable {E : Type} {n : ℕ} {S : Fin n → Set E} {U : Space E}

private def stages (S : Fin n → Set E) (A : Set E) (t : ℕ) :=
  A ∪ {e | ∃ i, i.val < t ∧ e ∈ S i}

private theorem stage_bound [Fintype E] (U : Space E) (S : Fin n → Set E) (A : Set E) :
    (bad U (stages S A) n).card ≤ nonregularity U := by
  have mono : Monotone (stages S A) := by
    rintro i j le e (h|⟨k,lt,mem⟩)
    · exact .inl h
    exact .inr ⟨k,lt.trans_le le,mem⟩
  obtain ⟨G,ordered,all⟩ := chain_of_bad U mono n
  exact chain_le U G _ ordered all

private theorem difference (dis : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (A : Set E) (off : ∀ i, Disjoint (S i) A) (i : Fin n) :
    stages S A (i.val+1) \ stages S A i.val = S i := by
  ext e
  constructor
  · rintro ⟨h|⟨j,lt,mem⟩,out⟩
    · exact (out (.inl h)).elim
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hj|eq
    · exact (out (.inr ⟨j,hj,mem⟩)).elim
    exact Fin.ext eq ▸ mem
  intro mem
  refine ⟨.inr ⟨i,Nat.lt_succ_self _,mem⟩,?_⟩
  rintro (ha|⟨j,lt,hj⟩)
  · exact Set.disjoint_left.mp (off i) mem ha
  exact Set.disjoint_left.mp (dis (show j ≠ i from (show j < i from lt).ne)) hj mem

private theorem projected (dis : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (ind : IndependentProjections U S) (i : Fin n)
    (ok : Regular (grade U (stages S ∅ i.val) (stages S ∅ (i.val+1)))) :
    Regular (project U (S i)) := by
  rw [Flag.grade,difference dis ∅ (fun _ ↦ by simp)] at ok
  suffices project (U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (stages S ∅ i.val))) (S i) =
      project U (S i) by rwa [← this]
  refine le_antisymm (project_mono inf_le_left _) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,read⟩ := ind i x hx
  refine mem_project.mpr ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext e
    obtain h|⟨j,lt,hj⟩ := e.property
    · exact h.elim
    exact (read j _ hj).trans (Set.indicator_of_notMem
      (Set.disjoint_left.mp (dis (show j ≠ i from (show j < i from lt).ne)) hj) x)
  exact funext fun e ↦ (read i _ e.property).trans (Set.indicator_of_mem e.property x)

private theorem sectioned (dis : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (ind : IndependentSections U S) (i : Fin n)
    (ok : Regular (grade U (stages S (⋃ j, S j)ᶜ i.val)
      (stages S (⋃ j, S j)ᶜ (i.val+1)))) : Regular (sectionSpace U (S i)) := by
  let A := (⋃ j, S j)ᶜ
  have off (j) : Disjoint (S j) A := Set.disjoint_left.mpr
    fun _ h out ↦ out (Set.mem_iUnion.mpr ⟨j,h⟩)
  have diff := difference dis A off i
  have before : stages S A i.val ⊆ (S i)ᶜ := by
    intro e he mem
    exact (show e ∈ stages S A (i.val+1) \ stages S A i.val from diff.symm ▸ mem).2 he
  rw [Flag.grade,diff] at ok
  suffices project (U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (stages S A i.val))) (S i) =
      sectionSpace U (S i) by rwa [← this]
  apply le_antisymm
  · rintro _ ⟨x,⟨hx,h⟩,rfl⟩
    have valid := ind i x hx (fun e he ↦ congrFun (LinearMap.mem_ker.mp h) ⟨e,.inl he⟩)
    exact mem_sectionSpace.mpr ⟨_,valid,funext fun e ↦ Set.indicator_of_notMem e.property x,
      funext fun e ↦ Set.indicator_of_mem e.property x⟩
  intro y hy
  obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hy
  exact mem_project.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr
    (funext fun e ↦ congrFun zero ⟨e,before e.property⟩)⟩,rfl⟩

theorem selection :
    open Matrix Module Function Cap Saturation in
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (S : Fin n → Set E),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
      IndependentProjections U S → IndependentSections U S →
      2 * nonregularity U < n → ∃ i, Both U (S i) := by
  intro E _ U n S dis proj sect many
  let P := bad U (stages S ∅) n
  let Q := bad U (stages S (⋃ j, S j)ᶜ) n
  by_contra miss
  have cover : range n ⊆ P ∪ Q := by
    intro i hi
    by_contra out
    apply miss
    let j : Fin n := ⟨i,mem_range.mp hi⟩
    exact ⟨j,projected dis proj j (by_contra fun bad ↦
      out (mem_union.mpr (.inl (mem_filter.mpr ⟨hi,bad⟩)))),
      sectioned dis sect j (by_contra fun bad ↦
      out (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,bad⟩))))⟩
  have bound := (card_le_card cover).trans (card_union_le P Q)
  rw [card_range] at bound
  exact many.not_ge (bound.trans (by
    rw [two_mul]
    exact Nat.add_le_add (stage_bound U S _) (stage_bound U S _)))

end GroupOptimization.DeltaModularIP.Shared.Patchwork

/-! # A single square passes both regularity tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

theorem third :
    ∀ {F H : Type} [Fintype F] [Fintype H] (r k a b s m : ℕ) (D : Link r → ℕ)
      (T : Relations.Rel F (Mark D)) (q : F → H) (B : Set (Site r)) (o : Site r),
      10 ≤ r → 2 * units k m ≤ s → 2 * Flag.nonregularity (wallSpace D T) < m →
      Good D T q B o k a b s →
        ∃ x y n, s ≤ 2 * units k m * n ∧ Good D T q B o k x y n ∧
          Both (wallSpace D T) (region D T q (square r x y n)) := by
  intro F H _ _ r k a b s m D T q B o tall big few good
  obtain ⟨x,y,n,pos,size,slots⟩ := Patchwork.place r k a b s m good.2.2.2.2.2.1 big
  obtain ⟨disN,disM,home,edges,disjoint⟩ := compatible r k a b s D T q B o x y n good slots
  have proj := splitProjections _ _ T q (.inl o) _ _ _ good.1 good.2.1 good.2.2.1.1
    disN disM home edges
  have sec := splitSections _ _ T q (.inl o) _ _ _ good.1 good.2.1 good.2.2.1.1
    disN disM home edges (exterior r k y n D x o tall good.2.2.2.1 (fun i ↦ (slots.1 i).1))
  obtain ⟨i,both⟩ := selection _ m _ disjoint proj sec few
  exact ⟨x i,y,n,size,smaller r k a b s D T q B o _ _ _ good pos
    (slots.1 i).1 (slots.1 i).2,both⟩

end GroupOptimization.DeltaModularIP.Shared.Patchwork

end
