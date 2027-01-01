import GeneralDeltaChallenges.AstraPlanarTables
import GeneralDeltaIP.Paper6.TableScalar
import GroupOptimization.GroupConstrainedIP.Lemmas.TraceInterpolation

/-! # The splitting property of Paper II and its consequences (12.2.ii) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset ResiduePatterns GroupConstrainedIP Ports
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {C : Set (Entry G)}

omit [AddCommGroup G] in
lemma Valid.listing (ok : Valid C) (ne : C.Nonempty) : ∃ T : Table G, rows T = C := by
  let _ := ok.finite.fintype
  let e := (Fintype.equivFin C).symm
  have h : Nonempty C := ne.to_subtype
  let T : Table G :=
    ⟨Fintype.card C,Subtype.val ∘ e,Fintype.card_pos,fun i ↦ ok.plane _ (e i).2,
      fun i j eq ↦ e.injective (Subtype.ext (ok.single (e i).2 (e j).2 eq))⟩
  refine ⟨T,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (e i).2
  intro x hx
  exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

lemma Exchange.split {T : Table G} (h : Exchange (rows T)) : T.Splitting := by
  intro q a p r b t x y
  obtain ⟨D,w,steps,labels,cost,valid,sub⟩ := h ⟨q,a,p⟩ x ⟨r,b,t⟩ y
  refine ⟨D,steps,labels,valid,?_⟩
  intro s _ z
  choose c m le using fun j ↦ sub (univ.filter (fun i ↦ z i = j))
  refine ⟨c,m,?_⟩
  rw [← cost,← sum_fiberwise univ z w]
  exact sum_le_sum fun j _ ↦ sub_le_iff_le_add'.mpr (le j)

lemma Exchange.asTable (h : Exchange C) (v : Valid C) (ne : C.Nonempty) :
    ∃ T : Table G, rows T = C ∧ T.Splitting := by
  obtain ⟨T,rfl⟩ := v.listing ne
  exact ⟨T,rfl,h.split⟩

lemma Exchange.box (h : Exchange C) (v : Valid C) :
    ∃ l u, ∀ q, (∃ x ∈ C, x.q = q) ↔ Box l u q := by
  by_cases ne : C.Nonempty
  · obtain ⟨T,rfl,sp⟩ := h.asTable v ne
    have live : T.domain.Nonempty := ⟨_,T.row_mem ⟨0,T.nonempty⟩⟩
    let f := fun i (q : Triple) ↦ q i
    choose l hl ml using fun i ↦ T.domain.exists_min_image (f i) live
    choose u hu mu using fun i ↦ T.domain.exists_max_image (f i) live
    refine ⟨fun i ↦ l i i,fun i ↦ u i i,fun q ↦ ⟨?_,?_⟩⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨T.valid i,fun j ↦ ml j _ (T.row_mem i),fun j ↦ mu j _ (T.row_mem i)⟩
    rintro ⟨lattice,lo,hi⟩
    have m : q ∈ traceHull (↑T.domain) :=
      ⟨lattice,fun i ↦ ⟨⟨_,hl i,lo i⟩,_,hu i,hi i⟩⟩
    rw [sp.hull] at m
    obtain ⟨a,b,k,eq⟩ := T.mem_iff.mp m
    exact ⟨⟨q,a,b⟩,⟨k,eq⟩,rfl⟩
  refine ⟨1,0,fun q ↦ iff_of_false (fun ⟨x,hx,_⟩ ↦ ne ⟨x,hx⟩) ?_⟩
  rintro ⟨_,a,b⟩
  exact (by norm_num : ¬ (1 : ℤ) ≤ 0) ((a 0).trans (b 0))

omit [AddCommGroup G] in
lemma Valid.cheapest (v : Valid C) {q : Triple} {a p} (m : ⟨q,a,p⟩ ∈ C) :
    ∃ t, Price C q t ∧ t ≤ p := by
  let S := v.finite.toFinset.filter (fun x ↦ x.q = q)
  have ok (x : Entry G) : x ∈ S ↔ x ∈ C ∧ x.q = q := by simp [S]
  have mem := (ok _).mpr (show (⟨q,a,p⟩ : Entry G) ∈ C ∧ q = q from ⟨m,rfl⟩)
  obtain ⟨⟨u,b,t⟩,h,small⟩ := S.exists_min_image Entry.c ⟨_,mem⟩
  obtain ⟨hu,eq⟩ := (ok _).mp h
  change u = q at eq
  subst u
  exact ⟨t,⟨⟨b,hu⟩,fun x hx e ↦ small x ((ok x).mpr ⟨hx,e⟩)⟩,small _ mem⟩

lemma Exchange.interpolate (h : Exchange C) (v : Valid C) {q r u : Triple} {a b p t}
    (x : ⟨q,a,p⟩ ∈ C) (y : ⟨r,b,t⟩ ∈ C) (plane : u ∈ W) (mid : Between q r u) :
    ∃ h' k' p' t', ⟨u,h',p'⟩ ∈ C ∧ ⟨q+r-u,k',t'⟩ ∈ C ∧ h'+k' = a+b ∧ p'+t' ≤ p+t := by
  obtain ⟨T,rfl,s⟩ := h.asTable v ⟨_,x⟩
  exact s.interpolate x y plane mid

lemma Exchange.shape (h : Exchange C) (v : Valid C) : Shape C := by
  refine ⟨h.asTable v,h.box v,?_⟩
  rintro q a b ha hb cmp p t ⟨⟨c,x⟩,_⟩ ⟨⟨d,y⟩,_⟩
  have m : Between q (q+a+b) (q+a) := by
    intro i
    simp only [Pi.add_apply]
    have z := abs_le.mp (compatible ha hb cmp i)
    omega
  obtain ⟨_,_,_,_,left,right,_,cost⟩ :=
    h.interpolate v x y (plane_add (v.plane _ x) ha.2.1) m
  rw [show q+(q+a+b)-(q+a) = q+b by abel] at right
  obtain ⟨s,hs,ls⟩ := v.cheapest left
  obtain ⟨u,hu,lu⟩ := v.cheapest right
  exact ⟨s,u,hs,hu,(add_le_add ls lu).trans cost⟩

end GroupOptimization.GeneralDeltaIP.Astra.Planar
