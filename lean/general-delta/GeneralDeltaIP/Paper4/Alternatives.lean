import GeneralDeltaIP.Paper4.Visible

/-! # The two graphical possibilities and the rank-five exception -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open GroupConstrainedIP Packing Fabric Replication Module

variable {n m k r : ℕ} {S : SignedTree n m k} {home : Fin n → Fin m} {u : Fin m}
    {T : Matrix (Fin r) (Fin n) ℤ} {W : DisplayTree.Space n} {p : Bool}
    {F G : Family (layout S home) u}

private theorem graphic (v : S.Valid) (own : Owns S home) (shown : shows S p W)
    (ok : sound (layout S home) u F W) (net : visible S p u) :
    PathTest.IsGraphic (seen (layout S home) u F W) := by
  obtain ⟨V,ft,inh,g,covers,entry,ports⟩ := net
  let A := layout S home
  let loc := location v.toPlacement
  have endpoints (i : Sites n k) :
      ∃ a b : V, ∀ y ∈ joined S p, ∀ x, g x = atNode S u y →
        observe A u F (y ∘ loc) i = x b - x a := by
    rcases seen_by_node v own shown ok i with z | ⟨d,hd⟩ | ⟨j,t,h⟩
    · obtain ⟨a⟩ := inh
      exact ⟨a,a,fun y hy x _ ↦ (z y hy).trans (sub_self _).symm⟩
    · obtain ⟨a,b,eq⟩ := entry d
      exact ⟨a,b,fun y hy x e ↦ (hd y hy).trans ((congrFun e d).symm.trans (eq x))⟩
    obtain ⟨a,b,eq⟩ := ports j t
    exact ⟨a,b,fun y hy x e ↦ (h y hy).trans
      ((congrFun (congrArg (sensor _ p) e) t).symm.trans (eq x))⟩
  choose a b he using endpoints
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V,e ∘ a,e ∘ b,?_⟩
  rw [seen,← shown v.toPlacement]
  ext z
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨x,eq⟩ := (covers _).mp ⟨y,hy,rfl⟩
    refine ⟨x ∘ e.symm,funext fun i ↦ ?_⟩
    change x (e.symm (e (b i))) - x (e.symm (e (a i))) = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
    exact (he i y hy x eq).symm
  rintro ⟨x,rfl⟩
  obtain ⟨y,hy,eq⟩ := (covers _).mpr ⟨x ∘ e,rfl⟩
  exact ⟨_,⟨y,hy,rfl⟩,funext fun i ↦ he i y hy _ eq.symm⟩

private theorem small (v : S.Valid) (own : Owns S home) (shown : shows S false W)
    (ok : sound (layout S home) u F W) (low : Fabric.low S u) :
    finrank Bin (seen (layout S home) u F W) ≤ 5 := by
  let U := joined S false
  let g := atNode S u
  let f := (observe (layout S home) u F).comp (read Bin (location v.toPlacement))
  have range : U.map g ≤ bag S false u := by
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_joined.mp hx).1 u
  have ker : U ⊓ LinearMap.ker g ≤ U ⊓ LinearMap.ker f := by
    rintro y ⟨hy,hg⟩
    have zero : atNode S u y = 0 := LinearMap.mem_ker.mp hg
    refine ⟨hy,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
    rcases seen_by_node v own shown ok i with z | ⟨d,hd⟩ | ⟨j,t,h⟩
    · exact z y hy
    · exact (hd y hy).trans (congrFun zero d)
    exact (h y hy).trans (congrFun ((congrArg (sensor _ false) zero).trans (map_zero _)) t)
  have bound := (Submodule.finrank_mono range).trans low
  have a := finrank_map_add_finrank_inf_ker U f
  have b := finrank_map_add_finrank_inf_ker U g
  have c := Submodule.finrank_mono ker
  have le : finrank Bin (U.map f) ≤ 5 := by omega
  rw [seen,← shown v.toPlacement,Replication.copies,← Submodule.map_comp]
  exact le

theorem alternatives (model : Model T S) (own : Owns S home)
    (ok : sound (layout S home) u F (Binary.rowSpace T))
    (ok' : sound (layout S home) u G (dual (Binary.rowSpace T))) :
    PathTest.IsGraphic (seen (layout S home) u F (Binary.rowSpace T)) ∨
    PathTest.IsGraphic (seen (layout S home) u G (dual (Binary.rowSpace T))) ∨
    finrank Bin (seen (layout S home) u F (Binary.rowSpace T)) ≤ 5 := by
  obtain ⟨ker,row⟩ := modelWords model
  rcases casesOfNode model.1 u with g | g | low
  · exact .inl (graphic model.1 own row ok (visibleAt model.1 model.2.1 g))
  · exact .inr (.inl (graphic model.1 own ker ok' (visibleAt model.1 model.2.1 g)))
  exact .inr (.inr (small model.1 own row ok low))

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
