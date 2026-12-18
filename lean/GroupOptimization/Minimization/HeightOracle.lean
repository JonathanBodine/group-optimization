import GroupOptimization.Minimization.LayerLabels
import GroupOptimization.Minimization.OracleWidth

/-!
# Two finite minimizations using the original oracle

Only closed sets may be queried. The product evaluator extracts one
mask per layer, then sums the corresponding charges using exact arithmetic.
The common value of the full set can be supplied from a stored register.
-/

namespace GroupOptimization.GroupSFM.Machine

open Height

universe w

variable {Ω : Type w} {E : Env Ω} {n k : Ω → ℕ}
variable {A : ∀ u, List (Fin (n u) × Fin (n u))} {o : ∀ u, Fin (n u)}
variable {f : ∀ u, Finset (Fin (n u)) → ℚ} {L : ∀ u, IndexedLabels (n u)}
variable {X : ∀ u, Finset (Fin (n u))} {Y : ∀ u, Finset (Fin (k u * n u))}

namespace Access

theorem readCharge (h : Access E (fun u ↦ (domain (A u)).family) f)
    (ho : SP E (fun u ↦ .idx (o u).val)) (hu : SP E (fun u ↦ .rat (f u Finset.univ)))
    (hx : SP E (fun u ↦ .mask (X u))) (legal : ∀ u, X u ∈ (domain (A u)).family) :
    SP E (fun u ↦ .rat (charge (o u) (f u) (X u))) :=
  (h.query hx legal).subQ ((hx.mem ho).iteQ hu (.zeroQ E))

theorem readPrice (h : Access E (fun u ↦ (domain (A u)).family) f)
    (hn : SP E (fun u ↦ .idx (n u))) (hk : SP E (fun u ↦ .idx (k u)))
    (ho : SP E (fun u ↦ .idx (o u).val)) (hu : SP E (fun u ↦ .rat (f u Finset.univ)))
    (hy : SP E (fun u ↦ .mask (Y u)))
    (legal : ∀ u, Y u ∈ (domain (copies (k u) (A u))).family) :
    SP E (fun u ↦ .rat (Height.price (k u) (o u) (f u) (Y u))) := by
  refine hk.sumQ (x := fun u i ↦ charge (o u) (f u) (slice (Y u) i)) fun _ l hi ↦ ?_
  exact (h.pull l).readCharge (ho.pull l) (hu.pull l)
    ((hn.pull l).sliceMask hi (hy.pull l)) fun i ↦ mem_copies.mp (legal i.1) i.2

theorem singleLayer (h : Access E (fun u ↦ (domain (A u)).family) f)
    (hf : ∀ u, SubmodularOn (domain (A u)).family (f u))
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ .list Value.arc (A u)))
    (ho : SP E (fun u ↦ .idx (o u).val)) (hu : SP E (fun u ↦ .rat (f u Finset.univ))) :
    SP E (fun u ↦ .reply (Height.single (A u) (o u) (f u))) := by
  obtain ⟨R, ev⟩ := EvaluatesOn.build (L := fun u ↦ (domain (A u)).family)
    (f := fun u ↦ charge (o u) (f u)) hn fun l _ hx legal ↦
      (h.pull l).readCharge (ho.pull l) (hu.pull l) hx legal
  exact ev.implements (fun u ↦ charge_submodular _ (hf u)) (hn.makeDomain ha)
    (.refl E) hn.empty hn.empty

theorem manyLayers (h : Access E (fun u ↦ (domain (A u)).family) f)
    (hf : ∀ u, SubmodularOn (domain (A u)).family (f u))
    (hk : SP E (fun u ↦ .idx (k u))) (ha : SP E (fun u ↦ .list Value.arc (A u)))
    (ho : SP E (fun u ↦ .idx (o u).val)) (hu : SP E (fun u ↦ .rat (f u Finset.univ)))
    (hl : SP E (fun u ↦ (L u).input))
    (size : Time E.N (fun u ↦ (k u * n u + 1) ^ depth (L u).G)) :
    SP E (fun u ↦ .reply (many (A u) (o u) (f u) (L u).g (L u).r (k u))) := by
  have hn := hl.snd.fst.len
  obtain ⟨R, ev⟩ := EvaluatesOn.build (L := fun u ↦ (domain (copies (k u) (A u))).family)
    (f := fun u ↦ Height.price (k u) (o u) (f u)) (hk.mul hn) fun l _ hy legal ↦
      (h.pull l).readPrice (hn.pull l) (hk.pull l) (ho.pull l) (hu.pull l) hy legal
  exact Implements.target
    (ev.implements (fun u ↦ price_submodular _ _ (hf u)) (hn.copyDomain hk ha))
    (hl.stacked hk ho) size

end Access

end GroupOptimization.GroupSFM.Machine
