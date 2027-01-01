import GeneralDeltaIP.Paper3.KpSample
import GeneralDeltaIP.Paper3.CliqueCenter
import GeneralDeltaIP.Paper3.Repair

/-! # Pinning the complement of a physical chart preserves all terminal scores -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open PairRepair

variable {t : Fin r → T} {p : Bits E →ₗ[ZMod 2] Bits (Fin r)} {u : T → Bits (Fin r)}

def fixedInterior (B : Relations.Rel E T) (J : Set E) :=
  B ⊓ LinearMap.ker ((restrictCoords (ZMod 2) Jᶜ).comp (phys E T))

theorem fixed_zero {z : Bits (E ⊕ T)} (hz : z ∈ fixedInterior B J) (e : E) (out : e ∉ J) :
    phys E T z e = 0 := congrFun (LinearMap.mem_ker.mp hz.2) ⟨e,out⟩

theorem fixed_lift (basis : TerminalBasis B t) (seesJ : sees (insideWords B) J) (v : Bits (Fin r)) :
    ∃ z ∈ fixedInterior B J, readTerm E t z = v := by
  let S := (B ⊓ LinearMap.ker (marks E T)).map (phys E T)
  have eq : dual S = insideWords B := by
    ext w
    rw [mem_dual,mem_insideWords]
    constructor
    · exact fun h z hz zero ↦ (dotProduct_comm _ _).trans
        (h _ ⟨z,⟨hz,LinearMap.mem_ker.mpr zero⟩,rfl⟩)
    rintro h _ ⟨z,⟨hz,zero⟩,rfl⟩
    exact (dotProduct_comm _ _).trans (h z hz (LinearMap.mem_ker.mp zero))
  obtain ⟨z,hz,val⟩ := basis.onto v
  have mem : restrictCoords (ZMod 2) Jᶜ (phys E T z) ∈ project S Jᶜ := by
    rw [← dual_dual (project S Jᶜ),mem_dual,dual_project,eq]
    intro y hy
    obtain ⟨w,hw,zero,rfl⟩ := mem_sectionSpace.mp hy
    rw [compl_compl] at zero
    rw [seesJ _ hw (fun i hi ↦ congrFun zero ⟨i,hi⟩),map_zero,zero_dotProduct]
  obtain ⟨_,⟨z',⟨hz',zero⟩,rfl⟩,matchJ⟩ := mem_project.mp mem
  refine ⟨z-z',⟨B.sub_mem hz hz',LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · rw [map_sub,LinearMap.comp_apply,LinearMap.comp_apply,matchJ,sub_self]
  have zero' : readTerm E t z' = 0 := by
    rw [readTerm,LinearMap.comp_apply,LinearMap.mem_ker.mp zero,map_zero]
  rw [map_sub,val,zero',sub_zero]

theorem drop_off_chart {x w : Bits E} {i : E} (inside : i ∈ J)
    (zero : ∀ e ∉ J, x e = 0) (hit : ∀ e ∈ J, w e = if e = i then 1 else 0) :
    w ⬝ᵥ x = x i := by
  classical
  unfold dotProduct
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hit i inside,if_pos rfl,one_mul]
  intro j _ ne
  by_cases mem : j ∈ J
  · rw [hit j mem,if_neg ne,zero_mul]
  rw [zero j mem,mul_zero]

theorem fixed_unique (basis : TerminalBasis B t) (chartJ : chart (insideWords B) J)
    (z) (hz : z ∈ fixedInterior B J) (zero : readTerm E t z = 0) :
    phys E T z = 0 := by
  funext i
  by_cases hi : i ∈ J
  · obtain ⟨w,hw,hit⟩ := (onUnits _ _).mp chartJ.2 i hi
    have cap := (mem_insideWords _ _).mp hw z hz.1 (basis.determines _ hz.1 zero)
    rwa [drop_off_chart hi (fixed_zero hz) hit] at cap
  exact fixed_zero hz i hi

/-- The unit responses parameterize the pinned space. -/
theorem fixed_matrix (pot : Potentials L B q) (basis : TerminalBasis B t)
    (chartJ : chart (insideWords B) J) :
    ∃ A : Mat (Fin r) E, Shows (center L Jᶜ) A ∧
      ∀ z ∈ fixedInterior B J, ∀ e, phys E T z e = readTerm E t z ⬝ᵥ A.col e := by
  choose z mem hit using fun i ↦ fixed_lift basis chartJ.1 (Pi.single i 1)
  let A := Matrix.of fun i ↦ phys E T (z i)
  have eq (x) (hx : x ∈ fixedInterior B J) (e : E) :
      phys E T x e = readTerm E t x ⬝ᵥ A.col e := by
    rw [dotProduct_comm]
    apply unit_scores _ _ z mem hit ((LinearMap.proj e).comp (phys E T)) _ x hx
    exact fun w hw h ↦ congrFun (fixed_unique basis chartJ w hw h) e
  refine ⟨A,?_,eq⟩
  intro x
  rw [← pot.columns]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,pin⟩
    exact ⟨_,eq z ⟨hz,pin⟩⟩
  rintro ⟨v,hv⟩
  obtain ⟨x',hx',val⟩ := fixed_lift basis chartJ.1 v
  have same : x = phys E T x' := funext fun i ↦ (hv i).trans (by rw [eq x' hx',val])
  rw [same]
  exact ⟨⟨_,hx'.1,rfl⟩,hx'.2⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
