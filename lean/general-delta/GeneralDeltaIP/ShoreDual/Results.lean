import GeneralDeltaChallenges.ShoreDual
import GeneralDeltaIP.DisplayRational.Results
import GeneralDeltaIP.MarkStar.Results
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Saturation.Duality

namespace GroupOptimization.GeneralDeltaIP.Shore

open Binary PortChart DisplayTree Replication Saturation
open scoped Classical

open private section_eq from GeneralDeltaIP.DisplayRational.Results

variable {E : Type} [Fintype E]

private theorem zero_iff (W : PortChart.Space (E ⊕ Fin 3)) (z : E → Bin) :
    z ∈ dual (copies W Sum.inl) ↔ Sum.elim z (0 : Triple) ∈ dual W := by
  have dot (w : E ⊕ Fin 3 → Bin) :
      w ⬝ᵥ Sum.elim z (0 : Triple) = read Bin Sum.inl w ⬝ᵥ z := by
    simp [dotProduct,Fintype.sum_sum_type]
  constructor
  · intro hz w hw
    exact (dot w).trans (mem_dual.mp hz _ ⟨w,hw,rfl⟩)
  rintro hz _ ⟨w,hw,rfl⟩
  exact (dot w).symm.trans (mem_dual.mp hz w hw)

omit [Fintype E] in
private theorem delta_fiber (W : PortChart.Space (E ⊕ Fin 3))
    (free : Sum.elim (0 : E → Bin) (1 : Triple) ∈ W) (z : E → Bin) :
    Sum.elim z (0 : Triple) ∈ W.map (Mark.deltaMap E) ↔ Sum.elim z (0 : Triple) ∈ W := by
  constructor
  · rintro ⟨w,hw,eq⟩
    let c := w (.inr 0)
    have constant (i : Fin 3) : w (.inr i) = c := by
      have a : c + w (.inr 1) = 0 := congrFun eq (.inr 0)
      have b : c + w (.inr 2) = 0 := congrFun eq (.inr 1)
      have force : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
      fin_cases i
      · rfl
      · exact force _ _ a
      exact force _ _ b
    have split : Sum.elim z (0 : Triple) =
        w - c • Sum.elim (0 : E → Bin) (1 : Triple) := by
      funext i
      cases i with
      | inl i =>
        have h : w (.inl i) = z i := congrFun eq (.inl i)
        simp [h]
      | inr i => simp [constant]
    rw [split]
    exact W.sub_mem hw (W.smul_mem _ free)
  intro hz
  refine ⟨_,hz,?_⟩
  funext i
  cases i with
  | inl i => rfl
  | inr i => fin_cases i <;> simp [Mark.deltaMap,Mark.differences]

theorem taggedDual : TaggedDual := by
  rintro E _ U V ⟨W,h⟩
  have free : Sum.elim (0 : E → Bin) (1 : Triple) ∈ dual W := by
    apply mem_dual.mpr
    intro w hw
    have he : w (.inr 2) = w (.inr 0) + w (.inr 1) := h.sum w hw
    simp [dotProduct,Fintype.sum_sum_type,Fin.sum_univ_succ,he]
    exact (by decide : ∀ a b : ZMod 2, a + (b + (a + b)) = 0) _ _
  have left : copies W Sum.inl = V := by
    ext z
    rw [h.all]
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w ∘ Sum.inr,?_⟩
      have eq : Sum.elim (read Bin Sum.inl w) (w ∘ Sum.inr) = w := by
        funext j
        cases j <;> rfl
      rwa [eq]
    rintro ⟨t,ht⟩
    exact ⟨_,ht,rfl⟩
  have right : copies (dual W) Sum.inl = dual U := by
    rw [← dual_dual (copies (dual W) Sum.inl)]
    apply congrArg dual
    ext z
    rw [zero_iff,dual_dual,h.fiber]
  refine ⟨(dual W).map (Mark.deltaMap E),Mark.starToTriangle _ h.reg.dual free,?_,?_,?_⟩
  · rintro _ ⟨w,_,rfl⟩
    exact (by decide : ∀ a b c : ZMod 2, b + c = a + b + (a + c))
      (w (.inr 0)) (w (.inr 1)) (w (.inr 2))
  · intro z
    rw [← right]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨Mark.differences (w ∘ Sum.inr),w,hw,rfl⟩
    rintro ⟨t,w,hw,eq⟩
    exact ⟨w,hw,funext fun i ↦ congrFun eq (.inl i)⟩
  intro z
  rw [← left,zero_iff,delta_fiber _ free]

theorem promisingDual : PromisingDual := by
  intro n S L good i
  obtain ⟨le,capU,capV,marks⟩ := good i
  have a := section_eq (dual L) (S i)
  rw [dual_dual] at a
  have b := congrArg dual (section_eq L (S i))
  rw [dual_dual] at b
  rw [← a,b]
  unfold block
  rw [Cap.rho_dual,Cap.rho_dual,modTwo_dual,modTwo_dual]
  exact ⟨dual_antitone le,capV,capU,taggedDual _ _ marks⟩

end GroupOptimization.GeneralDeltaIP.Shore
