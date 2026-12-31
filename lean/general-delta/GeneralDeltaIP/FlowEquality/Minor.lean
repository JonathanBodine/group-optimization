import GeneralDeltaIP.FlowEquality.MinorBase
import GeneralDeltaIP.AlignHoles.Basic
import GeneralDeltaIP.CriticalLift.Sites
import GeneralDeltaIP.LooseCover.Results

/-! # Specialization to a triangular assignment on the open paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset DirectedPaths
open scoped Classical

variable {V I : Type} {f : I → Dart V} {A : Finset (State V)}
  {B : Matrix (State V) (State V) ℂ} {y z : State V}

private theorem extend (base : Based f (A.erase y) B) (hy : y ∈ A) (hz : z ∈ A)
    (step : Edge (directed f) y z) :
    Based f A (B + alt y z 1) := by
  constructor
  · rw [transpose_add,base.1,neg_add]
    congr 1
    ext i j
    simp [alt,neg_sub]
  intro i j nz
  by_cases e : B i j = 0
  · by_cases a : y = i ∧ z = j
    · obtain ⟨rfl,rfl⟩ := a; exact ⟨hy,hz,step⟩
    by_cases b : y = j ∧ z = i
    · obtain ⟨rfl,rfl⟩ := b; exact ⟨hz,hy,(shows f).symmetric step⟩
    simp [alt,e,a,b] at nz
  obtain ⟨hi,hj,h⟩ := base.2 _ _ e
  exact ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,h⟩

private theorem clean_insert (base : Based f (A.erase y) B) {S T : Finset (State V)}
    (h : CleanMinor B (S.erase y) (T.erase z)) (hy : y ∈ S) (out : y ∉ T) (hz : z ∈ T) :
    CleanMinor (B + alt y z 1) S T := by
  intro x off van
  have zero (j) : B y j = 0 := by
    by_contra no
    exact notMem_erase _ _ (base.2 _ _ no).1
  have ne : z ≠ y := fun e ↦ out (e ▸ hz)
  have xz : x z = 0 := by
    have e := van y hy
    simpa [zero,alt,ne,hz] using e
  apply h x
  · intro i hi
    by_cases e : i = z
    · exact e.symm ▸ xz
    exact off _ (fun m ↦ hi (mem_erase.mpr ⟨e,m⟩))
  intro i hi
  obtain ⟨neq,mem⟩ := mem_erase.mp hi
  have eq := van _ mem
  rw [← add_sum_erase T _ hz] at eq
  simp only [xz,mul_zero,zero_add] at eq
  refine Eq.trans (sum_congr rfl fun j hj ↦ ?_) eq
  have ny : y ≠ j := fun t ↦ out (t.symm ▸ (mem_erase.mp hj).2)
  simp [alt,Ne.symm neq,ny]

theorem skewMinor : SkewMinor := by
  intro V I _ f p pack A X Y sx sy cov
  induction A using Finset.strongInductionOn generalizing Y with
  | _ A ih =>
    have dec : (fun a b : State V ↦ Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (State V)) := Subsingleton.elim _ _
    obtain ⟨σ,bij,edge⟩ := cov
    rw [dec] at edge
    rw [← coe_sdiff,← coe_sdiff] at bij
    by_cases sub : Y ⊆ X
    · have eq : A \ X = A \ Y := eq_of_subset_of_card_le (fun z hz ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun a ↦ (mem_sdiff.mp hz).2 (sub a)⟩)
        (card_bij (fun x _ ↦ σ x) (fun _ m ↦ bij.mapsTo m)
          (fun _ h _ k ↦ bij.injOn h k) (fun _ m ↦ by
            obtain ⟨x,hx,e⟩ := bij.surjOn m
            exact ⟨x,hx,e⟩)).ge
      rw [← eq] at bij ⊢
      obtain ⟨D,incl,size,pairs⟩ := portRounding f _ (shows f) p pack _ ⟨σ,bij,edge⟩
      obtain ⟨B,hB,clean⟩ := clean_pairs f _ pairs
      refine ⟨D,B,size,by simpa using incl,hB.1,?_,clean⟩
      intro i j nz
      obtain ⟨a,b,c⟩ := hB.2 i j nz
      exact ⟨sdiff_subset (sdiff_subset a),sdiff_subset (sdiff_subset b),c⟩
    obtain ⟨y,hy,out⟩ := not_subset.mp sub
    have m := sy hy
    have dom : y ∈ A \ X := mem_sdiff.mpr ⟨m,out⟩
    obtain ⟨hv,miss⟩ := mem_sdiff.mp (show σ y ∈ A \ Y from bij.mapsTo dom)
    have ne : σ y ≠ y := fun h ↦ miss (h.symm ▸ hy)
    have small := @PartialCover.remove (State V) (Edge (directed f)) A X Y y σ
    rw [dec] at small
    have smaller := small bij edge dom hy
    have sx' : X ⊆ A.erase y := fun z hz ↦
      mem_erase.mpr ⟨fun h ↦ out (h ▸ hz),sx hz⟩
    have sy' : insert (σ y) (Y.erase y) ⊆ A.erase y :=
      insert_subset (mem_erase.mpr ⟨ne,hv⟩) (erase_subset_erase _ sy)
    obtain ⟨D,B,size,incl,sk,allowed,clean⟩ := ih _ (erase_ssubset m) _ sx' sy' smaller
    have hB : Based f (A.erase y) B := ⟨sk,allowed⟩
    have more := extend hB m hv (edge _ dom)
    have yn : y ∉ D := fun e ↦ notMem_erase _ _ (sdiff_subset (mem_inter.mp (incl e)).1)
    have zn : σ y ∉ D := fun e ↦ (mem_sdiff.mp (mem_inter.mp (incl e)).2).2 (mem_insert_self ..)
    refine ⟨D,_,size,?_,more.1,more.2,clean_insert hB ?_ (mem_sdiff.mpr ⟨dom,yn⟩)
      (fun a ↦ (mem_sdiff.mp (sdiff_subset a)).2 hy)
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,miss⟩,zn⟩)⟩
    · intro i hi
      specialize incl hi
      simp only [mem_inter,mem_sdiff,mem_erase,mem_insert] at incl ⊢
      tauto
    have r : ((A \ X) \ D).erase y = (A.erase y \ X) \ D := by
      ext; simp [and_assoc]
    have c : ((A \ Y) \ D).erase (σ y) = (A.erase y \ insert (σ y) (Y.erase y)) \ D := by
      ext i
      by_cases h : i = y
      · simp [h,hy]
      simp [h,and_assoc,and_left_comm]
    rwa [r,c]

end GroupOptimization.GeneralDeltaIP.Flow.Equality
