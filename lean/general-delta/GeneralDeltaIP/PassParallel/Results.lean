import GeneralDeltaChallenges.PassParts
import GeneralDeltaIP.FlexCombine.Results
import GeneralDeltaIP.Parallel.Results

/-! # Passing on both sides of a parallel decomposition

Lift the two local pin sets to their original coordinates. Each side
then loses only its own pins, and the two bounds add.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Gain
open GroupOptimization.GeneralDeltaIP.Flow

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {X : Finset (Fin N)}
    {P Q : Gain.Family}

private theorem liftPins {K : ℕ} (Z : Finset (Fin X.card)) (small : Z.card ≤ K)
    (fit : Fits P (restrictCols (univ \ Z) (restrictCols X T))) :
    ∃ S ⊆ X, S.card ≤ K ∧ Fits P (restrictCols (X \ S) T) := by
  refine ⟨Z.image (X.orderEmbOfFin rfl),?_,card_image_le.trans small,(fits_sdiff X Z).mp fit⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact X.orderEmbOfFin_mem rfl j

private theorem rejoin (sep : Separable T X) {S R : Finset (Fin N)}
    (s : S ⊆ X) (r : R ⊆ univ \ X)
    (left : Fits P (restrictCols (X \ S) T))
    (right : Fits Q (restrictCols ((univ \ X) \ R) T)) :
    Fits (Flow.Parallel P Q) (restrictCols (univ \ (S ∪ R)) T) := by
  let F := (univ : Finset (Fin N)) \ (S ∪ R)
  have l : F ∩ X = X \ S := by
    ext i
    simp only [F,mem_inter,mem_sdiff,mem_univ,true_and,mem_union,not_or]
    exact ⟨fun h ↦ ⟨h.2,h.1.1⟩,fun h ↦ ⟨⟨h.2,fun hi ↦ (mem_sdiff.mp (r hi)).2 h.1⟩,h.1⟩⟩
  have q : F ∩ (univ \ X) = (univ \ X) \ R := by
    ext i
    simp only [F,mem_inter,mem_sdiff,mem_univ,true_and,mem_union,not_or]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨fun hi ↦ h.1 (s hi),h.2⟩,h.1⟩⟩
  have eq : univ \ Wiring.keep F X = Wiring.keep F (univ \ X) := by
    ext i
    simp [Wiring.mem_keep]
  refine ⟨_,restrictCols F T,rfl,Wiring.keep F X,sep.read (F.orderEmbOfFin rfl),?_,?_⟩
  · rw [fits_nested,Wiring.image_keep,l]
    exact left
  rw [eq,fits_nested,Wiring.image_keep,q]
  exact right

theorem passParallel : PassParallel := by
  rintro P Q A B c ⟨K,first⟩ ⟨L,second⟩
  refine ⟨K+L,?_⟩
  intro N h T fit one lim
  obtain ⟨X,sep,left,right⟩ := parallel_of_fit fit
  obtain ⟨⟨oneX,limX⟩,⟨oneY,limY⟩⟩ := sep.sides one lim
  obtain ⟨Z,size,a⟩ := first _ left oneX limX
  obtain ⟨W,bound,b⟩ := second _ right oneY limY
  obtain ⟨S,s,hs,ha⟩ := liftPins Z size a
  obtain ⟨R,r,hr,hb⟩ := liftPins W bound b
  exact ⟨S ∪ R,(card_union_le _ _).trans (Nat.add_le_add hs hr),rejoin sep s r ha hb⟩

private theorem signedParallel (p : SignedClosed P) (q : SignedClosed Q) :
    SignedClosed (Flow.Parallel P Q) := by
  intro N h T fit σ units
  obtain ⟨X,sep,left,right⟩ := parallel_of_fit fit
  exact ⟨_,_,rfl,X,sep.sign σ,
    p _ left (σ ∘ X.orderEmbOfFin rfl) (fun i ↦ units _),
    q _ right (σ ∘ (univ \ X).orderEmbOfFin rfl) (fun i ↦ units _)⟩

theorem together : Together := by
  intro P Q p q
  refine ⟨parallelCopies P Q p.copies q.copies,parallelRestriction P Q p.restrict q.restrict,?_⟩
  intro c
  obtain ⟨A,sa,pa,fa⟩ := p.transfer c
  obtain ⟨B,sb,pb,fb⟩ := q.transfer c
  exact ⟨Flow.Parallel A B,signedParallel sa sb,passParallel P Q A B c pa pb,
    fun a d hd ↦ combine A B a d (fa a d hd) (fb a d hd)⟩

end GroupOptimization.GeneralDeltaIP.Terrain
