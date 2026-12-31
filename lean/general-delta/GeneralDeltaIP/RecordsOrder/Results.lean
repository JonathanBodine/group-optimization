import GeneralDeltaChallenges.RecordsOrder
import GeneralDeltaIP.RecordsThin.Results

/-! # Uniform positions and readings from the two thinned lists -/

namespace GroupOptimization.GeneralDeltaIP.Records

open Relations
open scoped Classical

theorem decode : Decode := by
  rintro I J K n m k P r v apart e size ⟨diag,upper⟩
  constructor
  · constructor
    · intro i j a
      exact congrArg (fun x ↦ x.1.1 a) (diag i j)
    · intro i j a b
      exact decide_eq_decide.mp (congrArg (fun x ↦ x.1.2 a b) (diag i j))
    · intro i j u w ij uw a b
      exact decide_eq_decide.mp (congrArg (fun x ↦ x.1.2 a b) (upper i j u w ij uw))
    · exact fun _ _ lt ↦ apart _ _ (e.strictMono lt)
  · let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,size⟩
    refine ⟨block P r v (e a) (e b),block P r v (e a) (e a),block P r v (e b) (e a),?_,?_⟩
    · exact fun i ↦ congrArg (fun x ↦ x.2.1) (diag i a)
    · intro i j ij
      have eq := upper i j a b ij (show 0 < 1 by decide)
      exact ⟨congrArg (fun x ↦ x.2.1) eq,congrArg (fun x ↦ x.2.2) eq⟩

theorem arrange : Arrange := by
  intro I K S T _ _ _ _ t size
  let chart (X Y : Type) :=
    ((Y → Fin 4) × (Y → Y → Bool)) × (X → Bits Y) × (X → Bits Y)
  let cross := (K → T → Bool) × (I → Bits T) × (S → Bits K)
  obtain ⟨m,l,pick⟩ := thinBoth (chart I K) (chart S T) cross t t (by omega)
  refine ⟨m,l,?_⟩
  intro J n P r v s w apartV apartW dis
  obtain ⟨e,d,left,right,uniform⟩ := pick (chartCode P r v) (chartCode P s w)
    (bothCode P r v s w)
  obtain ⟨ordered,blocks⟩ := decode P s w apartW d size right
  refine ⟨e,d,(decode P r v apartV e size left).1,ordered,?_,?_,?_,blocks⟩
  · intro i j u z a b
    exact ⟨dis _ _ a b,decide_eq_decide.mp
      (congrArg (fun x ↦ x.1 a b) (uniform i j u z))⟩
  · exact fun i j u z ↦ congrArg (fun x ↦ x.2.1) (uniform i j u z)
  · exact fun i j u z ↦ congrArg (fun x ↦ x.2.2) (uniform j i z u)

end GroupOptimization.GeneralDeltaIP.Records
