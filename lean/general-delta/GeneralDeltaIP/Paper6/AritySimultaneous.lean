import GeneralDeltaIP.Paper6.ArityReadAll
import GeneralDeltaIP.PortExport.Results
import GeneralDeltaIP.Paper6.ArityReorder

/-! # Exact row space, full rank and componentwise minor formula on the same columns -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

open Replication

variable [Fintype I] [DecidableEq I] [Fintype Y]
  (f : Col (Y := Y) R ≃ Physical n Y)

omit [Fintype I] [Fintype Y] in
theorem integral (i j) : ∃ z : ℤ, output A R e f i j = z := by
  change ∃ z : ℤ, expanded (blocks A R e) (native (fixed A R e)) i (f.symm j) = z
  rcases f.symm j with ⟨d,k⟩|y <;> rcases i with i|i
  · let U := wing R d
    let b := assign A R e d.1
    refine ⟨edge U b 0 i * channel U 0 k + edge U b 1 i * channel U 1 k,?_⟩
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul]
    rfl
  · change ∃ z : ℤ, privateRows (blocks A R e) i ⟨d,k⟩ = z
    simp only [privateRows,of_apply]
    split
    · exact ⟨_,rfl⟩
    exact ⟨0,by simp⟩
  · exact ⟨link (fixed A R e y).1 (fixed A R e y).2 i,rfl⟩
  exact ⟨0,Int.cast_zero.symm⟩

omit [Fintype Y] in
theorem same_rows (ok : ∀ i, (R i).Replaces (A.block i)) (hf : ⇑f = physical R) :
    Display.space (output A R e f) = Display.space A.matrix := by
  ext z
  rw [output,relabel_mem,hf,expanded_mem ok,original]
  exact ⟨fun ⟨x,h⟩ ↦ ⟨_,lower ok h⟩,fun ⟨x,h⟩ ↦ raise ok h⟩

theorem simultaneous : Simultaneous := by
  intro I Y _ _ _ t h m n v A R hd ok
  obtain ⟨f,hf⟩ := physical_equiv ok
  refine ⟨f,hf,?_⟩
  intro s e
  have rows := same_rows (e := e) f ok hf
  have good := good_all (e := e) ok
  have li := full (e := e) hd ok
  have simple := simple_all (e := e) hd ok
  refine ⟨distinct hd ok,good,integralTU _ good,?_,simple,integral f,
    relabel_full _ f (multipleSpectra _ _ good li).1,rows,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha⟩ := isolated _ z hz
    have h := localExport _ (native (fixed A R e)) good z hz a ha
    refine ⟨a,ha,?_⟩
    cases a <;> exact h
  · intro z
    rw [annihilator,annihilator,rows]
  intro b c g C p hc hp
  rw [← rows,output,relabel,spectrum_copies f.symm.surjective]
  exact Signed.outputSpectrum _ _ good li (graph A R e g) g (catalogue g)
    (fun j ↦ simple (g j)) C p hc hp

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
