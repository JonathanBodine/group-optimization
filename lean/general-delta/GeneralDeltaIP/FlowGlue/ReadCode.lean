import GeneralDeltaIP.FlowGlue.Batch

/-! # Decoding each binary route to a menu choice -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GeneralDeltaIP.FarmLP.Numbering

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

variable {U : Ω → Gadget} {x : ∀ i, Fin (U i).m → ℤ}

private theorem unitCode {u v : ∀ i, Fin (n i)}
    (hu : SP F (fun i ↦ .idx (u i).val)) (hv : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .rat (FlowScalar.unit (u i) (v i))) := by
  refine ((hu.eqFin hv).ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases e : u i = v i <;> simp [FlowScalar.unit,e]

private theorem keyCode (h : SP F (fun i ↦ (U i).input))
    (hx : SP F (fun i ↦ .integerVector (x i))) :
    SP F (fun i ↦ .integerVector ((U i).key (x i))) := by
  have base := h.snd.snd.snd.snd.fst
  refine base.len.vector fun K l k ↦ ?_
  have a : SP K (fun i ↦ .rats fun j ↦
      (inc (U i.1).tail (U i.1).head j (i.2.castAdd (U i.1).n) : ℚ) * (x i.1 j : ℚ)) := by
    refine (hx.len.pull l).vector fun _ r j ↦ ?_
    have u := (h.pull (r.trans l)).snd
    have left := (u.snd.fst.get (i := fun i ↦ i.2) j)
    have right := (u.fst.get (i := fun i ↦ i.2) j)
    have a := unitCode (v := fun i ↦ i.1.2.castAdd (U i.1.1).n) left (k.pull r)
    have b := unitCode (v := fun i ↦ i.1.2.castAdd (U i.1.1).n) right (k.pull r)
    exact ((a.subQ b).mulQ ((hx.pull (r.trans l)).entry j)).congr fun _ ↦ by simp [inc]
  exact (((base.pull l).entry k).addQ a.sumQArray).congr fun _ ↦ by simp [Gadget.key,net]

private theorem priceCode (h : SP F (fun i ↦ (U i).input))
    (hx : SP F (fun i ↦ .integerVector (x i))) :
    SP F (fun i ↦ .rat ((U i).price (x i))) := by
  have cost := h.snd.snd.snd
  exact (cost.snd.snd.addQ (cost.fst.dot hx)).congr fun _ ↦ by simp [Gadget.price,dotProduct]

variable {yes : Ω → Prop} {u : ∀ i, E (D i) → ℤ} {P : ∀ i, Setup (A i) (D i)}

private theorem selectCode {G : Ω → Type} {g : Ω → ℕ} {e : ∀ i, Fin (g i) ≃ G i}
    {M : ∀ i, Menu (G i)}
    (ex : ∀ i, ∃ k, yes i → Read (U i) (M i) (x i) k)
    (h : SP F (fun i ↦ (U i).input)) (hx : SP F (fun i ↦ .integerVector (x i)))
    (m : SP F (fun i ↦ (M i).input (e i))) (hy : SP F (fun i ↦ .bit (decide (yes i)))) :
    SP F (fun i ↦ .idx (Machine.pick (ex i)).val) := by
  have a := keyCode h hx
  have b := priceCode h hx
  refine m.len.selectIndex (R := fun i k ↦ yes i → Read (U i) (M i) (x i) k) ex fun _ l j ↦ ?_
  have item := (m.pull l).get (i := fun i ↦ i.2) j
  have matchKey := (a.len.pull l).all (R := fun i k ↦ (U i.1).key (x i.1) k = (M i.1).q i.2 k)
    fun _ r k ↦ ((((a.pull (r.trans l)).entry k).eqQ ((item.fst.pull r).entry k))).iff
      fun _ ↦ by simp
  exact ((hy.pull l).imp (matchKey.conj (item.snd.snd.leQ (b.pull l)))).iff
    fun _ ↦ by simp [Read,funext_iff]

theorem decode {r : ℕ} (seed : Binary src (fun _ ↦ Seed.seed true))
    (m : Binary src (fun i ↦ menus (T i) (L i).e))
    (h : Binary src (fun i ↦ data (D i)))
    (hu : Binary src (fun i ↦ .pair (.bit (decide (yes i))) (.integerVector (u i))))
    (ok : ∀ i, Valid (A i) (T i) r) (good : ∀ i j, (D i j).Valid (T i j))
    (opt : ∀ i, Optimal (P i).graph (target (A i) (D i) (d i)) (weights (D i)) (u i) (yes i)) :
    ∃ x : ∀ i, Pick (T i), Binary src (fun i ↦ output (T i) (yes i) (x i)) ∧
      ∀ i, yes i → Base (D i) (T i) (u i) (x i) := by
  have ex (i) (j : Fin (s i)) : ∃ k, yes i → Read (D i j) (T i j) (part (u i) j) k := by
    by_cases e : yes i
    · obtain ⟨bit,eq⟩ := (opt i).1 e
      obtain ⟨k,a,b⟩ := (good i j).read _ ((P i).allowed bit eq j)
      exact ⟨k,fun _ ↦ ⟨a.symm,b⟩⟩
    exact ⟨⟨0,(ok i).nonempty j⟩,fun c ↦ (e c).elim⟩
  refine ⟨fun i j ↦ Machine.pick (ex i j),hu.fst.pair ?_,?_⟩
  · refine Binary.map seed (m.pair (h.pair hu)) fun _ a ↦ a.fst.len.vec fun _ l j ↦ ?_
    have all := a.pull l
    exact selectCode (fun i ↦ ex i.1 i.2) (all.snd.fst.get j)
      (unpackCode all.snd.fst all.snd.snd.snd j) (all.fst.get j) all.snd.snd.fst
  intro i e
  obtain ⟨bit,eq⟩ := (opt i).1 e
  exact ⟨fun j ↦ ⟨(P i).allowed bit eq j,(pick_spec (ex i j) e).1⟩,
    fun j ↦ (pick_spec (ex i j) e).2⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
