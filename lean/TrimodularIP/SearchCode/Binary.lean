import TrimodularIP.Program

/-!
# Binary-time routines on the Paper II integer machine

Size counts register words plus maximum register width. This bounds total
binary storage polynomially (its product is at most the square of the sum).
The bound is only an analysis parameter. It is never inspected by the code.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin

open GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM.Machine Program

def size (v : Value) := v.words + v.width

theorem size_pair (a b : Value) : size (.pair a b) ≤ size a + size b + 1 := by
  simp only [size,Value.words,Value.width]
  omega

variable {Ω Ξ : Type*} {x y z a b : Ω → Value} {n : Ω → ℕ}

def binaryEnv (x : Ω → Value) : Env Ω :=
  make (fun u ↦ size (x u)) x (Small.base.mono fun _ ↦ Nat.le_add_right ..)

def Binary (x y : Ω → Value) := Act (binaryEnv x) y

namespace Binary

theorem finish (h : Binary x y) :
    ∃ (q : ICode) (d e : ℕ), ∀ u, Runs q d e (size (x u)) (x u) (fun out ↦ out = y u) :=
  Act.finish h (accept := fun u out ↦ out = y u) (fun _ ↦ rfl)

theorem of_runs {q : ICode} {d e : ℕ}
    (h : ∀ u, Runs q d e (size (x u)) (x u) (fun out ↦ out = y u)) : Binary x y := by
  choose t v he _ ht hb hv using h
  simp only [one_mul] at ht hb
  refine ⟨q,t,fun u ↦ hv u ▸ he u,⟨d,fun u B _ ↦ ?_⟩,⟨e,fun u B hu ↦ ?_⟩⟩
  · apply (ht u : (t u).time ≤ (size (x u) + 2)^d).trans
    exact Nat.pow_le_pow_left (by change _ ≤ size (x u) + B + 2; omega) _
  · apply (hb u : (t u).bits ≤ (size (x u) + (x u).width + 2)^e).trans
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hu _) _) _

theorem sized (h : Binary x y) : Time (fun u ↦ size (x u)) (fun u ↦ size (y u)) := by
  obtain ⟨_,r⟩ := h
  obtain ⟨e,he⟩ := r.out.2
  refine r.out.1.add (((Small.base.add Small.base).add (.const 2)).pow e |>.mono fun u ↦ ?_)
  apply (he u (x u).width le_rfl).trans
  exact Nat.pow_le_pow_left (by change size (x u) + _ + 2 ≤ size (x u) + size (x u) + 2
                                unfold size; omega) _

theorem rescale {N : Ω → ℕ} {P : Ω → ℕ → Prop} (h : Binary x y)
    (hs : Time N (fun u ↦ size (x u))) :
    ∃ q, Seed.Integral.Runs N P x q y := by
  obtain ⟨q,d,e,hr⟩ := h.finish
  choose t v he _ ht hb hv using hr
  have hw : Time N (fun u ↦ (x u).width) := hs.mono fun _ ↦ Nat.le_add_left ..
  refine ⟨q,t,fun u ↦ hv u ▸ he u,((hs.add (.const 2)).pow d).mono fun u ↦ ?_,
    (((hs.add hw).add (.const 2)).pow e).of_time.mono fun u ↦ ?_⟩
  · simpa using ht u
  simpa using hb u

theorem seq (h : Binary x y) (k : Binary y z) : Binary x z := by
  obtain ⟨_,p⟩ := k.rescale (P := (binaryEnv x).pre) h.sized
  obtain ⟨_,q⟩ := h
  exact ⟨_,q.comp p⟩

theorem pair (h : Binary x y) (k : Binary x z) : Binary x (fun u ↦ .pair (y u) (z u)) :=
  Act.pair h k

theorem fst (h : Binary x (fun u ↦ .pair (y u) (z u))) : Binary x y := Act.fst h

theorem snd (h : Binary x (fun u ↦ .pair (y u) (z u))) : Binary x z := Act.snd h

theorem arg (a b : Ω → Value) :
    Binary (fun u ↦ .pair (a u) (b u)) (fun u ↦ .pair (a u) (b u)) := Act.arg _ rfl

theorem map (seed : Binary x (fun _ ↦ Seed.seed true)) (h : Binary x y)
    (body : ∀ D : Env Ω, SP D y → SP D z) : Binary x z := mapAct seed h body

theorem congr (h : Binary x y) (e : ∀ u, y u = z u) : Binary x z := actCongr h e

theorem pull (h : Binary x y) (π : Ξ → Ω) :
    Binary (fun i ↦ x (π i)) (fun i ↦ y (π i)) := by
  obtain ⟨q,d,e,hq⟩ := h.finish
  exact of_runs fun i ↦ hq (π i)

theorem split {C : Ω → Prop} [DecidablePred C]
    (h : Binary x (fun u ↦ .bit (decide (C u))))
    (yes : Binary (fun i : {u // C u} ↦ x i.1) (fun i ↦ y i.1))
    (no : Binary (fun i : {u // ¬ C u} ↦ x i.1) (fun i ↦ y i.1)) : Binary x y := by
  obtain ⟨_,p⟩ := h
  exact Seed.Integral.split (E := binaryEnv x) (C := C) p yes no

/-- Single fixed body, polynomial count, simultaneous storage bound.
The iteration number is made available to the body. -/
theorem loop {v : Ω → ℕ → Value}
    (count : Binary x (fun u ↦ .idx (n u))) (init : Binary x (fun u ↦ v u 0))
    (store : Time (fun i : Steps n ↦ size (x i.1)) (fun i ↦ size (v i.1 i.2.val)))
    (body : Binary (fun i : Steps n ↦ .pair (x i.1) (.pair (.idx i.2.val) (v i.1 i.2.val)))
      (fun i ↦ v i.1 (i.2.val+1))) :
    Binary x (fun u ↦ v u (n u)) := by
  let E := binaryEnv x
  have hn : Time E.N n := indexBound count
  have hi : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ size (.idx i.2.val)) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  have hs : Time (fun i : Steps n ↦ E.N i.1)
      (fun i ↦ size (.pair (x i.1) (.pair (.idx i.2.val) (v i.1 i.2.val)))) := by
    refine ((Small.base.add ((hi.add store).add (.const 1))).add (.const 1)).mono fun i ↦ ?_
    exact (size_pair ..).trans (Nat.add_le_add_right (Nat.add_le_add_left (size_pair ..) _) _)
  obtain ⟨p,a,hp,ht,hw⟩ := count
  obtain ⟨q,b,hq,h₀,w₀⟩ := init
  obtain ⟨r,c,hr,ht',hw'⟩ := body.rescale (P := fun i ↦ E.pre i.1) hs
  have t := (Small.sum (f := fun u i ↦ (c ⟨u,i⟩).time) ht' hn).add ((hn.add (.const 1)).pow 2)
  have w := Small.sup (P := E.pre) (f := fun u i ↦ (c ⟨u,i⟩).bits) hw'
  exact ⟨.loop p q r, fun u ↦ (a u).join ((b u).join (.many fun i ↦ c ⟨u,i⟩)),
    fun u ↦ .loop (y := v u) (hp u) (hq u) fun i ↦ hr ⟨u,i⟩,
    (ht.add ((h₀.add t).add (.const 1))).add (.const 1), hw.max (w₀.max w)⟩

end Binary
end GroupOptimization.TrimodularIP.Margin
