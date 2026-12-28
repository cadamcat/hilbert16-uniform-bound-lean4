import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # The source-seed recipe of a frame polynomial

Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

private def optionFinSuccEquiv (N : ℕ) : Option (Fin N) ≃ Fin (N + 1) where
  toFun
    | none => Fin.last N
    | some i => i.castSucc
  invFun i := if h : i.val < N then some ⟨i.val, h⟩ else none
  left_inv := by
    intro x
    cases x with
    | none => simp [Fin.val_last]
    | some i => simp [i.isLt]
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val < N
    · simp [h]
    · have hi : i.val = N :=
        Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h)
      simp [hi, Fin.val_last]

private theorem packetEvaluationCoreCastLift
    {C Q : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (h : C = Q) (E : PacketEvaluation C T) :
    (cast (congrArg (fun P => PacketEvaluation P T) h) E).lift = E.lift := by
  cases h
  rfl

/- Proof sketch. Sources: the inputs' sources, input by input, then the library's context source:
`sourceCount := (∑ e, (L.recipe (index e)).sourceCount) + 1`, `σ none := Fin.last _`,
`σ (some x) := Fin.castSucc (finSigmaFinEquiv x)` (an equivalence, e.g. through `Equiv.optionEquivSumPUnit`,
`finSigmaFinEquiv`, `finSumFinEquiv`), `source x := Option.elim (σ.symm x) L.contextSource
(fun y => (L.recipe (index y.1)).source y.2)`; the two source clauses by `Equiv.symm_apply_apply`. The result ignores
the context source's evaluation (it reads `E` and the inputs' results); the context source is there so that joint
estimates with the polynomial can include the context's own (its background raws).
The inputs and the context have the same band lifts on the frame overlay.
Apply `framePolyOverlayEvaluation` there, retaining its full rooms and its lifts.
Seeds: at a state `h`, choose `L.seeds (index e) h` for each input and `L.contextSeeds h` for the context source, and
index them through `σ`; their `Good` and lifts are those seeds'. Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
/-- **The recipe of a frame polynomial.** At any preparation `prepare'` that contains the library's preparation of a
request `Q R` refining the polynomial's source request at `R`, the polynomial core has a source-seed recipe whose
sources are the inputs' recipe sources, input by input, and the context's source, and whose seeds at the context's
states are theirs.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
def literalPolynomialSeedRecipe {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (prepare' : PacketRequest m n k b → PacketRequest m n k b)
    (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R)) :
    {ρ : SeedRecipe Src prepare' refines' (framePolyAtom A p) //
      ∃ (σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin ρ.sourceCount),
      (∀ e y, ρ.source (σ (some ⟨e, y⟩)) = (L.recipe (index e)).source y) ∧
        ρ.source (σ none) = L.contextSource ∧ FrameStateSeeds D Src prepare' refines' ρ} := by
  classical
  let N : ℕ := ∑ e : Fin s, (L.recipe (index e)).sourceCount
  let eFin : (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin N := finSigmaFinEquiv
  let σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin (N + 1) :=
    (Equiv.optionCongr eFin).trans (optionFinSuccEquiv N)
  let optionSource : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) → β :=
    fun o => Option.elim o L.contextSource fun q => (L.recipe (index q.1)).source q.2
  let sourceFn : Fin (N + 1) → β := fun x => optionSource (σ.symm x)
  have hsourceInput : ∀ e y,
      sourceFn (σ (some ⟨e, y⟩)) = (L.recipe (index e)).source y := by
    intro e y
    dsimp [sourceFn]
    rw [Equiv.symm_apply_apply]
    rfl
  have hsourceContext : sourceFn (σ none) = L.contextSource := by
    dsimp [sourceFn]
    rw [Equiv.symm_apply_apply]
    rfl
  let buildTarget :
      ∀ (R' O : PacketRequest m n k b) (hPO : (prepare' R').Refines O)
        (T : PacketTest F n b O) (E : PacketEvaluation C T)
        (Es : ∀ x, PacketEvaluation (Src (sourceFn x)).core T)
        (hEs : ∀ x sign j, (Es x).lift sign j = E.lift sign j),
        {out : PacketEvaluation (framePolyCore A p)
          (T.weaken (PacketRequest.frameOverlay_refines_right ((refines' R').trans hPO))) //
          ∀ sign j, out.lift sign j = E.lift sign j} := by
    intro R' O hPO T E Es hEs
    let X := Q R'
    have hXprep : (prepare X).Refines O := (hQprep R').trans hPO
    have hXO : X.Refines O := (refines X).trans hXprep
    let hbaseO : (X.frameOverlay O).Refines O := PacketRequest.frameOverlay_refines_right hXO
    let Tbase := T.weaken hbaseO
    have hsourceCore : ∀ e y,
        (Src (sourceFn (σ (some ⟨e, y⟩)))).core =
          (Src ((L.recipe (index e)).source y)).core := by
      intro e y
      exact congrArg (fun z => (Src z).core) (hsourceInput e y)
    let sourceEs : ∀ e y,
        PacketEvaluation (Src ((L.recipe (index e)).source y)).core T := fun e y =>
      cast (congrArg (fun P => PacketEvaluation P T) (hsourceCore e y))
        (Es (σ (some ⟨e, y⟩)))
    have hsourceBands : ∀ e y sign j, (sourceEs e y).lift sign j = E.lift sign j := by
      intro e y sign j
      change (cast (congrArg (fun P => PacketEvaluation P T) (hsourceCore e y))
        (Es (σ (some ⟨e, y⟩)))).lift sign j = E.lift sign j
      exact (congrFun (congrFun (packetEvaluationCoreCastLift (hsourceCore e y)
        (Es (σ (some ⟨e, y⟩)))) sign) j).trans
          (hEs (σ (some ⟨e, y⟩)) sign j)
    let inputResult : ∀ e, PacketEvaluation (A.core e) Tbase := fun e =>
      cast (congrArg (fun P => PacketEvaluation P Tbase) (hindex e))
        ((L.recipe (index e)).target X O hXprep T E
          (sourceEs e) (fun y sign j => hsourceBands e y sign j))
    have inputBands : ∀ e sign j, (inputResult e).lift sign j = E.lift sign j := by
      intro e sign j
      change (cast (congrArg (fun P => PacketEvaluation P Tbase) (hindex e))
        ((L.recipe (index e)).target X O hXprep T E
          (sourceEs e) (fun y sign j => hsourceBands e y sign j))).lift sign j = E.lift sign j
      exact (congrFun (congrFun (packetEvaluationCoreCastLift (hindex e)
        ((L.recipe (index e)).target X O hXprep T E
          (sourceEs e) (fun y sign j => hsourceBands e y sign j))) sign) j).trans
            ((L.recipe (index e)).target_lifts X O hXprep T E (sourceEs e)
              (fun y sign j => hsourceBands e y sign j) sign j)
    have bands (e : Fin s) : (inputResult e).lift = (E.weaken hbaseO).lift :=
      funext fun sign => funext (inputBands e sign)
    let out := framePolyOverlayEvaluation A p R' X O (hQ R') hXO
      ((refines' R').trans hPO) T (E.weaken hbaseO) inputResult bands
    exact ⟨out, fun _ _ => rfl⟩
  let ρ : SeedRecipe Src prepare' refines' (framePolyAtom A p) := {
    sourceCount := N + 1
    source := sourceFn
    target := fun R' O hPO T E Es hEs =>
      (buildTarget R' O hPO T E Es hEs).1
    target_lifts := fun R' O hPO T E Es hEs sign j =>
      (buildTarget R' O hPO T E Es hEs).2 sign j
  }
  refine ⟨ρ, ⟨σ, hsourceInput, hsourceContext, ?_⟩⟩
  · intro h
    obtain ⟨ctxEval, hctxGood, hctxLift⟩ := L.contextSeeds h
    let ctxIndex : Fin (SeedRecipe.context Src prepare refines L.contextSource).sourceCount :=
      ⟨0, by simp [SeedRecipe.context]⟩
    let inputEval : ∀ e, ∀ y : Fin (L.recipe (index e)).sourceCount,
        PacketEvaluation (Src ((L.recipe (index e)).source y)).core
          ((D.availability.state h).family.test ()) :=
      fun e => Classical.choose (L.seeds (index e) h)
    have inputProps : ∀ e,
        (∀ y, (Src ((L.recipe (index e)).source y)).Good
          (D.availability.state h).request ((D.availability.state h).family.test ())
          (inputEval e y)) ∧
        ∀ y sign j, (inputEval e y).lift sign j =
          ((D.availability.state h).evaluation ()).lift sign j := by
      intro e
      exact Classical.choose_spec (L.seeds (index e) h)
    let optionEval : ∀ (o : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount)),
        PacketEvaluation (Src (optionSource o)).core ((D.availability.state h).family.test ()) :=
      fun
      | none => ctxEval ctxIndex
      | some q => inputEval q.1 q.2
    have optionGood : ∀ (o : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount)),
        (Src (optionSource o)).Good (D.availability.state h).request
          ((D.availability.state h).family.test ()) (optionEval o) := by
      intro o
      cases o with
      | none => exact hctxGood ctxIndex
      | some q => exact (inputProps q.1).1 q.2
    have optionLift : ∀ (o : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount))
        (sign : Bool) (j : Fin m),
        (optionEval o).lift sign j = ((D.availability.state h).evaluation ()).lift sign j := by
      intro o sign j
      cases o with
      | none => exact hctxLift ctxIndex sign j
      | some q => exact (inputProps q.1).2 q.2 sign j
    refine ⟨fun x => optionEval (σ.symm x), ?_, ?_⟩
    · intro x
      exact optionGood (σ.symm x)
    · intro x sign j
      exact optionLift (σ.symm x) sign j
/-- The literal polynomial recipe preserves the source indices and state seeds. -/
theorem framePolyRecipe_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (prepare' : PacketRequest m n k b → PacketRequest m n k b)
    (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R)) :
    ∃ (ρ : SeedRecipe Src prepare' refines' (framePolyAtom A p))
      (σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin ρ.sourceCount),
      (∀ e y, ρ.source (σ (some ⟨e, y⟩)) = (L.recipe (index e)).source y) ∧
        ρ.source (σ none) = L.contextSource ∧ FrameStateSeeds D Src prepare' refines' ρ := by
  let recipe := literalPolynomialSeedRecipe D Src prepare refines W L A index hindex p
    prepare' refines' Q hQ hQprep
  obtain ⟨σ, inputs, context, seeds⟩ := recipe.property
  exact ⟨recipe.val, σ, inputs, context, seeds⟩

end Hilbert16.FramePolynomial
