import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.CutoffJetAgreement
import Hilbert16.FramePolynomial.Pending.FramePolyJoint
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.ResponseWindows
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RequestRooms.AngularRooms
/-!
# Planned estimates of the frame polynomial core

Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:46–77,95–127,228–231,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The equivalence `Option (Fin N) ≃ Fin (N + 1)` sending `none` to the last index. -/
private def optionFinSuccEquivLast (N : ℕ) : Option (Fin N) ≃ Fin (N + 1) where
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

/-- The source-seed recipe of the frame polynomial: its sources are the inputs' recipe sources and the context's
source, and its targets are the polynomial evaluations of the inputs' results on the overlay tests.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
private theorem framePolyRecipeSeeds {C : PacketCore Tag F n b} (D : PacketData C)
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
  classical
  let N : ℕ := ∑ e : Fin s, (L.recipe (index e)).sourceCount
  let eFin : (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin N := finSigmaFinEquiv
  let σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin (N + 1) :=
    (Equiv.optionCongr eFin).trans (optionFinSuccEquivLast N)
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
    let hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R')).Refines
        (X.frameOverlay O) := by
      have h := PacketRequest.overlay_refines_left (hQ R') hXO
      have hn : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R')).normalizations ⊆
          X.normalizations := (hQ R').2.2.2.2.2.2.2.1
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hn,
        h.2.2.2.2.2.2.2.2⟩
    have hRcl : R'.Refines (polyTransitionClosure A p R') :=
      polyTransitionClosure_refines A p R'
    have hpoly : (polyTransitionClosure A p R').Refines
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p R')) :=
      polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R')
    have hSO : (polyTransitionClosure A p R').Refines (X.frameOverlay O) :=
      hpoly.trans hsrc
    have hR'X : R'.Refines X := hRcl.trans (hpoly.trans (hQ R'))
    have hWbase : (R'.frameOverlay O).Refines (X.frameOverlay O) := by
      rcases hR'X with ⟨hl, _, hd, hu, _, _, ht, hn, _, _, _, _, _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hl
      · simp [PacketRequest.frameOverlay, PacketRequest.overlay]
      · simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hd
      · simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hu
      · simp [PacketRequest.frameOverlay, PacketRequest.overlay]
      · intro j
        simp [PacketRequest.frameOverlay, PacketRequest.overlay]
      · simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using ht
      · simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hn
      · simp [PacketRequest.frameOverlay, PacketRequest.overlay]
      · simp [PacketRequest.frameOverlay, PacketRequest.overlay]
      · simp [PacketRequest.frameOverlay, PacketRequest.overlay]
      · simp [PacketRequest.frameOverlay, PacketRequest.overlay]
      · simp [PacketRequest.frameOverlay, PacketRequest.overlay]
    have hlabels : (R'.frameOverlay O).labels ⊆ (polyTransitionClosure A p R').labels := by
      simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hRcl.1
    have huses : ∀ u ∈ (R'.frameOverlay O).domainUses,
        u ∈ (polyTransitionClosure A p R').domainUses := by
      simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hRcl.2.2.2.1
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
    let contextResult := E.weaken hbaseO
    have bands : ∀ e, (inputResult e).lift = contextResult.lift := fun e => funext fun sign =>
      funext fun j => inputBands e sign j
    let baseEval := polyOrdinaryEvaluationOn A p (polyTransitionClosure A p R') hWbase hlabels huses
      hsrc.1 hsrc.2.2.2.1 hsrc.2.2.2.2.2.2.2.2.2.2.2.2.1 Tbase contextResult inputResult bands
    exact ⟨framePolyEvaluation A p baseEval (contextResult.weaken hWbase)
      (fun e => (inputResult e).weaken hWbase), fun _ _ => rfl⟩
  let ρ : SeedRecipe Src prepare' refines' (framePolyAtom A p) := {
    sourceCount := N + 1
    source := sourceFn
    target := fun R' O hPO T E Es hEs =>
      (buildTarget R' O hPO T E Es hEs).1
    target_lifts := fun R' O hPO T E Es hEs sign j =>
      (buildTarget R' O hPO T E Es hEs).2 sign j
  }
  refine ⟨ρ, σ, hsourceInput, hsourceContext, ?_⟩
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

/-- A test of a frame overlay read at its base request: the overlay keeps the base request's numerical
controls, ordinary room and orders, and a packet test reads only those (not the labels or normalizations). -/
def frameTestRetype {S Q : PacketRequest m n k b}
    (T : PacketTest F n b (S.frameOverlay Q)) : PacketTest F n b Q where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := T.full_ordinary_range
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/-- A controlled test family of a frame overlay read at its base request. -/
def frameTestsRetype {S Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (S.frameOverlay Q) ι) :
    ControlledPacketTests F b Q ι where
  test := fun i => frameTestRetype (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := fun i e he => A.comparisons_diverge i e he
  ordinary_jet_bound := fun i j a ha u hu => A.ordinary_jet_bound i j a ha u hu
  positive_jet_small := fun i j a ha0 ha u hu => A.positive_jet_small i j a ha0 ha u hu
  backgroundControl := fun i sign j l => A.backgroundControl i sign j l
  background_domain := fun i sign j l => A.background_domain i sign j l
  background_value := fun i sign j l => A.background_value i sign j l
  background_reference := fun i sign j l u => A.background_reference i sign j l u
  background_bound := fun i sign j l => A.background_bound i sign j l
  geometry_bound := fun i => A.geometry_bound i
  geometry_error := A.geometry_error
  geometry_error_bound := fun i u => A.geometry_error_bound i u
  individual_return := fun W hW hb i => A.individual_return W hW hb i
  ordinary_derivative_taylor := A.ordinary_derivative_taylor
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun i => hK i⟩
  ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift; ⟨C, fun i => hC i⟩

/-- The frame overlay changes finite items on both sides of the literal cut. -/
theorem frameTestsRetype_admitted {C : PacketCore Tag F n b} {S Q : PacketRequest m n k b} {ι : Type}
    (carrier : FamilyCarrier C) {reserve : ℝ}
    {A : ControlledPacketTests F b (S.frameOverlay Q) ι}
    (admission : FamilyAdmittedAt carrier A reserve) :
    FamilyAdmittedAt carrier (frameTestsRetype A) reserve := by
  obtain ⟨angular, carried, nonnegative, ⟨earlier⟩⟩ := admission
  let long := Q.familyAdmission reserve nonnegative
  let B := frameTestsRetype (S := S) (Q := long) earlier.reference
  have held := earlier.admitted.2
  refine ⟨angular, ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩,
    nonnegative, ⟨⟨B, ⟨earlier.admitted.1, ⟨held.tuned, held.side_power, held.references, held.taylor⟩⟩, ?_⟩⟩⟩
  intro i
  exact congrArg (frameTestRetype (S := S) (Q := Q)) (earlier.reads i)

#print axioms frameTestsRetype_admitted

/-- A flag evaluation of the polynomial core read as a flag evaluation of the base core on the retyped test:
the polynomial core keeps the base backgrounds, logarithms and first band, and its context cutoff
injection recovers the base cutoff rules. -/
def frameFlagToBase {C : PacketCore Tag F n b} {A : PacketTuple C s} {p : PacketPolynomial s}
    {S Q : PacketRequest m n k b} {T : PacketTest F n b (S.frameOverlay Q)}
    (E : PacketFlagEvaluation (framePolyCore A p) T) :
    PacketFlagEvaluation C (frameTestRetype T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background := fun sign j l => E.background sign j l
  logarithm := fun sign j l => E.logarithm sign j l
  background_lift := fun sign j l => E.background_lift sign j l
  logarithm_lift := fun sign j l => E.logarithm_lift sign j l
  background_identity := fun sign j l z hz => E.background_identity sign j l z hz
  logarithm_identity := fun sign j l z hz => E.logarithm_identity sign j l z hz
  cutoffDomain := fun c => E.cutoffDomain (Sum.inl c)
  cutoff := fun c => E.cutoff (Sum.inl c)

/-- Transport of a lifted evaluation along an equality of its input functions. -/
private def liftedReinput {Tg : Type} {d : ℕ} {g : LiftedFunction Tg d} {D : Set ℂ}
    {I I' : ℂ → ComplexSpace d} (h : I = I') (E : LiftedEvaluation g D I) :
    LiftedEvaluation g D I' :=
  h ▸ E

private theorem liftedReinput_lift {Tg : Type} {d : ℕ} {g : LiftedFunction Tg d} {D : Set ℂ}
    {I I' : ℂ → ComplexSpace d} (h : I = I') (E : LiftedEvaluation g D I) :
    (liftedReinput h E).lift = E.lift := by
  subst h
  rfl

/-- `SameInputs` is transitive (its clauses are equalities of path data and ordinary values). -/
private theorem sameInputsTrans {R R' R'' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} {V : PacketTest F n b R''}
    (h₁ : T.SameInputs U) (h₂ : U.SameInputs V) : T.SameInputs V := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h₁
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := h₂
  exact ⟨a₁.trans b₁, a₂.trans b₂, a₃.trans b₃, a₄.trans b₄, a₅.trans b₅, a₆.trans b₆⟩

/-- Two evaluations of one lifted function with the same lift and the same input agree on their jets on
their common domain (the standard jet agreement of lifted evaluations, through the representatives). -/
private theorem frameLiftedJetAgree {Tg : Type} {d : ℕ} {g : LiftedFunction Tg d}
    {D₁ D₂ : Set ℂ} {I₁ I₂ : ℂ → ComplexSpace d}
    (E₁ : LiftedEvaluation g D₁ I₁) (E₂ : LiftedEvaluation g D₂ I₂)
    (hL : E₁.lift = E₂.lift) (hI : I₁ = I₂) (z : ℂ) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (word : List (ComplexDerivativeSlot d)) :
    E₁.jet word z = E₂.jet word z := by
  subst hI
  obtain ⟨W, s, _, hzW, htag, hlocal⟩ := E₁.locally_represented z hz₁
  let hr : RepresentativeAt g E₁.lift (I₁ z) := ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag⟩
  let hr2 : RepresentativeAt g E₂.lift (I₁ z) := ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag.trans hL⟩
  let hr2' : RepresentativeAt g E₁.lift (I₁ z) := ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag⟩
  have e1 := Hilbert16.PacketCalculus.evaluation_jet_at_representative E₁ hz₁ hr word
  have e2 := Hilbert16.PacketCalculus.evaluation_jet_at_representative E₂ hz₂ hr2 word
  exact e1.trans ((Hilbert16.PacketCalculus.representative_jet_eq g hr hr2' word).trans e2.symm)

/-- The rooms the frame polynomial data asks of a family on its plan: the context's rooms of the family read at
the base request (the family handed to the context's planned response and seeds).
Source: 03-separation.tex:91–105; 04-calculus.tex:46–52. -/
def framePolyFamilyRooms {C : PacketCore Tag F n b} (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R)) :
    ∀ (R : PacketRequest m n k b) (ι' : Type),
      ControlledPacketTests F b (framePolyPlan A p D prepare refines Q hQ R).working ι' → Prop :=
  fun R ι' A' => D.familyRooms (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R) ι'
    (frameTestsRetype (S := (framePolyControlPlan A p D R).working)
      (Q := (D.plan (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R)).working) A')

/-- The frame polynomial plan asks its responses on every family in the angular rooms of its
request that the frame polynomial core evaluates: the base datum asks them on the same tests.
Source: `04-calculus.tex:34–52`; `03-separation.tex:91–99`. -/
theorem framePolyFamilyRooms_angular {C : PacketCore Tag F n b} (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) (ι' : Type)
    (A' : ControlledPacketTests F b (framePolyPlan A p D prepare refines Q hQ R).working ι')
    (admission : FamilyAdmittedAt D.carrier A'
      (D.familyReserve (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R)))
    (E : ∀ i, PacketFlagEvaluation (framePolyCore A p) (A'.test i)) :
    framePolyFamilyRooms D prepare refines A p Q hQ R ι' A' :=
  D.familyRooms_angular (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R) ι'
    (frameTestsRetype A') (frameTestsRetype_admitted D.carrier admission)
    (fun i => frameFlagToBase (E i))

/-- One request of the planned family: the response of the frame polynomial to a controlled family `A'` on the
frame overlay of the polynomial's working request, with the three clauses of the statement. -/
private theorem framePolyFrameStep {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (hseeds : FramePlannedSeeds D Src)
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (R : PacketRequest m n k b) (ι' : Type)
    (A' : ControlledPacketTests F b (framePolyPlan A p D prepare refines Q hQ R).working ι')
    (h : A'.Covers (framePolyPlan A p D prepare refines Q hQ R).comparisons)
    (hr : framePolyFamilyRooms D prepare refines A p Q hQ R ι' A')
    (E : ∀ i, PacketFlagEvaluation (framePolyCore A p) (A'.test i)) :
    ∃ r : FlagPacketResponse A' E,
      (∀ t ht, (r.bounds.transition t ht).truncation =
        (framePolyPlan A p D prepare refines Q hQ R).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (r.bounds.background_transition l sign j t ht matchAt).truncation =
        (framePolyPlan A p D prepare refines Q hQ R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ L' : PacketRequest m n k b, L'.GrowthExtension R →
        PacketLabelGrowth r.family r.evaluation L' (g L')) := by
  classical
  let Wk := (framePolyControlPlan A p D R).working
  let base := framePolyBase prepare (Q Wk) R
  let O := (D.plan base).working
  have hWO : Wk.Refines O := framePolyControl_refines_base A p D prepare refines Q hQ R
  have hPO : (prepare (Q Wk)).Refines O :=
    (framePolyBase_refines prepare (Q Wk) R).trans (D.plan base).refines
  have hQW : (Q Wk).Refines O := (refines (Q Wk)).trans hPO
  -- the family read at the base request, and its planned response
  let A₀ : ControlledPacketTests F b O ι' := frameTestsRetype A'
  have h₀ : A₀.Covers (D.plan base).comparisons := h
  let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) := fun i => frameFlagToBase (E i)
  obtain ⟨N, kept, hN⟩ := hseeds base ι' A₀ h₀ hr E₀
  choose Es hEsGood hEsLift using hN
  have hinput : ∀ i, (A₀.test i).input = (N.family.test i).input := fun i =>
    funext fun z => (N.same_inputs i).input_eq z
  -- the context evaluation, with the cutoffs of the planned seed `E`
  let Ectx : ∀ i, PacketEvaluation C (N.family.test i) := fun i =>
    { N.evaluation i with
      cutoffDomain := (E₀ i).cutoffDomain
      cutoff := fun c => liftedReinput (hinput i) ((E₀ i).cutoff c) }
  -- the tuple: the context (index `0`) and the inputs (indices `e.succ`)
  let index' : Fin (s + 1) → Option ι := Fin.cons none (fun e : Fin s => some (index e))
  let ρ : ∀ e : Fin (s + 1),
      SeedRecipe Src prepare refines (Option.elim (index' e) (FrameAtom.context C) W) :=
    fun e => SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
      L.recipe (index' e)
  let E₀' : ∀ e x i, PacketEvaluation (Src ((ρ e).source x)).core (N.family.test i) :=
    fun e x i => Es ((ρ e).source x) i
  have hGood : ∀ e x i, (Src ((ρ e).source x)).Good O (N.family.test i) (E₀' e x i) :=
    fun e x i => hEsGood _ i
  have hE₀ : ∀ e x i sign j, (E₀' e x i).lift sign j = (Ectx i).lift sign j :=
    fun e x i sign j => hEsLift _ i sign j
  obtain ⟨B, hBgrow, hBkeep⟩ :=
    (L.estimates (s + 1) index') (Q Wk) O hPO ⟨base, rfl⟩ ι' N.family Ectx E₀' hGood hE₀
  -- seeds of the joint tuple and of the polynomial
  let seedL : ∀ (e : Fin (s + 1)) (i : ι'),
      PacketEvaluation (Option.elim (index' e) (FrameAtom.context C) W).core
        ((N.family.test i).weaken (PacketRequest.frameOverlay_refines_right hQW)) :=
    fun e i => (ρ e).target (Q Wk) O hPO (N.family.test i) (Ectx i) (fun x => E₀' e x i)
      (fun x sign j => hE₀ e x i sign j)
  have hL0 : ∀ (i : ι') sign j, (seedL 0 i).lift sign j = (Ectx i).lift sign j :=
    fun i sign j => (ρ 0).target_lifts (Q Wk) O hPO (N.family.test i) (Ectx i)
      (fun x => E₀' 0 x i) (fun x sign' j' => hE₀ 0 x i sign' j') sign j
  have hsl : ∀ (e : Fin (s + 1)) (i : ι') sign j, (seedL e i).lift sign j = (seedL 0 i).lift sign j :=
    fun e i sign j => ((ρ e).target_lifts (Q Wk) O hPO (N.family.test i) (Ectx i)
      (fun x => E₀' e x i) (fun x sign' j' => hE₀ e x i sign' j') sign j).trans (hL0 i sign j).symm
  have hG1 : ∀ e : Fin s, B.growthBound e.succ = L.growthBound (index e) :=
    fun e => hBgrow e.succ
  have hG2 : B.growthBound 0 = L.contextGrowthBound := hBgrow 0
  have hrefP : ∀ R' : PacketRequest m n k b, R'.Refines (prepare (Q R')) := fun R' =>
    (((polyTransitionClosure_refines A p R').trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R'))).trans (hQ R')).trans
        (refines (Q R'))
  obtain ⟨ρP, -, -⟩ := framePolyRecipeSeeds D Src prepare refines W L A index hindex p
    (fun R' => prepare (Q R')) hrefP Q hQ (fun R' => PacketRequest.refines_refl _)
  let seedP : ∀ i : ι', PacketEvaluation (framePolyAtom A p).core
      ((N.family.test i).weaken (PacketRequest.frameOverlay_refines_right hWO)) :=
    fun i => ρP.target Wk O hPO (N.family.test i) (Ectx i) (fun x => Es (ρP.source x) i)
      (fun x sign j => hEsLift (ρP.source x) i sign j)
  have hPlift : ∀ (i : ι') sign j, (seedP i).lift sign j = (Ectx i).lift sign j :=
    fun i sign j => ρP.target_lifts Wk O hPO (N.family.test i) (Ectx i)
      (fun x => Es (ρP.source x) i) (fun x sign' j' => hEsLift (ρP.source x) i sign' j') sign j
  have hseedPl : ∀ (i : ι') sign j, (seedP i).lift sign j = (seedL 0 i).lift sign j :=
    fun i sign j => (hPlift i sign j).trans (hL0 i sign j).symm
  -- the product rule
  obtain ⟨B', hB1, hB2, hB3, hB4, hB5⟩ :=
    hrule Wk O hQW hWO N.family (fun e => Option.elim (index' e) (FrameAtom.context C) W) seedL B 0
      rfl Fin.succ (fun e => hindex e) hsl hG1 hG2 (fun _ : Fin 1 => framePolyAtom A p)
      (fun _ => none) (fun _ i => seedP i) (fun _ _ hx => by simp at hx) (fun _ _ => rfl)
      (fun _ i sign j => hseedPl i sign j)
  -- the response
  let hFam := PacketRequest.frameOverlay_refines_right hWO
  let fam := N.family.weaken hFam rfl
  have hinIn : ∀ i, (fam.test i).input = (A'.test i).input := fun i =>
    funext fun z => ((N.same_inputs i).input_eq z).symm
  have hsameI : ∀ i, (A'.test i).SameInputs (fam.test i) := fun i => by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := N.same_inputs i
    exact ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩
  have hcutoff : ∀ c r s, ((framePolyCore A p).cutoff c).value r =
      ((framePolyCore A p).cutoff c).value s := by
    rintro (c | ⟨e, c⟩) r s
    · exact L.context_cutoff_values c r s
    · have hvalues := L.cutoff_values (index e)
      rw [hindex e] at hvalues
      exact hvalues c r s
  obtain ⟨H, provenance, baseReady, outputTime⟩ := N.jointWindow kept
    (B'.bounds 0).threshold (B'.bounds 0).threshold_expressions
  refine ⟨{ family := fam
            evaluation := fun i => B'.evaluation 0 i
            bounds := B'.bounds 0
            same_inputs := hsameI
            domain_subset := fun i sign j _ hz => N.domain_subset i sign j
              ((N.family.test i).weaken_domain_subset hFam hz)
            side_weight := fun i => N.side_weight i
            side_power := fun i => N.side_power i
            epsilon := fun i j => N.epsilon i j
            contours := fun i sign j u hu hu' => N.contours i sign j u (by
              rw [(N.family.test i).geometry.common_start]
              exact ((N.family.test i).commonStart_le_weakenCut hFam).trans_lt hu) hu'
            side_defining := fun i sign j z hz => N.side_defining i sign j z
              ((N.family.test i).weaken_domain_subset hFam hz)
            cutoff_overlap := fun i c word z hz₁ hz₂ =>
              cutoffJet_eq_of_value_eq (hcutoff c)
                ((B'.evaluation 0 i).cutoff c) ((E i).cutoff c)
                (hinIn i) z hz₁ hz₂ word
            threshold := H
            threshold_expressions := provenance
            seed_coverage := fun i z time => (B'.bounds 0).coverage i z (outputTime i _ time)
            retained_threshold_expressions := N.retained_threshold_expressions
            family_threshold_expressions := N.family_threshold_expressions
            family_ready := N.family_ready
            family_logarithm := fun i sign j z hz => N.family_logarithm i sign j z
              ((N.family.test i).weaken_domain_subset hFam hz)
            full_forward_ray := fun i u hu hr sign =>
              (N.family.test i).mem_weaken_domain_of_backstep hFam rfl ( N.full_forward_ray i u hu (baseReady i u hr) sign)
            lifts := fun i sign j =>
              ((B'.same_lifts 0 i sign j).trans (hPlift i sign j)).trans (N.lifts i sign j) },
          ?_, ?_, ?_⟩
  · intro t ht
    exact hB3 0 rfl t ht
  · intro l sign j t ht matchAt
    exact hB4 0 rfl l sign j t ht matchAt
  · intro L' hL'
    have hLW : L'.Refines (framePolyPlan A p D prepare refines Q hQ R).working :=
      hL'.refines.trans (framePolyPlan A p D prepare refines Q hQ R).refines
    have hg := B'.growth 0 L' hLW
    rw [congrFun (hB2 0 rfl) L'] at hg
    exact hg

/-- **Planned estimates of the frame polynomial core.** With seeds of the base packets on responses of the context at
its planned families, every controlled family of the frame polynomial plan has, from every seed evaluation of the
polynomial core, a response with the plan's truncations and the product rule's growth constants.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:46–77,95–127,228–231,245–313. -/
theorem framePolyPlannedEstimates_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (hseeds : FramePlannedSeeds D Src)
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b (framePolyPlan A p D prepare refines Q hQ R).working ι'),
        A'.Covers (framePolyPlan A p D prepare refines Q hQ R).comparisons →
        framePolyFamilyRooms D prepare refines A p Q hQ R ι' A' →
        ∀ E : ∀ i, PacketFlagEvaluation (framePolyCore A p) (A'.test i),
          FlagPacketResponse A' E,
      (∀ R ι' A' h hr E t ht, ((resp R ι' A' h hr E).bounds.transition t ht).truncation =
        (framePolyPlan A p D prepare refines Q hQ R).truncation t ht) ∧
      (∀ R ι' A' h hr E l sign j t ht matchAt,
        ((resp R ι' A' h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          (framePolyPlan A p D prepare refines Q hQ R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι' A' h hr E (L' : PacketRequest m n k b), L'.GrowthExtension R →
        PacketLabelGrowth (resp R ι' A' h hr E).family (resp R ι' A' h hr E).evaluation L' (g L')) := by
  classical
  choose resp hresp using fun (R : PacketRequest m n k b) (ι' : Type)
      (A' : ControlledPacketTests F b (framePolyPlan A p D prepare refines Q hQ R).working ι')
      (h : A'.Covers (framePolyPlan A p D prepare refines Q hQ R).comparisons)
      (hr : framePolyFamilyRooms D prepare refines A p Q hQ R ι' A')
      (E : ∀ i, PacketFlagEvaluation (framePolyCore A p) (A'.test i)) =>
    framePolyFrameStep D Src prepare refines hseeds W L A index hindex p Q g hQ hrule R ι' A' h hr E
  exact ⟨resp,
    fun R ι' A' h hr E t ht => (hresp R ι' A' h hr E).1 t ht,
    fun R ι' A' h hr E l sign j t ht matchAt => (hresp R ι' A' h hr E).2.1 l sign j t ht matchAt,
    fun R ι' A' h hr E L' hL' => (hresp R ι' A' h hr E).2.2 L' hL'⟩

end Hilbert16.FramePolynomial
