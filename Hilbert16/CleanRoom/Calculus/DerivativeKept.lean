import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeItems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Realization
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivBoundsTransport
import Hilbert16.IndependentDerivatives.Pending.DerivEvaluate
import Hilbert16.IndependentDerivatives.Pending.DerivGrowthTransport
import Hilbert16.IndependentDerivatives.Pending.DerivRoomFit
import Hilbert16.IndependentDerivatives.Pending.DerivativeCore
import Hilbert16.IndependentDerivatives.Pending.DifferentiatedPositive
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.FringeTailHeldEntries
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.Pending.RootTailShape
import Hilbert16.IndependentDerivatives.RootHeldWithZeros
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeBackstep
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.RootBackstep
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailTransport
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PreparationRooms.Kept
import Hilbert16.PreparationRooms.Pending.OfItemwise
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The derivative of a scalar with its preparation in view

The derivative of a scalar in one slot is built from the root tail of the scalar, differentiated with the owning symbols of the
slot and read at the fringe requests. Its evaluation prepares a request by that tail: the request together with the demand of the
tail at its guarded part. So the preparation reads only the items of the request when the symbols do, and it agrees before the
ceiling for requests which agree before the ceiling when the symbols do.
Source: `03-separation.tex:91–112,1107–1116`; `04-calculus.tex:34–77,95–127,245–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The transports of the owning symbols of one slot which the derivative keeps. -/
def SymbolSources (C : PacketCore Tag F n b) (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k)) : Prop :=
  ∀ q, ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
    Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (S q slot) theta ∧
    Hilbert16.IndependentDerivatives.SymbolBackstepStable (S q slot)

variable (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m) (S : OwningDerivativeSymbols C)
  (slot : ComplexDerivativeSlot (n + k)) (hsource : SymbolSources C S slot)

/-- The symbols of the slot at the bands from the first. -/
def keptSymbols : ∀ q : Fin m, (⟨0, hm⟩ : Fin m) ≤ q → OwningDerivativeSymbol C q slot := fun q _ => S q slot

/-- The factors of the symbols. -/
def keptFactors : ∀ q : Fin m, (⟨0, hm⟩ : Fin m) ≤ q → PacketRequest m n k b → ℝ := fun q _ => (hsource q).choose

theorem keptRoot (sign : Bool) :
    reachableRawPrefix (packetTailCoreOfBase C D hm).atlas.tree sign (Nat.le_of_lt (⟨0, hm⟩ : Fin m).isLt) (0 : Space 0) :=
  reachableRawPrefix_zero (packetTailCoreOfBase C D hm).atlas.tree sign 0

theorem keptSymbols_transport (q : Fin m) (h : (⟨0, hm⟩ : Fin m) ≤ q) :
    Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (keptSymbols C hm S slot q h) (keptFactors C hm S slot hsource q h) :=
  (hsource q).choose_spec.2.1

include hsource in
theorem keptControl : DerivativeProductControl (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) :=
  derivativeProductControl_of_origins (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot)
    (thetaS := keptFactors C hm S slot hsource) (packetTail_factorTransport C D hm) (keptSymbols_transport C hm S slot hsource)

/-- The derivative of the root tail of the scalar with the symbols of the slot. -/
def derivativeTail :
    PacketTailCore C D ⟨0, hm⟩ 0 (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]) :=
  derivativeTailCoreOf (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) (keptRoot C D hm)
    (keptControl C D hm S slot hsource)

/-- The fringe tail of the derivative: the derivative tail read at the fringe requests.
Source: `04-calculus.tex:95–127,245–313,356–402`. -/
def derivativeFringeTail :
    PacketTailCore C D ⟨0, hm⟩ 0 (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]) :=
  fringeTailCoreOf hm (derivativeTail C D hm S slot hsource)

/-- The factor of the truncated derivative tail. -/
def keptTheta (R : PacketRequest m n k b) : ℝ :=
  derivativeSourceMinimum (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) (fun _ => 1) (keptFactors C hm S slot hsource)
    R / 2

theorem keptControls : SourceTruncatedTailFactorTransport (derivativeTail C D hm S slot hsource) (keptTheta C D hm S slot hsource) :=
  (derivativeTail_source_controls (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) (keptRoot C D hm) (fun _ => 1)
    (keptFactors C hm S slot hsource) (fun _ => zero_lt_one) (fun q _ => (hsource q).choose_spec.1)
    (packetTail_factorTransport C D hm) (keptSymbols_transport C hm S slot hsource)).2

theorem keptTruncated : (derivativeTail C D hm S slot hsource).SourceTruncated := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, _, htr⟩ := keptControls C D hm S slot hsource R hR hG W hW ι A E B K hK hside
  exact ⟨TB, htr⟩

theorem keptStable : TailBackstepStable (derivativeFringeTail C D hm S slot hsource) :=
  fringeTail_backstep hm (derivativeTail C D hm S slot hsource)
    (derivativeTail_backstep (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) (keptRoot C D hm)
      (keptControl C D hm S slot hsource) (packetTail_backstep C D hm) (fun q _ => (hsource q).choose_spec.2.2))

/-- The item lists of the derivative. -/
def keptLists : ItemDomainLists m n b := (derivativeFringeTail C D hm S slot hsource).demand_itemFits.choose

/-- The core of the derivative. -/
def keptCore : PacketCore Tag F n b :=
  derivativeTailCore C D hm slot (derivativeTail C D hm S slot hsource) (keptLists C D hm S slot hsource)

def keptCore_spec := derivativeCore_exists_captured C D hm slot (derivativeTail C D hm S slot hsource)
  (keptLists C D hm S slot hsource)

theorem keptCore_cutoff (c : (keptCore C D hm S slot hsource).Cutoff) :
    (keptCore C D hm S slot hsource).cutoff c = C.cutoff (cast rfl c) := rfl

def keptRoomFit := derivRoomFit hm (derivativeFringeTail C D hm S slot hsource) (keptCore C D hm S slot hsource)
  (keptLists C D hm S slot hsource) (derivativeFringeTail C D hm S slot hsource).demand_itemFits.choose_spec
  (fun t U hU => by
    obtain ⟨core, e, -, -, -, -, -, -, -, -, -, -, -, -, hlt, -⟩ := keptCore_spec C D hm S slot hsource
    subst e
    change U ∈ (derivativeTailCore C D hm slot (derivativeTail C D hm S slot hsource) (keptLists C D hm S slot hsource)).transitionDomains t
    rw [hlt t]
    exact List.mem_append_left _ hU)
  (fun x U hU => by
    obtain ⟨core, e, -, -, -, -, -, -, -, -, -, -, -, -, -, hll, -⟩ := keptCore_spec C D hm S slot hsource
    subst e
    change U ∈ (derivativeTailCore C D hm slot (derivativeTail C D hm S slot hsource) (keptLists C D hm S slot hsource)).labelDomains x
    rw [hll x]
    exact List.mem_append_left _ hU)
  (fun u U hU => by
    obtain ⟨core, e, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlu, -⟩ := keptCore_spec C D hm S slot hsource
    subst e
    change U ∈ (derivativeTailCore C D hm slot (derivativeTail C D hm S slot hsource) (keptLists C D hm S slot hsource)).useDomains u
    rw [hlu u]
    exact List.mem_append_left _ (List.mem_append_left _ hU))

def keptEvaluate_exists := derivEvaluate_with_zero hm (derivativeFringeTail C D hm S slot hsource) (keptCore C D hm S slot hsource)
  rfl rfl rfl rfl rfl rfl (keptCore_cutoff C D hm S slot hsource)

/-- The evaluation of the derivative on prepared families. -/
def keptEvaluate := (keptEvaluate_exists C D hm S slot hsource).choose

def keptEvaluate_spec := (keptEvaluate_exists C D hm S slot hsource).choose_spec

def keptBounds := derivBoundsTransport hm (derivativeFringeTail C D hm S slot hsource)
  (fun R => keptTheta C D hm S slot hsource (fringeTailSourceRequest (derivativeTail C D hm S slot hsource).atlas R))
  (fringeTail_truncatedFactorTransport hm (derivativeTail C D hm S slot hsource) (keptTheta C D hm S slot hsource)
    (keptControls C D hm S slot hsource)) (keptStable C D hm S slot hsource) (keptCore C D hm S slot hsource) rfl rfl rfl rfl rfl
  (keptCore_cutoff C D hm S slot hsource) (keptEvaluate C D hm S slot hsource) (keptEvaluate_spec C D hm S slot hsource).1
  (keptEvaluate_spec C D hm S slot hsource).2.2.1
  (fringeTailCoreOf_spec hm (derivativeTail C D hm S slot hsource) (keptTruncated C D hm S slot hsource)).2

variable (hheld : DerivativeTailHeld D S slot)

/-- The evaluation map of the derivative: a request is prepared by the fringe tail of the derivative.
Source: `04-calculus.tex:95–127,245–313,356–402`. -/
def keptMap : LooseEvaluationMap C (keptCore C D hm S slot hsource) where
  prepare := rootPrepare hm (derivativeFringeTail C D hm S slot hsource)
  refines := rootPrepare_refines hm (derivativeFringeTail C D hm S slot hsource)
  controlsLoose := rootPrepare_loose hm (derivativeFringeTail C D hm S slot hsource)
  evaluate := derivEvaluatePrepared hm (derivativeFringeTail C D hm S slot hsource) (keptEvaluate C D hm S slot hsource)
  coverage := derivativeEvaluation_covers hm (derivativeFringeTail C D hm S slot hsource) (keptCore C D hm S slot hsource) rfl
    (keptEvaluate C D hm S slot hsource) (keptEvaluate_spec C D hm S slot hsource).1 (keptEvaluate_spec C D hm S slot hsource).2.2.1
    (keptStable C D hm S slot hsource)
  lifts := fun R => (keptEvaluate_spec C D hm S slot hsource).1.1 R _ (PacketRequest.refines_refl _)
  terminal_lifts := fun R => (keptEvaluate_spec C D hm S slot hsource).2.1 R _ (PacketRequest.refines_refl _)
  evaluateOn := keptEvaluate C D hm S slot hsource
  evaluateOn_lift := (keptEvaluate_spec C D hm S slot hsource).1.1
  evaluateOn_terminalLift := (keptEvaluate_spec C D hm S slot hsource).2.1
  growthTransport := derivGrowthConst hm (derivativeFringeTail C D hm S slot hsource)
  growthTransport_raiseSideWeight := derivGrowthConst_raiseSideWeight hm (derivativeFringeTail C D hm S slot hsource)
  growthControlInvariant := rootTail_shape hm (derivativeFringeTail C D hm S slot hsource)
  sideNeed := derivSideNeed hm (derivativeFringeTail C D hm S slot hsource)
  sideNeed_raiseSideWeight := derivSideNeed_raiseSideWeight hm (derivativeFringeTail C D hm S slot hsource)
  prepare_transitions := rootPrepare_transitions hm (derivativeFringeTail C D hm S slot hsource)
  prepare_held := rootPrepare_keepsHeld hm (derivativeFringeTail C D hm S slot hsource)
    (fringeTailCoreOf_heldWithZeros hm (derivativeTail C D hm S slot hsource) (hheld hm _ _))
  prepare_growthExtension := fun _ _ h => rootPrepare_growthExtension hm (derivativeFringeTail C D hm S slot hsource) h
  prepare_raiseSideWeight := rootPrepare_raiseSideWeight hm (derivativeFringeTail C D hm S slot hsource)
  growthOfBase := derivGrowthTransport hm (derivativeFringeTail C D hm S slot hsource) (keptCore C D hm S slot hsource) rfl
    (keptEvaluate C D hm S slot hsource) (keptEvaluate_spec C D hm S slot hsource).1 (keptEvaluate_spec C D hm S slot hsource).2.2.1
    (keptEvaluate_spec C D hm S slot hsource).2.2.2.1 (keptStable C D hm S slot hsource)
  boundsOfBase := (keptBounds C D hm S slot hsource).toPrepared
  prepare_roomFit := (keptRoomFit C D hm S slot hsource).1
  prepare_keepsIn := PreparationKeepsFittedRoomsIn.of_itemwise (keptRoomFit C D hm S slot hsource).2

/-- The derivative construction with its preparation and its evaluation in view.
Source: `04-calculus.tex:95–127,245–313,356–402`. -/
def derivativeKept : DerivativeConstruction C S slot where
  core := keptCore C D hm S slot hsource
  restriction := {
    backgroundAtlas := rfl
    background := rfl
    logarithm := rfl
    lift := rfl
    real_subset := le_rfl
    cofinal := fun R => ⟨R, R.refines_refl, fun T => Filter.Eventually.of_forall (fun q => T.point_admissible q)⟩ }
  primitiveLift_injective := by
    obtain ⟨core, e, -, -, -, -, -, -, -, -, -, -, -, hprim, -⟩ := keptCore_spec C D hm S slot hsource
    subst e
    exact hprim
  free_domain := rfl
  room := le_rfl
  actual := by
    obtain ⟨core, e, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hactual⟩ := keptCore_spec C D hm S slot hsource
    subst e
    exact hactual
  formal := fun sign => by
    exact ((derivativeTailCoreOf_spec (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) (keptRoot C D hm)
      (keptControl C D hm S slot hsource)).1 sign).trans rfl
  positive := (differentiated_positive C S slot (keptCore C D hm S slot hsource).tree.array fun sign => by
    exact ((derivativeTailCoreOf_spec (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) (keptRoot C D hm)
      (keptControl C D hm S slot hsource)).1 sign).trans rfl).1
  strict_positive := (differentiated_positive C S slot (keptCore C D hm S slot hsource).tree.array fun sign => by
    exact ((derivativeTailCoreOf_spec (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot) (keptRoot C D hm)
      (keptControl C D hm S slot hsource)).1 sign).trans rfl).2
  evaluationMap := keptMap C D hm S slot hsource hheld
  formula := fun sign α hα => (derivativeTail C D hm S slot hsource).formula sign α hα
  source_bounds := keptBounds C D hm S slot hsource
  cutoffType := rfl
  cutoff_eq := keptCore_cutoff C D hm S slot hsource
  evaluate_cutoff := fun R => (keptEvaluate_spec C D hm S slot hsource).1.2.2.2.2 R _ (PacketRequest.refines_refl _)
  roomFit := (keptRoomFit C D hm S slot hsource).1
  prepare_room := (keptRoomFit C D hm S slot hsource).2
  itemLists := by
    obtain ⟨core, e, -, -, -, -, -, -, -, -, -, -, -, -, hlt, hll, hlu, -⟩ := keptCore_spec C D hm S slot hsource
    subst e
    exact ⟨keptLists C D hm S slot hsource, hlt, hll, hlu⟩

theorem derivativeKept_prepare :
    (derivativeKept C D hm S slot hsource hheld).evaluationMap.prepare = rootPrepare hm (derivativeFringeTail C D hm S slot hsource) := rfl

theorem derivativeKept_evaluateOn :
    (derivativeKept C D hm S slot hsource hheld).evaluationMap.evaluateOn = keptEvaluate C D hm S slot hsource := rfl

/-- The fringe tail of the derivative reads only the items of its requests when the symbols do. -/
theorem derivativeFringeTail_itemsRead (items : ∀ q, SymbolItemsRead (S q slot)) :
    TailItemsRead (derivativeFringeTail C D hm S slot hsource) :=
  fringeTailCoreOf_itemsRead hm (derivativeTailCoreOf_itemsRead _ slot _ _ _ (packetTailCoreOfBase_itemsRead hm)
    fun q _ => items q)

/-- The fringe tail of the derivative agrees before the ceiling when the symbols do. -/
theorem derivativeFringeTail_ceilingRead (ceiling : ∀ q, SymbolCeilingRead (S q slot)) :
    TailCeilingRead (derivativeFringeTail C D hm S slot hsource) :=
  fringeTailCoreOf_ceilingRead hm (derivativeTailCoreOf_ceilingRead _ slot _ _ _ (packetTailCoreOfBase_ceilingRead hm)
    fun q _ => ceiling q)

/-- A derivative construction whose preparation reads only the items of a request, and agrees before the ceiling for requests
which agree before the ceiling, when the symbols of the slot do.
Source: `03-separation.tex:91–112,1107–1116`; `04-calculus.tex:34–77,95–127,356–402`. -/
theorem exists_derivativeConstruction_items (items : ∀ q, SymbolItemsRead (S q slot))
    (ceiling : ∀ q, SymbolCeilingRead (S q slot)) :
    (∀ R R' : PacketRequest m n k b, R.SameItems R' →
      ((derivativeKept C D hm S slot hsource hheld).evaluationMap.prepare R).SameItems
        ((derivativeKept C D hm S slot hsource hheld).evaluationMap.prepare R')) ∧
    (∀ R R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
      ((derivativeKept C D hm S slot hsource hheld).evaluationMap.prepare R).SameBeforeCeiling
        ((derivativeKept C D hm S slot hsource hheld).evaluationMap.prepare R')) :=
  ⟨fun _ _ h => rootPrepare_sameItems hm (derivativeFringeTail_itemsRead C D hm S slot hsource items) h,
    fun _ _ h => rootPrepare_sameBeforeCeiling hm (derivativeFringeTail_ceilingRead C D hm S slot hsource ceiling) h⟩

#print axioms derivativeKept
#print axioms exists_derivativeConstruction_items

end Hilbert16.CleanRoom.JointGrowth
