import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.FramePolynomial.Pending.FrameEstimatesOverlay
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-! # Estimates of one scalar at fewer finite demands

The estimates of a scalar at the finite demands of a request contain those at every smaller list of demands with the
same numerical controls, on the same family. The sources, costs, truncations and normalizations are unchanged.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:34–77,95–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.RequestBoundsRestriction Hilbert16.Blueprint.FrameEstimateRestriction

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
  {O R S : PacketRequest m n k b} {ι : Type}

/-- A test with fewer finite demands is the weakened test. -/
theorem withItems_weaken_test (T : PacketTest F n b O) (h : (O.withItems S).Refines (O.withItems R)) :
    (T.withItems R).weaken h = T.withItems S := by
  have same : ((T.withItems R).weaken h).geometry = T.geometry :=
    restrict_self T.geometry _ ((T.withItems R).commonStart_le_weakenCut h) T.geometry_backstep.symm
  cases T
  dsimp only [PacketTest.withItems, PacketTest.weaken] at same ⊢
  congr 1

/-- A family with fewer finite demands is the weakened family. -/
theorem withItems_weaken (A : ControlledPacketTests F b O ι) (h : (O.withItems S).Refines (O.withItems R)) :
    (A.withItems R).weaken h rfl = A.withItems S := by
  have tests (i : ι) := withItems_weaken_test (A.test i) h
  cases A
  dsimp only [ControlledPacketTests.withItems, ControlledPacketTests.weaken]
  congr 1 <;> exact funext tests

/-- A request at common controls is contained in its own demands at these controls. -/
theorem refines_withItems_self (h : R.Refines (O.withItems S)) : R.Refines (O.withItems R) := by
  obtain ⟨_, joins, _, _, side, angle, _, _, jet, taylor, backstep, smaller, larger, _⟩ := h
  exact ⟨subset_rfl, joins, subset_rfl, fun _ h => h, side, angle, fun _ h => h, subset_rfl, jet, taylor, backstep,
    smaller, larger, fun _ h => h⟩

/-- The demands of a request which is contained in given demands at the same controls. -/
theorem withItems_refines_of (h : R.Refines (O.withItems S)) : (O.withItems R).Refines (O.withItems S) := by
  obtain ⟨labels, _, words, uses, _, _, transitions, normalizations, _, _, _, _, _, named⟩ := h
  exact ⟨labels, subset_rfl, words, uses, le_rfl, fun _ => le_rfl, transitions, normalizations, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl, named⟩

/-- The second evaluation reads the backgrounds, the logarithms and the raw functions of the background trees of the
first one. Source: `04-calculus.tex:101–109,141–158,280–313`. -/
structure ReadsBackgrounds {K K' : PacketCore Tag F n b} {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {T' : PacketTest F n b R'} (E : PacketEvaluation K T) (E' : PacketEvaluation K' T') : Prop where
  background : ∀ sign j l word z, (E'.background sign j l).jet word z = (E.background sign j l).jet word z
  logarithm : ∀ sign j l word z, (E'.logarithm sign j l).jet word z = (E.logarithm sign j l).jet word z
  domain : ∀ l sign α, E'.backgroundRawDomain l sign α = E.backgroundRawDomain l sign α
  raw : ∀ l sign α word z, (E'.backgroundRaw l sign α).jet word z = (E.backgroundRaw l sign α).jet word z

section Estimates

variable {A : ControlledPacketTests F b R ι} {A' : ControlledPacketTests F b S ι}

/-- The estimates `B'` of a scalar at a smaller request read the estimates `B` of the same scalar.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:34–77,95–127,407–429`. -/
structure ReadsEstimates {E : ∀ i, PacketEvaluation K (A.test i)} (B : DifferentiatedPacketBounds A E)
    {E' : ∀ i, PacketEvaluation K (A'.test i)} (B' : DifferentiatedPacketBounds A' E') : Prop where
  lift : ∀ i, (E' i).lift = (E i).lift
  cutoffDomain : ∀ i c, (E' i).cutoffDomain c = (E i).cutoffDomain c
  cutoff : ∀ i c word z, ((E' i).cutoff c).jet word z = ((E i).cutoff c).jet word z
  backgrounds : ∀ i, ReadsBackgrounds (E i) (E' i)
  threshold : B'.threshold = B.threshold
  transition : ∀ t ht ht', (B'.transition t ht').truncation = (B.transition t ht).truncation
  background : ∀ l sign j t ht ht' matchAt, (B'.background_transition l sign j t ht' matchAt).truncation =
    (B.background_transition l sign j t ht matchAt).truncation
  growth : ∀ L g, PacketLabelGrowth A E L g → PacketLabelGrowth A' E' L g
  column : ∀ i v, SafeColumn (E i) B.threshold B.constant v → SafeColumn (E' i) B'.threshold B'.constant v
  columnGrowth : ∀ i c z, ColumnGrowth R (E i) c z → ColumnGrowth S (E' i) c z
  losses : NumericalSourceLossesOn E B → NumericalSourceLossesOn E' B'
  source : ∀ src : PacketSourceIndex B'.toUniformPacketBounds, ∃ old : PacketSourceIndex B.toUniformPacketBounds,
    old.member = src.member ∧ old.sign = src.sign ∧ old.band = src.band ∧
      src.term.mechanism.joinIndex = old.term.mechanism.joinIndex ∧ src.term.cost = old.term.cost ∧
      B'.joinReserve * (src.term.precision * src.term.costLower) =
        B.joinReserve * (old.term.precision * old.term.costLower) ∧ ∀ z ∈ src.active, z ∈ old.active
  factors : ∀ ε c i sign j z cost, NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c i sign j z cost →
    NumericalLossFactorsAt B'.toUniformPacketBounds B'.fixedSourceLossData ε c i sign j z cost
  join_factors : ∀ ε c w i sign j z,
    NumericalJoinLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c w i sign j z →
      NumericalJoinLossFactorsAt B'.toUniformPacketBounds B'.fixedSourceLossData ε c w i sign j z

/-- Every estimate has its restriction to a smaller request with the same numerical controls. -/
def RestrictsTo (A : ControlledPacketTests F b R ι) (A' : ControlledPacketTests F b S ι)
    (K : PacketCore Tag F n b) : Prop :=
  ∀ (E : ∀ i, PacketEvaluation K (A.test i)) (B : DifferentiatedPacketBounds A E),
    ∃ (E' : ∀ i, PacketEvaluation K (A'.test i)) (B' : DifferentiatedPacketBounds A' E'), ReadsEstimates B B'

/-- A smaller request with the same numerical controls reads the restricted estimates on two weakenings of a family. -/
theorem restrictsTo_inner (A : ControlledPacketTests F b O ι) (outer : R.Refines O) (last : R.taylorOrder = O.taylorOrder)
    (whole : S.Refines O) (small : S.Refines R) (collar : S.collarWindowConstant = R.collarWindowConstant)
    (safe : S.safeIntervalLength = R.safeIntervalLength) (backstep : S.backstep = R.backstep)
    (taylor : S.taylorOrder = O.taylorOrder) : RestrictsTo (A.weaken outer last) (A.weaken whole taylor) K := by
  intro E B
  refine ⟨fun i => (E i).weaken small, restrictBounds A whole small collar safe backstep taylor B, {
    lift := fun _ => rfl
    cutoffDomain := fun _ _ => rfl
    cutoff := fun _ _ _ _ => rfl
    backgrounds := fun _ => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    threshold := rfl
    transition := fun _ _ _ => rfl
    background := fun _ _ _ _ _ _ _ => rfl
    growth := fun _ _ h => packetLabelGrowth_refines A whole small backstep taylor h
    column := fun _ _ h => safeColumn_refines small collar backstep h
    columnGrowth := fun i c z h => ?_
    losses := fun own ε positive => ?_
    source := fun src => ⟨restrictIndex A whole small collar safe backstep taylor B src, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ here => restrictIndex_active A whole small collar safe backstep taylor B src here⟩
    factors := fun ε c i sign j z cost h =>
      lossFactorsAt_refines A whole small collar safe backstep taylor B ε c i sign j z cost h
    join_factors := fun ε c w i sign j z h =>
      joinLossFactorsAt_refines A whole small collar safe backstep taylor B ε c w i sign j z h }⟩
  · have room (sign : Bool) (j : Fin m) := congrFun (congrArg BandRoom.belowSide
      (((A.test i).weaken outer).weaken_room_of_backstep small backstep sign j)) z
    exact {
      raw := fun sign j α word hw here demand inside => h.raw sign j α word (refines_derivatives small hw)
        (((A.test i).weaken outer).weaken_room_of_backstep small backstep sign j ▸ here)
        (mainDemandAt_refines small (((A.test i).weaken outer).ownerRegion_weaken_subset small) demand) inside
      background := fun sign j α l asked word hw here demand inside => h.background sign j α l
        (requestedBackgroundLabel_refines small asked) word (refines_derivatives small hw)
        (((A.test i).weaken outer).weaken_room_of_backstep small backstep sign j ▸ here)
        (backgroundDemandAt_refines small (((A.test i).weaken outer).ownerRegion_weaken_subset small) demand)
        inside }
  · obtain ⟨c, H, nonnegative, rates, loss⟩ := own ε positive
    exact ⟨c, H, nonnegative, rates,
      restrictBounds_sourceLossBounds A whole small collar safe backstep taylor B loss⟩

/-- A smaller request with the same numerical controls reads the restricted estimates on the weakened family. -/
theorem restrictsTo_weaken (A : ControlledPacketTests F b R ι) (small : S.Refines R)
    (collar : S.collarWindowConstant = R.collarWindowConstant)
    (safe : S.safeIntervalLength = R.safeIntervalLength) (backstep : S.backstep = R.backstep)
    (taylor : S.taylorOrder = R.taylorOrder) : RestrictsTo A (A.weaken small taylor) K := by
  have weakened := restrictsTo_inner (K := K) A R.refines_refl rfl small small collar safe backstep taylor
  rwa [family_self] at weakened

/-- The estimates of a scalar on a family at fewer finite demands. -/
theorem restrictsTo_items (A : ControlledPacketTests F b O ι) (small : (O.withItems S).Refines (O.withItems R)) :
    RestrictsTo (A.withItems R) (A.withItems S) K := by
  have h := restrictsTo_weaken (K := K) (A.withItems R) small rfl rfl rfl rfl
  rwa [withItems_weaken A small] at h

end Estimates

#print axioms restrictsTo_inner
#print axioms restrictsTo_weaken
#print axioms restrictsTo_items

end Hilbert16.CleanRoom.JointGrowth
