import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePrecision
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivFixedSourceData
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivBoundsTransport
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailTransport
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Exact source rates and estimates on the retained derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace DerivativeRule

variable {C : PacketCore Tag F n b}

set_option maxHeartbeats 600000 in
/-- The estimates of the explicit derivative of a member at the overlay of a prepared request come from those of the
member: the bounds of the derivative from the bounds of its tail and of its fixed sources, with the source truncations,
the background cutoffs and the normalizations of the member, so with the cross factors transported; the cutoffs of the
member; and the growth and safe columns transported.
Source: `03-separation.tex:132–205`; `04-calculus.tex:95–127,288–354,356–402,407–489`. -/
theorem retainedKeptEstimates_withRates {P : FrameAtom C} {D : PacketData P.core}
    {slot : ComplexDerivativeSlot (n + k)} {ι : Type} (R O : PacketRequest m n k b)
    (paid : ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P.core (A.test i)) (c : ℝ)
    (B : DifferentiatedPacketBounds A E)
    (grows : PacketLabelGrowth A E ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R) c)
    (side : (retainedKept (bands_positive P) P.core D slot).evaluationMap.sideNeed R c ≤ R.minimumSideWeight) :
    ∃ (E' : ∀ i, PacketEvaluation (retainedStepAtom P D slot).core
        ((A.weaken (PacketRequest.overlay_refines_right
          (((retainedKept (bands_positive P) P.core D slot).evaluationMap.refines R).trans paid)) rfl).test i))
      (B' : DifferentiatedPacketBounds
        (A.weaken (PacketRequest.overlay_refines_right
          (((retainedKept (bands_positive P) P.core D slot).evaluationMap.refines R).trans paid)) rfl) E'),
      (retainedDerivativeFactor (bands_positive P) D slot R O * B.sourcePrecision ≤ B'.sourcePrecision ∧
        B'.joinPrecision = B.joinPrecision) ∧
      OperandOutput (P := P) (Z := retainedStepAtom P D slot) B B' ∧
      (∀ i c', (E' i).cutoffDomain c' ⊆ (E i).cutoffDomain (Equiv.cast (retainedKept (bands_positive P) P.core D slot).cutoffType c') ∧
        ∀ word z, z ∈ (E' i).cutoffDomain c' →
          ((E' i).cutoff c').jet word z =
            ((E i).cutoff (Equiv.cast (retainedKept (bands_positive P) P.core D slot).cutoffType c')).jet word z) ∧
      ∀ Q c'', Q.GrowthExtension R → PacketLabelGrowth A E ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare Q) c'' →
        PacketLabelGrowth (A.weaken (PacketRequest.overlay_refines_right
          (((retainedKept (bands_positive P) P.core D slot).evaluationMap.refines R).trans paid)) rfl) E' Q
          ((retainedKept (bands_positive P) P.core D slot).evaluationMap.growthTransport Q c'') := by
  have hm := bands_positive P
  let symbols := retainedSymbols P.core D
  let hs := retainedSymbolSources P.core D slot
  have spec := (keptEvaluate_spec P.core D hm symbols slot hs).1
  obtain ⟨TB, W, _, _, hjoin, _, _, precision⟩ := derivFixedSourceData_with_source_controls hm
    (derivativeFringeTail P.core D hm symbols slot hs)
    (fun R => keptTheta P.core D hm symbols slot hs
      (fringeTailSourceRequest (derivativeTail P.core D hm symbols slot hs).atlas R))
    (fringeTail_truncatedFactorTransport hm (derivativeTail P.core D hm symbols slot hs)
      (keptTheta P.core D hm symbols slot hs)
      (keptControls P.core D hm symbols slot hs))
    (keptStable P.core D hm symbols slot hs)
    (keptCore P.core D hm symbols slot hs) rfl rfl rfl rfl rfl
    (keptCore_cutoff P.core D hm symbols slot hs)
    (keptEvaluate P.core D hm symbols slot hs) spec
    (keptEvaluate_spec P.core D hm symbols slot hs).2.2.1
    (fringeTailCoreOf_spec hm (derivativeTail P.core D hm symbols slot hs)
      (keptTruncated P.core D hm symbols slot hs)).2 paid ι A E c B grows side
  obtain ⟨B', ⟨out, transitions, backgrounds⟩, hU, -, hfixed, -⟩ := derivBoundsTransport_retaining_fixedSourceData hm
    (derivativeFringeTail P.core D hm symbols slot hs)
    (keptCore P.core D hm symbols slot hs) rfl rfl rfl rfl rfl
    (keptCore_cutoff P.core D hm symbols slot hs)
    (keptEvaluate P.core D hm symbols slot hs) spec
    (keptEvaluate_spec P.core D hm symbols slot hs).2.2.1
    (keptStable P.core D hm symbols slot hs) paid ι A E B TB W hjoin
  have key : ∀ (U : UniformPacketBounds _ _) (Dd : FixedSourceLossData _ _ U), U = W.uniform → HEq Dd W.fixed →
      ∀ i sign r (hr : r ∈ (R.overlay O).normalizations) word z,
        (Dd.normalization i sign r hr).jet word z = (B.fixedSourceLossData.normalization i sign r hr).jet word z := by
    intro U Dd hU' hD
    subst hU'
    rw [eq_of_heq hD]
    exact W.normalization_jet
  have sourceRate : retainedDerivativeFactor hm D slot R O * B.sourcePrecision ≤ B'.sourcePrecision := by
    change _ ≤ B'.toUniformPacketBounds.sourcePrecision
    rw [hU]
    exact precision.common_precision
  have joinRate : B'.joinPrecision = B.joinPrecision := by
    change B'.toUniformPacketBounds.joinPrecision = _
    rw [hU]
    exact hjoin
  refine ⟨_, B', ⟨sourceRate, joinRate⟩, {
      lift := fun i => spec.1 R O paid (A.test i) (E i)
      safe := out.safe_columns
      sources := out.sources
      joins := out.joins
      cross := crossFactorTransport_of_boundsOutput (((retainedKept hm P.core D slot).evaluationMap.refines R).trans paid)
        hm out (key B'.toUniformPacketBounds B'.fixedSourceLossData hU hfixed)
      transition := transitions
      background := fun l sign j t ht _ matchAt => PrefixTruncation.ext_cutoff
        ((backgrounds l sign j t ht matchAt).trans (moveCut_cutoff (sameAtlas P (retainedStepAtom P D slot)) _).symm) },
    fun i c' => ⟨(spec.2.2.2.2 R O paid (A.test i) (E i) c').1.subset,
      fun word z _ => (spec.2.2.2.2 R O paid (A.test i) (E i) c').2 word z⟩,
    fun Q c'' extension grown => (retainedKept hm P.core D slot).evaluationMap.growthOfBase ι R O paid A E Q c''
      extension grown⟩

#print axioms retainedKeptEstimates_withRates

end DerivativeRule

end Hilbert16.CleanRoom.JointGrowth
