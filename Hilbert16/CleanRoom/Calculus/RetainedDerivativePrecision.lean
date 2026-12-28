import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivBoundsTransport
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailTransport
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The rates retained by an independent derivative

The actual derivative packet pays its source and join rates from the source
reply. The finite tail and symbol demands fix the precision factor before the
family. Source: `03-separation.tex:174–205`; `04-calculus.tex:245–313,356–402`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The factor retained for the actual derivative at its two prepared requests. -/
def retainedDerivativeFactor (hm : 0 < m) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    (R O : PacketRequest m n k b) : ℝ :=
  let S := retainedSymbols C D
  let source := retainedSymbolSources C D slot
  min 1 (keptTheta C D hm S slot source
    (fringeTailSourceRequest (derivativeTail C D hm S slot source).atlas (derivativeWindow R O)))

theorem retainedDerivativeFactor_positive (hm : 0 < m) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    (R O : PacketRequest m n k b) : 0 < retainedDerivativeFactor hm D slot R O := by
  let S := retainedSymbols C D
  let source := retainedSymbolSources C D slot
  have positive := (derivativeTail_source_controls (packetTailCoreOfBase C D hm) slot (keptSymbols C hm S slot)
    (keptRoot C D hm) (fun _ => 1) (keptFactors C hm S slot source) (fun _ => zero_lt_one)
    (fun q _ => (source q).choose_spec.1) (packetTail_factorTransport C D hm)
    (keptSymbols_transport C hm S slot source)).1
  exact lt_min one_pos (positive _)

/-- The differentiated bounds keep the old join rate and the prescribed share
of the old source rate on the same prepared output. -/
theorem retainedKept_bounds_with_precision (hm : 0 < m) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    {R O : PacketRequest m n k b} (paid : ((retainedKept hm C D slot).evaluationMap.prepare R).Refines O)
    {source join : ℝ} {ι : Type} (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (growth : ℝ) (B : DifferentiatedPacketBounds A E) (sourceFloor : source ≤ B.sourcePrecision)
    (joinFloor : join ≤ B.joinPrecision)
    (grows : PacketLabelGrowth A E ((retainedKept hm C D slot).evaluationMap.prepare R) growth)
    (side : (retainedKept hm C D slot).evaluationMap.sideNeed R growth ≤ R.minimumSideWeight) :
    let K := retainedKept hm C D slot
    ∃ B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans paid)) rfl)
      (fun i => preparedOverlayEvaluation K.evaluationMap.prepare K.evaluationMap.refines K.evaluationMap.evaluateOn paid (E i)),
      retainedDerivativeFactor hm D slot R O * source ≤ B'.sourcePrecision ∧ join ≤ B'.joinPrecision ∧
      PreparedBoundsOutput B B' ∧
      (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
        sourcePrefixTruncation K.core.tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
        (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
          (B.background_transition l sign j t
            (((K.evaluationMap.refines R).trans paid).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff := by
  let S := retainedSymbols C D
  let sourceHeads := retainedSymbolSources C D slot
  let T := derivativeTail C D hm S slot sourceHeads
  let Q := derivativeFringeTail C D hm S slot sourceHeads
  obtain ⟨B', reply, precision, joins, _, main, background⟩ :=
    derivBoundsTransport_with_source_controls hm Q
      (fun X => keptTheta C D hm S slot sourceHeads (fringeTailSourceRequest T.atlas X))
      (fringeTail_truncatedFactorTransport hm T (keptTheta C D hm S slot sourceHeads)
        (keptControls C D hm S slot sourceHeads)) (keptStable C D hm S slot sourceHeads)
      (keptCore C D hm S slot sourceHeads) rfl rfl rfl rfl rfl
      (keptCore_cutoff C D hm S slot sourceHeads) (keptEvaluate C D hm S slot sourceHeads)
      (keptEvaluate_spec C D hm S slot sourceHeads).1 (keptEvaluate_spec C D hm S slot sourceHeads).2.2.1
      (fringeTailCoreOf_spec hm T (keptTruncated C D hm S slot sourceHeads)).2 ι R O paid A E growth B grows side
  refine ⟨B', ?_, joins.symm ▸ joinFloor, reply, main, background⟩
  exact (mul_le_mul_of_nonneg_left sourceFloor (retainedDerivativeFactor_positive hm D slot R O).le).trans
    precision.common_precision

#print axioms retainedDerivativeFactor_positive
#print axioms retainedKept_bounds_with_precision

end Hilbert16.CleanRoom.JointGrowth
