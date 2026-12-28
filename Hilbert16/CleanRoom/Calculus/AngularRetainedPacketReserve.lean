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
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularDerivativeReserveTransport
import Hilbert16.CleanRoom.Calculus.AngularDerivedPacketReserve
import Hilbert16.CleanRoom.Calculus.AngularSourceReserve
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.TailTransport
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The prescribed source fraction of a retained derivative packet

Raising the input reserve before a finite derivative calculation preserves
any prescribed fraction below one. The actual retained packet, its working
requests, its costs and the seam estimates are the original ones.
Source: 03-separation.tex:91–112,142–147,174–205; 04-calculus.tex:407–429,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Lower only the input reserve in the original comparison. Its loss
events and source terms have the same quantitative data. -/
private theorem preparedBoundsOutput_of_raised {Q : PacketCore Tag F n b}
    {R R' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {A' : ControlledPacketTests F b R' ι} {E' : ∀ i, PacketEvaluation Q (A'.test i)}
    {B : DifferentiatedPacketBounds A E} {B' : DifferentiatedPacketBounds A' E'}
    {r : ℝ} {r1 : r < 1} (out : PreparedBoundsOutput (B.raiseReserve r r1) B') : PreparedBoundsOutput B B' := by
  refine ⟨out.safe_columns, out.sources, ?_, out.loss_transport⟩
  intro s' j join
  obtain ⟨s, index, member, sign, band, used, pays⟩ := out.joins s' j join
  exact ⟨s, index, member, sign, band, used, (mul_le_mul_of_nonneg_right
    (show B.joinReserve ≤ (B.raiseReserve r r1).joinReserve from le_max_right _ _)
    (mul_pos s.term.precision_positive s.term.costLower_positive).le).trans pays⟩

/-- Choose the prescribed source fraction before paying the selected
finite derivative requests on the actual reply. -/
theorem retainedKept_bounds_with_reserved_rate (hm : 0 < m) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    (depth : Fin m → PacketRequest m n k b → ℕ)
    (symbols : ∀ q, SymbolReserveTransport (retainedSymbols C D q slot) (depth q))
    {theta : ℝ} (theta0 : 0 ≤ theta) (theta1 : theta < 1)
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
      theta * source ≤ B'.sourcePrecision ∧ join ≤ B'.joinPrecision ∧ B.joinReserve ≤ B'.joinReserve ∧
      PreparedBoundsOutput B B' ∧
      (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
        sourcePrefixTruncation K.core.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
        (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
          (B.background_transition l sign j t
            (((K.evaluationMap.refines R).trans paid).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff) ∧
      B'.joinPrecision = B.joinPrecision ∧
      ∀ i sign r (hr : r ∈ (R.overlay O).normalizations) word z,
        (B'.fixedSourceLossData.normalization i sign r hr).jet word z =
          (B.fixedSourceLossData.normalization i sign r hr).jet word z := by
  let S := retainedSymbols C D
  let sourceHeads := retainedSymbolSources C D slot
  let T := derivativeTail C D hm S slot sourceHeads
  let Q := derivativeFringeTail C D hm S slot sourceHeads
  let root := packetTailCoreOfBase C D hm
  let Owning := keptSymbols C hm S slot
  let d (X : PacketRequest m n k b) :=
    derivativeReserveDepth root slot Owning (fun _ => 0) (fun q _ => depth q) X + 1
  let df (X : PacketRequest m n k b) := d (fringeTailSourceRequest T.atlas X)
  have tReserve : TruncatedTailReserveTransport T d :=
    derivativeTailReserveTransport root slot Owning (keptRoot C D hm) (keptControl C D hm S slot sourceHeads)
      (fun _ => 0) (fun q _ => depth q) (tailReserveTransport_of_unit (packetTail_factorTransport C D hm))
      (fun q _ => symbols q)
  obtain ⟨r, r1, retained⟩ := exists_raisedSourceReserve (df (derivativeWindow R O)) theta1 B
  let base := B.raiseReserve r r1
  obtain ⟨B', reply, precision, joins, reserve, main, background, normal⟩ :=
    derivBoundsTransport_with_reserve_controls hm Q df
      (fringeTail_truncatedReserveTransport T tReserve) (keptStable C D hm S slot sourceHeads)
      (keptCore C D hm S slot sourceHeads) rfl rfl rfl rfl rfl
      (keptCore_cutoff C D hm S slot sourceHeads) (keptEvaluate C D hm S slot sourceHeads)
      (keptEvaluate_spec C D hm S slot sourceHeads).1 (keptEvaluate_spec C D hm S slot sourceHeads).2.2.1
      (fringeTailCoreOf_spec hm T (keptTruncated C D hm S slot sourceHeads)).2 ι R O paid A E growth base grows side
  have oldReserve : B.joinReserve ≤ base.joinReserve := le_max_right _ _
  refine ⟨B', ?_, joins.symm ▸ joinFloor, oldReserve.trans reserve, preparedBoundsOutput_of_raised reply,
    main, background, joins, normal⟩
  calc
    theta * source ≤ theta * base.sourcePrecision := mul_le_mul_of_nonneg_left sourceFloor theta0
    _ ≤ base.joinReserve ^ df (derivativeWindow R O) * base.sourcePrecision :=
      mul_le_mul_of_nonneg_right (retained _ le_rfl) base.sourcePrecision_positive.le
    _ ≤ B'.sourcePrecision := precision.common_precision

#print axioms retainedKept_bounds_with_reserved_rate

end Hilbert16.CleanRoom.JointGrowth
