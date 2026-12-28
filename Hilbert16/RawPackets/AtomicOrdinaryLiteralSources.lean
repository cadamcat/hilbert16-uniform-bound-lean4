import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FrameMaps.LiteralOrdinarySourcePreparation
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.BoundedCallAtomFrame
import Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Mapped ordinary atoms with their actual ordinary representative cores -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets.AtomicMapPreparation

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers
  Hilbert16.OrdinaryPacketPackages.FunctionSource

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicMapContext H}

private theorem ordinaryAtom_literalSource {e : TerminalAtom T.call} (Y : AtomicMapAtom X e)
    {U : Set (ComplexSpace H.ordinaryCount)} {V : ComplexSpace H.ordinaryCount → ℂ}
    {g : Space H.ordinaryCount → ℝ} {hg : AnalyticAt ℝ g H.point}
    (source : OrdinaryFunctionSourceConstruction X.field U V g hg Y.field)
    (openU : IsOpen U) (analytic : DifferentiableOn ℂ V U)
    (real : ∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U → V (fun j => (t j : ℂ)) = (g t : ℂ))
    (room : ∀ x ∈ X.field.core.realDomain, (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) :
    ∃ Z : AtomicMapAtom X e,
      PreparedScaleLossTransport Z.map.val ∧
      Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core Z.map.val.prepare ∧
      ∃ (hf : AnalyticAt ℝ g H.point), OrdinaryFunctionSourceConstruction X.field U V g hf Z.field ∧
        ∃ I : Input H.ordinaryCount H.point, Z.field.core = I.core X.field := by
  obtain ⟨Q, flag, atlas, bg, logs, lift, free, domain, value, M, scale, pullbacks, cutoff, hf, receipt, I, core⟩ :=
    Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_literalSource X.field H.coordinates X.flag U
      openU V analytic g real room
  have sameValue (x) (hx : x ∈ X.field.core.realDomain) : Q.value x = Y.field.value x :=
    (value x (domain.symm ▸ hx)).trans (source.1.2.2.1 x (Y.input_room hx)).symm
  let Z : AtomicMapAtom X e :=
    { field := Q
      flag := flag
      cutoff_values := cutoff
      backgroundAtlas := atlas
      background := bg
      logarithm := logs
      lift := lift
      free_domain := free
      input_room := fun _ hx => domain.symm ▸ hx
      value := fun x hx selected => (sameValue x hx).trans (Y.value x hx selected)
      map := ⟨M, scale⟩ }
  exact ⟨Z, scale, pullbacks, hf, receipt, I, core⟩

/-- The selected ordinary analytic atom has its full preparation source and
stores the actual ordinary-function core. Source: `04-calculus.tex:95–109,223–241,623–652`. -/
theorem ordinaryAnalyticAtom_literalSource (ar : ℕ) (op : BoundedAnalyticOperation ar)
    (slot : Fin ar → Fin ((a + n + extra) + T.added))
    (hargs : ∃ args : Space H.ordinaryCount → Space ar,
      AnalyticOnNhd ℝ args H.coordinates.ordinaryDomain ∧
      (∀ x ∈ H.coordinates.domain, args (fun j => x (Fin.castAdd H.freeCount j)) =
        fun j => H.map x (slot j)) ∧
      ∀ t ∈ H.coordinates.ordinaryDomain, args t ∈ Metric.ball op.center op.radius) :
    ∃ Z : AtomicMapAtom X (.ordinaryAnalytic ar op slot),
      Source H X (.ordinaryAnalytic ar op slot) Z ∧
      ∃ I : Input H.ordinaryCount H.point, Z.field.core = I.core X.field := by
  obtain ⟨Y, _, _, _, args, hanal, hmap, hball, U, V, openU, analytic, hU, real, room, _, source⟩ :=
    ordinaryAnalyticAtom_map_with_domainPullbacks H X ar op slot hargs
  obtain ⟨Z, scale, pullbacks, hf, receipt, I, core⟩ :=
    ordinaryAtom_literalSource Y source openU analytic (fun t ht => (real t ht).2) room
  exact ⟨Z, .ordinaryAnalytic ⟨Z.map.val, rfl, scale, pullbacks, args, hanal, hmap, hball,
    U, V, openU, analytic, hU, real, room, hf, receipt⟩, I, core⟩

/-- The selected bounded call uses the actual ordinary-function core and
retains its argument map, kernel extension and preparation source. Source:
`04-calculus.tex:95–109,223–241,623–652`; `11-counting.tex:854–862`. -/
theorem boundedCallAtom_literalSource (i : Fin A.count) (j : Fin T.callCount)
    (word : List (Fin (T.call j).argumentCount)) (hi : A.atom i = .primitive j word)
    (hj : (H.input j).IsOrdinary) :
    ∃ Z : AtomicMapAtom X (.primitive j word), Source H X (.primitive j word) Z ∧
      ∃ I : Input H.ordinaryCount H.point, Z.field.core = I.core X.field := by
  obtain ⟨Y, _, _, _, arguments, analytic, id, room, openRoom, argsInRoom, extension,
    analyticExtension, extensionEq, D, g, dom, formula, openD, analyticG, U, V, openU, hU,
    analyticV, real, fieldRoom, _, source⟩ := boundedCallAtom_map_with_domainPullbacks H X i j word hi hj
  obtain ⟨Z, scale, pullbacks, hf, receipt, I, core⟩ := ordinaryAtom_literalSource Y source
    openU analyticV.differentiableOn (fun t ht => (real t ht).2) fieldRoom
  exact ⟨Z, .boundedCall hj ⟨Z.map.val, rfl, scale, pullbacks, arguments, analytic, id, room,
    openRoom, argsInRoom, extension, analyticExtension, extensionEq, D, g, dom, formula,
    openD, analyticG, U, V, openU, hU, analyticV, real, fieldRoom, hf, receipt⟩, I, core⟩

#print axioms ordinaryAnalyticAtom_literalSource
#print axioms boundedCallAtom_literalSource

end Hilbert16.RawPackets.AtomicMapPreparation
