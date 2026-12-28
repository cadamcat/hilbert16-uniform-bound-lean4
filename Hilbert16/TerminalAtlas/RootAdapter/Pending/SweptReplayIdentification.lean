import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.CleanRoom.WeightedCurves.SweptPlanRealFunction
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace
import Hilbert16.TerminalAtlas.RootAdapter.Pending.IdentifiedReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
/-! # Native sweeps for an identified primitive

On the selected smaller chart, the identified occurrence retains the
same sweep conditions and growth function of its original reply. The
atlas, its finite requests and its column windows are unchanged.
Source: `04-calculus.tex:95–127,1107–1137`; `10-terminal.tex:1031–1043`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets
open JointGrowth

open private PacketCore.traceFunction traceCoreEq
  from Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace

variable {a m n k : ℕ} {K₀ K₁ : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model₀ : PrimitiveCertificate K₀} {model₁ : PrimitiveCertificate K₁} {D : RealFlagCoordinates F n b}
  {input₀ : PrimitiveFlagMap model₀ D} {word₀ : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension D}
  {X : ChartDispersal input₀ word₀ array E} {C : PacketCore (FlagLift F) F n b}

private theorem sameAtom {Z₀ Z₁ : FrameAtom C} (same : Z₀.core = Z₁.core) : Z₀ = Z₁ := by
  cases Z₀
  cases Z₁
  cases same
  rfl

/-- The selected smaller chart of an identified primitive uses the
finite replies of the original chart on the same core data. -/
theorem SweptReplayBounds.reidentify (bounds : SweptReplayBounds X) (traces : ChartFramedWithCohortPlanTrace X)
    (input₁ : PrimitiveFlagMap model₁ D) (word₁ : List (Fin a))
    (agreement : PrimitiveJetAgreement input₀ word₀ input₁ word₁) :
    SweptReplayBounds (X.reidentifyPrimitive input₁ word₁ agreement) := by
  let copy := X.reidentifyPrimitiveData input₁ word₁ agreement
  let value := fun x => (independentJet word₁ K₁.transfer (input₁.arguments x) : ℂ)
  have real : EqOn value X.core.realFunction X.core.realDomain :=
    fun x hx => congrArg Complex.ofReal (agreement x (flagRealDomain_subset E X.freeDomain_inside hx))
  refine ⟨?_, ?_⟩
  · have core : copy.dispersal.core = PacketCore.traceFunction X.core value real := by
      change copy.dispersal.toFlagRawJet.toCore copy.dispersal.nodes_pos = _
      rw [copy.jet]
      rfl
    change ZeroPrefixPruned copy.dispersal.core
    rw [core]
    exact bounds.pruned
  · intro E' W Q trace C chart Z same
    have opened : IsOpen W := trace.free ▸ trace.shrink.free_open
    have within : W ⊆ X.freeDomain := by
      rw [← copy.freeDomain, ← trace.free]
      exact trace.shrink.free_subset
    have tail := trace.shrink.free_reference
    rw [trace.free] at tail
    obtain ⟨Q₀, _, _, _, _, ⟨trace₀⟩⟩ := traces E' trace.shrink.inside W opened within tail
    have sameReal : EqOn value Q₀.core.realFunction Q₀.core.realDomain := by
      intro x hx
      exact (congrArg Complex.ofReal (agreement x (Q₀.chart_domain hx))).trans
        ((Q₀.actual_jet x hx).symm.trans (Q₀.core.realFunction_identity x hx))
    have sameShrink : EqOn value (trace₀.shrink.jet.toCore X.nodes_pos).realFunction
        (trace₀.shrink.jet.toCore X.nodes_pos).realDomain := by
      rw [← trace₀.core]
      exact sameReal
    have core : Q.core = PacketCore.traceFunction Q₀.core value sameReal :=
      trace.core.trans ((copy.restriction_core trace₀.shrink trace.shrink (trace.free.trans trace₀.free.symm)).trans
        (traceCoreEq trace₀.core value sameReal sameShrink).symm)
    let Z₀ : FrameAtom C :=
      { core := Q₀.core
        backgroundAtlas_frame := by
          have h := Z.backgroundAtlas_frame
          rw [same, core] at h
          exact h
        background_frame := by
          have h := Z.background_frame
          rw [same, core] at h
          exact h
        logarithm_frame := by
          have h := Z.logarithm_frame
          rw [same, core] at h
          exact h
        realLift_frame := by
          have h := Z.realLift_frame
          rw [same, core] at h
          exact h
        freeDomain_frame := by
          have h := Z.freeDomain_frame
          rw [same, core] at h
          exact h }
    have traced : FrameAtom.traceRealFunction Z₀ value sameReal = Z := sameAtom (same.trans core).symm
    obtain ⟨g, shape, ⟨own⟩⟩ := bounds.own trace₀ chart Z₀ rfl
    exact ⟨g, shape, ⟨traced ▸ own.traceRealFunction value sameReal⟩⟩

#print axioms SweptReplayBounds.reidentify

end Hilbert16.CleanRoom.Refinement
