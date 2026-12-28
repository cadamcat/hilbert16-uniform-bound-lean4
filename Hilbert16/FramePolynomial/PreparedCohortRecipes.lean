import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
/-! # The prepared evaluators of a chart cohort -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.LocalElimination
  Hilbert16.OneRateLayers Hilbert16.PacketCalculus Hilbert16.RawPacketCovers Hilbert16.RawPackets

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}

local notation "Core" => PacketCore (FlagLift H.signature) H.signature H.ordinaryCount H.point
local notation "Req" => PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point

/-- The selected map is the actual atomic construction with its literal
raw formula, or the displayed monomial on the original frame with the
later-rate coefficients arising from its background atlas.
Source: `04-calculus.tex:95–109,314–346,623–652`, `11-counting.tex:864–894`. -/
def PreparedCohortMap (P : AtomicFrameCohort X) : FrameRecipeMaps X.packet.core :=
  fun {U V} M =>
    (∃ (e : TerminalAtom T.call) (Y : AtomicFrameCohortAtom P e)
      (N : ScaledEvaluationMap X.field.core Y.field.core),
      U = X.packet.core ∧ V = Y.field.core ∧ HEq M N.val ∧
        AtomicMappedSourceCertificate P Y N ∧ RetainedCohortOperand P Y.field.core) ∨
    ∃ (B : FrameAtom X.packet.core) (γ : Space H.scaleCount)
      (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
      (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)),
      U = B.core ∧ V = displayedCore H.signature B.core γ coeff rep ∧
      HEq M (displayedPreparedEvaluationMap H.signature B.core γ coeff rep) ∧
      MonomialScaleFormula B.core coeff rep

/-- The context's seed is its original context packet and the used
library recipes are the actual evaluators of the prepared construction.
Source: `04-calculus.tex:95–109,245–346,1107–1135`. -/
def PreparedCohortRecipes (P : AtomicFrameCohort X)
    {prepare : Req → Req} {refines : ∀ R : Req, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom X.packet.core}
    (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
    (index : Fin s → ι) : Prop :=
  L.contextSource = none ∧
    ∀ e, LiteralSeedRecipe (atomicFramePayloadSource P) (PreparedCohortMap P) none (L.recipe (index e))

end Hilbert16.FramePolynomial.ChartRoomAssembly
