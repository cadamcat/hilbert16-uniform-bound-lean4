import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `OrdinaryFunctionPacket`

One declaration of `Hilbert16.Blueprint.OrdinaryFunctionSources`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Filter Elimination

/-- The actual ordinary function leaf of `G` (real values `g`) has the same flag,
cofinal real domain, raw functions equal to `G` on the ordinary part at the
zero prefix and `0` at the other prefixes, and only its canonical ordinary leaf.
Source: 04-calculus.tex:95–100,210–241,245–285,623–652. -/
def OrdinaryFunctionPacket {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (G : ComplexSpace n → ℂ)
    (g : Space n → ℝ) (hg : AnalyticAt ℝ g b) (Q : RealPacketField Tag F n b) : Prop := by
  classical
  exact SamePacketFlag P Q ∧ Q.Positive ∧
    (∀ x ∈ Q.core.realDomain, Q.value x = g (fun i => x (Fin.castAdd k i))) ∧
    (∀ r x, x ∈ Q.core.central.domain r →
      Q.core.central.value r x = G (fun i => x (Fin.castAdd k i))) ∧
    (∀ sign α r x, x ∈ (Q.core.raw sign α).domain r →
      (Q.core.raw sign α).value r x = if α.2 = 0 then G (fun i => x (Fin.castAdd k i)) else 0) ∧
    (∀ sign, (Q.core.tree.array sign).coeff 0 = realCoefficientGerm g hg) ∧
    (∀ sign ν, ν ≠ 0 → (Q.core.tree.array sign).coeff ν = 0) ∧
    (∀ R : PacketRequest m n k b, ∃ R' : PacketRequest m n k b,
      R.Refines R' ∧ ∀ T : PacketTargets P.core R', ∀ᶠ a in atTop,
        T.point a ∈ Q.core.realDomain) ∧
    Q.core.PrimitiveLift = P.core.PrimitiveLift ∧
      ∀ t, HEq (Q.core.primitiveLift t) (P.core.primitiveLift t)
