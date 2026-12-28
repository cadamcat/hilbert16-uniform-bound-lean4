import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.ProjectAxis
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The visible exit at an ordinary simple zero

The numerical selection precedes the promotion. In particular the
sign of the normalized scalar is only fixed on a cofinal subsequence.
Source: `05-elimination.tex:627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The measured normalized scalar on the original input. -/
def normalizedSamples (X : Endpoint source) (i : Fin (X.d+1))
    (nz : ¬ (X.slots i).core.tree.array.IsZero) : ℕ → ℝ :=
  X.history.value (X.division i nz) ∘ X.anchors.point

/-- The three numerical properties used to form a signed logarithm
at the retained input of a simple zero. -/
def SignedNormalization (source : RootCertificate P A) : Prop :=
  Packages.FormulaPacketClosure source → ∀ (X : Endpoint source) i δ,
    leadingOrder X i 1 → Visible δ (X.samples i) →
    ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (s : ℕ → ℕ)
      (hs : StrictMono s) (sign : Bool),
      Tendsto (normalizedSamples X i nz) atTop (𝓝 0) ∧
      (∀ a, 0 < lateralSign sign * normalizedSamples X i nz (s a)) ∧
      Visible (alongFloor δ s hs) (normalizedSamples X i nz ∘ s)

/-- At the normalized simple zero, the regular ordinary coordinate
is promoted by one signed logarithmic residual. Use the same
retained inputs in the refinement, the exact hit, and the bounds.
Source: `05-elimination.tex:100–175,627–635,710–729`,
`04-calculus.tex:1107–1144`. -/
def DirectSignedPromotion (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i δ,
    Visible δ (X.samples i) →
    ∀ (Y : Endpoint origin.prepared) z,
      axis X i 1 Y z → Y.b = 0 →
      ∀ (nz : ¬ (X.slots i).core.tree.array.IsZero) (s : ℕ → ℕ)
        (hs : StrictMono s) (sign : Bool),
        Tendsto (normalizedSamples X i nz) atTop (𝓝 0) →
        (∀ a, 0 < lateralSign sign * normalizedSamples X i nz (s a)) →
        Visible (alongFloor δ s hs) (normalizedSamples X i nz ∘ s) →
        VisibleOutput X i

theorem simple_visible_of_signed_promotion (origin : RootCertificate P A)
    (selection : SignedNormalization origin.prepared)
    (promote : DirectSignedPromotion origin) : SimpleVisible origin := by
  intro given X i δ act
  obtain ⟨nz,s,hs,sign,lim,signed,seen⟩ :=
    selection given.1 X i δ act.2.2.1 act.1
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,z,direction,center⟩ :=
    normalized_axis_exists given.1 X i 1 Nat.one_pos act.2.2.1
  exact promote given X i δ act.1 H.endpoint z direction center nz s hs sign lim signed seen

#print axioms simple_visible_of_signed_promotion

end Hilbert16.CleanRoom.InductionCases
