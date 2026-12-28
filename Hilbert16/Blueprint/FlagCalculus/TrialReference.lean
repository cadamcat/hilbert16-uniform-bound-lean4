import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Real reference backgrounds for implicit trial geometry

The trial bands use the actual real backgrounds on the already constructed
real branch. An arbitrary reference background on the same free logarithms
does not prescribe those bands.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Actual real reference data, before complex trial targets are selected.
The branch is the previously constructed real branch. The reference
background is its original chart background evaluated on that branch.
Source: 04-calculus.tex:795–812,825–855. -/
structure RealImplicitReferenceFamily (S : RealSquarePacketSystem P)
    (R₀ : RealRegularImplicitProblem (n + k) q) (B : RealOrdinaryBranch R₀)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) where
  start : ι → ℝ
  source_room : ∀ j u, start j < u → packetRealSourcePath (A.test j) u ∈ R₀.sourceDomain
  context_room : ∀ j u, start j < u →
    realOrdinaryGraphInput (packetRealSourcePath (A.test j) u)
      (B.value (packetRealSourcePath (A.test j) u)) ∈ S.context.realDomain
  background : ∀ j u, start j < u → (A.test j).path.referenceBackground u =
    S.context.realBackgroundFunction
      (realOrdinaryGraphInput (packetRealSourcePath (A.test j) u)
        (B.value (packetRealSourcePath (A.test j) u)))

/-- Every reference component is the actual real lifted background of
the old chart, at the real branch input used for interpolation. -/
theorem RealImplicitReferenceFamily.background_value {S : RealSquarePacketSystem P}
    {R₀ : RealRegularImplicitProblem (n + k) q} {B : RealOrdinaryBranch R₀}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (L : RealImplicitReferenceFamily S R₀ B A) (j : ι) (u : ℝ) (hu : L.start j < u)
    (l : Fin m) :
    (S.context.realBackground
      (realOrdinaryGraphInput (packetRealSourcePath (A.test j) u)
        (B.value (packetRealSourcePath (A.test j) u))) (L.context_room j u hu) l).value =
      ((A.test j).path.referenceBackground u l : ℂ) := by
  rw [S.context.realBackground_identity, L.background j u hu]

#print axioms RealImplicitReferenceFamily.background_value

end Hilbert16.Blueprint
