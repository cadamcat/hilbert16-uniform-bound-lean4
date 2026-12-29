import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValue
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTupleEvalMap
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.Blueprint.Elimination.RecordCharts
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
/-! # Actual real fields from constructed packet cores -/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped BigOperators

/-- A constructed core whose actual real values are real gives an actual
real field, with its original full packet data and analytic function.
Source: 04-calculus.tex:95–109; 05-elimination.tex:43–67. -/
def RealPacketField.ofCore {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (D : PacketData C)
    (real : ∀ x ∈ C.realDomain, (C.realFunction x).im = 0) : RealPacketField Tag F n b where
  core := C
  data := D
  path_supply := D.pathSupply
  value := fun x => (C.realFunction x).re
  analytic := by
    intro x hx
    exact (Complex.reCLM.analyticAt _).comp (C.realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [C.realFunction_identity]
    apply Complex.ext <;> simp [real x hx]

/-- The real field computes the very same given real formula on its
original admitted domain. No additional analyticity proof for that
formula is needed when forming the field from its actual core. -/
theorem RealPacketField.ofCore_value {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {real : ∀ x ∈ C.realDomain, (C.realFunction x).im = 0}
    {f : Space (n + k) → ℝ} (actual : ∀ x ∈ C.realDomain, C.realFunction x = (f x : ℂ))
    {x : Space (n + k)} (hx : x ∈ C.realDomain) :
    (RealPacketField.ofCore C D real).value x = f x := by
  exact congrArg Complex.re (actual x hx)

/-- The field's current scales are the original actual analytic scale
functions of the same packet core. -/
theorem RealPacketField.scale_eq_realScale {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    {x : Space (n + k)} (hx : x ∈ P.core.realDomain) (i : Fin m) :
    P.scale x i = P.core.realScaleFunction x i := by
  simp only [RealPacketField.scale, dif_pos hx]
  exact (P.core.realScale_identity x hx i).symm

end Hilbert16.Blueprint.Elimination
