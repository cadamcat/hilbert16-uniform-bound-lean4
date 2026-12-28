import Hilbert16.Blueprint.Elimination.CommonFlags
import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinaryJet
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `CenterCoefficientData`

One declaration of `Hilbert16.Blueprint.Elimination.CenterCoefficients`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- The actual lower center coefficients and their sum-of-even-powers field.
All coefficients have full packet data and their prescribed ambient-derivative
origin. The half-powers satisfy an exact integer identity, so no truncated
integer division is hidden inside a real exponent.
Source: `05-elimination.tex:731–748,750–759,878–889`. -/
structure CenterCoefficientData {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space (n + 1)} {P : RealPacketField Tag F (n + 1) b}
    {limit : OrdinaryPacketLimit P} {A : PacketRegimeWitness P.core}
    (C : DerivativeCoordinate P limit A) where
  commonMultiple : ℕ
  commonMultiple_positive : 0 < commonMultiple
  divisible : ∀ j : Fin (C.precedingOrder + 1), j.val + 1 ∣ commonMultiple
  halfPower : Fin C.precedingOrder → ℕ
  halfPower_positive : ∀ j, 0 < halfPower j
  power_identity : ∀ j,
    (C.precedingOrder + 1 - j.val) * halfPower j = commonMultiple
  coefficient : Fin C.precedingOrder → RealPacketField C.CoordinateTag F n 0
  coefficient_positive : ∀ j, (coefficient j).Positive
  coefficient_flag : ∀ j, SamePacketFlag C.center (coefficient j)
  coefficientLimit : ∀ j, OrdinaryPacketLimit (coefficient j)
  coefficient_limit_zero : ∀ j, (coefficientLimit j).value 0 = 0
  coefficient_limit : ∀ j, (coefficientLimit j).value =ᶠ[𝓝 0] fun y =>
    ambientJet (List.replicate j.val (Fin.last n)) C.preparedLimit.value
      (Function.update (Fin.snoc y 0) (Fin.last n) (C.solvedLimit.value (Fin.snoc y 0)))
  field : RealPacketField C.CoordinateTag F n 0
  positive : field.Positive
  flag : SamePacketFlag C.center field
  coefficient_room : ∀ j, field.core.realDomain ⊆ (coefficient j).core.realDomain
  coefficient_ordinary : ∀ j,
    (coefficient j).core.ordinaryDomain ⊆ field.core.ordinaryDomain
  coefficient_value : ∀ j x, x ∈ field.core.realDomain →
    (coefficient j).value x = lastOrdinaryJet j.val C.prepared.value
      (C.inverse.map (C.center_map.map x))
  sum_identity : ∀ x ∈ field.core.realDomain,
    field.value x = ∑ j, (coefficient j).value x ^ (2 * halfPower j)
  /-- The actual ambient power sum, inverse pullback and common room retain
  the same selected scalar and derivative sources.
  Source: `05-elimination.tex:264–268,310–314,731–748`; `04-calculus.tex:1089–1118`. -/
  field_recipe : Hilbert16.RetestCompatibility.SourceFieldRecipe C.prepared →
    Hilbert16.RetestCompatibility.SourceFieldRecipe C.derivative →
    Hilbert16.RetestCompatibility.SourceFieldRecipe field
  ordinaryLimit : OrdinaryPacketLimit field
  limit_sum : ordinaryLimit.value =ᶠ[𝓝 0] fun y =>
    ∑ j, (coefficientLimit j).value y ^ (2 * halfPower j)
  limit_zero : ordinaryLimit.value 0 = 0
