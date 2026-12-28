import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
/-! # Original sources of a derivative output

Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The derivative changes only the type of a cutoff rule. All other
mechanism data remain those of the original source. -/
def derivativeSourceMechanismCast {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    {j : Fin m} (mechanism : SourceMechanism C j) : SourceMechanism core j :=
  match mechanism with
  | .cutoff rule node earlier dependent child_later cosineNode later =>
      .cutoff (cast hcut.symm rule) node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier

/-- A transported term retains one original source with both relative factors.
Activity is measured on the actual input room under the output threshold. -/
def DerivativeSourceOrigin {C : PacketCore Tag F n b}
    {O : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b O ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff) (i : ι) (sign : Bool) (j : Fin m)
    {R' : PacketRequest m n k b} {T' : PacketTest F n b R'}
    {E' : PacketEvaluation core T'} {H : RateThreshold m}
    (P : PacketSource E' sign j H) (theta : ℝ) : Prop :=
  ∃ s : PacketSourceIndex B.toUniformPacketBounds,
    s.member = i ∧ s.sign = sign ∧ s.band = j ∧
    HEq P.mechanism (derivativeSourceMechanismCast core hcut s.term.mechanism) ∧
    P.cost = s.term.cost ∧ theta * s.term.precision ≤ P.precision ∧
    theta * s.term.costLower ≤ P.costLower ∧
    ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      H.Ready (A.test i).path z.re → P.value z ≠ 0 → z ∈ s.active

/-- Source factors certify the same uniform bounds selected by the derivative
builder. The full cutoff cast is retained, as well as the stored common floor. -/
structure DerivativeUniformSourceFactors {C : PacketCore Tag F n b}
    {O R' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b O ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    {A' : ControlledPacketTests F b R' ι} {E' : ∀ i, PacketEvaluation core (A'.test i)}
    (UB : UniformPacketBounds A' E') (theta : ℝ) : Prop where
  factor_nonnegative : 0 ≤ theta
  common_precision : theta * B.sourcePrecision ≤ UB.sourcePrecision
  sources_retained : ∀ s' : PacketSourceIndex UB,
    ∃ s : PacketSourceIndex B.toUniformPacketBounds,
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      HEq s'.term.mechanism (derivativeSourceMechanismCast core hcut s.term.mechanism) ∧
      s'.term.cost = s.term.cost ∧
      theta * s.term.precision ≤ s'.term.precision ∧
      theta * s.term.costLower ≤ s'.term.costLower ∧ s'.active ⊆ s.active

end Hilbert16.IndependentDerivatives
