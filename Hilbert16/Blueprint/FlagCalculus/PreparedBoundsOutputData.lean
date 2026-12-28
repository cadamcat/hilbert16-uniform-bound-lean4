import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
/-! # Prepared output bounds with fixed numerical loss coefficients -/

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b}

/-- Output bounds preserve safe columns, cutoff-source costs and the reserved
join precision of their base. One nonnegative factor and offset transport both
cutoff factors with current scales and later-join factors at every numerical
loss level, with the same output bounds and fixed source data chosen first.
Source: 03-separation.tex:149–204; 04-calculus.tex:305–310,407–429. -/
structure PreparedBoundsOutput {R R' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {A' : ControlledPacketTests F b R' ι} {E' : ∀ i, PacketEvaluation Q (A'.test i)}
    (B : DifferentiatedPacketBounds A E) (B' : DifferentiatedPacketBounds A' E') : Prop where
  safe_columns : ∀ i u, SafeColumn (E i) B.threshold B.constant u →
    SafeColumn (E' i) B'.threshold B'.constant u
  sources : ∀ s' : PacketSourceIndex B'.toUniformPacketBounds,
    s'.term.mechanism.joinIndex = none →
    ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = none ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      s'.active ⊆ s.active ∧ ∀ z ∈ s'.active, s'.term.cost z = s.term.cost z
  joins : ∀ (s' : PacketSourceIndex B'.toUniformPacketBounds) (j : Fin m),
    s'.term.mechanism.joinIndex = some j →
    ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      s'.active ⊆ s.active ∧
      B.joinReserve * (s.term.precision * s.term.costLower) ≤
        B'.joinReserve * (s'.term.precision * s'.term.costLower)
  /-- One fixed coefficient pair transports both cutoff and later-join factors
  at every numerical level, for these same output bounds and source data.
  Source: 04-calculus.tex:305–310,407–429. -/
  loss_transport : ∃ kappa c0 : ℝ, 0 ≤ kappa ∧ 0 ≤ c0 ∧
    (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
      ∀ i sign (j : Fin m) z cost,
        z ∈ ((A.test i).geometry.room sign j).domain →
        B.LossControlledAt eta c i sign j z cost →
        B'.LossControlledAt (kappa * eta) (kappa * c + c0) i sign j z cost) ∧
    (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i (j : Fin m) z,
      JoinFactorsBoundedAt A E i j z
        (eta * (A.test i).path.joinCost j z.re + c) →
      JoinFactorsBoundedAt A' E' i j z
        ((kappa * eta) * (A'.test i).path.joinCost j z.re + (kappa * c + c0)))

end Hilbert16.Blueprint
