import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-!
# Numerical control in a chart frame

Entering costs use threshold events on fixed sources. Scalar factor control
chooses its affine coefficients before the common scale budget. The latter
control is independent of any packet supplying a source or a cost.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- Guarded entering costs at the same fixed sources, with one threshold event
for both cutoff and later-join costs. Baseline and additional readiness are
retained. Source: 03-separation.tex:149–158,174–204; 04-calculus.tex:407–429. -/
def NumericalChartFrameEnteringCosts {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)}
    (D : DifferentiatedPacketBounds T Ev) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → EventuallyInFamilyThreshold T (fun K H =>
    0 ≤ K ∧ ((∀ e ∈ D.threshold.comparisons, e ∈ H.comparisons) →
      (∀ s : PacketSourceIndex D.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none → ∀ z ∈ s.active,
        H.Ready (T.test s.member).path z.re → ∀ sign (j : Fin m),
          z ∈ ((T.test s.member).geometry.room sign j).belowSide →
          z ∉ ((T.test s.member).geometry.room sign j).fringe →
          (T.test s.member).path.enteringExceptional j ≤ epsilon * s.term.cost z + K) ∧
      (∀ (s : PacketSourceIndex D.toUniformPacketBounds) (j₀ : Fin m),
        s.term.mechanism.joinIndex = some j₀ → ∀ z ∈ s.active,
        H.Ready (T.test s.member).path z.re → ∀ sign (j : Fin m), j₀ < j →
          z ∈ ((T.test s.member).geometry.room sign j).belowSide →
          z ∉ ((T.test s.member).geometry.room sign j).fringe →
          (T.test s.member).path.enteringExceptional j ≤
            epsilon * (T.test s.member).path.joinCost j₀ z.re + K)))

/-- A fixed affine factor bound for every common scalar scale-and-entering
allowance, on all containing rooms. The scalar may have either sign; no source
cost is selected here. Source: 03-separation.tex:149–204;
04-calculus.tex:291–312,407–429. -/
def NumericalChartFrameScaleDomination {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)}
    (D : DifferentiatedPacketBounds T Ev) : Prop :=
  ∃ kappa c0 : ℝ, 0 ≤ kappa ∧ 0 ≤ c0 ∧
    (∀ i sign (j : Fin m) (z : ℂ) (V : ℝ),
      z ∈ ((T.test i).geometry.room sign j).domain →
      D.threshold.Ready (T.test i).path z.re →
      (∀ sign' (j' l : Fin m), j' ≤ l →
        z ∈ ((T.test i).geometry.room sign' j').domain →
        |(((T.test i).geometry.determination sign' j').scale l z).re| +
            logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤ V) →
      (∀ sign' (j' : Fin m),
        z ∈ ((T.test i).geometry.room sign' j').belowSide →
        z ∉ ((T.test i).geometry.room sign' j').fringe →
        (T.test i).path.enteringExceptional j' ≤ V) →
      NumericalLossFactorsAt D.toUniformPacketBounds D.fixedSourceLossData
        kappa c0 i sign j z V) ∧
    (∀ i (j₀ : Fin m) (z : ℂ) (V : ℝ),
      D.threshold.Ready (T.test i).path z.re →
      (∀ sign (l l' : Fin m), j₀ < l → l ≤ l' →
        z ∈ ((T.test i).geometry.room sign l).domain →
        |(((T.test i).geometry.determination sign l).scale l' z).re| +
            logPlusNorm (((T.test i).geometry.determination sign l).scale l' z) ≤ V) →
      (∀ sign (j : Fin m), j₀ < j →
        z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∉ ((T.test i).geometry.room sign j).fringe →
        (T.test i).path.enteringExceptional j ≤ V) →
      JoinFactorsBoundedAt T Ev i j₀ z (kappa * V + c0))

/-- Numerical entering events and source-independent scalar factor control
for the same fixed differentiated bounds.
Source: 03-separation.tex:174–204; 04-calculus.tex:291–312,407–429. -/
def NumericalChartFrameCrossControl {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)}
    (D : DifferentiatedPacketBounds T Ev) : Prop :=
  NumericalChartFrameEnteringCosts T D ∧ NumericalChartFrameScaleDomination T D

end Hilbert16.Blueprint
