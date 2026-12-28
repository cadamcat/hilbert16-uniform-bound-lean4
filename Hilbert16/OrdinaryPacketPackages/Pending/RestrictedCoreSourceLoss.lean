import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OrdinaryPacketPackages.Restriction.UniformBounds
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages.ProductRoom
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (D : ProductRoom C)
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

private theorem toFixedSourceLossData_normalization_jet (B : DifferentiatedPacketBounds A E)
    (i : ι) (sign : Bool) (r : NormalizationRequest m) (hr : r ∈ R.normalizations) :
    ((D.toFixedSourceLossData B).normalization i sign r hr).jet =
      (B.normalization i sign r hr).jet :=
  castFormulaEvaluation_jet _ _

/-- Numerical losses of the same sources and fixed normalization data after
restricting the packet core. Source: 04-calculus.tex:407–452. -/
/- Proof sketch. For each epsilon reuse B.sourceLossEvent and its SAME K0/H0.
For later K/H retain nonnegativity and baseline inclusion unchanged.
Transport all ten certificate fields along D.ofIndex, including cost_large.
Source activity, cost, precision and member paths are unchanged; rewrite
castFormulaEvaluation_jet for normalization and the existing mechanism lemmas. -/
theorem toSourceLossEvent (B : DifferentiatedPacketBounds A E) :
    FixedSourceLossEvent A (fun i => D.toEval (E i)) (D.toUniformBounds B.toUniformPacketBounds)
      (D.toFixedSourceLossData B) := by
  intro epsilon hepsilon
  obtain ⟨K0, H0, hH0, hP⟩ := B.sourceLossEvent epsilon hepsilon
  refine ⟨K0, H0, hH0, ?_⟩
  intro K H hK hH
  obtain ⟨hK_nonneg, hLoss⟩ := hP K H hK hH
  refine ⟨hK_nonneg, ?_⟩
  intro hHcomp
  have hLossB := hLoss hHcomp
  have hact : ∀ (s : PacketSourceIndex (D.toUniformBounds B.toUniformPacketBounds)) z,
      z ∈ s.active → z ∈ (D.ofIndex s).active := fun s z hz => by
    rw [← D.ofIndex_active s]; exact hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z hz hready
    exact hLossB.cost_large (D.ofIndex s) z (hact s z hz) hready
  · intro s hjoin sign α word hword z hz hready hdem hloss
    have hjoin' : (D.ofIndex s).term.mechanism.joinIndex = none :=
      (D.ofIndex_joinIndex s).symm.trans hjoin
    exact hLossB.cutoff_raw_loss (D.ofIndex s) hjoin' sign α word hword z (hact s z hz) hready hdem hloss
  · intro s hjoin sign j α l hreq word hword z hz hready hdem hdom
    have hjoin' : (D.ofIndex s).term.mechanism.joinIndex = none :=
      (D.ofIndex_joinIndex s).symm.trans hjoin
    exact hLossB.cutoff_background_raw_loss (D.ofIndex s) hjoin' sign j α l hreq word hword z
      (hact s z hz) hready hdem hdom
  · intro s hjoin l word hword z hz hready
    have hjoin' : (D.ofIndex s).term.mechanism.joinIndex = none :=
      (D.ofIndex_joinIndex s).symm.trans hjoin
    exact hLossB.cutoff_background_loss (D.ofIndex s) hjoin' l word hword z (hact s z hz) hready
  · intro s c r hr hd hl cos hc hmech word hword z hz hready
    exact hLossB.cutoff_rule_loss (D.ofIndex s) c r hr hd hl cos hc
      (D.toMechanism_eq_cutoff hmech) word hword z (hact s z hz) hready
  · intro s hjoin r hr hband word hword z hz hready
    have hjoin' : (D.ofIndex s).term.mechanism.joinIndex = none :=
      (D.ofIndex_joinIndex s).symm.trans hjoin
    rw [D.toFixedSourceLossData_normalization_jet B]
    exact hLossB.cutoff_normalization_loss (D.ofIndex s) hjoin' r hr hband word hword z (hact s z hz) hready
  · intro s hjoin sign j l hj z hz hready hroom
    have hjoin' : (D.ofIndex s).term.mechanism.joinIndex = none :=
      (D.ofIndex_joinIndex s).symm.trans hjoin
    exact hLossB.cutoff_scale_loss (D.ofIndex s) hjoin' sign j l hj z (hact s z hz) hready hroom
  · intro s j hjoin r hr hband word hword z hz hready hcollar
    have hjoin' : (D.ofIndex s).term.mechanism.joinIndex = some j :=
      (D.ofIndex_joinIndex s).symm.trans hjoin
    rw [D.toFixedSourceLossData_normalization_jet B]
    exact hLossB.join_normalization_loss (D.ofIndex s) j hjoin' r hr hband word hword z (hact s z hz) hready hcollar
  · intro s j hjoin r hr hband word hword z hz hready hroom
    have hjoin' : (D.ofIndex s).term.mechanism.joinIndex = some j :=
      (D.ofIndex_joinIndex s).symm.trans hjoin
    rw [D.toFixedSourceLossData_normalization_jet B]
    exact hLossB.later_join_normalization_loss (D.ofIndex s) j hjoin' r hr hband word hword z (hact s z hz) hready hroom
  · intro s j hjoin z hz hready
    have hjoin' : (D.ofIndex s).term.mechanism.joinIndex = some j :=
      (D.ofIndex_joinIndex s).symm.trans hjoin
    exact hLossB.join_factor_loss (D.ofIndex s) j hjoin' z (hact s z hz) hready

end Hilbert16.OrdinaryPacketPackages.ProductRoom
