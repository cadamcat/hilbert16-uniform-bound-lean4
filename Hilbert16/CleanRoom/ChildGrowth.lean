import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedRawChildGrowth
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedRawChildTuple
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GrowthRequest
import Hilbert16.CleanRoom.PlannedLetters
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SideDemand
import Hilbert16.CleanRoom.Store
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.GrowthBounds
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.SourceChildEvaluations
/-! # Growth of the positive input children on a common analytic demand -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.AnalyticOperations Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  (Q : Fin s → PacketRequest M N K c)
  {R : PacketRequest M N K c} {r : ℕ} {η : ℝ} {ι : Type}

/-- The fixed loss determines the side weight before the family.
Then one constant and one threshold serve the positive children
of all the operands on this owning fringe.
Source: `03-separation.tex:91–112`, `04-calculus.tex:245–313,632–652`. -/
theorem positive_child_growth (pos : 0 < η)
    (tests : ControlledPacketTests G c (H.sideDemand ok adm laws Q R r η) ι)
    (args : ∀ i q, PacketEvaluation (H.cutArgument ok adm i) (tests.test q))
    (bounds : ∀ i, DifferentiatedPacketBounds tests (args i))
    (growth : ∀ i, PacketLabelGrowth tests (args i)
      (H.growthRequest ok adm laws Q R r) (H.growthCost ok adm laws Q R r i))
    (u : TransitionRequest M) (hu : u ∈ R.transitions) (next : u.band.val + 1 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ far : RateThreshold M,
      (∀ e ∈ far.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ i q a, a ∈ H.growthChildren ok adm laws Q u i →
        ∀ w : List (ComplexDerivativeSlot (N+K)), w.length ≤ r → ∀ z,
          z ∈ ((tests.test q).geometry.room u.sign u.band).fringe →
          (tests.test q).InWindow far z.re →
          ‖weightedRawChildJet (args i q) u.sign u.band 0 a w z‖ ≤
            B * Real.exp (-(a-η) * (((tests.test q).geometry.determination
              u.sign u.band).scale u.band z).re) := by
  let cost := fun i => |H.growthCost ok adm laws Q R r i|
  have paid (i) : PacketLabelGrowth tests (args i) (H.growthRequest ok adm laws Q R r) (cost i) :=
    labelGrowth_mono_constant (growth i) (le_abs_self _)
  have words : (H.sideDemand ok adm laws Q R r η).derivatives ⊆
      (H.growthRequest ok adm laws Q R r).derivatives := Finset.Subset.refl _
  choose W positive thresholds listed all using fun i => weighted_raw_child_jet_growth
    (bounds i) (abs_nonneg _) (paid i) words η pos (H.sideDemand_weight ok adm laws Q R r η i)
  obtain ⟨B,hB,factors⟩ := exists_weighted_child_finite_envelope G u.band
    (H.growthChildren ok adm laws Q u) (jetWords (N+K) r) W cost
  let far : RateThreshold M := ⟨(List.finRange s).flatMap fun i => (thresholds i).comparisons⟩
  refine ⟨B,hB,far,?_,?_⟩
  · intro e he
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp he
    exact listed i e hit
  · rintro i q a ha w hw z hz ⟨after,ready⟩
    have read := H.growthRequest_charge ok adm laws Q r u hu i a ha
    have hj := H.sideDemand_order ok adm laws Q R r η (mem_jetWords.mpr hw)
    have ratio := all i q u.sign u.band next 0 a read w hj z hz
      ⟨after,fun e he => ready e (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,he⟩)⟩
    exact ratio.trans (mul_le_mul_of_nonneg_right
      ((factors i).2 a ha w (mem_jetWords.mpr hw)) (Real.exp_nonneg _))

#print axioms positive_child_growth

end Hilbert16.CleanRoom.RawStack
