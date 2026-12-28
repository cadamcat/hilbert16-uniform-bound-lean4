import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # One extracted weight has a common sublist jet bound -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Fixing the real exponent makes the weight-jet prefactor common to all
requested words, members and matching current representatives. -/
theorem fixedWeight_fringe_subJetBound_uniform
    {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (sign : Bool) (j : Fin m)
    (e eta : ℝ) (heta : 0 < eta) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room sign j).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C sign j), s.lift = (E idx).lift sign j → (A.test idx).input z ∈ s.domain →
        SubJetBound (fun x => TaylorSeries.weight (s.scaleValue j x) e) ((A.test idx).input z) word
          (D * Real.exp (-(e - eta) * (((A.test idx).geometry.determination sign j).scale j z).re)) := by
  obtain ⟨Bw, _, hweight⟩ := transitionWeightJet_family_small_loss B eta heta
  let V := ((m : ℝ) + 1) * Real.exp 1
  let weights := Q.derivatives.toList.map fun w => transitionWeightJetFactor F j w e Bw V
  have hn : ∀ v ∈ weights, 0 ≤ v := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact transitionWeightJetFactor_nonneg F j w e Bw V
  let D := 1 + weights.sum
  have hD : 1 ≤ D := by dsimp [D]; linarith [List.sum_nonneg hn]
  have hfactor : ∀ w ∈ Q.derivatives, transitionWeightJetFactor F j w e Bw V ≤ D := by
    intro w hw
    have hmem : transitionWeightJetFactor F j w e Bw V ∈ weights :=
      List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩
    have hh := List.single_le_sum hn _ hmem
    dsimp [D]; linarith
  refine ⟨transitionWeightLossThreshold A eta, D, hD,
    transitionWeightLossThreshold_commonFar A eta, ?_⟩
  intro idx word hw z hz hb hr s hs hxs v hv
  simp only [TaylorSeries.weight]
  rw [transitionWeightJet_eq_complexIndependentJet (E idx) sign j e v hz.1 s hxs hs]
  have hvQ := Q.derivatives_sublist word hw v hv
  exact (hweight idx sign j e v hvQ z (BandRoom.fringe_subset_belowSide _ hz) hb hr).trans
    (mul_le_mul_of_nonneg_right (hfactor v hvQ) (Real.exp_nonneg _))

end Hilbert16.ExponentialMonomial
