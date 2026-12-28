import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Sharp.Bounds
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Formulas
import Hilbert16.OrdinaryPacketPackages.Sharp.Logistic
import Hilbert16.OrdinaryPacketPackages.Sharp.Uniform
/-!
# Differentiated bounds on the sharp core

The jets of the global logistic cutoff along the finitely many requested
words are bounded. Their fixed bound is absorbed in the additive numerical
constant; source costs, normalization and join data are retained.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

local notation "Slot" => ComplexDerivativeSlot (n + k)

/-- A common bound for the jets of the logistic cutoff along finitely many words. -/
def sigmoidJetBound (e : Fin (n + k)) (W : Finset (List Slot)) : ℝ :=
  ∑ w ∈ W, Classical.choose (norm_complexIndependentJet_sigmoidCutoff_le e w)

theorem norm_sigmoid_jet_le (e : Fin (n + k)) {W : Finset (List Slot)} {w : List Slot}
    (hw : w ∈ W) (x : ComplexSpace (n + k)) :
    ‖complexIndependentJet w (sigmoidCutoff e) x‖ ≤ sigmoidJetBound e W := by
  have hspec := fun v => Classical.choose_spec (norm_complexIndependentJet_sigmoidCutoff_le e v)
  refine ((hspec w).2 x).trans ?_
  exact Finset.single_le_sum (f := fun v => Classical.choose
    (norm_complexIndependentJet_sigmoidCutoff_le e v)) (fun v _ => (hspec v).1) hw

/-- A positive background transition on the sharp core. -/
def sharpBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ}
    {H : RateThreshold m} {K : ℝ} (U : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i))
      l sign j M H K where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation i := castFormula (sharpFormula_backgroundTransition _ _ _ _)
    (sharpFormulaEvaluation (E i) _ (cutoffFree_backgroundTransition _ _ _ _) (U.evaluation i))
  estimate := U.estimate
  zero_child := U.zero_child

/-- A background label transition on the sharp core. -/
def sharpBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i))
      l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := castFormula (sharpFormula_backgroundLabelTransition _ _ _ _ _)
    (sharpFormulaEvaluation (E i) _ (cutoffFree_backgroundLabelTransition _ _ _ _ _)
      (U.evaluation i))
  estimate := U.estimate

theorem sharp_cost_loss_nonneg {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (sharpUniformBounds (t₀ := t₀) (e := e) U)) {z : ℂ}
    (hz : z ∈ s.active) (V : VanishingModulus) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ V.value z.re * s.term.cost z + K := by
  have := s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2
  have := V.nonnegative z.re
  positivity


/-- The normalization and join data of the sharp core, fixed before every
numerical loss level on the unchanged source list. -/
def sharpFixedSourceLossData (DB : DifferentiatedPacketBounds A E) :
    FixedSourceLossData A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i))
      (sharpUniformBounds DB.toUniformPacketBounds) where
  normalization i sign r hr := castFormula (sharpFormula_normalization _ _ _)
    (sharpFormulaEvaluation (E i) _ (cutoffFree_normalization _ _ _)
      (DB.normalization i sign r hr))
  joinWeight := DB.joinWeight
  joinWeight_nonnegative := DB.joinWeight_nonnegative
  joinReserve := DB.joinReserve
  joinReserve_positive := DB.joinReserve_positive
  joinReserve_lt_one := DB.joinReserve_lt_one
  join_precision_room := by
    intro s j hs
    exact DB.join_precision_room (unsharpIndex s) j ((unsharpIndex_joinIndex s).symm.trans hs)

end Hilbert16.OrdinaryPacketPackages
