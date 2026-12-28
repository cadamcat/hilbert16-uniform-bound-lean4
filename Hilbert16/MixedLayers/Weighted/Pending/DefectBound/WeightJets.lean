import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.BinLog
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
/-! # Uniform bin-weight jets over a fixed finite derivative order -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

def wordsOfLengthAtMost {d : ℕ} (N : ℕ) :
    Finset (List (ComplexDerivativeSlot d)) :=
  (List.finite_length_le (ComplexDerivativeSlot d) N).toFinset

theorem uniformWeightJetBound
    (X : MixedWeightedChart word A) (N : ℕ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ N →
      ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ)
        (g : ComplexSpace (n + k) → ℂ),
        0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
        (∀ x ∈ Metric.ball x₀ r,
          binModulus X.extension X.binNode x = Real.exp (g x).re) →
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Cw / r ^ N := by
  classical
  let Vs := wordsOfLengthAtMost (d := n + k) N
  have hVs : Vs.Nonempty := by
    refine ⟨[], ?_⟩
    simp [Vs, wordsOfLengthAtMost]
  let CwOf := fun v : List (ComplexDerivativeSlot (n + k)) =>
    Classical.choose (X.weight_jet_bound v)
  have hCwOf : ∀ v, 0 ≤ CwOf v ∧
      ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ)
        (g : ComplexSpace (n + k) → ℂ),
        0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
        (∀ x ∈ Metric.ball x₀ r,
          binModulus X.extension X.binNode x = Real.exp (g x).re) →
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤
          CwOf v / r ^ v.length := by
    intro v
    exact Classical.choose_spec (X.weight_jet_bound v)
  let Cw := Vs.sup' hVs CwOf
  have hCw_nonneg : 0 ≤ Cw := by
    have hnil : [] ∈ Vs := by simp [Vs, wordsOfLengthAtMost]
    exact le_trans ((hCwOf ([] : List (ComplexDerivativeSlot (n + k)))).1)
      (Finset.le_sup' CwOf hnil)
  refine ⟨Cw, hCw_nonneg, ?_⟩
  intro v hv p x₀ r g hr hr1 hga hmod hosc
  have hvSet : v ∈ Vs := by
    simp [Vs, wordsOfLengthAtMost, hv]
  have hCvw : CwOf v ≤ Cw := Finset.le_sup' CwOf hvSet
  have hraw := (hCwOf v).2 p x₀ r g hr hr1 hga hmod hosc
  have hpow : r ^ N ≤ r ^ v.length := pow_le_pow_of_le_one hr.le hr1 hv
  have hfirst : CwOf v / r ^ v.length ≤ Cw / r ^ v.length :=
    div_le_div_of_nonneg_right hCvw (pow_nonneg hr.le _)
  have hsecond : Cw / r ^ v.length ≤ Cw / r ^ N :=
    div_le_div_of_nonneg_left hCw_nonneg (pow_pos hr N) hpow
  exact hraw.trans (hfirst.trans hsecond)

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
