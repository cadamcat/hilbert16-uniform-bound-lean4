import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallNormalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:306–325,562–565,1426–1491`.

Scale only the two fast vectors by the positive lamRoom. Their norms are then <2G.amplitude, while state and parameter remain inside the quadrupled G box. Apply G.majorizes there, rewrite with hscale, and lower lamRoom^totalDegree by lamRoom^eventCount using hdegree and lamRoom>=1. Divide by the positive event factor. Constants: explicit lamRoom>=64; there are no choice-dependent room constants; hscale/hdegree are hypotheses on the tree weights. -/
theorem mixedTree_weight_small_room_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (lamRoom : ℝ) (hlam : 64 ≤ lamRoom)
    (hscale : ∀ (T : OrderedMixedTree S) (z : ℂ) (x : MixedCoefficientPoint S),
      T.weight (z • x.1, z • x.2.1, x.2.2.1, x.2.2.2) =
        z ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x)
    (hdegree : ∀ T : OrderedMixedTree S, T.eventCount ≤ ∑ p, additiveFastDegree (T.index p)) :
    ∀ (T : OrderedMixedTree S) x, x ∈ mixedSmallCoefficientRoom G lamRoom →
      ‖T.weight x‖ ≤ G.majorant T /
        (lamRoom * (1 + 4 / S.fastLower)) ^ T.eventCount := by
  intro T x hx
  have hlampos : 0 < lamRoom := by linarith
  have hkpos : 0 < 1 + 4 / S.fastLower := by
    have hf : 0 < S.fastLower := S.fastLower_positive
    have h4 : 0 < 4 / S.fastLower := by positivity
    linarith
  -- Scale the two fast vectors up by the room factor; the state and the
  -- parameter coordinates are kept.
  set y : MixedCoefficientPoint S :=
    ((lamRoom : ℂ) • x.1, (lamRoom : ℂ) • x.2.1, x.2.2.1, x.2.2.2) with hy
  have hnorm : ∀ {N : ℕ} (v : ComplexSpace N), ‖(lamRoom : ℂ) • v‖ = lamRoom * ‖v‖ :=
    fun v => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_ofPred_eq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hA : lamRoom * (2 * G.amplitude / lamRoom) = 2 * G.amplitude := by
    rw [mul_comm, div_mul_cancel₀ _ hlampos.ne']
  have hI : lamRoom * (2 * G.inputRadius / lamRoom) = 2 * G.inputRadius := by
    rw [mul_comm, div_mul_cancel₀ _ hlampos.ne']
  have hP : lamRoom * (2 * G.parameterRadius / lamRoom) = 2 * G.parameterRadius := by
    rw [mul_comm, div_mul_cancel₀ _ hlampos.ne']
  have hybox : y ∈ mixedCoefficientBox S
      (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(lamRoom : ℂ) • x.1‖ < 4 * G.amplitude
      rw [hnorm]
      have hlt := mul_lt_mul_of_pos_left h1 hlampos
      rw [hA] at hlt
      linarith [G.amplitude_positive]
    · show ‖(lamRoom : ℂ) • x.2.1‖ < 4 * G.amplitude
      rw [hnorm]
      have hlt := mul_lt_mul_of_pos_left h2 hlampos
      rw [hA] at hlt
      linarith [G.amplitude_positive]
    · show ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius
      have hle : 2 * G.inputRadius / lamRoom ≤ 2 * G.inputRadius :=
        div_le_self (by linarith [G.input_positive]) (by linarith)
      linarith [G.input_positive]
    · show ‖x.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius
      have hle : 2 * G.parameterRadius / lamRoom ≤ 2 * G.parameterRadius :=
        div_le_self (by linarith [G.parameter_positive]) (by linarith)
      linarith [G.parameter_positive]
  set d := ∑ q, additiveFastDegree (T.index q) with hd
  set r := T.eventCount with hr
  have hrd : r ≤ d := by rw [hr, hd]; exact hdegree T
  have hws : T.weight y = (lamRoom : ℂ) ^ d * T.weight x := by
    rw [hd]; exact hscale T (lamRoom : ℂ) x
  have hmaj := G.majorizes T y hybox
  have hxy : ‖T.weight y‖ = lamRoom ^ d * ‖T.weight x‖ := by
    rw [hws, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
  have hpow : lamRoom ^ r ≤ lamRoom ^ d := pow_le_pow_right₀ (by linarith) hrd
  rw [le_div_iff₀ (pow_pos (mul_pos hlampos hkpos) r)]
  calc ‖T.weight x‖ * (lamRoom * (1 + 4 / S.fastLower)) ^ r
      = ‖T.weight x‖ * lamRoom ^ r * (1 + 4 / S.fastLower) ^ r := by
        rw [mul_pow]; ring
    _ ≤ ‖T.weight x‖ * lamRoom ^ d * (1 + 4 / S.fastLower) ^ r := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hkpos.le r)
        exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖T.weight y‖ * (1 + 4 / S.fastLower) ^ r := by rw [hxy]; ring
    _ ≤ G.majorant T := hmaj

end Hilbert16.MixedLayers
