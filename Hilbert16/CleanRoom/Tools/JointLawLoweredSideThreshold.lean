import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideProfile
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAtGoodContour
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlopeThreshold
import Hilbert16.FlagContours.Slice
import Hilbert16.Separation.InnerBarrierAngle
/-! # The common numerical threshold for the smaller side power -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.CleanRoom.Calculation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Choose the rate and gap thresholds and the two error payments
before selecting the continuous side. The same choice works on every
member of the original controlled family.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:43–54,91–112,142–147. -/
theorem loweredSide_threshold (A : ControlledPacketTests F b R ι) {w c K eps : ℝ}
    (weight : 0 ≤ w) (constant : 0 < c) (power : K ≤ 4) (positive : 0 < eps)
    (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j) :
    ∃ ratio : ℝ, 0 ≤ ratio ∧ w * m * ratio ≤ 1 / 32 ∧ ∃ start : ℝ, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j u, start ≤ u → ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        LoweredSideControls (A.test i).geometry sign j w c K ratio u := by
  obtain ⟨goodStart, goodCut, goodNames, good⟩ := raisedSide_good_threshold_payments A weight positive angles
  obtain ⟨ratio, ratioPositive, smallRatio, slopeStart, slopeCut, slopeNames, slope⟩ :=
    raisedSide_later_threshold A weight (Real.exp 6 + 11)
  obtain ⟨scaleFloor, scales⟩ := eventually_atTop.mp
    (Hilbert16.Separation.eventually_mul_one_add_pow_le_exp (max c 1) 5)
  let scaleCut : List (RateExpression m × ℝ) := List.ofFn (fun j => (.logarithm j, scaleFloor))
  let H : RateThreshold m := ⟨(goodCut.comparisons ++ slopeCut.comparisons) ++ scaleCut⟩
  refine ⟨ratio, ratioPositive, smallRatio, max goodStart slopeStart, H, ?_, ?_⟩
  · intro e held
    rcases List.mem_append.mp held with previous | scale
    · exact (List.mem_append.mp previous).elim (goodNames e) (fun h => (slopeNames e h).mem_threshold A)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp scale
      obtain ⟨f, member, name⟩ := A.logarithm_comparisons j
      exact ⟨f, member, name.symm⟩
  intro i sign j u late past ready
  let T := A.test i
  let G := T.geometry
  let x := T.path.referenceLog j u
  let r := T.path.rate j u
  have hg := good i sign j u ((le_max_left _ _).trans late) past (fun e h =>
    ready e (List.mem_append_left _ (List.mem_append_left _ h)))
  obtain ⟨large, error, cosine, later⟩ := slope i sign j u ((le_max_right _ _).trans late) past (fun e h =>
    ready e (List.mem_append_left _ (List.mem_append_right _ h)))
  have scaleReady : scaleFloor ≤ x := ready (.logarithm j, scaleFloor)
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have exponential : max c 1 * (1 + x) ^ 5 ≤ Real.exp x := scales x scaleReady
  have xLarge : 1 ≤ x := by linarith [large, Real.exp_pos 6]
  have speed := G.rates_positive sign j u past
  refine ⟨large, error, cosine, hg.2.2.1, hg.2.2.2, ?_, ?_, later⟩
  · have quadratic : x ^ 2 ≤ Real.exp x := by
      calc
        _ ≤ (1 + x) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ (1 + x) ^ (5 : ℕ) := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ _ := (le_mul_of_one_le_left (by positivity) (le_max_right c 1)).trans exponential
    have eighth : 8 * r ≤ G.epsilon j * Real.exp x := by
      have h := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 32 * Real.exp 1 by linarith [Real.add_one_le_exp 1]) speed.le
      exact (h.trans hg.2.2.2).trans (mul_le_mul_of_nonneg_left quadratic (G.epsilon_positive j).le)
    have absorbs : 1 ≤ G.epsilon j / 8 * T.path.joinCost j u := by
      change 1 ≤ G.epsilon j / 8 * (Real.exp x / r)
      rw [← mul_div_assoc]
      apply (le_div_iff₀ speed).mpr
      nlinarith only [eighth]
    exact error.trans ((by norm_num : (1 / 100 : ℝ) ≤ 1).trans absorbs)
  · have posPower : 0 < Real.rpow x (K + 1) := Real.rpow_pos_of_pos (zero_lt_one.trans_le xLarge) _
    have buffer : c * Real.rpow x (K + 1) ≤ Real.exp x := by
      calc
        _ ≤ max c 1 * (1 + x) ^ 5 := by
          apply mul_le_mul (le_max_left _ _) _ posPower.le (zero_le_one.trans (le_max_right _ _))
          calc
            Real.rpow x (K + 1) ≤ Real.rpow x 5 := Real.rpow_le_rpow_of_exponent_le xLarge (by linarith)
            _ = x ^ (5 : ℕ) := Real.rpow_natCast x 5
            _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ _ := exponential
    have absorbs : 1 ≤ T.path.scale j u / (c * Real.rpow x (K + 1)) :=
      (le_div_iff₀ (mul_pos constant posPower)).mpr (by simpa [FreePath.scale, x] using buffer)
    exact error.trans ((by norm_num : (1 / 100 : ℝ) ≤ 1).trans absorbs)

#print axioms loweredSide_threshold

end Hilbert16.CleanRoom.JointGrowth
