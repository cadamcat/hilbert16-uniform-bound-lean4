import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialEntryThreshold
import Hilbert16.ChartRoomContinuation.InitialSixthPowerThreshold
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-! # A common threshold for the initial chart band comparisons -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.InversePackets.DatumEstimates
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison

/-- The family comparisons enforce all the original column bounds used
to retain the entering collar and compare the sixth-power upper edge.
The common side weight fixes the scale ratio at the original log gaps.
Source `02-flags.tex:581–630,659–697,735–760`, `03-separation.tex:91–112`
and `04-calculus.tex:795–812`. -/
theorem initialBandComparisonThreshold_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}
    (E : FlagChartExtension C) (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    (first : Fin m) (q : ℕ) (L : ℝ) {η cap : ℝ} (ηPositive : 0 < η) (capPositive : 0 < cap) :
    ∃ (w K θ : ℝ) (threshold : RateThreshold m),
      2 ≤ w ∧ (∀ i, (A.test i).geometry.sideWeight = w) ∧
      0 ≤ K ∧ 0 < θ ∧ (∀ i j, θ ≤ (A.test i).geometry.epsilon j) ∧ familyGate A threshold ∧
      ∀ a u, (A.test a).workingAnchor ≤ u → threshold.Ready (A.test a).path u →
        (A.test a).geometry.error.value u ≤ 1 / 100 ∧
        (∀ l, 1 ≤ (A.test a).path.rate l u) ∧
        (∀ j, j ∉ range F.freeNode →
          ∑ l, |F.coefficient j l| * (Real.exp ((A.test a).path.referenceLog l u) * (A.test a).path.rate l u) ≤
            K * (A.test a).path.rate j u) ∧
        ∀ j, let f := (A.test a).path.referenceLog j u
          11 ≤ f ∧ cap * (4 * (3 + w * (m : ℝ))) ≤ 1 + f ∧
          cap * (1 + f) ^ 6 ≤ Real.exp f ∧
          (∀ i, j ≤ i → (A.test a).path.referenceLog i u ≤ f) ∧
          (∀ i, j < i → Real.exp ((A.test a).path.referenceLog i u) ≤
            (1 / (16 * w * (m : ℝ))) * Real.exp f) ∧
          (2 * A.commonBound * (2 * (1 + Real.exp 1 * K) ^ m * L) * 6 ^ q) / θ ≤
            (A.test a).path.rate j u ∧ 6 / (A.test a).path.rate j u ≤ η := by
  obtain ⟨side, _, fixed⟩ := rooms.2
  let w := max 2 side
  have two : 2 ≤ w := le_max_left _ _
  have sideEq (a : ι) : (A.test a).geometry.sideWeight = w := by
    have old := (A.test a).geometry.sideWeight_large
    rw [(fixed a).1] at old
    exact (fixed a).1.trans (max_eq_right old).symm
  have mOne : 1 ≤ (m : ℝ) := by
    have natural : 1 ≤ m := Nat.zero_lt_of_lt first.isLt
    exact_mod_cast natural
  let gapFactor := 16 * w * (m : ℝ)
  have factorOne : 1 ≤ gapFactor := by
    have h : (32 : ℝ) ≤ gapFactor := by
      calc
        _ = 16 * 2 * 1 := by norm_num
        _ ≤ gapFactor := mul_le_mul (mul_le_mul_of_nonneg_left two (by norm_num)) mOne
          (by norm_num) (mul_nonneg (by norm_num) (by linarith only [two]))
    linarith only [h]
  have factorPositive := zero_lt_one.trans_le factorOne
  obtain ⟨outer, outerGate, outerBounds⟩ := initialSixthPowerThreshold_exists_of_floors
    A first cap (4 * (3 + w * (m : ℝ))) 11 (Real.log gapFactor) capPositive
  obtain ⟨K, θ, entry, Knonnegative, θPositive, angle, entryGate, entryBounds⟩ :=
    initialEntryThreshold_exists E A rooms first q L ηPositive
  let threshold : RateThreshold m := ⟨outer.comparisons ++ entry.comparisons⟩
  refine ⟨w, K, θ, threshold, two, sideEq, Knonnegative, θPositive, angle, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with ho | he
    · exact outerGate e ho
    · exact entryGate e he
  intro a u anchor ready
  obtain ⟨error, column⟩ := outerBounds a u anchor (fun e h => ready e (List.mem_append_left _ h))
  obtain ⟨_, rates, weighted, collar⟩ :=
    entryBounds a u anchor (fun e h => ready e (List.mem_append_right _ h))
  refine ⟨error, rates, weighted, fun j => ?_⟩
  obtain ⟨reference, separation, expBound, gaps⟩ := column j
  refine ⟨(le_max_right _ _).trans reference, separation, expBound, ?_, ?_, (collar j).1, (collar j).2⟩
  · intro i order
    rcases order.eq_or_lt with same | strict
    · subst i
      exact le_rfl
    · exact sub_nonneg.mp ((Real.log_nonneg factorOne).trans (gaps i strict))
  · intro i order
    have h := Real.exp_le_exp.mpr (gaps i order)
    rw [Real.exp_log factorPositive, Real.exp_sub] at h
    change Real.exp ((A.test a).path.referenceLog i u) ≤
      (1 / gapFactor) * Real.exp ((A.test a).path.referenceLog j u)
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ factorPositive).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ (Real.exp_pos _)).mp h)

#print axioms initialBandComparisonThreshold_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
