import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Reserve for the supported source estimates

The numerical loss estimates do not read the reserve. Increasing it below
one keeps the selected source terms, costs and normalizations. This allows
a fixed total allowance to be divided among finitely many multiplications.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–429,513–527.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {U : UniformPacketBounds A E}

/-- Increase the reserve on the same source terms. The normalization and
join weight used in the loss event are unchanged. -/
def FixedSourceLossData.raiseReserve (D : FixedSourceLossData A E U) (r : ℝ) (r1 : r < 1) :
    FixedSourceLossData A E U :=
  { D with
    joinReserve := max r D.joinReserve
    joinReserve_positive := D.joinReserve_positive.trans_le (le_max_right _ _)
    joinReserve_lt_one := max_lt r1 D.joinReserve_lt_one
    join_precision_room := fun s j hj => (D.join_precision_room s j hj).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_pos s.term.precision_positive s.term.costLower_positive).le) }

/-- The numerically controlled tails for every loss level belong to the same
normalizations and terms after raising the reserve. -/
theorem NumericalSourceLossBounds.raiseReserve {D : FixedSourceLossData A E U}
    {epsilon K r : ℝ} {H : RateThreshold m} (r1 : r < 1)
    (bounds : NumericalSourceLossBounds A E U D epsilon K H) :
    NumericalSourceLossBounds A E U (D.raiseReserve r r1) epsilon K H :=
  ⟨bounds.cost_large, bounds.cutoff_raw_loss, bounds.cutoff_background_raw_loss,
    bounds.cutoff_background_loss, bounds.cutoff_rule_loss, bounds.cutoff_normalization_loss,
    bounds.cutoff_scale_loss, bounds.join_normalization_loss, bounds.later_join_normalization_loss,
    bounds.join_factor_loss⟩

/-- All estimates of the actual reply are kept, with only its bookkeeping
reserve increased. -/
def SourceControlledPacketBounds.raiseReserve (B : SourceControlledPacketBounds A E)
    (r : ℝ) (r1 : r < 1) : SourceControlledPacketBounds A E :=
  { B with
    fixedSourceLossData := B.fixedSourceLossData.raiseReserve r r1
    sourceLossEvent := by
      intro epsilon epsilon0
      obtain ⟨K, H, expressions, responds⟩ := B.sourceLossEvent epsilon epsilon0
      refine ⟨K, H, expressions, ?_⟩
      intro K' H' hK hH
      obtain ⟨h0, ready⟩ := responds K' H' hK hH
      exact ⟨h0, fun h => (ready h).raiseReserve r1⟩ }

/-- The requested lower reserve is paid on the same packet estimates. -/
theorem SourceControlledPacketBounds.le_raiseReserve (B : SourceControlledPacketBounds A E)
    (r : ℝ) (r1 : r < 1) : r ≤ (B.raiseReserve r r1).joinReserve :=
  le_max_left _ _

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom

/-- Divide a fixed physical loss allowance among finitely many factors.
The exponent is the number of multiplication estimates in the chosen
finite formula. -/
theorem exists_source_retention (N : ℕ) {θ : ℝ} (hθ : θ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ θ ≤ r ^ N := by
  let r : ℝ := 1 - (min 1 (1 - θ)) / (2 * ((N : ℝ) + 1))
  have ε : 0 < min 1 (1 - θ) := lt_min zero_lt_one (sub_pos.mpr hθ)
  have den : 0 < 2 * ((N : ℝ) + 1) := by positivity
  have sub0 : 0 < min 1 (1 - θ) / (2 * ((N : ℝ) + 1)) := div_pos ε den
  have subsmall : min 1 (1 - θ) / (2 * ((N : ℝ) + 1)) ≤ 1 / 2 := by
    apply (div_le_iff₀ den).mpr
    have h := min_le_left (1 : ℝ) (1 - θ)
    linarith
  have r0 : 0 < r := by dsimp [r]; linarith
  have r1 : r < 1 := by dsimp [r]; linarith
  have power : ∀ d : ℕ, 1 - d * (1 - r) ≤ r ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih r0.le)
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg (1 - r))]
  refine ⟨r, r0, r1, le_trans ?_ (power N)⟩
  have scale : (N : ℝ) * (min 1 (1 - θ) / (2 * ((N : ℝ) + 1))) ≤ 1 - θ := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    have low := sub_pos.mpr hθ
    have h := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (1 - θ)) (Nat.cast_nonneg (α := ℝ) N)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) low.le]
  dsimp [r]
  linarith

#print axioms Hilbert16.Blueprint.SourceControlledPacketBounds.raiseReserve
#print axioms exists_source_retention

end Hilbert16.CleanRoom
