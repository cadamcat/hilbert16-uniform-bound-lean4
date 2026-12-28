import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# Small shifts keep box points in the small series region
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallSR_fastSlotShift_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {ω ν N r₀ ρ : ℝ}
    (hω : 0 ≤ ω) (hν : 0 ≤ ν) (hνN : ν ≤ N) (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ ρ)
    (v : ℂ × ℂ) (hv : ‖v‖ ≤ ρ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ r₀)
    (t : Fin (Fintype.card (FastSlotIndex g))) :
    ‖fastSlotShift g ω ν v z t‖ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) := by
  have hcs : ∀ c : Fin 2, ‖fastClockShift v c‖ ≤ ρ := by
    intro c
    unfold fastClockShift
    split_ifs
    · exact (norm_fst_le v).trans hv
    · exact (norm_snd_le v).trans hv
  have hM : 0 ≤ max (max N 1) ω := by positivity
  have hexp_ge_one : 1 ≤ Real.exp (max (max N 1) ω * ρ) :=
    Real.one_le_exp (mul_nonneg hM hρ)
  have hcw : |fastChargeWeight ν| ≤ max (max N 1) ω := by
    unfold fastChargeWeight
    split_ifs with h0
    · rw [abs_one]
      exact (le_max_right N 1).trans (le_max_left _ _)
    · rw [abs_of_nonneg hν]
      exact (hνN.trans (le_max_left N 1)).trans (le_max_left _ _)
  have hexp_charge :
      ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖ ≤
        Real.exp (max (max N 1) ω * ρ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-(fastChargeWeight ν : ℂ) * fastClockShift v d).re
        ≤ ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d‖ := Complex.re_le_norm _
      _ = |fastChargeWeight ν| * ‖fastClockShift v d‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ max (max N 1) ω * ρ := mul_le_mul hcw (hcs d) (norm_nonneg _) hM
  have hexp_shift :
      ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ ≤
        Real.exp (max (max N 1) ω * ρ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-(ω : ℂ) * fastClockShift v (otherMixedClock d)).re
        ≤ ‖-(ω : ℂ) * fastClockShift v (otherMixedClock d)‖ := Complex.re_le_norm _
      _ = ω * ‖fastClockShift v (otherMixedClock d)‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hω]
      _ ≤ max (max N 1) ω * ρ :=
        mul_le_mul (le_max_right _ _) (hcs _) (norm_nonneg _) hM
  have hzt := hz t
  have h1ρ : ∀ u : ℝ, 0 ≤ u → r₀ * u ≤ (1 + ρ) * r₀ * u := fun u hu => by
    have : r₀ * u + ρ * (r₀ * u) = (1 + ρ) * r₀ * u := by ring
    nlinarith [mul_nonneg hr₀ hu]
  rcases hst : ((fastSlotEquiv g).symm t).1 with _ | _ | l | _ | _ | ⟨c, l⟩ | c | c <;>
    simp only [fastSlotShift, hst]
  · calc
      ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖
        = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_charge (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · calc
      ‖z t * Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t‖ * ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_shift (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · calc
      ‖z t * Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t‖ * ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_shift (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · have hsh : ‖fastSlotAt g z .shift trivial‖ ≤ r₀ := hz _
    have hadd : ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ ≤
        (1 + ρ) * r₀ := by
      calc
        ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖
          ≤ ‖z t‖ + ‖fastClockShift v (otherMixedClock d)‖ * ‖fastSlotAt g z .shift trivial‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ r₀ + ρ * r₀ := add_le_add hzt (mul_le_mul (hcs _) hsh (norm_nonneg _) hρ)
        _ = (1 + ρ) * r₀ := by ring
    calc
      ‖(z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial) *
          Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ *
            ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hadd hexp_shift (norm_nonneg _) (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · have hli : ‖fastSlotAt g z (.leadInverse c) trivial‖ ≤ r₀ := hz _
    calc
      ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖
        ≤ ‖z t‖ + ‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) trivial‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ r₀ + ρ * r₀ := add_le_add hzt (mul_le_mul (hcs c) hli (norm_nonneg _) hρ)
      _ = (1 + ρ) * r₀ * 1 := by ring
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)

/-- The charge weight is at most `N + 1` when `0 ≤ ν ≤ N` and `0 < N`. -/
private theorem smallSR_chargeWeight_le {ν N : ℝ} (hN : 0 < N) (hν : 0 ≤ ν) (hνN : ν ≤ N) :
    |fastChargeWeight ν| ≤ N + 1 := by
  unfold fastChargeWeight
  split_ifs with h0
  · rw [abs_one]; linarith
  · rw [abs_of_nonneg hν]; linarith

/-- Every shifted small slot has norm at most `(1 + ρ) r₀ exp ((N + 1 + ω (1 + σ)) ρ)`, with `ω` the
small slot constant and `σ` the slope shift of the charge. Source: `08-mixed.tex:105–127,1130–1135`. -/
private theorem smallSR_slot_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {ν N ρ r₀ : ℝ} (hν : 0 ≤ ν) (hνN : ν ≤ N) (hN : 0 < N)
    (hρ : 0 ≤ ρ) (hr₀ : 0 ≤ r₀) (v : ℂ × ℂ) (hv : ‖v‖ ≤ ρ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ r₀)
    (t : Fin (Fintype.card (FastSlotIndex g))) :
    ‖smallSlotShift g ν v z t‖ ≤
      (1 + ρ) * r₀ * Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) := by
  have hω : (0 : ℝ) ≤ (smallOmega S : ℝ) := by
    unfold smallOmega; positivity
  have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
  have hωσ : (0 : ℝ) ≤ (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ)) :=
    mul_nonneg hω (by linarith)
  have hcs : ∀ c : Fin 2, ‖fastClockShift v c‖ ≤ ρ := by
    intro c
    unfold fastClockShift
    split_ifs
    · exact (norm_fst_le v).trans hv
    · exact (norm_snd_le v).trans hv
  have hmax : max (max N 1) (smallOmega S : ℝ) ≤
      N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by
    have hω1 : (smallOmega S : ℝ) ≤ (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by
      nlinarith [mul_nonneg hω hσ]
    refine max_le (max_le ?_ ?_) ?_
    · linarith
    · linarith
    · linarith
  have hexp_le : Real.exp (max (max N 1) (smallOmega S : ℝ) * ρ) ≤
      Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmax hρ)
  have hpre : (0 : ℝ) ≤ (1 + ρ) * r₀ := mul_nonneg (by linarith) hr₀
  unfold smallSlotShift
  split
  · -- charge slot
    have hexp : ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
        ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))‖ ≤
        Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hc := smallSR_chargeWeight_le hN hν hνN
      have hsO : ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ =
          (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) := by
        rw [← Complex.ofReal_ratCast, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hω]
      calc (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
            ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d)).re
          ≤ ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d +
            ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d)‖ :=
            Complex.re_le_norm _
        _ ≤ ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d‖ +
            ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d)‖ :=
            norm_add_le _ _
        _ = |fastChargeWeight ν| * ‖fastClockShift v d‖ +
            ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * ‖fastClockShift v (otherMixedClock d)‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hsO]
        _ ≤ (N + 1) * ρ + ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * ρ :=
            add_le_add (mul_le_mul hc (hcs d) (norm_nonneg _) (by linarith))
              (mul_le_mul_of_nonneg_left (hcs _) (mul_nonneg hσ hω))
        _ ≤ (N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ := by
            nlinarith [mul_nonneg hω hρ]
    have hX := Real.exp_pos ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ)
    calc ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))‖
        = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))‖ :=
          norm_mul _ _
      _ ≤ r₀ * Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) :=
          mul_le_mul (hz t) hexp (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) := by
          nlinarith [mul_nonneg hρ (mul_nonneg hr₀ hX.le)]
  · -- the other slots are those of `fastSlotShift`
    exact (smallSR_fastSlotShift_norm_le g hω hν hνN hr₀ hρ v hv z hz t).trans
      (mul_le_mul_of_nonneg_left hexp_le hpre)

/-- Adding a coefficient shift of norm at most `ρ ≤ (room radius) / (64 c)` moves the coefficient box of
radii `2 R / (128 c)` into the box of radii `2 R / (64 c)`. Source: `08-mixed.tex:306–325,737–753`. -/
private theorem smallSR_mem_coeffRoom (G : MixedTreeCoefficients S) {c ρ : ℝ}
    {pt u : MixedCoefficientPoint S}
    (hpt : pt ∈ mixedSmallCoefficientRoom G (128 * c)) (hu : ‖u‖ ≤ ρ)
    (hA : ρ ≤ G.amplitude / (64 * c)) (hI : ρ ≤ G.inputRadius / (64 * c))
    (hP : ρ ≤ G.parameterRadius / (64 * c)) :
    pt + u ∈ mixedSmallCoefficientRoom G (64 * c) := by
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_ofPred_eq] at hpt ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hpt
  simp only [Prod.fst_add, Prod.snd_add]
  have hu1 : ‖u.1‖ ≤ ρ := (norm_fst_le u).trans hu
  have hu2 : ‖u.2.1‖ ≤ ρ := ((norm_fst_le u.2).trans (norm_snd_le u)).trans hu
  have hu3 : ‖u.2.2.1‖ ≤ ρ :=
    ((norm_fst_le u.2.2).trans ((norm_snd_le u.2).trans (norm_snd_le u))).trans hu
  have hu4 : ‖u.2.2.2‖ ≤ ρ :=
    ((norm_snd_le u.2.2).trans ((norm_snd_le u.2).trans (norm_snd_le u))).trans hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖pt.1 + u.1‖ ≤ ‖pt.1‖ + ‖u.1‖ := norm_add_le _ _
      _ < 2 * G.amplitude / (128 * c) + G.amplitude / (64 * c) :=
          add_lt_add_of_lt_of_le h1 (hu1.trans hA)
      _ = 2 * G.amplitude / (64 * c) := by ring
  · calc ‖pt.2.1 + u.2.1‖ ≤ ‖pt.2.1‖ + ‖u.2.1‖ := norm_add_le _ _
      _ < 2 * G.amplitude / (128 * c) + G.amplitude / (64 * c) :=
          add_lt_add_of_lt_of_le h2 (hu2.trans hA)
      _ = 2 * G.amplitude / (64 * c) := by ring
  · have e : pt.2.2.1 + u.2.2.1 - (S.stateCenter : ℂ) =
        (pt.2.2.1 - (S.stateCenter : ℂ)) + u.2.2.1 := by ring
    rw [e]
    calc ‖(pt.2.2.1 - (S.stateCenter : ℂ)) + u.2.2.1‖
        ≤ ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ + ‖u.2.2.1‖ := norm_add_le _ _
      _ < 2 * G.inputRadius / (128 * c) + G.inputRadius / (64 * c) :=
          add_lt_add_of_lt_of_le h3 (hu3.trans hI)
      _ = 2 * G.inputRadius / (64 * c) := by ring
  · have e : pt.2.2.2 + u.2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + u.2.2.2 := by ring
    rw [e]
    calc ‖(pt.2.2.2 - complexify S.parameterCenter) + u.2.2.2‖
        ≤ ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖u.2.2.2‖ := norm_add_le _ _
      _ < 2 * G.parameterRadius / (128 * c) + G.parameterRadius / (64 * c) :=
          add_lt_add_of_lt_of_le h4 (hu4.trans hP)
      _ = 2 * G.parameterRadius / (64 * c) := by ring

/-- Some positive shift radius below any given bound makes `(1 + ρ) exp (L ρ) ≤ 3` hold, for `L ≥ 0`. -/
private theorem smallSR_exists_rho {Lc R : ℝ} (hL : 0 ≤ Lc) (hR : 0 < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ (1 + ρ) * Real.exp (Lc * ρ) ≤ 3 := by
  have hρ2 : 0 < 1 / (2 * (Lc + 1)) := div_pos one_pos (by linarith)
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ρ ≤ 1 / (2 * (Lc + 1)) → (1 + ρ) * Real.exp (Lc * ρ) ≤ 3 := by
    intro ρ _ hρ4 hρ2' 
    have hLρ : Lc * ρ ≤ 1 / 2 := by
      calc Lc * ρ ≤ Lc * (1 / (2 * (Lc + 1))) := mul_le_mul_of_nonneg_left hρ2' hL
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]
          linarith
    have hF : 1 / 2 ≤ Real.exp (-(Lc * ρ)) := by
      have := Real.add_one_le_exp (-(Lc * ρ))
      linarith
    have hEF : Real.exp (Lc * ρ) * Real.exp (-(Lc * ρ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hE0 : 0 ≤ Real.exp (Lc * ρ) := (Real.exp_pos _).le
    have hE : Real.exp (Lc * ρ) ≤ 2 := by
      nlinarith [mul_nonneg hE0 (sub_nonneg.mpr hF)]
    calc (1 + ρ) * Real.exp (Lc * ρ) ≤ (5 / 4) * 2 :=
          mul_le_mul (by linarith) hE hE0 (by norm_num)
      _ ≤ 3 := by norm_num
  have hpos : 0 < min R (min (1 / 4) (1 / (2 * (Lc + 1)))) :=
    lt_min hR (lt_min (by norm_num) hρ2)
  exact ⟨min R (min (1 / 4) (1 / (2 * (Lc + 1)))), hpos, min_le_left _ _,
    key _ hpos ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- Box points with small arguments in half the slot radius stay in the small series region under all shifts of a fixed
small radius. Source: `08-mixed.tex:664–675,691–705,1130–1135`. -/
theorem exists_smallShiftAction_mem_region {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ s₀ ρ₀ : ℝ, 0 < s₀ ∧ 0 < ρ₀ ∧
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n, (∀ t, ‖y.1 t‖ < s₀) → y.2 ∈ κ.box →
        ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ₀,
          smallShiftAction g ν v (y, fastCoefficientPoint (fastChartData A) y.2) ∈ smallSeriesRegion g κ := by
  have hc1 : (1 : ℝ) ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hcpos : (0 : ℝ) < 64 * mixedContourBase (mixedRoomData S) := by linarith
  have hω : (0 : ℝ) ≤ (smallOmega S : ℝ) := by
    unfold smallOmega; positivity
  have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
  have hωσ : (0 : ℝ) ≤ (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ)) :=
    mul_nonneg hω (by linarith)
  have hL : (0 : ℝ) ≤ ν + 1 + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by
    linarith
  have hR : (0 : ℝ) < min G.amplitude (min G.inputRadius G.parameterRadius) /
      (64 * mixedContourBase (mixedRoomData S)) :=
    div_pos (lt_min G.amplitude_positive (lt_min G.input_positive G.parameter_positive)) hcpos
  obtain ⟨ρ₀, hρ₀pos, hρ₀R, hρ₀exp⟩ := smallSR_exists_rho hL hR
  have hA : ρ₀ ≤ G.amplitude / (64 * mixedContourBase (mixedRoomData S)) :=
    hρ₀R.trans (div_le_div_of_nonneg_right (min_le_left _ _) hcpos.le)
  have hI : ρ₀ ≤ G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) :=
    hρ₀R.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hcpos.le)
  have hP : ρ₀ ≤ G.parameterRadius / (64 * mixedContourBase (mixedRoomData S)) :=
    hρ₀R.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hcpos.le)
  have hκs : (0 : ℝ) < κ.slot / 2 := half_pos κ.slot_pos
  refine ⟨κ.slot / 2, ρ₀, hκs, hρ₀pos, ?_⟩
  intro y hy hbox v hv
  have hv1 : ‖v.1‖ ≤ ρ₀ := (norm_fst_le v).trans (mem_ball_zero_iff.mp hv).le
  have hv2 : ‖v.2‖ ≤ ρ₀ := (norm_snd_le v).trans (mem_ball_zero_iff.mp hv).le
  have hz : ∀ t, ‖y.1 t‖ ≤ κ.slot / 2 := fun t => (hy t).le
  -- the shifted slots stay below twice the slot radius
  have hslot : ∀ t, ‖smallSlotShift g ν v.1 y.1 t‖ < 2 * κ.slot := by
    intro t
    have h := smallSR_slot_norm_le g hν (N := ν + 1) (by linarith) (by linarith) hρ₀pos.le hκs.le v.1 hv1
      y.1 hz t
    calc ‖smallSlotShift g ν v.1 y.1 t‖
        ≤ (1 + ρ₀) * (κ.slot / 2) *
          Real.exp ((ν + 1 + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ₀) := h
      _ = (κ.slot / 2) * ((1 + ρ₀) *
          Real.exp ((ν + 1 + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ₀)) := by
          ring
      _ ≤ (κ.slot / 2) * 3 := mul_le_mul_of_nonneg_left hρ₀exp hκs.le
      _ < 2 * κ.slot := by linarith [κ.slot_pos]
  -- the coefficient point: the box lies in the half ball, hence in the doubled chart ball
  have hball : y.2 ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_inner hbox)
  have hcoef : fastCoefficientPoint (fastChartData A) y.2 ∈
      mixedSmallCoefficientRoom G (128 * mixedContourBase (mixedRoomData S)) :=
    κ.coefficient_cover y.2 hball
  have hmem := smallSR_mem_coeffRoom G hcoef hv2 hA hI hP
  unfold smallSeriesRegion smallShiftAction
  rw [Set.mem_ofPred_eq]
  exact ⟨hslot, hbox, hmem⟩

end Hilbert16.MixedLayers
