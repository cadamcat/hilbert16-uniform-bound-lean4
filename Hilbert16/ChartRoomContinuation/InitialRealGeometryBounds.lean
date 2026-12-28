import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
/-! # Real angular-geometry bounds at a prescribed constant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint

/-- Above one common floor for the reference logarithms and gaps, increasing
the common polylogarithmic exponent by one allows the same prescribed
constant in the rate, gap and jet bounds. Source `02-flags.tex:366–424`
and `04-calculus.tex:46–57`. -/
theorem initialPath_real_geometry_bounds
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) {cap c u : ℝ} {p : ℕ}
    (capBound : H.constant ≤ cap) (powerBound : H.polylogPower ≤ p)
    (constant : 4 ≤ c) (late : start < u)
    (referenceFloor : ∀ i, Real.exp cap ≤ P.referenceLog i u)
    (gapFloor : ∀ i l, i < l → Real.exp cap ≤ P.referenceLog i u - P.referenceLog l u) :
    (∀ i, P.referenceLog i u / c ≤ P.rate i u ∧
      P.rate i u ≤ c * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ (p + 1)) ∧
    (∀ i l, i < l →
      (P.referenceLog i u - P.referenceLog l u) / c ≤ P.rate i u - P.rate l u ∧
      P.rate i u - P.rate l u ≤ c * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ (p + 1)) ∧
    (∀ i r, 0 < r → r ≤ N →
      ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤
        c * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ (p + 1)) ∧
    (∀ i l r, i < l → 0 < r → r ≤ N →
      ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ)) u‖ ≤
        c * (P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ (p + 1)) := by
  have lower (x : ℝ) (floor : Real.exp cap ≤ x) : x / c ≤ x / 2 :=
    div_le_div_of_nonneg_left ((Real.exp_pos cap).le.trans floor) (by norm_num) (by linarith)
  have upper (x : ℝ) (floor : Real.exp cap ≤ x) :
      H.constant * x * (1 + Real.log x) ^ H.polylogPower ≤
        c * x * (1 + Real.log x) ^ (p + 1) := by
    have xPositive := (Real.exp_pos cap).trans_le floor
    have logFloor := Real.log_le_log (Real.exp_pos cap) floor
    rw [Real.log_exp] at logFloor
    have logBase : 1 ≤ 1 + Real.log x := by linarith [H.constant_positive]
    have coefficient : H.constant ≤ c * (1 + Real.log x) := calc
      _ ≤ 1 + Real.log x := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) (by linarith)
    calc
      _ ≤ H.constant * x * (1 + Real.log x) ^ p := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ logBase powerBound) (mul_nonneg H.constant_positive.le xPositive.le)
      _ ≤ (c * (1 + Real.log x)) * x * (1 + Real.log x) ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coefficient xPositive.le)
          (pow_nonneg (by linarith) _)
      _ = _ := by rw [pow_succ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨below, above⟩ := H.first_bounds i u late
    exact ⟨(lower _ (referenceFloor i)).trans below, above.trans (upper _ (referenceFloor i))⟩
  · intro i l il
    obtain ⟨below, above⟩ := H.gaps i l u il late
    exact ⟨(lower _ (gapFloor i l il)).trans below, above.trans (upper _ (gapFloor i l il))⟩
  · intro i r positive order
    exact (H.jets i r u positive order late).trans (upper _ (referenceFloor i))
  · intro i l r il positive order
    exact (H.gap_jets i l r u il positive order late).trans (upper _ (gapFloor i l il))

#print axioms initialPath_real_geometry_bounds

end Hilbert16.FramePolynomial.ChartRoomAssembly
