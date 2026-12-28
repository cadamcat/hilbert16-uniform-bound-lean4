import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialDependentJets
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.LeadingDifference
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealPaths
/-! # Finite-order real jets of logarithm gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- If the left logarithm is bounded by a fixed multiple of its gap to the
right logarithm, the individual jet bounds control the gap's jets.
Source: `02-flags.tex:366–387,419–424`. -/
theorem initialGap_jets_of_comparable {N p : ℕ} {B fraction u : ℝ} {f g : ℝ → ℝ}
    (cap : 0 ≤ B) (fractionPositive : 0 < fraction) (fractionLe : fraction ≤ 1) (rightOne : 1 ≤ g u)
    (floor : 1 / fraction ≤ f u - g u) (comparable : fraction * f u ≤ f u - g u)
    (smoothF : Smooth f) (smoothG : Smooth g) (jetsF : JetsAt N B p f u) (jetsG : JetsAt N B p g u) :
    JetsAt N ((2 * B) / fraction * 2 ^ p) p (fun v => f v - g v) u := by
  have gapPositive := (show 0 < 1 / fraction by positivity).trans_le floor
  have compare : g u ≤ f u := by linarith only [gapPositive]
  have leftOne := rightOne.trans compare
  refine jetsAt_of_le_mul (g := fun v => f v - g v) (S := N) (P := p)
    fractionPositive fractionLe comparable leftOne floor (by positivity : 0 ≤ 2 * B) ?_
  intro r hr hrN
  change |iteratedDeriv r (f - g) u| ≤ 2 * B * f u * plog p (f u)
  rw [iteratedDeriv_sub ((smoothF r).contDiffAt) ((smoothG r).contDiffAt)]
  have right := (jetsG r hr hrN).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left compare cap) (plog_mono rightOne compare p)
      (plog_nonneg rightOne p) (mul_nonneg cap (zero_le_one.trans leftOne)))
  have total := (abs_sub _ _).trans (add_le_add (jetsF r hr hrN) right)
  linarith only [total]

/-- The gap between two dependent logarithms is an affine row with a positive
leading coefficient. Bounds on the later jets and the backgrounds thus
give jets in the gap's own value. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialDependent_pair_jets_exists {m k : ℕ} {F : FlagSignature m k}
    (V : FlagSequence F) {d e : Fin m} (strict : d < e)
    (left : d ∉ Set.range F.freeNode) (right : e ∉ Set.range F.freeNode)
    {B M : ℝ} (rateCap : 0 ≤ B) (backgroundCap : 0 ≤ M) (p N : ℕ) (order : 1 ≤ N) :
    ∃ (C floor : ℝ) (q : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F) (u : ℝ), P.start < u →
        (∀ l, d < l → floor ≤ P.referenceLog l u) →
        (∀ l s, d < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, d < l → P.referenceLog l u / 2 ≤ P.rate l u) →
        (∀ l s, d < l → l ≤ s → P.rate s u ≤ P.rate l u) →
        (∀ l, d < l → JetsAt N B p (P.referenceLog l) u) →
        (∀ l r, r ≤ N → |iteratedDeriv r (fun v => P.referenceBackground v l) u| ≤ M) →
        JetsAt N C q (fun v => P.referenceLog d v - P.referenceLog e v) u := by
  obtain ⟨lead, before, positive⟩ := exists_leading_difference V left right strict
  have later : d < lead := by
    by_contra! h
    rw [F.triangular d lead h, F.triangular e lead (h.trans strict.le), sub_self] at positive
    exact (lt_irrefl 0) positive
  let c (l : Fin m) := F.coefficient d l - F.coefficient e l
  obtain ⟨C, floor, q, nonnegative, estimate⟩ :=
    initialAffine_jets_from_later_exists (F := F) d lead later c before positive
      rateCap (add_nonneg backgroundCap backgroundCap) p N order
  refine ⟨C, floor, q, nonnegative, ?_⟩
  intro P u past logs gaps rates ordered jets background
  let β (v : ℝ) := P.referenceBackground v d - P.referenceBackground v e
  have smooth (l : Fin m) : Smooth (fun v => P.referenceBackground v l) := fun r =>
    (contDiff_pi.mp P.referenceBackground_smooth l).of_le (by exact_mod_cast le_top)
  have remainder (r : ℕ) (hr : r ≤ N) : |iteratedDeriv r β u| ≤ M + M := by
    change |iteratedDeriv r
      ((fun v => P.referenceBackground v d) - (fun v => P.referenceBackground v e)) u| ≤ _
    rw [iteratedDeriv_sub ((smooth d r).contDiffAt) ((smooth e r).contDiffAt)]
    exact (abs_sub _ _).trans (add_le_add (background d r hr) (background e r hr))
  have same (v : ℝ) (hv : P.start < v) :
      P.referenceLog d v - P.referenceLog e v = affSum c P.referenceLog β v := by
    rw [P.dependent_agreement d v hv left, P.dependent_agreement e v hv right]
    simp only [affSum, c, β, sub_mul, Finset.sum_sub_distrib]
    ring
  exact JetsAt.congr same past (estimate P β u ((smooth d).sub (smooth e)) logs gaps rates ordered jets remainder)

#print axioms initialGap_jets_of_comparable
#print axioms initialDependent_pair_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
