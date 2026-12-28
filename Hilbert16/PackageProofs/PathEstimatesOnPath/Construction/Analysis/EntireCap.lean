import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapLarge
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapSmall
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
/-!
# Jets of the entire cap

The entire cap `Y (1 - e^(-X/Y))` of an exponential gap `X` (whose derivatives
are bounded by `|X|`) by a cap value `Y = c e^G` (with `|G^(t)| ≤ M`) has jets
bounded by `min(|X|, |Y|)` times a power of `1 + min(1, |X|/|Y|) Λ`. When `|X|`
is small against `|Y|` the cap is `X φ(X/Y)` with `φ` entire and bounded with
its derivatives near the origin; otherwise it is `Y - c e^(G - X/Y)`, and the
sector condition `Re(X/Y) ≥ |X/Y|/2` keeps `e^(-X/Y)` and its jets bounded.
Source: 02-flags.tex:426–447,521–533.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set

/-- Jets of the entire cap at one point. -/
theorem entireCap_jets {U : Set ℝ} (hU : IsOpen U) {X G : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hXs : VSm X U) (hGs : VSm G U) {w : ℝ} (hw : w ∈ U) {S : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ t, t ≤ S → ‖iteratedDeriv t X w‖ ≤ ‖X w‖)
    (hG : ∀ t, 1 ≤ t → t ≤ S → ‖iteratedDeriv t G w‖ ≤ M)
    (hsector : ‖c * Complex.exp (G w)‖ ≤ 2 * ‖X w‖ →
      ‖X w / (c * Complex.exp (G w))‖ / 2 ≤ (X w / (c * Complex.exp (G w))).re)
    (r : ℕ) (hr1 : 1 ≤ r) (hrS : r ≤ S) :
    ‖iteratedDeriv r (fun v => c * Complex.exp (G v) *
        (1 - Complex.exp (-(X v / (c * Complex.exp (G v)))))) w‖ ≤
      capCoreConst S * min ‖X w‖ ‖c * Complex.exp (G w)‖ *
        (1 + min 1 (‖X w‖ / ‖c * Complex.exp (G w)‖) * capLambda S M) ^ r := by
  rcases lt_or_ge (2 * ‖X w‖) ‖c * Complex.exp (G w)‖ with h | h
  · exact entireCap_jets_small hU hc hXs hGs hw hM hX hG h r hr1 hrS
  · exact entireCap_jets_large hU hc hXs hGs hw hM hX hG h (hsector h) r hr1 hrS

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
