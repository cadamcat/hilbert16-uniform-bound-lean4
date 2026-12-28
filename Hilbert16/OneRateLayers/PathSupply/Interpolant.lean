import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
/-!
# Exponential ordinary interpolants

An anchor value `x` at the anchor parameter `a` is tested by the real-symmetric
entire function `b + (x − b) e^{−(δ (z − a))²}`, which returns to the germ `b` on
every forward ray; a small rate `δ` keeps its values inside the ordinary room
on the whole strip of half width one and makes its positive-order jets small.
Its real values stay on the segment from `b` to `x` for every real parameter, so
chart backgrounds along it are real analytic on the whole line; the profile
`e^{−δ(s − u₀)}` of the source leaves every fixed box backwards.

Source: `02-flags.tex:338–350` (the test `t(s) = t_c + (t⁰ − t_c) e^{−δ(s − u₀)}`;
any real-symmetric test with these properties serves).
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/-- The exponential ordinary interpolant through `x` at `a` with rate `δ`, with the Gaussian
profile `e^{−(δ (z − a))²}`. -/
def expInterpolant {n : ℕ} (b x : Space n) (δ a : ℝ) : ℂ → ComplexSpace n :=
  fun z j => (b j : ℂ) + ((x j - b j : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)

theorem expInterpolant_anchor {n : ℕ} (b x : Space n) (δ a : ℝ) :
    expInterpolant b x δ a a = fun j => (x j : ℂ) := by
  funext j
  simp [expInterpolant]

end Hilbert16.OneRateLayers.PathSupply
