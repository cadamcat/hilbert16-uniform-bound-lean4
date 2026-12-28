import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

/-- Source: `02-flags.tex:858–865`; `08-mixed.tex:631–634`.

For each lattice point split the imaginary part at one. A large imaginary part already
bounds the complex norm. Otherwise subtract the supplied real shift from the real detuning,
then use abs_re_le_norm. This is the fixed positive-multiple version of
SafeColumns.safe_of_real_detuning; no family or asymptotic choice enters the proof.
Constants: the same delta and eta for the entire finite list. -/
theorem PositivePoleLattices.separated_of_real_shift (L : PositivePoleLattices)
    (x delta eta : ℝ) (z : ℂ) (hdelta : delta ≤ 1)
    (hreal : ∀ i (q : ℤ), delta + eta ≤
      |L.multiple i * x - (L.offset i + L.period i * q)|)
    (hshift : ∀ i, |((L.multiple i : ℂ) * z).im| < 1 →
      |((L.multiple i : ℂ) * z).re - L.multiple i * x| ≤ eta) :
    L.Separated z delta := by
  intro i q
  by_cases hsmall : |((L.multiple i : ℂ) * z).im| < 1
  · have h1 := hshift i hsmall
    have h2 := hreal i q
    have h3 : |((L.multiple i : ℂ) * z).re - (L.offset i + L.period i * q)| ≤
        ‖(L.multiple i : ℂ) * z - ((L.offset i + L.period i * q : ℝ) : ℂ)‖ := by
      have := Complex.abs_re_le_norm
        ((L.multiple i : ℂ) * z - ((L.offset i + L.period i * q : ℝ) : ℂ))
      simpa only [Complex.sub_re, Complex.ofReal_re] using this
    have h4 : |L.multiple i * x - (L.offset i + L.period i * q)| ≤
        |((L.multiple i : ℂ) * z).re - (L.offset i + L.period i * q)| +
          |((L.multiple i : ℂ) * z).re - L.multiple i * x| := by
      have := abs_sub_le (L.multiple i * x) ((L.multiple i : ℂ) * z).re
        (L.offset i + L.period i * q)
      have e : |L.multiple i * x - ((L.multiple i : ℂ) * z).re| =
          |((L.multiple i : ℂ) * z).re - L.multiple i * x| := abs_sub_comm _ _
      linarith
    linarith
  · rw [not_lt] at hsmall
    have := Complex.abs_im_le_norm
      ((L.multiple i : ℂ) * z - ((L.offset i + L.period i * q : ℝ) : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith

end Hilbert16.MixedLayers
