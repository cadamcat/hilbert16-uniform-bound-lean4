import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.ExpansionCoeff
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.PowerHasSum
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.ProductHasSum
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.StepsAdditive
/-!
# Expansion of a charge term into endpoint terms

`exp (r β̃(D) L D) · O · I^r`, with the balanced quotient, the output layer and the input layer absolutely convergent,
is the absolutely convergent sum over endpoint pairs `(μ_out, μ_in)` and balanced degrees `ℓ` of
`r^ℓ / ℓ! · (β^ℓ ⋆ O)_{μ_out} (I^r)_{μ_in} X^{μ_out + μ_in} D^{s(μ_out, μ_in) - ℓ} (L D)^ℓ`: the expansion of the endpoint
recipe (`fastEndpointFactor`) before any truncation in the inverse ratio. Source: `08-mixed.tex:1007–1022`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Notation: `s := fastDampingSteps S false`, `s' := fastDampingSteps S true`, `b κ := β κ X^κ D^(s κ - 1)`,
`o κ := O κ X^κ D^(s κ)`, `i κ := I κ X^κ D^(s' κ)`, so `fastBetaQuotient S β X D = ∑' b`, `fastLayerEval S false O X D =
∑' o`, `fastLayerEval S true I X D = ∑' i` (unfold). Let `B̄ := ∑' ‖b‖`, `Ō := ∑' ‖o‖`, `Ī := ∑' ‖i‖`.
(a) `fastCoefficientPower_hasSum` (PowerHasSum.lean) and `mixedCoefficientProduct_hasSum` (ProductHasSum.lean):
`P_ell := mixedCoefficientProduct (fastCoefficientPower b ell) o` has `HasSum P_ell ((∑' b)^ell * ∑' o)` and
`∑' ‖P_ell‖ ≤ B̄^ell Ō`; `fastCoefficientPower i r` has `HasSum _ ((∑' i)^r)` and norm sum `≤ Ī^r`.
(b) By `fastChargeExpansion_coeff` (ExpansionCoeff.lean), `P_ell μ = (β^ell ⋆ O)_μ X^μ D^(s μ - ell)`, the weighted input
power is `(I^r)_μ X^μ D^(s' μ)`, and `(β^ell ⋆ O)_μ ≠ 0 → ell ≤ s μ`. With `fastPairSteps S μ = s μ.1 + s' μ.2`
(`fastSteps_additive`) and `fastMonomial X (μ.1 + μ.2) = fastMonomial X μ.1 * fastMonomial X μ.2`, the summand at
`z = ((μ.1, μ.2), ell)` equals `(r^ell / ell!) LDv^ell * P_ell μ.1 * (i^r)_{μ.2}` (when `(β^ell ⋆ O)_{μ.1} = 0` both are `0`;
otherwise `s μ.1 + s' μ.2 - ell = (s μ.1 - ell) + s' μ.2`).
(c) Norms: the summand norm is `(r ‖LDv‖)^ell / ell! * ‖P_ell μ.1‖ * ‖(i^r)_{μ.2}‖`; summable over `(μ.1, μ.2)` for fixed `ell`
(`Summable.mul_of_nonneg` / `summable_mul_of_summable_norm`) with sum `≤ (r‖LDv‖)^ell / ell! * B̄^ell Ō Ī^r`, and these are
summable over `ell` (`Real.summable_pow_div_factorial`); conclude with `Summable.prod_factor`-type arguments
(`summable_prod_of_nonneg` / `HasSum.prod_fiberwise` after `Equiv.prodComm` if needed).
(d) Values: for fixed `ell`, `HasSum (fun μ => P_ell μ.1 * (i^r) μ.2) ((∑' b)^ell (∑' o) (∑' i)^r)`
(`tsum_mul_tsum_of_summable_norm`, `HasSum.mul`); then sum over `ell` with `Complex.exp_eq_exp_ℂ`/`NormedSpace.exp_eq_tsum`
or `Complex.hasSum_exp`-type series `exp w = ∑ w^ell / ell!` at `w = r (∑' b) LDv`, and assemble with
`HasSum.prod_fiberwise`/`HasSum.sigma` from the absolute summability of (c). -/
/-- Expansion of `exp (r β̃ L D) · O · I^r` into endpoint terms, absolutely convergent when the balanced quotient, the
output layer and the input layer converge absolutely. -/
theorem fastChargeExpansion_hasSum {S : MixedSpec} (h : S.damped = true) (r : ℕ) (β O I : MixedFastIndex S → ℂ)
    (X : ComplexSpace (S.left.count + S.right.count)) (Dv LDv : ℂ)
    (hβs : ∀ κ, β κ ≠ 0 → 1 ≤ fastDampingSteps S false κ)
    (hβ : Summable fun κ => ‖β κ * fastMonomial X κ * Dv ^ (fastDampingSteps S false κ - 1)‖)
    (hO : Summable fun κ => ‖O κ * fastMonomial X κ * Dv ^ fastDampingSteps S false κ‖)
    (hI : Summable fun κ => ‖I κ * fastMonomial X κ * Dv ^ fastDampingSteps S true κ‖) :
    Summable (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
      ‖(r : ℂ) ^ z.2 / (z.2.factorial : ℂ) * mixedCoefficientProduct (fastCoefficientPower β z.2) O z.1.1 *
          fastCoefficientPower I r z.1.2 * fastMonomial X (fun t => z.1.1 t + z.1.2 t) *
          Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2‖) ∧
    HasSum (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
      (r : ℂ) ^ z.2 / (z.2.factorial : ℂ) * mixedCoefficientProduct (fastCoefficientPower β z.2) O z.1.1 *
          fastCoefficientPower I r z.1.2 * fastMonomial X (fun t => z.1.1 t + z.1.2 t) *
          Dv ^ (fastPairSteps S z.1 - z.2) * LDv ^ z.2)
      (Complex.exp ((r : ℂ) * fastBetaQuotient S β X Dv * LDv) * fastLayerEval S false O X Dv *
        fastLayerEval S true I X Dv ^ r) := by
  obtain ⟨bw, hbw⟩ : ∃ bw : MixedFastIndex S → ℂ,
      bw = fun κ => β κ * fastMonomial X κ * Dv ^ (fastDampingSteps S false κ - 1) := ⟨_, rfl⟩
  obtain ⟨ow, how⟩ : ∃ ow : MixedFastIndex S → ℂ,
      ow = fun κ => O κ * fastMonomial X κ * Dv ^ fastDampingSteps S false κ := ⟨_, rfl⟩
  obtain ⟨iw, hiw⟩ : ∃ iw : MixedFastIndex S → ℂ,
      iw = fun κ => I κ * fastMonomial X κ * Dv ^ fastDampingSteps S true κ := ⟨_, rfl⟩
  have hbS : Summable fun κ => ‖bw κ‖ := by rw [hbw]; exact hβ
  have hoS : Summable fun κ => ‖ow κ‖ := by rw [how]; exact hO
  have hiS : Summable fun κ => ‖iw κ‖ := by rw [hiw]; exact hI
  have hBq : fastBetaQuotient S β X Dv = ∑' κ, bw κ := by rw [hbw]; rfl
  have hOq : fastLayerEval S false O X Dv = ∑' κ, ow κ := by rw [how]; rfl
  have hIq : fastLayerEval S true I X Dv = ∑' κ, iw κ := by rw [hiw]; rfl
  rw [hBq, hOq, hIq]
  have hY : ∀ ℓ μ, mixedCoefficientProduct (fastCoefficientPower bw ℓ) ow μ =
      mixedCoefficientProduct (fastCoefficientPower β ℓ) O μ * fastMonomial X μ *
        Dv ^ (fastDampingSteps S false μ - ℓ) := by
    intro ℓ μ
    rw [hbw, how]
    exact (fastChargeExpansion_coeff h β O I X Dv hβs ℓ r μ).1
  have hsupp : ∀ ℓ μ, mixedCoefficientProduct (fastCoefficientPower β ℓ) O μ ≠ 0 →
      ℓ ≤ fastDampingSteps S false μ := fun ℓ μ =>
    (fastChargeExpansion_coeff h β O I X Dv hβs ℓ r μ).2.1
  have hW : ∀ μ, fastCoefficientPower iw r μ =
      fastCoefficientPower I r μ * fastMonomial X μ * Dv ^ fastDampingSteps S true μ := by
    intro μ
    rw [hiw]
    exact (fastChargeExpansion_coeff h β O I X Dv hβs 0 r μ).2.2
  have hmono : ∀ μ₁ μ₂ : MixedFastIndex S,
      fastMonomial X (fun t => μ₁ t + μ₂ t) = fastMonomial X μ₁ * fastMonomial X μ₂ := by
    intro μ₁ μ₂
    unfold fastMonomial
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => pow_add _ _ _
  have hpair : ∀ p : MixedFastIndex S × MixedFastIndex S,
      fastPairSteps S p = fastDampingSteps S false p.1 + fastDampingSteps S true p.2 :=
    (fastSteps_additive h).2
  -- Opaque abbreviations, each with a defining equation.
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → MixedFastIndex S → ℂ,
      Y = fun ℓ μ => mixedCoefficientProduct (fastCoefficientPower bw ℓ) ow μ := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : MixedFastIndex S → ℂ,
      W = fun μ => fastCoefficientPower iw r μ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℂ,
      c = fun ℓ => (r : ℂ) ^ ℓ / (ℓ.factorial : ℂ) * LDv ^ ℓ := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ × (MixedFastIndex S × MixedFastIndex S) → ℂ,
      f = fun p => c p.1 * (Y p.1 p.2.1 * W p.2.2) := ⟨_, rfl⟩
  have hYpt : ∀ ℓ μ, Y ℓ μ = mixedCoefficientProduct (fastCoefficientPower bw ℓ) ow μ := by
    intro ℓ μ
    rw [hYdef]
  have hWpt : ∀ μ, W μ = fastCoefficientPower iw r μ := by
    intro μ
    rw [hWdef]
  have hcpt : ∀ ℓ, c ℓ = (r : ℂ) ^ ℓ / (ℓ.factorial : ℂ) * LDv ^ ℓ := by
    intro ℓ
    rw [hcdef]
  have hfpt : ∀ ℓ q, f (ℓ, q) = c ℓ * (Y ℓ q.1 * W q.2) := by
    intro ℓ q
    rw [hfdef]
  -- Pointwise identity: a summand is the balanced-degree factor times the two layer factors.
  have hpt : ∀ (p : MixedFastIndex S × MixedFastIndex S) (ℓ : ℕ),
      (r : ℂ) ^ ℓ / (ℓ.factorial : ℂ) * mixedCoefficientProduct (fastCoefficientPower β ℓ) O p.1 *
          fastCoefficientPower I r p.2 * fastMonomial X (fun t => p.1 t + p.2 t) *
          Dv ^ (fastPairSteps S p - ℓ) * LDv ^ ℓ = c ℓ * (Y ℓ p.1 * W p.2) := by
    intro p ℓ
    rw [hcpt, hYpt, hWpt, hW p.2, hY ℓ p.1, hmono p.1 p.2]
    by_cases hP : mixedCoefficientProduct (fastCoefficientPower β ℓ) O p.1 = 0
    · simp [hP]
    · have hle := hsupp ℓ p.1 hP
      have hexp : fastPairSteps S p - ℓ =
          (fastDampingSteps S false p.1 - ℓ) + fastDampingSteps S true p.2 := by
        rw [hpair p]
        omega
      rw [hexp, pow_add]
      ring
  -- Coefficient sums of the weighted arrays.
  have hYs : ∀ ℓ : ℕ, HasSum (Y ℓ) ((∑' κ, bw κ) ^ ℓ * ∑' κ, ow κ) := by
    intro ℓ
    have hP := fastCoefficientPower_hasSum hbS ℓ
    have hQ := mixedCoefficientProduct_hasSum hP.1 hoS
    have heq : ∑' μ, fastCoefficientPower bw ℓ μ = (∑' κ, bw κ) ^ ℓ := hP.2.2.tsum_eq
    have hH : HasSum (mixedCoefficientProduct (fastCoefficientPower bw ℓ) ow)
        ((∑' μ, fastCoefficientPower bw ℓ μ) * ∑' κ, ow κ) := hQ.2.2
    rw [heq] at hH
    have hfun : Y ℓ = mixedCoefficientProduct (fastCoefficientPower bw ℓ) ow :=
      funext (hYpt ℓ)
    rw [hfun]
    exact hH
  have hYn : ∀ ℓ : ℕ, Summable (fun μ => ‖Y ℓ μ‖) ∧
      ∑' μ, ‖Y ℓ μ‖ ≤ (∑' κ, ‖bw κ‖) ^ ℓ * ∑' κ, ‖ow κ‖ := by
    intro ℓ
    have hP := fastCoefficientPower_hasSum hbS ℓ
    have hQ := mixedCoefficientProduct_hasSum hP.1 hoS
    simp only [hYpt]
    exact ⟨hQ.1, hQ.2.1.trans
      (mul_le_mul_of_nonneg_right hP.2.1 (tsum_nonneg fun _ => norm_nonneg _))⟩
  have hWs := fastCoefficientPower_hasSum hiS r
  have hWn : Summable fun μ => ‖W μ‖ := by
    simp only [hWpt]
    exact hWs.1
  have hWb : ∑' μ, ‖W μ‖ ≤ (∑' κ, ‖iw κ‖) ^ r := by
    simp only [hWpt]
    exact hWs.2.1
  have hWH : HasSum W ((∑' κ, iw κ) ^ r) := by
    have hfun : W = fastCoefficientPower iw r := funext hWpt
    rw [hfun]
    exact hWs.2.2
  have hcn : ∀ ℓ : ℕ, ‖c ℓ‖ = (r : ℝ) ^ ℓ / (ℓ.factorial : ℝ) * ‖LDv‖ ^ ℓ := by
    intro ℓ
    rw [hcpt]
    simp
  -- Absolute summability of each fibre over the balanced degree.
  have hfib : ∀ ℓ : ℕ, Summable (fun q : MixedFastIndex S × MixedFastIndex S => ‖f (ℓ, q)‖) ∧
      ∑' q : MixedFastIndex S × MixedFastIndex S, ‖f (ℓ, q)‖ ≤
        ‖c ℓ‖ * (((∑' κ, ‖bw κ‖) ^ ℓ * ∑' κ, ‖ow κ‖) * (∑' κ, ‖iw κ‖) ^ r) := by
    intro ℓ
    have hYn1 : Summable fun μ => ‖‖Y ℓ μ‖‖ := by simpa only [norm_norm] using (hYn ℓ).1
    have hWn1 : Summable fun μ => ‖‖W μ‖‖ := by simpa only [norm_norm] using hWn
    have hprod : Summable fun q : MixedFastIndex S × MixedFastIndex S => ‖Y ℓ q.1‖ * ‖W q.2‖ :=
      summable_mul_of_summable_norm hYn1 hWn1
    have hfe : ∀ q : MixedFastIndex S × MixedFastIndex S,
        ‖f (ℓ, q)‖ = ‖c ℓ‖ * (‖Y ℓ q.1‖ * ‖W q.2‖) := by
      intro q
      rw [hfpt, norm_mul, norm_mul]
    have hsum' : Summable fun q : MixedFastIndex S × MixedFastIndex S => ‖f (ℓ, q)‖ :=
      (hprod.mul_left ‖c ℓ‖).congr fun q => (hfe q).symm
    have hmulT : (∑' μ, ‖Y ℓ μ‖) * (∑' μ, ‖W μ‖) =
        ∑' q : MixedFastIndex S × MixedFastIndex S, ‖Y ℓ q.1‖ * ‖W q.2‖ :=
      tsum_mul_tsum_of_summable_norm hYn1 hWn1
    have hts : ∑' q : MixedFastIndex S × MixedFastIndex S, ‖f (ℓ, q)‖ =
        ‖c ℓ‖ * ((∑' μ, ‖Y ℓ μ‖) * ∑' μ, ‖W μ‖) := by
      rw [tsum_congr hfe, hprod.tsum_mul_left, hmulT]
    refine ⟨hsum', ?_⟩
    rw [hts]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hYn ℓ).2 hWb (tsum_nonneg fun _ => norm_nonneg _)
        (mul_nonneg (pow_nonneg (tsum_nonneg fun _ => norm_nonneg _) _)
          (tsum_nonneg fun _ => norm_nonneg _)))
      (norm_nonneg _)
  -- Majorant over the balanced degree.
  have hgeo : Summable fun ℓ : ℕ =>
      ‖c ℓ‖ * (((∑' κ, ‖bw κ‖) ^ ℓ * ∑' κ, ‖ow κ‖) * (∑' κ, ‖iw κ‖) ^ r) := by
    have h0 : Summable fun ℓ : ℕ => ((r : ℝ) * ‖LDv‖ * ∑' κ, ‖bw κ‖) ^ ℓ / (ℓ.factorial : ℝ) *
        ((∑' κ, ‖ow κ‖) * (∑' κ, ‖iw κ‖) ^ r) :=
      (Real.summable_pow_div_factorial _).mul_right _
    refine h0.congr fun ℓ => ?_
    rw [hcn ℓ]
    simp only [mul_pow]
    ring
  have hnorm : Summable fun p : ℕ × (MixedFastIndex S × MixedFastIndex S) => ‖f p‖ := by
    refine (summable_prod_of_nonneg
      (f := fun p : ℕ × (MixedFastIndex S × MixedFastIndex S) => ‖f p‖)
      (Pi.le_def.mpr fun p => norm_nonneg (f p))).mpr ⟨fun ℓ => (hfib ℓ).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun ℓ => tsum_nonneg fun q => norm_nonneg _)
      (fun ℓ => (hfib ℓ).2) hgeo
  have hfs : Summable f := Summable.of_norm hnorm
  -- Value of each fibre, then the sum over the balanced degree.
  have hvalfib : ∀ ℓ : ℕ, HasSum (fun q : MixedFastIndex S × MixedFastIndex S => f (ℓ, q))
      (c ℓ * (((∑' κ, bw κ) ^ ℓ * ∑' κ, ow κ) * (∑' κ, iw κ) ^ r)) := by
    intro ℓ
    have hprodS : HasSum (fun q : MixedFastIndex S × MixedFastIndex S => Y ℓ q.1 * W q.2)
        (((∑' κ, bw κ) ^ ℓ * ∑' κ, ow κ) * (∑' κ, iw κ) ^ r) :=
      HasSum.mul (hYs ℓ) hWH (summable_mul_of_summable_norm (hYn ℓ).1 hWn)
    have hfun : (fun q : MixedFastIndex S × MixedFastIndex S => f (ℓ, q)) =
        fun q => c ℓ * (Y ℓ q.1 * W q.2) := funext fun q => hfpt ℓ q
    rw [hfun]
    exact hprodS.mul_left (c ℓ)
  have hg : HasSum (fun ℓ : ℕ => c ℓ * (((∑' κ, bw κ) ^ ℓ * ∑' κ, ow κ) * (∑' κ, iw κ) ^ r))
      (∑' p, f p) := HasSum.prod_fiberwise hfs.hasSum hvalfib
  have hE : HasSum (fun n : ℕ => ((r : ℂ) * (∑' κ, bw κ) * LDv) ^ n / (n.factorial : ℂ))
      (Complex.exp ((r : ℂ) * (∑' κ, bw κ) * LDv)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hg2 : HasSum (fun ℓ : ℕ => c ℓ * (((∑' κ, bw κ) ^ ℓ * ∑' κ, ow κ) * (∑' κ, iw κ) ^ r))
      (Complex.exp ((r : ℂ) * (∑' κ, bw κ) * LDv) * ((∑' κ, ow κ) * (∑' κ, iw κ) ^ r)) := by
    convert hE.mul_right ((∑' κ, ow κ) * (∑' κ, iw κ) ^ r) using 1
    funext ℓ
    rw [hcpt]
    simp only [mul_pow]
    ring
  have hsumval : ∑' p, f p = Complex.exp ((r : ℂ) * (∑' κ, bw κ) * LDv) *
      ((∑' κ, ow κ) * (∑' κ, iw κ) ^ r) := hg.unique hg2
  have hsumval' : ∑' p, f p = Complex.exp ((r : ℂ) * (∑' κ, bw κ) * LDv) * (∑' κ, ow κ) *
      (∑' κ, iw κ) ^ r := by
    rw [hsumval]
    ring
  have hHasf : HasSum f (Complex.exp ((r : ℂ) * (∑' κ, bw κ) * LDv) * (∑' κ, ow κ) *
      (∑' κ, iw κ) ^ r) := by
    rw [← hsumval']
    exact hfs.hasSum
  -- Transport to the stated indexing `((μ₁, μ₂), ℓ)`.
  refine ⟨?_, ?_⟩
  · refine ((Equiv.summable_iff (Equiv.prodComm (MixedFastIndex S × MixedFastIndex S) ℕ)).mpr
      hnorm).congr fun z => ?_
    exact congrArg (fun x => ‖x‖) ((hfpt z.2 z.1).trans (hpt z.1 z.2).symm)
  · have hH := (Equiv.hasSum_iff (Equiv.prodComm (MixedFastIndex S × MixedFastIndex S) ℕ)).mpr hHasf
    convert hH using 1
    funext z
    exact (hpt z.1 z.2).trans (hfpt z.2 z.1).symm

end Hilbert16.MixedLayers
