import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Real arguments of the residual passage -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (inverseAction inverseAction_spec inverseActionRoom additiveAClockRoom)

private lemma norm_complexify_passage {n : ℕ} (x : Space n) :
    ‖Hilbert16.Blueprint.complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [Hilbert16.Blueprint.complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (Hilbert16.Blueprint.complexify x))).mpr
    intro j
    simpa only [Hilbert16.Blueprint.complexify, Complex.norm_real] using
      norm_le_pi_norm (Hilbert16.Blueprint.complexify x) j

private lemma complexify_sub_passage {n : ℕ} (x y : Space n) :
    Hilbert16.Blueprint.complexify (x - y) =
      Hilbert16.Blueprint.complexify x - Hilbert16.Blueprint.complexify y := by
  ext j
  simp [Hilbert16.Blueprint.complexify]

/- Proof sketch. Write `(q, Q, δ, χ, e, d, z, η) := C.layout x`; `C.admitted` gives
`C.threshold < q`, `4q < Q`, `|δ|, ‖χ‖, ‖e‖, ‖d‖ < C.amplitude`, `|z - c| < C.inputRadius`,
`‖η - center‖ < C.parameterSlack`. Clock room of both sides (inside the wide one):
`θ ≤ C.threshold < q = Re q`; `4‖q‖ < ‖Q‖`; `Re (Q - q) = Q - q > 3Q/4 > s log Q` by `hlog` at
`t = Q > 4θ`; the imaginary parts vanish and `-(ε q) < 0`, `-(ε Q) < 0`. Box: `‖complexify v‖ = ‖v‖` (sup norms) and the
amplitude, input and slack bounds. Endpoint: `p := C.outerEndpoint x` satisfies `q < p` and
`p + δ q log (p/q) = Q` (`C.endpoint`, `Blueprint.action`); as complex numbers the same equation
holds with `Complex.log` (`Complex.ofReal_log`, `p/q > 0`). `(q, δ, Q) ∈ inverseActionRoom`
(`|δ| < 1/1024`, `q/2 < Q`, `Re (Q q̄) = Q q > 0`). `|p - Q| = |δ| q log (p/q) ≤ Q/4`: from the
equation `p ≤ Q + |δ| q log (p/q)`, so `p ≤ 2Q` and `|δ| q log (p/q) ≤ (1/1024) q log (2Q/q) ≤ Q/4`
(`x log (2/x) ≤ 1` for `0 < x ≤ 1/4`). Uniqueness clause of `inverseAction_spec`. -/
/-- The complexified arguments of every admitted real argument of a certificate lie in both
lateral domains with any bounds above the certificate's, for thresholds up to the certificate's
beyond which the charge exponent dominates the logarithm; for small amplitudes the outer
endpoint is the inverse action. Source: `06-additive.tex:28–49,129–133`. -/
theorem passage_real_domain {S : AdditiveBSpec} {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) {θ s ε r σ ρ : ℝ} (hθ : 1 ≤ θ) (hθC : θ ≤ C.threshold)
    (hlog : ∀ t : ℝ, 4 * θ < t → s * Real.log t < 3 * t / 4) (hε : 0 < ε)
    (hr : C.amplitude ≤ r) (hσ : C.inputRadius ≤ σ) (hρ : C.parameterSlack ≤ ρ) :
    ∀ x ∈ K.domain,
      additiveBRealPoint C x ∈ additiveBLateralDomain S θ s ε r σ ρ true ∩
        additiveBLateralDomain S θ s ε r σ ρ false ∧
      (C.amplitude ≤ 1 / 1024 →
        inverseAction (((C.layout x).1 : ℂ), ((C.layout x).2.2.1 : ℂ), ((C.layout x).2.1 : ℂ)) =
          (C.outerEndpoint x : ℂ)) := by
  intro x hx
  let q : ℝ := (C.layout x).1
  let Q : ℝ := (C.layout x).2.1
  let δ : ℝ := (C.layout x).2.2.1
  let χ : Space S.slow.count := (C.layout x).2.2.2.1
  let e : Space S.left.count := (C.layout x).2.2.2.2.1
  let d : Space S.right.count := (C.layout x).2.2.2.2.2.1
  let z : ℝ := (C.layout x).2.2.2.2.2.2.1
  let η : Space S.ordinaryDimension := (C.layout x).2.2.2.2.2.2.2
  have hadm := (C.admitted x).mp hx
  dsimp [q, Q, δ, χ, e, d, z, η] at hadm
  rcases hadm with ⟨hq, hqQ, hδ, hχ, he, hd, hz, hη⟩
  change C.threshold < q at hq
  change 4 * q < Q at hqQ
  change |δ| < C.amplitude at hδ
  change ‖χ‖ < C.amplitude at hχ
  change ‖e‖ < C.amplitude at he
  change ‖d‖ < C.amplitude at hd
  change |z - S.stateCenter| < C.inputRadius at hz
  change ‖η - S.parameterCenter‖ < C.parameterSlack at hη
  have hqpos : 0 < q := by
    have hthreshold : 1 < C.threshold := C.threshold_large
    linarith [hθ, hθC]
  have hQpos : 0 < Q := by linarith
  have hthetaQ : 4 * θ < Q := by
    linarith [hθC, hq]
  have hQnorm : ‖(Q : ℂ)‖ = Q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQpos]
  have hqnorm : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos]
  have hclock (upper : Bool) :
      ((q : ℂ), (Q : ℂ)) ∈ additiveAClockRoom θ s ε upper := by
    cases upper with
    | false =>
        change θ < ((q : ℂ)).re ∧ 4 * ‖(q : ℂ)‖ < ‖(Q : ℂ)‖ ∧
          s * Real.log ‖(Q : ℂ)‖ < ((Q : ℂ) - (q : ℂ)).re ∧
          -(ε * ((q : ℂ)).re) < -((q : ℂ)).im ∧
          -(ε * ((Q : ℂ)).re) < -((Q : ℂ)).im
        rw [Complex.ofReal_re, Complex.ofReal_im, neg_zero,
          Complex.ofReal_re, Complex.ofReal_im, neg_zero, hqnorm, hQnorm]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact lt_of_le_of_lt hθC hq
        · simpa [q, Q] using hqQ
        · have hlog := hlog Q hthetaQ
          have hsep : 3 * Q / 4 < Q - q := by linarith
          have hgap : s * Real.log Q < Q - q := by linarith
          simpa using hgap
        · have := mul_pos hε hqpos
          linarith
        · have := mul_pos hε hQpos
          linarith
    | true =>
        change θ < ((q : ℂ)).re ∧ 4 * ‖(q : ℂ)‖ < ‖(Q : ℂ)‖ ∧
          s * Real.log ‖(Q : ℂ)‖ < ((Q : ℂ) - (q : ℂ)).re ∧
          -(ε * ((q : ℂ)).re) < ((q : ℂ)).im ∧
          -(ε * ((Q : ℂ)).re) < ((Q : ℂ)).im
        rw [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
          Complex.ofReal_im, hqnorm, hQnorm]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact lt_of_le_of_lt hθC hq
        · simpa [q, Q] using hqQ
        · have hlog := hlog Q hthetaQ
          have hsep : 3 * Q / 4 < Q - q := by linarith
          have hgap : s * Real.log Q < Q - q := by linarith
          simpa using hgap
        · have := mul_pos hε hqpos
          linarith
        · have := mul_pos hε hQpos
          linarith
  have hbox :
      ((δ : ℂ), complexify χ, complexify e, complexify d, (z : ℂ), complexify η) ∈
        additiveBBoundedBox S r σ ρ := by
    change ‖(δ : ℂ)‖ < r ∧ ‖complexify χ‖ < r ∧ ‖complexify e‖ < r ∧
      ‖complexify d‖ < r ∧ ‖(z : ℂ) - (S.stateCenter : ℂ)‖ < σ ∧
      ‖complexify η - complexify S.parameterCenter‖ < ρ
    have hδnorm : ‖(δ : ℂ)‖ = |δ| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hχnorm : ‖complexify χ‖ = ‖χ‖ := by
      simpa [Blueprint.complexify] using norm_complexify_passage χ
    have henorm : ‖complexify e‖ = ‖e‖ := by
      simpa [Blueprint.complexify] using norm_complexify_passage e
    have hdnorm : ‖complexify d‖ = ‖d‖ := by
      simpa [Blueprint.complexify] using norm_complexify_passage d
    have hznorm : ‖(z : ℂ) - (S.stateCenter : ℂ)‖ = |z - S.stateCenter| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hηnorm : ‖complexify η - complexify S.parameterCenter‖ =
        ‖η - S.parameterCenter‖ := by
      rw [← complexify_sub_passage, norm_complexify_passage]
    rw [hδnorm, hχnorm, henorm, hdnorm, hznorm, hηnorm]
    exact ⟨lt_of_lt_of_le hδ hr, lt_of_lt_of_le hχ hr,
      lt_of_lt_of_le he hr, lt_of_lt_of_le hd hr,
      lt_of_lt_of_le hz hσ, lt_of_lt_of_le hη hρ⟩
  have hmem (upper : Bool) :
      additiveBRealPoint C x ∈ additiveBLateralDomain S θ s ε r σ ρ upper := by
    change ((q : ℂ), (Q : ℂ)) ∈ additiveWideClockRoom θ s ε upper ∧
      ((δ : ℂ), complexify χ, complexify e, complexify d, (z : ℂ), complexify η) ∈
        additiveBBoundedBox S r σ ρ
    exact ⟨additiveAClockRoom_subset_wide θ s ε upper (hclock upper), hbox⟩
  refine ⟨⟨hmem true, hmem false⟩, ?_⟩
  intro hamp
  let p : ℝ := C.outerEndpoint x
  have hend := C.endpoint x hx
  dsimp [q, Q, δ, p] at hend
  rcases hend with ⟨hqp, hact⟩
  have hppos : 0 < p := hqpos.trans hqp
  have hrpos : 0 < p / q := div_pos hppos hqpos
  have hrone : 1 < p / q := (one_lt_div hqpos).2 hqp
  have hlogpos : 0 < Real.log (p / q) := Real.log_pos hrone
  have hlogle : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos hrpos
  have hqlog : q * Real.log (p / q) ≤ p := by
    have hmul := mul_le_mul_of_nonneg_left hlogle hqpos.le
    have hcalc : q * (p / q - 1) = p - q := by
      rw [mul_sub, mul_div_cancel₀ p hqpos.ne', mul_one]
    linarith
  have hδsmall : |δ| < 1 / 1024 := lt_of_lt_of_le hδ hamp
  have hact' : p + δ * q * Real.log (p / q) = Q := by
    change action q δ p = Q at hact
    simpa [Blueprint.action] using hact
  have hdiff : p - Q = -(δ * (q * Real.log (p / q))) := by
    nlinarith [hact']
  have hdist : |p - Q| ≤ (1 / 1024 : ℝ) * p := by
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (mul_pos hqpos hlogpos)]
    calc
      |δ| * (q * Real.log (p / q)) ≤ |δ| * p :=
        mul_le_mul_of_nonneg_left hqlog (abs_nonneg δ)
      _ ≤ (1 / 1024 : ℝ) * p :=
        mul_le_mul_of_nonneg_right hδsmall.le hppos.le
  have hsuble : p - Q ≤ |p - Q| := le_abs_self (p - Q)
  have hpQ : p ≤ 2 * Q := by linarith
  have hquarter : |p - Q| ≤ Q / 4 := by nlinarith
  have hcomplexAct :
      (p : ℂ) + (δ : ℂ) * (q : ℂ) * Complex.log ((p : ℂ) / (q : ℂ)) = (Q : ℂ) := by
    have hnonneg : 0 ≤ p / q := hrpos.le
    rw [← Complex.ofReal_div, ← Complex.ofReal_log hnonneg]
    exact_mod_cast hact'
  have hdeltaNorm : ‖(δ : ℂ)‖ < 1 / 64 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hinvRoom : ((q : ℂ), (δ : ℂ), (Q : ℂ)) ∈ inverseActionRoom := by
    change ‖(δ : ℂ)‖ < 1 / 64 ∧ ‖(q : ℂ)‖ / 2 < ‖(Q : ℂ)‖ ∧
      -(‖(Q : ℂ)‖ * ‖(q : ℂ)‖ / 2) <
        ((Q : ℂ) * starRingEnd ℂ (q : ℂ)).re
    rw [hqnorm, hQnorm]
    refine ⟨hdeltaNorm, ?_, ?_⟩
    · linarith
    · have hprod : (((Q : ℂ) * starRingEnd ℂ (q : ℂ)).re) = Q * q := by simp
      rw [hprod]
      nlinarith [mul_pos hQpos hqpos]
  have hnear : ‖(p : ℂ) - (Q : ℂ)‖ ≤ ‖(Q : ℂ)‖ / 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hQnorm]
    exact hquarter
  have hunique := (inverseAction_spec.2 _ hinvRoom).2.2 (p : ℂ) hnear hcomplexAct
  simpa [p] using hunique.symm

end Hilbert16.AdditiveB
