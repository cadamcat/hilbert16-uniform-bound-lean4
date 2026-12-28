import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeArgumentsRatio
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Holomorphy of the finite charge expansion on the clock room -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The power `z ↦ z ^ (j/d)` with constant exponent is analytic where its base lies in the slit
plane. -/
private lemma chargeExpansion_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hx : f x ∈ Complex.slitPlane) (d : ℕ) (j : ℤ) :
    AnalyticAt ℂ (fun y => chargePower d j (f y)) x :=
  hf.cpow analyticAt_const hx

/-- The prefactor `q^{α/d} Q^{β/d} (log q)^e (log Q)^f` is analytic where both clocks lie in the
slit plane. -/
private lemma chargeExpansion_prefactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fq fQ : E → ℂ} {x : E} (hfq : AnalyticAt ℂ fq x) (hfQ : AnalyticAt ℂ fQ x)
    (hq : fq x ∈ Complex.slitPlane) (hQ : fQ x ∈ Complex.slitPlane) (d : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) :
    AnalyticAt ℂ (fun y => chargePrefactor d π (fq y) (fQ y)) x := by
  unfold chargePrefactor
  exact (((chargeExpansion_power hfq hq d π.1).mul
    (chargeExpansion_power hfQ hQ d π.2.1)).mul
    ((hfq.clog hq).pow π.2.2.1)).mul ((hfQ.clog hQ).pow π.2.2.2)

/-- The five analytic small arguments of the charge are analytic where both clocks lie in the
slit plane. -/
private lemma chargeExpansion_arguments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fq fQ : E → ℂ} {x : E} (hfq : AnalyticAt ℂ fq x) (hfQ : AnalyticAt ℂ fQ x)
    (hq : fq x ∈ Complex.slitPlane) (hQ : fQ x ∈ Complex.slitPlane) (d : ℕ) :
    AnalyticAt ℂ (fun y => chargeArguments d (fq y) (fQ y)) x := by
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i
  · dsimp [chargeArguments]
    exact (chargeExpansion_power hfq hq d 1).mul (chargeExpansion_power hfQ hQ d (-1))
  · dsimp [chargeArguments]
    exact ((chargeExpansion_power hfq hq d 1).mul (chargeExpansion_power hfQ hQ d (-1))).mul
      ((hfQ.clog hQ).sub (hfq.clog hq))
  · dsimp [chargeArguments]
    exact (chargeExpansion_power hfQ hQ d (-1)).mul (hfQ.clog hQ)
  · dsimp [chargeArguments]
    exact (chargeExpansion_power hfQ hQ d (-1)).mul (hfq.clog hq)
  · dsimp [chargeArguments]
    exact (chargeExpansion_power hfq hq d (-1)).mul (hfq.clog hq)

/-- Points of the lateral clock room have an inner clock in the inner room and both clocks in the
slit plane. -/
private lemma chargeExpansion_clockFacts (X : AdditiveChargeData K model) {sign : Bool} {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveAClockRoom X.threshold X.slope X.angle sign) :
    q ∈ additiveInnerRoom X.threshold X.angle sign ∧ q ∈ Complex.slitPlane ∧
      Q ∈ Complex.slitPlane := by
  simp only [additiveAClockRoom, Set.mem_ofPred_eq] at hqQ
  obtain ⟨h1, h2, h3, h4, -⟩ := hqQ
  have hthr := X.threshold_large
  have hslope := X.slope_large
  have hqn : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hQn : 1 < ‖Q‖ := by linarith
  have hlog : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg hQn.le
  have hsl : 0 ≤ X.slope * Real.log ‖Q‖ := mul_nonneg (by linarith) hlog
  rw [Complex.sub_re] at h3
  have hq_re : 0 < q.re := by linarith
  have hQ_re : 0 < Q.re := by linarith
  refine ⟨?_, Complex.mem_slitPlane_iff.mpr (Or.inl hq_re),
    Complex.mem_slitPlane_iff.mpr (Or.inl hQ_re)⟩
  simp only [additiveInnerRoom, Set.mem_ofPred_eq]
  exact ⟨h1, h4⟩

/-- The fringe term of one charge is analytic at a point of the clock room whose bounded argument
lies in the room, for an anchor `R` above the modulus of the inner clock. -/
private lemma chargeExpansion_fringeTerm (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (c J : ℕ) (R : ℝ) {q Q : ℂ} {w : ComplexSpace a}
    (hqQ : (q, Q) ∈ additiveAClockRoom X.threshold X.slope X.angle sign) (hw : w ∈ X.room)
    (hqR : ‖q‖ < R) (hRQ : R ≤ 8 * ‖Q‖) :
    AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a =>
      chargeFringeTerm X.denominator (X.prefactors word sign c) (X.fringe word sign c) J R
        y.1 y.2.1 y.2.2) (q, Q, w) := by
  obtain ⟨hin, hq, hQ⟩ := chargeExpansion_clockFacts X hqQ
  have hQne : Q ≠ 0 := Complex.slitPlane_ne_zero hQ
  have hA1 : AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a => y.1) (q, Q, w) := analyticAt_fst
  have hA2 : AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a => y.2.1) (q, Q, w) :=
    analyticAt_fst.comp analyticAt_snd
  have hA3 : AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a => y.2.2) (q, Q, w) :=
    analyticAt_snd.comp analyticAt_snd
  have hg : AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a =>
      (y.1, (chargeArguments X.denominator y.1 y.2.1, y.2.2))) (q, Q, w) :=
    hA1.prod ((chargeExpansion_arguments hA1 hA2 hq hQ X.denominator).prod hA3)
  have hmem : (q, chargeArguments X.denominator q Q, w) ∈
      {p : ℂ × (Fin 5 → ℂ) × ComplexSpace a | p.1 ∈ additiveInnerRoom X.threshold X.angle sign ∧
        ‖p.1‖ < R ∧ p.2.1 ∈ Metric.ball 0 X.radius ∧ p.2.2 ∈ X.room ∧
        ‖p.2.1 0‖ ^ X.denominator * R < 64 * ‖p.1‖} :=
    ⟨hin, hqR, Metric.ball_subset_ball (by linarith [X.radius_positive])
      (X.arguments_mem sign q Q hqQ), hw,
      norm_chargeArguments_zero_pow_mul_lt X.denominator_pos (Complex.slitPlane_ne_zero hq) hQne hRQ⟩
  have hfr : ∀ (π : ℤ × ℤ × ℕ × ℕ) (j : ℕ), AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a =>
      X.fringe word sign c π j R y.1 (chargeArguments X.denominator y.1 y.2.1) y.2.2) (q, Q, w) :=
    fun π j => (X.fringe_analytic word sign c π j R _ hmem).comp
      (f := fun y : ℂ × ℂ × ComplexSpace a =>
        (y.1, (chargeArguments X.denominator y.1 y.2.1, y.2.2))) (x := (q, Q, w)) hg
  unfold chargeFringeTerm
  refine Finset.analyticAt_fun_sum _ fun π _ => ?_
  refine (chargeExpansion_prefactor hA1 hA2 hq hQ X.denominator π).mul ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (hfr π j).mul ((hA2.inv hQne).pow j)

/-- The jet minus finitely many charges of its finite expansion at a frozen anchor `R` is
holomorphic in `(q, Q, w)` at every point of the clock room with `w` in the bounded room and
`|q| < R ≤ 8 |Q|`.

Proof sketch: the jet is analytic on `additiveJetRoom` (`X.jet_analytic`), which contains the point
(`subset_additiveJetRoom`, `ChargeData.lean`). `q` and `Q` lie in the right half plane (`threshold > 1`;
`(Q - q).re > slope · log ‖Q‖ ≥ 0`), hence in `Complex.slitPlane`, so `Complex.log` and
`z ↦ z ^ w` are analytic there (`analyticAt_clog`, `AnalyticAt.cpow`), and so are `chargePrefactor`,
`chargeArguments` and `Q⁻¹` (`Q ≠ 0`). Each `X.fringe word sign n' π j R` is analytic at
`(q, chargeArguments d q Q, w)` by `X.fringe_analytic`: `q ∈ additiveInnerRoom` (first and fourth
clock-room conditions), `‖q‖ < R`, `chargeArguments d q Q ∈ ball 0 (radius / 2) ⊆ ball 0 radius`
(`X.arguments_mem`), `w ∈ X.room`, and the ratio premise at the actual arguments for `R ≤ 8 ‖Q‖`
(`norm_chargeArguments_zero_pow_mul_lt`); compose (`AnalyticAt.comp`, `analyticAt_fst`, `analyticAt_snd`) and
close under finite sums and products (`Finset.analyticAt_sum`, `AnalyticAt.mul`, `.pow`, `.cexp`).
Source: `06-additive.tex:1173–1208`. -/
theorem analyticAt_chargeExpansion (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (N : Finset ℕ) (J : ℕ → ℕ) (R : ℝ) {q Q : ℂ} {w : ComplexSpace a}
    (hqQ : (q, Q) ∈ additiveAClockRoom X.threshold X.slope X.angle sign) (hw : w ∈ X.room)
    (hqR : ‖q‖ < R) (hRQ : R ≤ 8 * ‖Q‖) :
    AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a => X.jet word y.1 y.2.1 y.2.2 -
      ∑ n' ∈ N, Complex.exp (-(n' : ℂ) * (y.2.1 - y.1)) *
        chargeFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n')
          (J n') R y.1 y.2.1 y.2.2) (q, Q, w) := by
  have hjet_mem : (q, Q, w) ∈ additiveJetRoom X.jetMargin X.threshold X.slope X.angle X.room sign :=
    subset_additiveJetRoom X.jetMargin_positive X.threshold X.slope X.angle X.room sign ⟨hqQ, hw⟩
  refine (X.jet_analytic word sign (q, Q, w) hjet_mem).sub ?_
  refine Finset.analyticAt_fun_sum N fun n' _ => ?_
  obtain ⟨-, hq, hQ⟩ := chargeExpansion_clockFacts X hqQ
  have hA1 : AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a => y.1) (q, Q, w) := analyticAt_fst
  have hA2 : AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a => y.2.1) (q, Q, w) :=
    analyticAt_fst.comp analyticAt_snd
  have hE : AnalyticAt ℂ (fun y : ℂ × ℂ × ComplexSpace a => -(n' : ℂ) * (y.2.1 - y.1)) (q, Q, w) :=
    analyticAt_const.mul (hA2.sub hA1)
  exact hE.cexp'.mul (chargeExpansion_fringeTerm X word sign n' (J n') R hqQ hw hqR hRQ)

end Hilbert16.AdditiveA
