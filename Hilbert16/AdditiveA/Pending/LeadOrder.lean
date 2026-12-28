import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# The outer clock leads at an earlier node than a large inner clock
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem primary_eval_div_leading {D : RealFlagCoordinates F n b}
    (P : PrimaryCombination D) :
    Tendsto (fun q => P.eval (D.reference q) /
      (P.coefficient (primaryLead P) * D.flag.scale q (primaryLead P)))
      atTop (𝓝 1) := by
  classical
  let i := primaryLead P
  let remainder : ℕ → ℝ := fun q =>
    P.ordinary.value (fun j => D.reference q (Fin.castAdd k j))
  have hlead := Classical.choose_spec P.positive_leading
  change 0 < P.coefficient (primaryLead P) ∧
    ∀ j, j < primaryLead P → P.coefficient j = 0 at hlead
  have hbound : ∃ M : ℝ, ∀ᶠ q : ℕ in atTop, |remainder q| ≤ M := by
    refine ⟨P.ordinary.bound, Filter.Eventually.of_forall fun q => ?_⟩
    exact P.ordinary.bounded _ (D.reference_ordinary q)
  have heval (q : ℕ) : P.eval (D.reference q) =
      (∑ j, P.coefficient j * D.flag.scale q j) + remainder q := by
    simp only [PrimaryCombination.eval, remainder]
    rw [← D.reference_scale q]
  have hterm : ∀ j : Fin m, Tendsto
      (fun q => P.coefficient j * D.flag.scale q j / D.flag.scale q i)
      atTop (𝓝 (if j = i then P.coefficient i else 0)) := by
    intro j
    rcases lt_trichotomy j i with hj | hj | hj
    · simpa [hlead.2 j hj, ne_of_lt hj] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · subst j
      have hfun : (fun q : ℕ =>
          P.coefficient i * D.flag.scale q i / D.flag.scale q i) =
          fun _ : ℕ => P.coefficient i := by
        funext q
        simp [(D.flag.positive q i).ne']
      simpa [hfun] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => P.coefficient i) atTop
          (𝓝 (P.coefficient i)))
    · simpa [ne_of_gt hj, mul_div_assoc] using
        (D.flag.hierarchy i j hj).const_mul (P.coefficient j)
  have hsum : Tendsto
      (fun q => (∑ j, P.coefficient j * D.flag.scale q j) / D.flag.scale q i)
      atTop (𝓝 (P.coefficient i)) := by
    simpa [Finset.sum_div] using
      tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hbone : Asymptotics.IsBigO atTop remainder (fun _ : ℕ => (1 : ℝ)) := by
    obtain ⟨M, hM⟩ := hbound
    rw [Asymptotics.isBigO_iff]
    exact ⟨M, by simpa only [Real.norm_eq_abs, norm_one, mul_one] using hM⟩
  have hone : Asymptotics.IsLittleO atTop (fun _ : ℕ => (1 : ℝ))
      (fun q => D.flag.scale q i) := by
    apply (Asymptotics.isLittleO_one_left_iff ℝ).mpr
    have hnorm : (fun q => ‖D.flag.scale q i‖) = fun q => D.flag.scale q i := by
      funext q
      exact Real.norm_of_nonneg (D.flag.positive q i).le
    simpa only [hnorm] using D.flag.diverges i
  have hrem : Tendsto (fun q => remainder q / D.flag.scale q i) atTop (𝓝 0) :=
    (hbone.trans_isLittleO hone).tendsto_div_nhds_zero
  have htotal : Tendsto
      (fun q => ((∑ j, P.coefficient j * D.flag.scale q j) + remainder q) /
        D.flag.scale q i) atTop (𝓝 (P.coefficient i)) := by
    simpa only [add_div, add_zero] using hsum.add hrem
  have htotal' : Tendsto (fun q => P.eval (D.reference q) / D.flag.scale q i)
      atTop (𝓝 (P.coefficient i)) := by
    apply htotal.congr'
    filter_upwards with q
    rw [heval q]
  have hfun : (fun q => P.eval (D.reference q) /
      (P.coefficient i * D.flag.scale q i)) =
      fun q => (P.eval (D.reference q) / D.flag.scale q i) / P.coefficient i := by
    funext q
    rw [div_div, mul_comm (D.flag.scale q i) (P.coefficient i)]
  rw [hfun]
  simpa [i, hlead.1.ne'] using htotal'.div_const (P.coefficient i)

private theorem not_tendsto_atTop_and_nhds {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop atTop) (hL : Tendsto u atTop (𝓝 L)) : False := by
  have hlarge := hu.eventually_gt_atTop (L + 1)
  have hnear : ∀ᶠ q : ℕ in atTop, dist (u q) L < 1 := by
    filter_upwards [hL.eventually (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1))]
      with q hq
    simpa only [Metric.mem_ball] using hq
  obtain ⟨q, hq, hnear⟩ := (hlarge.and hnear).exists
  rw [Real.dist_eq] at hnear
  have hupper : u q < L + 1 := by linarith [abs_lt.mp hnear]
  exact (not_lt_of_ge (le_of_lt hq)) hupper

/- Proof sketch. Along `x_q = D.reference q` (in `D.domain`), `G.clock_identity` gives
`Q_q = (G.primary r1).eval x_q` and `q_q = (G.primary r0).eval x_q` with `Q_q / q_q → ∞`
(`G.large_clock_regime`, first conjunct of the second component, after `D.reference_scale`). With
leading nodes `i₁ = primaryLead (G.primary r1)`, `i₀ = primaryLead (G.primary r0)`, positive leading
coefficients and `D.flag.hierarchy`/`diverges` (bounded ordinary remainders),
`Q_q ~ c₁ Z_{i₁}` and `q_q ~ c₀ Z_{i₀}`. If `i₀ ≤ i₁` then `Q_q / q_q` stays bounded (`i₀ = i₁`) or
tends to `0` (`i₀ < i₁`), a contradiction. -/
/-- For a large primary inner clock the leading node of the outer clock comes strictly
before the leading node of the inner clock. -/
theorem additiveA_lead_order {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    {C : AdditiveACertificate K S} {D : RealFlagCoordinates F n b}
    (G : PrimitiveFlagMap (.additiveA S C) D) {r0 r1 : Fin G.primaryCount}
    (h0 : G.clockExpression 0 = .primary r0) (h1 : G.clockExpression 1 = .primary r1) :
    primaryLead (G.primary r1) < primaryLead (G.primary r0) := by
  let c₀ : ℕ → ℝ := fun q =>
    PrimitiveCertificate.clock (.additiveA S C) 0 (G.arguments (D.reference q))
  let c₁ : ℕ → ℝ := fun q =>
    PrimitiveCertificate.clock (.additiveA S C) 1 (G.arguments (D.reference q))
  let e₀ : ℕ → ℝ := fun q => (G.primary r0).eval (D.reference q)
  let e₁ : ℕ → ℝ := fun q => (G.primary r1).eval (D.reference q)
  have hdom (q : ℕ) : D.reference q ∈ D.domain :=
    ⟨D.reference_ordinary q, D.reference_free q⟩
  have hc₀ (q : ℕ) : c₀ q = e₀ q := by
    calc
      c₀ q = (G.clockExpression 0).eval (D.reference q) := by
        simpa [c₀] using G.clock_identity (D.reference q) (hdom q) 0
      _ = e₀ q := by simp [e₀, ClockExpression.eval, h0]
  have hc₁ (q : ℕ) : c₁ q = e₁ q := by
    calc
      c₁ q = (G.clockExpression 1).eval (D.reference q) := by
        simpa [c₁] using G.clock_identity (D.reference q) (hdom q) 1
      _ = e₁ q := by simp [e₁, ClockExpression.eval, h1]
  obtain ⟨_, hratio, _⟩ := G.large_clock_regime
  have hratio' : Tendsto (fun q => e₁ q / e₀ q) atTop atTop := by
    apply (show Tendsto (fun q => c₁ q / c₀ q) atTop atTop from by simpa only [c₀, c₁] using hratio).congr'
    filter_upwards with q
    rw [hc₁ q, hc₀ q]
  let i₀ := primaryLead (G.primary r0)
  let i₁ := primaryLead (G.primary r1)
  let a₀ := (G.primary r0).coefficient i₀
  let a₁ := (G.primary r1).coefficient i₁
  let z₀ : ℕ → ℝ := fun q => D.flag.scale q i₀
  let z₁ : ℕ → ℝ := fun q => D.flag.scale q i₁
  let u₀ : ℕ → ℝ := fun q => e₀ q / (a₀ * z₀ q)
  let u₁ : ℕ → ℝ := fun q => e₁ q / (a₁ * z₁ q)
  have hlead₀ := Classical.choose_spec (G.primary r0).positive_leading
  have hlead₁ := Classical.choose_spec (G.primary r1).positive_leading
  change 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) ∧
    ∀ j, j < primaryLead (G.primary r0) → (G.primary r0).coefficient j = 0 at hlead₀
  change 0 < (G.primary r1).coefficient (primaryLead (G.primary r1)) ∧
    ∀ j, j < primaryLead (G.primary r1) → (G.primary r1).coefficient j = 0 at hlead₁
  have h₀ : Tendsto u₀ atTop (𝓝 1) := by
    simpa [u₀, e₀, a₀, z₀, i₀] using primary_eval_div_leading (G.primary r0)
  have h₁ : Tendsto u₁ atTop (𝓝 1) := by
    simpa [u₁, e₁, a₁, z₁, i₁] using primary_eval_div_leading (G.primary r1)
  have hunitratio : Tendsto (u₁ / u₀) atTop (𝓝 1) := by
    simpa only [div_self one_ne_zero] using h₁.div h₀ one_ne_zero
  have ha₀ : a₀ ≠ 0 := hlead₀.1.ne'
  have ha₁ : a₁ ≠ 0 := hlead₁.1.ne'
  have hratio_factor : ∀ᶠ q : ℕ in atTop,
      e₁ q / e₀ q = (a₁ / a₀) * (u₁ q / u₀ q) * (z₁ q / z₀ q) := by
    filter_upwards [h₀.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq
    have hz₀ : z₀ q ≠ 0 := (D.flag.positive q i₀).ne'
    have hz₁ : z₁ q ≠ 0 := (D.flag.positive q i₁).ne'
    have hu₀ : u₀ q ≠ 0 := ne_of_gt hq
    have he₀ : e₀ q ≠ 0 := by
      have hquot : e₀ q / (a₀ * z₀ q) ≠ 0 := by simpa [u₀, a₀, z₀] using hu₀
      exact (div_ne_zero_iff.mp hquot).1
    field_simp [ha₀, ha₁, hz₀, hz₁, hu₀, he₀]
    dsimp [u₀, u₁]
    field_simp [ha₀, ha₁, hz₀, hz₁]
  by_contra hnot
  have hle : i₀ ≤ i₁ := le_of_not_gt hnot
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hratio_limit : Tendsto (fun q => e₁ q / e₀ q) atTop (𝓝 (a₁ / a₀)) := by
      have hfactor : Tendsto (fun q => (a₁ / a₀) * (u₁ q / u₀ q))
          atTop (𝓝 (a₁ / a₀)) := by
        simpa only [Pi.div_apply, mul_one] using hunitratio.const_mul (a₁ / a₀)
      apply hfactor.congr'
      filter_upwards [hratio_factor] with q hq
      calc
        (a₁ / a₀) * (u₁ q / u₀ q) =
            (a₁ / a₀) * (u₁ q / u₀ q) * (z₁ q / z₀ q) := by
          simp [z₀, z₁, heq, (D.flag.positive q i₁).ne']
        _ = e₁ q / e₀ q := hq.symm
    exact not_tendsto_atTop_and_nhds hratio' hratio_limit
  · have hscale : Tendsto (fun q => z₁ q / z₀ q) atTop (𝓝 0) := by
      simpa [z₀, z₁] using D.flag.hierarchy i₀ i₁ hlt
    have hratio_limit : Tendsto (fun q => e₁ q / e₀ q) atTop (𝓝 0) := by
      have hfactor : Tendsto (fun q => (a₁ / a₀) * (u₁ q / u₀ q))
          atTop (𝓝 (a₁ / a₀)) := by
        simpa only [Pi.div_apply, mul_one] using hunitratio.const_mul (a₁ / a₀)
      have hlim : Tendsto (fun q =>
          (a₁ / a₀) * (u₁ q / u₀ q) * (z₁ q / z₀ q)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hfactor.mul hscale
      apply hlim.congr'
      exact hratio_factor.mono fun _ hq => hq.symm
    exact not_tendsto_atTop_and_nhds hratio' hratio_limit

end Hilbert16.AdditiveA
