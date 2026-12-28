import Hilbert16.AdditiveA.GeneratorPositive
import Hilbert16.AdditiveA.Pending.ChargeFamilySummable
import Hilbert16.AdditiveA.Pending.ChargeSupport
import Hilbert16.AdditiveA.Pending.ExponentAdd
import Hilbert16.AdditiveA.Pending.ExponentLeading
import Hilbert16.AdditiveA.Pending.ExponentLeadingConverse
import Hilbert16.AdditiveA.Pending.LateMul
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalPositive
import Hilbert16.AdditiveA.TerminalRegular
import Hilbert16.AdditiveA.TerminalSummable
import Hilbert16.AdditiveB.TerminalData
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Admissible residual terminal data are regular on every admitted substitution -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.AdditiveA
open scoped Topology

/- Proof sketch. Port of `Hilbert16.AdditiveA.additiveA_terminal_regular`
(`AdditiveA/TerminalRegular.lean:33`) with its inputs, replacing `.additiveA S C`,
`AdditiveACertificate`, `additiveABoundedClosure` and `AdditiveATerminalData.Admissible` by
`.additiveB S C`, `AdditiveBCertificate`, `additiveBBoundedClosure`, `AdditiveBTerminalAdmissible`
(the layout is the 8-tuple `(q, Q, δ, χ, e, d, z, η)`; `C.admitted` gives strict bounds, the
closure the closed ones, and `|z - S.stateCenter| < C.inputRadius` replaces `|v| < C.amplitude`).
Copy as local lemmas: `additiveA_innerClock_limit` (`AdditiveA/Pending/InnerClockLimit.lean`),
`additiveA_boundedArguments_limit` (`AdditiveA/Pending/BoundedArgumentsLimit.lean:61`),
`additiveA_terminal_analytic` (`AdditiveA/Pending/TerminalAnalytic.lean`),
`additiveA_large_summable` and `additiveA_bounded_summable` (`AdditiveA/TerminalSummable.lean`);
the model-independent lemmas (`primaryUnitPart_summable`, `ArrayLate`, …) are reused as they are. -/

private theorem terminalB_outer_primary {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (G : PrimitiveFlagMap (.additiveB S C) D) :
    ∃ r, G.clockExpression 1 = .primary r := by
  obtain ⟨h1, -⟩ := G.large_clock_regime
  revert h1
  cases G.clockExpression 1 with
  | primary r => exact fun _ => ⟨r, rfl⟩
  | ordinary v => exact fun h1 => h1.elim

private theorem terminalB_primary_eval_div_leading {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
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

private theorem terminalB_not_tendsto_atTop_and_nhds {u : ℕ → ℝ} {L : ℝ}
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

private theorem terminalB_lead_order {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (G : PrimitiveFlagMap (.additiveB S C) D) {r0 r1 : Fin G.primaryCount}
    (h0 : G.clockExpression 0 = .primary r0) (h1 : G.clockExpression 1 = .primary r1) :
    primaryLead (G.primary r1) < primaryLead (G.primary r0) := by
  let c₀ : ℕ → ℝ := fun q =>
    PrimitiveCertificate.clock (.additiveB S C) 0 (G.arguments (D.reference q))
  let c₁ : ℕ → ℝ := fun q =>
    PrimitiveCertificate.clock (.additiveB S C) 1 (G.arguments (D.reference q))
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
    simpa [u₀, e₀, a₀, z₀, i₀] using terminalB_primary_eval_div_leading (G.primary r0)
  have h₁ : Tendsto u₁ atTop (𝓝 1) := by
    simpa [u₁, e₁, a₁, z₁, i₁] using terminalB_primary_eval_div_leading (G.primary r1)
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
    exact terminalB_not_tendsto_atTop_and_nhds hratio' hratio_limit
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
    exact terminalB_not_tendsto_atTop_and_nhds hratio' hratio_limit

private theorem terminalB_boundedClosure_closed {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) :
    IsClosed (additiveBBoundedClosure C) := by
  have hL : Continuous C.layout := C.layout.continuous
  have h1 : IsClosed {y : Space a | (C.layout y).1 = 0} :=
    isClosed_eq (continuous_fst.comp hL) continuous_const
  have h2 : IsClosed {y : Space a | (C.layout y).2.1 = 0} :=
    isClosed_eq (continuous_fst.comp (continuous_snd.comp hL)) continuous_const
  have h3 : IsClosed {y : Space a | |(C.layout y).2.2.1| ≤ C.amplitude} :=
    isClosed_le (continuous_abs.comp (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp hL)))) continuous_const
  have h4 : IsClosed {y : Space a | ‖(C.layout y).2.2.2.1‖ ≤ C.amplitude} :=
    isClosed_le (continuous_norm.comp (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hL))))) continuous_const
  have h5 : IsClosed {y : Space a | ‖(C.layout y).2.2.2.2.1‖ ≤ C.amplitude} :=
    isClosed_le (continuous_norm.comp (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp hL)))))) continuous_const
  have h6 : IsClosed {y : Space a | ‖(C.layout y).2.2.2.2.2.1‖ ≤ C.amplitude} :=
    isClosed_le (continuous_norm.comp (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp hL))))))) continuous_const
  have hz : Continuous (fun y : Space a => (C.layout y).2.2.2.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hL))))))
  have heta : Continuous (fun y : Space a => (C.layout y).2.2.2.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hL))))))
  have h7 : IsClosed {y : Space a |
      |(C.layout y).2.2.2.2.2.2.1 - S.stateCenter| ≤ C.inputRadius} :=
    isClosed_le (continuous_abs.comp (hz.sub continuous_const)) continuous_const
  have h8 : IsClosed {y : Space a |
      ‖(C.layout y).2.2.2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack} :=
    isClosed_le (continuous_norm.comp (heta.sub continuous_const)) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

private theorem terminalB_withoutClocks_layout {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (x : Space a) :
    C.layout (PrimitiveCertificate.withoutClocks (.additiveB S C) x) =
      (0, 0, (C.layout x).2.2.1, (C.layout x).2.2.2.1,
        (C.layout x).2.2.2.2.1, (C.layout x).2.2.2.2.2.1,
        (C.layout x).2.2.2.2.2.2.1, (C.layout x).2.2.2.2.2.2.2) := by
  dsimp [PrimitiveCertificate.withoutClocks]
  exact C.layout.apply_symm_apply _

private theorem terminalB_withoutClocks_mem (a : ℕ) {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (x : Space a) (hx : x ∈ K.domain) :
    PrimitiveCertificate.withoutClocks (.additiveB S C) x ∈ additiveBBoundedClosure C := by
  have hadm := (C.admitted x).mp hx
  have h_app := terminalB_withoutClocks_layout C x
  dsimp [additiveBBoundedClosure]
  rw [h_app]
  dsimp only
  exact ⟨rfl, rfl, le_of_lt hadm.2.2.1, le_of_lt hadm.2.2.2.1,
    le_of_lt hadm.2.2.2.2.1, le_of_lt hadm.2.2.2.2.2.1,
    le_of_lt hadm.2.2.2.2.2.2.1, le_of_lt hadm.2.2.2.2.2.2.2⟩

private theorem terminalB_boundedArguments_limit {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (G : PrimitiveFlagMap (.additiveB S C) D) :
    G.boundedArguments b ∈ additiveBBoundedClosure C := by
  have h_tendsto : Tendsto (fun q =>
      G.boundedArguments (fun j => D.reference q (Fin.castAdd k j)))
      atTop (𝓝 (G.boundedArguments b)) :=
    (G.bounded_analytic b D.ordinary_contains).continuousAt.tendsto.comp D.ordinary_limit
  have h_mem : ∀ q, G.boundedArguments
      (fun j => D.reference q (Fin.castAdd k j)) ∈ additiveBBoundedClosure C := by
    intro q
    have href : D.reference q ∈ D.domain :=
      ⟨D.reference_ordinary q, D.reference_free q⟩
    have hid := G.bounded_identity (D.reference q) href
    rw [← hid]
    exact terminalB_withoutClocks_mem a C (G.arguments (D.reference q))
      (G.admitted (D.reference q) href)
  exact terminalB_boundedClosure_closed C |>.mem_of_tendsto h_tendsto
    (Eventually.of_forall h_mem)

private theorem terminalB_innerClock_limit {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (G : PrimitiveFlagMap (.additiveB S C) D)
    {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hv : G.clockExpression 0 = .ordinary v) : C.threshold ≤ v.value b := by
  have hlim : Tendsto (fun q => v.value (fun j => D.reference q (Fin.castAdd k j)))
      atTop (𝓝 (v.value b)) :=
    ((v.analytic b D.ordinary_contains).continuousAt.tendsto).comp D.ordinary_limit
  have hle : ∀ q, C.threshold ≤ v.value
      (fun j => D.reference q (Fin.castAdd k j)) := by
    intro q
    have href : D.reference q ∈ D.domain :=
      ⟨D.reference_ordinary q, D.reference_free q⟩
    have hadm := (C.admitted (G.arguments (D.reference q))).mp
      (G.admitted (D.reference q) href)
    have hadm' : C.threshold < (C.layout (G.arguments (D.reference q))).1 ∧
        4 * (C.layout (G.arguments (D.reference q))).1 <
          (C.layout (G.arguments (D.reference q))).2.1 ∧
        |(C.layout (G.arguments (D.reference q))).2.2.1| < C.amplitude ∧
        ‖(C.layout (G.arguments (D.reference q))).2.2.2.1‖ < C.amplitude ∧
        ‖(C.layout (G.arguments (D.reference q))).2.2.2.2.1‖ < C.amplitude ∧
        ‖(C.layout (G.arguments (D.reference q))).2.2.2.2.2.1‖ < C.amplitude ∧
        |(C.layout (G.arguments (D.reference q))).2.2.2.2.2.2.1 - S.stateCenter| <
          C.inputRadius ∧
        ‖(C.layout (G.arguments (D.reference q))).2.2.2.2.2.2.2 - S.parameterCenter‖ <
          C.parameterSlack := hadm
    rcases hlay : C.layout (G.arguments (D.reference q)) with
      ⟨q₀, Q₀, δ₀, χ₀, e₀, d₀, z₀, η₀⟩
    rw [hlay] at hadm'
    have hclock := G.clock_identity (D.reference q) href 0
    rw [hv] at hclock
    have hq₀ : (PrimitiveCertificate.additiveB S C).clock 0
        (G.arguments (D.reference q)) = q₀ := by
      dsimp [PrimitiveCertificate.clock]
      rw [hlay]
    dsimp [ClockExpression.eval] at hclock
    rw [hq₀] at hclock
    rw [hclock] at hadm'
    exact hadm'.1.le
  exact ge_of_tendsto hlim (Eventually.of_forall hle)

private theorem terminalB_analytic {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {X : AdditiveATerminalData a} (hX : AdditiveBTerminalAdmissible X C)
    (G : PrimitiveFlagMap (.additiveB S C) D) (word : List (Fin a)) (sign : Bool) :
    (∀ p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ),
      AnalyticAt ℝ (fun t => X.large word sign p.1 p.2.1 p.2.2
        (G.boundedArguments t)) b) ∧
    ∀ {v : BoundedOrdinaryInput D.ordinaryDomain},
      G.clockExpression 0 = .ordinary v →
      ∀ p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ),
        AnalyticAt ℝ (fun t => X.bounded word sign p.1 p.2.1 p.2.2
          (v.value t) (G.boundedArguments t)) b := by
  constructor
  · intro p
    have harguments : AnalyticAt ℝ G.boundedArguments b :=
      G.bounded_analytic b D.ordinary_contains
    exact (hX.large_analytic word sign p.1 p.2.1 p.2.2
      (G.boundedArguments b) (terminalB_boundedArguments_limit G)).comp harguments
  · intro v hv p
    have harguments : AnalyticAt ℝ G.boundedArguments b :=
      G.bounded_analytic b D.ordinary_contains
    have hvalue : AnalyticAt ℝ v.value b := v.analytic b D.ordinary_contains
    have hpair : AnalyticAt ℝ (fun t => (v.value t, G.boundedArguments t)) b :=
      hvalue.prod harguments
    have hbounded := hX.bounded_analytic word sign p.1 p.2.1 p.2.2
      (v.value b) (terminalB_innerClock_limit G hv) (G.boundedArguments b)
      (terminalB_boundedArguments_limit G)
    simpa only [Function.comp_def] using
      AnalyticAt.comp
        (g := fun z : ℝ × Space a => X.bounded word sign p.1 p.2.1 p.2.2 z.1 z.2)
        (f := fun t : Space n => (v.value t, G.boundedArguments t)) (x := b)
        hbounded hpair

private theorem terminalB_largeGenerator_positive {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (X : AdditiveATerminalData a) (G : PrimitiveFlagMap (.additiveB S C) D)
    {r0 r1 : Fin G.primaryCount}
    (h0 : G.clockExpression 0 = .primary r0) (h1 : G.clockExpression 1 = .primary r1)
    (g : Fin 7) : Hilbert16.OneRateLayers.ArrayPositive (X.largeGenerator G g) := by
  have hd : (0 : ℝ) < X.denominator := Nat.cast_pos.2 X.denominator_pos
  set iq := primaryLead (G.primary r0) with hiq
  set iQ := primaryLead (G.primary r1) with hiQ
  have hord : iQ < iq := terminalB_lead_order G h0 h1
  have hdq : iq ∉ Set.range F.freeNode :=
    (G.primary r0).primary_logs _ (primaryLead_spec (G.primary r0)).1.ne'
  have hdQ : iQ ∉ Set.range F.freeNode :=
    (G.primary r1).primary_logs _ (primaryLead_spec (G.primary r1)).1.ne'
  obtain ⟨sQ, -, hsQ, hzQ⟩ := F.leading iQ hdQ
  obtain ⟨sq, -, hsq, hzq⟩ := F.leading iq hdq
  have hw := flag_row_difference_positive D hord hdQ hdq
  obtain ⟨rw', hrw, hzw⟩ := exponent_leading_of_positive _ hw
  have eP : ∀ (j : ℤ) (i : Fin m) (l : Fin m),
      (-((((j : ℤ) : ℝ) / X.denominator) • F.coefficient i)) l =
        -(j : ℝ) / X.denominator * F.coefficient i l :=
    fun j i l => by simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hinv : ∀ (i s : Fin m), 0 < F.coefficient i s →
      (∀ l, l < s → F.coefficient i l = 0) →
      0 < exponentOfCoordinates m
        (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient i)) := by
    intro i s hs hz
    refine exponent_positive_of_leading _ s ?_ fun l hl => ?_
    · rw [eP]; push_cast; exact mul_pos (by rw [neg_neg]; exact div_pos one_pos hd) hs
    · rw [eP, hz l hl, mul_zero]
  have hratio : 0 < exponentOfCoordinates m
      (-((((1 : ℤ) : ℝ) / X.denominator) • F.coefficient iq)) +
      exponentOfCoordinates m
        (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) := by
    rw [← exponentOfCoordinates_add]
    refine exponent_positive_of_leading _ rw' ?_ fun l hl => ?_
    · simp only [Pi.add_apply, eP]; push_cast
      have := div_pos hrw hd
      simp only [Pi.sub_apply] at this
      linarith [show (-(1 : ℝ) / X.denominator * F.coefficient iq rw' +
        -(-1 : ℝ) / X.denominator * F.coefficient iQ rw') =
          (F.coefficient iQ rw' - F.coefficient iq rw') / X.denominator by ring]
    · have := hzw l hl
      simp only [Pi.sub_apply] at this
      simp only [Pi.add_apply, eP]; push_cast
      have h' : F.coefficient iQ l = F.coefficient iq l := by linarith
      rw [h']; ring
  have hqs : ∀ j, F.coefficient iq j ≠ 0 → sQ ≤ j := by
    intro j hj
    by_contra hlt
    push_neg at hlt
    have hwj : (F.coefficient iQ - F.coefficient iq) j ≠ 0 := by
      simp only [Pi.sub_apply, hzQ j hlt, zero_sub, neg_ne_zero]
      exact hj
    have hrj : rw' ≤ j := by
      by_contra h
      push_neg at h
      exact hwj (hzw j h)
    have hrs : rw' < sQ := lt_of_le_of_lt hrj hlt
    have hneg : F.coefficient iq rw' < 0 := by
      have := hrw
      simp only [Pi.sub_apply, hzQ rw' hrs, zero_sub] at this
      linarith
    by_cases hts : sq < rw'
    · have h1' := hzw sq hts
      simp only [Pi.sub_apply, hzQ sq (hts.trans hrs), zero_sub, neg_eq_zero] at h1'
      exact (ne_of_gt hsq) h1'
    · rcases (not_lt.1 hts).lt_or_eq with h | h
      · exact absurd (hzq rw' h) (ne_of_lt hneg)
      · rw [h] at hneg
        exact absurd hsq (not_lt.2 hneg.le)
  have hQs : ∀ j, F.coefficient iQ j ≠ 0 → sQ ≤ j := fun j hj => by
    by_contra h
    push_neg at h
    exact hj (hzQ j h)
  have hqs' : ∀ j, F.coefficient iq j ≠ 0 → sq ≤ j := fun j hj => by
    by_contra h
    push_neg at h
    exact hj (hzq j h)
  have hinvc : ∀ i s, 0 < F.coefficient i s →
      (∀ l, l < s → F.coefficient i l = 0) →
      (0 < (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient i)) s ∧
        ∀ l, l < s → (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient i)) l = 0) := by
    intro i s hs hz
    refine ⟨?_, fun l hl => ?_⟩
    · rw [eP]; push_cast; exact mul_pos (by rw [neg_neg]; exact div_pos one_pos hd) hs
    · rw [eP, hz l hl, mul_zero]
  have hQshift := formalClockPower_shifted (D := D) (primary := G.primary)
    ((((-1 : ℤ) : ℝ)) / X.denominator) r1
  have hqshift := formalClockPower_shifted (D := D) (primary := G.primary)
    ((((-1 : ℤ) : ℝ)) / X.denominator) r0
  have hqshift1 := formalClockPower_shifted (D := D) (primary := G.primary)
    ((((1 : ℤ) : ℝ)) / X.denominator) r0
  fin_cases g
  · show Hilbert16.OneRateLayers.ArrayPositive (X.innerPower G 1 * X.outerPower G (-1))
    simp only [AdditiveATerminalData.innerPower, AdditiveATerminalData.outerPower, h0, h1]
    refine (hqshift1.mul hQshift).positive ?_
    rintro x ⟨a', ha', c', hc', rfl⟩
    rw [Set.mem_singleton_iff] at ha' hc'
    subst ha' hc'
    exact hratio
  · show Hilbert16.OneRateLayers.ArrayPositive (X.outerPower G (-1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine hQshift.positive ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hinv iQ sQ hsQ hzQ
  · show Hilbert16.OneRateLayers.ArrayPositive (X.innerPower G (-1))
    simp only [AdditiveATerminalData.innerPower, h0]
    refine hqshift.positive ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hinv iq sq hsq hzq
  · show Hilbert16.OneRateLayers.ArrayPositive (X.innerPower G 1 * X.outerPower G (-1) *
      (formalClockLog D (G.clockExpression 1) - formalClockLog D (G.clockExpression 0)))
    simp only [AdditiveATerminalData.innerPower, AdditiveATerminalData.outerPower, h0, h1]
    refine ((hqshift1.mul hQshift).mul (formalClockLog_sub_shifted r1 r0)).positive ?_
    rintro x ⟨y, ⟨a', ha', c', hc', rfl⟩, e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha' hc'
    subst ha' hc'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he
      subst he
      simp only [add_zero]
      exact hratio
    · beta_reduce
      rw [← exponentOfCoordinates_add]
      have hjr : rw' ≤ j := by
        by_contra h
        push_neg at h
        have := hzw j h
        simp only [Pi.sub_apply] at this
        exact hj (by linarith)
      have hlead : ∀ l, l < rw' →
          (-((((1 : ℤ) : ℝ) / X.denominator) • F.coefficient iq) +
            -((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) l = 0 := by
        intro l hl
        have := hzw l hl
        simp only [Pi.sub_apply] at this
        simp only [Pi.add_apply, eP]
        push_cast
        have h' : F.coefficient iQ l = F.coefficient iq l := by linarith
        rw [h']
        ring
      have hval : 0 <
          (-((((1 : ℤ) : ℝ) / X.denominator) • F.coefficient iq) +
            -((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) rw' := by
        simp only [Pi.add_apply, eP]
        push_cast
        have := div_pos hrw hd
        simp only [Pi.sub_apply] at this
        linarith [show (-(1 : ℝ) / X.denominator * F.coefficient iq rw' +
          -(-1 : ℝ) / X.denominator * F.coefficient iQ rw') =
            (F.coefficient iQ rw' - F.coefficient iq rw') / X.denominator by ring]
      exact shift_sub_row_positive _ rw' hval hlead j hjr
  · show Hilbert16.OneRateLayers.ArrayPositive (X.outerPower G (-1) * formalClockLog D (G.clockExpression 1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine (hQshift.mul (formalClockLog_shifted r1)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he
      subst he
      simp only [add_zero]
      exact hinv iQ sQ hsQ hzQ
    · obtain ⟨h1', h2'⟩ := hinvc iQ sQ hsQ hzQ
      exact shift_sub_row_positive _ sQ h1' h2' j (hQs j hj)
  · show Hilbert16.OneRateLayers.ArrayPositive (X.outerPower G (-1) * formalClockLog D (G.clockExpression 0))
    simp only [AdditiveATerminalData.outerPower, h0, h1]
    refine (hQshift.mul (formalClockLog_shifted r0)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he
      subst he
      simp only [add_zero]
      exact hinv iQ sQ hsQ hzQ
    · obtain ⟨h1', h2'⟩ := hinvc iQ sQ hsQ hzQ
      exact shift_sub_row_positive _ sQ h1' h2' j (hqs j hj)
  · show Hilbert16.OneRateLayers.ArrayPositive (X.innerPower G (-1) * formalClockLog D (G.clockExpression 0))
    simp only [AdditiveATerminalData.innerPower, h0]
    refine (hqshift.mul (formalClockLog_shifted r0)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he
      subst he
      simp only [add_zero]
      exact hinv iq sq hsq hzq
    · obtain ⟨h1', h2'⟩ := hinvc iq sq hsq hzq
      exact shift_sub_row_positive _ sq h1' h2' j (hqs' j hj)

private theorem terminalB_boundedGenerator_positive {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (X : AdditiveATerminalData a) (G : PrimitiveFlagMap (.additiveB S C) D)
    {r1 : Fin G.primaryCount} (h1 : G.clockExpression 1 = .primary r1) (g : Fin 2) :
    Hilbert16.OneRateLayers.ArrayPositive (X.boundedGenerator G g) := by
  have hd : (0 : ℝ) < X.denominator := Nat.cast_pos.2 X.denominator_pos
  set iQ := primaryLead (G.primary r1) with hiQ
  have hdQ : iQ ∉ Set.range F.freeNode :=
    (G.primary r1).primary_logs _ (primaryLead_spec (G.primary r1)).1.ne'
  obtain ⟨sQ, -, hsQ, hzQ⟩ := F.leading iQ hdQ
  have eP : ∀ (j : ℤ) (i : Fin m) (l : Fin m),
      (-((((j : ℤ) : ℝ) / X.denominator) • F.coefficient i)) l =
        -(j : ℝ) / X.denominator * F.coefficient i l :=
    fun j i l => by simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1c : 0 < (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) sQ := by
    rw [eP]
    push_cast
    exact mul_pos (by rw [neg_neg]; exact div_pos one_pos hd) hsQ
  have h2c : ∀ l, l < sQ →
      (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) l = 0 :=
    fun l hl => by rw [eP, hzQ l hl, mul_zero]
  have hQs : ∀ j, F.coefficient iQ j ≠ 0 → sQ ≤ j := fun j hj => by
    by_contra h
    push_neg at h
    exact hj (hzQ j h)
  have hQshift := formalClockPower_shifted (D := D) (primary := G.primary)
    ((((-1 : ℤ) : ℝ)) / X.denominator) r1
  fin_cases g
  · show Hilbert16.OneRateLayers.ArrayPositive (X.outerPower G (-1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine hQshift.positive ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact exponent_positive_of_leading _ sQ h1c h2c
  · show Hilbert16.OneRateLayers.ArrayPositive (X.outerPower G (-1) * formalClockLog D (G.clockExpression 1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine (hQshift.mul (formalClockLog_shifted r1)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he
      subst he
      simp only [add_zero]
      exact exponent_positive_of_leading _ sQ h1c h2c
    · exact shift_sub_row_positive _ sQ h1c h2c j (hQs j hj)

private theorem terminalB_large_summable {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {X : AdditiveATerminalData a} (hX : AdditiveBTerminalAdmissible X C)
    (G : PrimitiveFlagMap (.additiveB S C) D) {r : Fin G.primaryCount}
    (hr : G.clockExpression 0 = .primary r) (word : List (Fin a)) (sign : Bool) :
    ArraySummable fun p => Hilbert16.Retest.CoefficientArray.constantHom m _ (X.largeGerm G word sign p) *
      X.largeMonomial G p := by
  obtain ⟨r1, h1⟩ := terminalB_outer_primary G
  have hord := terminalB_lead_order G hr h1
  have hl0 := Classical.choose_spec (G.primary r).positive_leading
  change 0 < (G.primary r).coefficient (primaryLead (G.primary r)) ∧
    ∀ j, j < primaryLead (G.primary r) → (G.primary r).coefficient j = 0 at hl0
  have hl1 := Classical.choose_spec (G.primary r1).positive_leading
  change 0 < (G.primary r1).coefficient (primaryLead (G.primary r1)) ∧
    ∀ j, j < primaryLead (G.primary r1) → (G.primary r1).coefficient j = 0 at hl1
  have hq : ∀ α, ArrayLate (primaryLead (G.primary r1))
      (formalClockPower D α (G.clockExpression 0)) :=
    fun α => by rw [hr]; exact (formalClockPower_late α r).mono hord.le
  have hQ : ∀ α, ArrayLate (primaryLead (G.primary r1))
      (formalClockPower D α (G.clockExpression 1)) :=
    fun α => by rw [h1]; exact formalClockPower_late α r1
  have hlq : ArrayLate (primaryLead (G.primary r1))
      (formalClockLog D (G.clockExpression 0)) := by
    rw [hr]
    exact (formalClockLog_late r).mono hord.le
  have hlQ : ArrayLate (primaryLead (G.primary r1))
      (formalClockLog D (G.clockExpression 1)) := by
    rw [h1]
    exact formalClockLog_late r1
  have hgl : ∀ g, ArrayLate (primaryLead (G.primary r1)) (X.largeGenerator G g) := by
    intro g
    fin_cases g
    · exact (hq _).mul (hQ _)
    · exact hQ _
    · exact hq _
    · exact ((hq _).mul (hQ _)).mul (hlQ.sub hlq)
    · exact (hQ _).mul hlQ
    · exact (hQ _).mul hlq
    · exact (hq _).mul hlq
  have hz := formalCharge_support G h1
  rw [hr] at hz
  have h := arraySummable_charge_family (primaryLead (G.primary r1))
    ((G.primary r1).coefficient - (G.primary r).coefficient)
    (fun j hj => by simp [hl1.2 j hj, hl0.2 j (hj.trans hord)])
    (by simp [hl0.2 _ hord, hl1.1]) (formalCharge G) hz
    (fun π : ℤ × ℤ × ℕ × ℕ => X.innerPower G π.1 * X.outerPower G π.2.1 *
      formalClockLog D (G.clockExpression 0) ^ π.2.2.1 *
      formalClockLog D (G.clockExpression 1) ^ π.2.2.2)
    (fun π => (((hq _).mul (hQ _)).mul (hlq.pow _)).mul (hlQ.pow _))
    (X.largeGenerator G) (terminalB_largeGenerator_positive X G hr h1)
    hgl (X.largeGerm G word sign)
    (fun N => (hX.large_prefactors word sign N).subset fun π ⟨κ, hκ⟩ => ⟨κ, fun h0 => hκ (by
      simp only [AdditiveATerminalData.largeGerm, h0, Pi.zero_apply]
      exact ordinaryGermAt_zero)⟩)
  have e : (fun p => Hilbert16.Retest.CoefficientArray.constantHom m _ (X.largeGerm G word sign p) *
      X.largeMonomial G p) = fun p => Hilbert16.Retest.CoefficientArray.constantHom m _
      (X.largeGerm G word sign p) *
      (formalCharge G ^ p.1 * (X.innerPower G p.2.1.1 * X.outerPower G p.2.1.2.1 *
        formalClockLog D (G.clockExpression 0) ^ p.2.1.2.2.1 *
        formalClockLog D (G.clockExpression 1) ^ p.2.1.2.2.2) *
        ∏ g, X.largeGenerator G g ^ p.2.2 g) := by
    funext p
    simp only [AdditiveATerminalData.largeMonomial]
    ring
  rw [e]
  exact h

private theorem terminalB_bounded_summable {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {X : AdditiveATerminalData a} (hX : AdditiveBTerminalAdmissible X C)
    (G : PrimitiveFlagMap (.additiveB S C) D)
    {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hv : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) :
    ArraySummable fun p => Hilbert16.Retest.CoefficientArray.constantHom m _ (X.boundedGerm G v word sign p) *
      X.boundedMonomial G p := by
  obtain ⟨r1, h1⟩ := terminalB_outer_primary G
  have hl1 := Classical.choose_spec (G.primary r1).positive_leading
  change 0 < (G.primary r1).coefficient (primaryLead (G.primary r1)) ∧
    ∀ j, j < primaryLead (G.primary r1) → (G.primary r1).coefficient j = 0 at hl1
  have hQ : ∀ α, ArrayLate (primaryLead (G.primary r1))
      (formalClockPower D α (G.clockExpression 1)) :=
    fun α => by rw [h1]; exact formalClockPower_late α r1
  have hlQ : ArrayLate (primaryLead (G.primary r1))
      (formalClockLog D (G.clockExpression 1)) := by
    rw [h1]
    exact formalClockLog_late r1
  have hgl : ∀ g, ArrayLate (primaryLead (G.primary r1)) (X.boundedGenerator G g) := by
    intro g
    fin_cases g
    · exact hQ _
    · exact (hQ _).mul hlQ
  have hz := formalCharge_support G h1
  rw [hv, sub_zero] at hz
  have h := arraySummable_charge_family (primaryLead (G.primary r1))
    (G.primary r1).coefficient (fun j hj => hl1.2 j hj) hl1.1 (formalCharge G) hz
    (fun π : ℤ × ℕ => X.outerPower G π.1 *
      formalClockLog D (G.clockExpression 1) ^ π.2)
    (fun π => (hQ _).mul (hlQ.pow _)) (X.boundedGenerator G)
    (terminalB_boundedGenerator_positive X G h1) hgl (X.boundedGerm G v word sign)
    (fun N => (hX.bounded_prefactors word sign N).subset fun π ⟨κ, hκ⟩ => ⟨κ, fun h0 => hκ (by
      simp only [AdditiveATerminalData.boundedGerm, h0, Pi.zero_apply]
      exact ordinaryGermAt_zero)⟩)
  have e : (fun p => Hilbert16.Retest.CoefficientArray.constantHom m _ (X.boundedGerm G v word sign p) *
      X.boundedMonomial G p) = fun p => Hilbert16.Retest.CoefficientArray.constantHom m _
      (X.boundedGerm G v word sign p) *
      (formalCharge G ^ p.1 * (X.outerPower G p.2.1.1 *
        formalClockLog D (G.clockExpression 1) ^ p.2.1.2) *
        ∏ g, X.boundedGenerator G g ^ p.2.2 g) := by
    funext p
    simp only [AdditiveATerminalData.boundedMonomial]
    ring
  rw [e]
  exact h
/-- Admissible terminal data of a residual certificate are regular on every admitted flag
substitution. Source: `06-additive.tex:1173–1252,1713–1748`. -/
theorem additiveB_terminal_regular {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {X : AdditiveATerminalData a} (hX : AdditiveBTerminalAdmissible X C)
    (G : PrimitiveFlagMap (.additiveB S C) D) (word : List (Fin a)) :
    AdditiveATerminalRegular X G word where
  unit_summable := fun _ r _ => primaryUnitPart_summable (G.primary r)
  inner_positive := fun _ hv =>
    lt_of_lt_of_le (zero_lt_one.trans C.threshold_large) (terminalB_innerClock_limit G hv)
  large_summable := fun _ hr sign => terminalB_large_summable hX G hr word sign
  bounded_summable := fun _ hv sign => terminalB_bounded_summable hX G hv word sign
  large_analytic := fun _ _ sign p => (terminalB_analytic hX G word sign).1 p
  bounded_analytic := fun _ hv sign p => (terminalB_analytic hX G word sign).2 hv p

end Hilbert16.AdditiveB
