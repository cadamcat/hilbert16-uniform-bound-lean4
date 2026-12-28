import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleSlope
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A function whose derivative is nonnegative after a point `c0` is nondecreasing after `c0`. -/
private theorem collar_mono_of_hasDeriv {F g : ℝ → ℝ} {c0 a b : ℝ}
    (hd : ∀ s, c0 < s → HasDerivAt F (g s) s) (hg : ∀ s, c0 < s → 0 ≤ g s)
    (ha : c0 < a) (hab : a ≤ b) : F a ≤ F b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope F g h
      (fun x hx => (hd x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (lt_trans ha hx.1))
    have hg0 : 0 ≤ g ξ := hg ξ (lt_trans ha hξ.1)
    have hba : 0 < b - a := sub_pos.mpr h
    have hne : b - a ≠ 0 := ne_of_gt hba
    have h1 : F b - F a = g ξ * (b - a) := by
      rw [hξe, div_mul_cancel₀ _ hne]
    have h2 := mul_nonneg hg0 hba.le
    linarith

/-- A lower bound on the derivative gives a lower bound on the change of a differentiable function. -/
private theorem collar_lower_mvt {F : ℝ → ℝ} (hF : Differentiable ℝ F) {c0 m u t : ℝ}
    (hm : ∀ s, c0 < s → m ≤ deriv F s) (hu : c0 < u) (ht : c0 < t) :
    m * |t - u| ≤ |F t - F u| := by
  have key : ∀ a b : ℝ, c0 < a → a < b → m * (b - a) ≤ |F b - F a| := by
    intro a b ha hab
    obtain ⟨ξ, hξ, hξe⟩ := exists_deriv_eq_slope F hab hF.continuous.continuousOn
      hF.differentiableOn
    have hξ0 : c0 < ξ := lt_trans ha hξ.1
    have hba : 0 < b - a := sub_pos.mpr hab
    have h1 : F b - F a = deriv F ξ * (b - a) := by
      rw [hξe, div_mul_cancel₀ _ (ne_of_gt hba)]
    have h2 : m ≤ |deriv F ξ| := le_trans (hm ξ hξ0) (le_abs_self _)
    rw [h1, abs_mul, abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right h2 hba.le
  rcases lt_trichotomy u t with h | h | h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact key u t hu h
  · subst h
    simp
  · rw [abs_sub_comm t u, abs_sub_comm (F t) (F u), abs_of_pos (sub_pos.mpr h)]
    exact key t u ht h

/-- An upper bound on the derivative over a segment bounds the change over that segment. -/
private theorem collar_upper_mvt {f : ℝ → ℝ} {u t V : ℝ}
    (hd : ∀ s ∈ uIcc u t, DifferentiableAt ℝ f s) (hV : ∀ s ∈ uIcc u t, |deriv f s| ≤ V) :
    |f t - f u| ≤ V * |t - u| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f)
    (s := uIcc u t) (fun s hs => (hd s hs).hasDerivAt.hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hV s hs) (convex_uIcc u t)
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using this

/-- The rate comparisons of a chart threshold are nondecreasing after the common start. -/
private theorem collar_chart_mono {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) {c0 : ℝ}
    (hdiff : ∀ i, Differentiable ℝ (P.referenceLog i))
    (hpos : ∀ i s, c0 < s → 0 < P.rate i s)
    (hord : ∀ i l : Fin m, i < l → ∀ s, c0 < s → P.rate l s < P.rate i s)
    {e : RateExpression m × ℝ} (he : ChartComparison e) {a b : ℝ} (ha : c0 < a) (hab : a ≤ b) :
    e.1.eval P a ≤ e.1.eval P b := by
  rcases he with ⟨k, hk⟩ | ⟨i, l, hil, hk⟩
  · rw [hk]
    simp only [RateExpression.eval]
    exact collar_mono_of_hasDeriv (g := P.rate k) (fun s _ => (hdiff k s).hasDerivAt)
      (fun s hs => (hpos k s hs).le) ha hab
  · rw [hk]
    simp only [RateExpression.eval]
    refine collar_mono_of_hasDeriv (g := fun s => P.rate i s + -1 * P.rate l s)
      (fun s _ => ((hdiff i s).hasDerivAt).add (((hdiff l s).hasDerivAt).const_mul (-1)))
      (fun s hs => ?_) ha hab
    have := hord i l hil s hs
    linarith

/-- If the derivative of `f` is at most `M f^(Q+1)`, the reciprocal power `(f^(Q+1))⁻¹`
drops by at most `(Q+1) M` per unit of the variable. -/
private theorem collar_inv_pow_lower {f r : ℝ → ℝ} {c0 u s M : ℝ} {Q : ℕ} (hM : 0 ≤ M)
    (hd : ∀ x, HasDerivAt f (r x) x) (hf1 : ∀ x, c0 < x → 1 ≤ f x)
    (hr : ∀ x, c0 < x → r x ≤ M * f x ^ (Q + 1)) (hu : c0 < u) (hus : u ≤ s) :
    (f u ^ (Q + 1))⁻¹ - ((Q + 1 : ℕ) : ℝ) * M * (s - u) ≤ (f s ^ (Q + 1))⁻¹ := by
  have hG : ∀ x, c0 < x → HasDerivAt
      (fun y => (f y ^ (Q + 1))⁻¹ + ((Q + 1 : ℕ) : ℝ) * M * y)
      (-(((Q + 1 : ℕ) : ℝ) * f x ^ (Q + 1 - 1) * r x) / (f x ^ (Q + 1)) ^ 2
        + ((Q + 1 : ℕ) : ℝ) * M) x := by
    intro x hx
    have hpos : f x ^ (Q + 1) ≠ 0 := pow_ne_zero _ (by linarith [hf1 x hx])
    have hinv := ((hd x).pow (Q + 1)).inv hpos
    have hlin : HasDerivAt (fun y : ℝ => ((Q + 1 : ℕ) : ℝ) * M * y)
        (((Q + 1 : ℕ) : ℝ) * M) x := by
      simpa using (hasDerivAt_id x).const_mul (((Q + 1 : ℕ) : ℝ) * M)
    exact hinv.add hlin
  have hnn : ∀ x, c0 < x → 0 ≤ -(((Q + 1 : ℕ) : ℝ) * f x ^ (Q + 1 - 1) * r x) /
      (f x ^ (Q + 1)) ^ 2 + ((Q + 1 : ℕ) : ℝ) * M := by
    intro x hx
    have h1 := hf1 x hx
    have hp : 0 < f x := by linarith
    have hr' := hr x hx
    have hkey : ((Q + 1 : ℕ) : ℝ) * f x ^ (Q + 1 - 1) * r x
        ≤ ((Q + 1 : ℕ) : ℝ) * M * (f x ^ (Q + 1)) ^ 2 := by
      have e1 : f x ^ (Q + 1 - 1) = f x ^ Q := by simp
      rw [e1]
      calc ((Q + 1 : ℕ) : ℝ) * f x ^ Q * r x
          ≤ ((Q + 1 : ℕ) : ℝ) * f x ^ Q * (M * f x ^ (Q + 1)) :=
            mul_le_mul_of_nonneg_left hr' (by positivity)
        _ = ((Q + 1 : ℕ) : ℝ) * M * (f x ^ Q * f x ^ (Q + 1)) := by ring
        _ ≤ ((Q + 1 : ℕ) : ℝ) * M * (f x ^ (Q + 1)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hM)
            rw [sq]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (Nat.le_succ Q))
              (by positivity)
    have hB : 0 < (f x ^ (Q + 1)) ^ 2 := by positivity
    have hdiv : ((Q + 1 : ℕ) : ℝ) * f x ^ (Q + 1 - 1) * r x / (f x ^ (Q + 1)) ^ 2
        ≤ ((Q + 1 : ℕ) : ℝ) * M := by
      rw [div_le_iff₀ hB]
      linarith [hkey]
    rw [neg_div]
    linarith
  have hmono := collar_mono_of_hasDeriv
    (F := fun y => (f y ^ (Q + 1))⁻¹ + ((Q + 1 : ℕ) : ℝ) * M * y) (c0 := c0)
    (fun x hx => hG x hx) hnn hu hus
  have e : ((Q + 1 : ℕ) : ℝ) * M * (s - u)
      = ((Q + 1 : ℕ) : ℝ) * M * s - ((Q + 1 : ℕ) : ℝ) * M * u := by ring
  rw [e]
  linarith

/-- A polynomial times `e^{-D}` becomes eventually at most any positive bound. -/
private theorem collar_eventually_small (K ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ D in atTop, K * (D ^ n * Real.exp (-D)) ≤ ε := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

/-- On an active exceptional entering collar every real sweep changes by less than any prescribed amount over the entering window after the common start of the rooms, beyond common thresholds and with one choice for the finite list. Source: `08-mixed.tex:636–644,1529–1534`; `02-flags.tex:901–916`. -/
theorem smallPreChart_pole_collar {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 0 < j →
        j ≤ g.ratioNode →
          ∀ (W : PacketRequest m n k b),
            2 + fastExtraWeight g ≤ W.minimumSideWeight →
              ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (floor : ℝ) (eta : ℝ),
                0 < eta →
                  ∃ (H : RateThreshold m),
                    (∀ e ∈ H.comparisons, ChartComparison e) ∧
                      ∀ (T : PacketTest F n b W),
                        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                          -floor ≤ T.path.anchor →
                          (∀ sign (i : Fin m), 0 < i.val →
                            T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
                          ∀ (i : Fin (smallPoleLattices S ν).count) (u u' : ℝ),
                            T.geometry.commonStart < u →
                              T.geometry.commonStart < u' →
                                H.Ready T.path u →
                                  H.Ready T.path u' →
                                    T.path.scale j u /
                                          (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) <
                                        T.path.enteringExceptional j →
                                      |T.path.referenceLog
                                                ⟨j.val - 1,
                                                  lt_of_le_of_lt (Nat.sub_le j.val (1)) j.isLt⟩
                                                u' -
                                              T.path.referenceLog
                                                ⟨j.val - 1,
                                                  lt_of_le_of_lt (Nat.sub_le j.val (1)) j.isLt⟩
                                                u| ≤
                                          W.collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
                                        |(smallPoleLattices S ν).multiple i *
                                                ((fastPoleRatio g (fastExtension D)).value
                                                    ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                                                      (T.input (Complex.ofReal u')))).re -
                                              (smallPoleLattices S ν).multiple i *
                                                ((fastPoleRatio g (fastExtension D)).value
                                                    ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                                                      (T.input (Complex.ofReal u)))).re| ≤
                                          eta := by
  intro ν hν j hj0 hjr W hW M pw εm floor eta heta
  obtain ⟨Cd, hCd, Hs, hHs, hslope⟩ :=
    smallPreChart_pole_slope g G I κ ν hν j hj0 hjr W hW M pw εm
  have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hj0)
  -- constants: a threshold for the owning logarithm and the growth of the entering constant
  obtain ⟨F₀, hF₀1, hF₀⟩ : ∃ F₀ : ℝ, 1 ≤ F₀ ∧ ∀ y : ℝ, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2) := by
    have ht : Tendsto (fun y : ℝ => Real.exp (y / 2) / (y / 2) ^ 7) atTop atTop :=
      (Real.tendsto_exp_div_pow_atTop 7).comp (tendsto_id.atTop_div_const (by norm_num))
    obtain ⟨F, hF⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 128)
    refine ⟨max F 1, le_max_right _ _, fun y hy => ?_⟩
    have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
    have h1 := hF y (le_trans (le_max_left _ _) hy)
    have h2 : 0 < (y / 2) ^ 7 := pow_pos (by linarith) 7
    rw [le_div_iff₀ h2] at h1
    calc y ^ 7 = 128 * (y / 2) ^ 7 := by ring
      _ ≤ Real.exp (y / 2) := h1
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 4 * ((pw + 1 : ℕ) : ℝ) * M ^ 2 * W.collarWindowConstant *
      Real.exp floor * 2 ^ (pw + 1) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 2 * Cd * M ^ 2 * W.collarWindowConstant *
      Real.exp floor * 4 ^ (pw + 1) := ⟨_, rfl⟩
  have hEv : ∀ᶠ E in atTop, max 3 (M + 1) ≤ E ∧
      K1 * (E ^ (pw + 1 + 1) * Real.exp (-E)) ≤ 1 ∧
      K2 * (E ^ (pw + 1 + 5) * Real.exp (-E)) ≤ eta :=
    (eventually_ge_atTop _).and ((collar_eventually_small K1 1 one_pos _).and
      (collar_eventually_small K2 eta heta _))
  obtain ⟨L, hL⟩ := eventually_atTop.1 hEv
  obtain ⟨T0, hT0⟩ := eventually_atTop.1
    ((Real.tendsto_exp_div_pow_atTop 7).eventually_ge_atTop L)
  -- the threshold: the slope threshold of the sweep, and the owning logarithm
  obtain ⟨H, hHdef⟩ : ∃ H : RateThreshold m,
      H.comparisons = Hs.comparisons ++ [(RateExpression.logarithm j, max T0 F₀)] :=
    ⟨⟨_⟩, rfl⟩
  have hHmem : ∀ e, e ∈ H.comparisons ↔
      (e ∈ Hs.comparisons ∨ e = (RateExpression.logarithm j, max T0 F₀)) := by
    intro e
    rw [hHdef, List.mem_append, List.mem_singleton]
  have hHc : ∀ e ∈ H.comparisons, ChartComparison e := by
    intro e he
    rcases (hHmem e).1 he with h | h
    · exact hHs e h
    · subst h
      exact Or.inl ⟨j, rfl⟩
  refine ⟨H, hHc, ?_⟩
  intro T hT _hanc hstart i u u' hu hu' hRu hRu' hact hwin
  have hT' := hT
  unfold ChartControlledTest at hT'
  obtain ⟨-, -, -, -, -, -, -, hcM, -, hQ, -, -, -⟩ := hT'
  have hcpos : 0 < T.geometry.constant := T.geometry.constant_positive
  have hM0 : 0 ≤ M := le_trans hcpos.le hcM
  have hC0 : 0 ≤ W.collarWindowConstant := W.collarWindowConstant_positive.le
  have hcst : ∀ s, T.geometry.commonStart < s → ∀ (sign : Bool) (l : Fin m),
      (T.geometry.room sign l).start < s := by
    intro s hs sign l
    rw [T.geometry.common_start sign l]
    exact hs
  have hdiff : ∀ l, Differentiable ℝ (T.path.referenceLog l) := fun l =>
    (T.path.referenceLog_smooth l).differentiable (by simp)
  have hf1 : ∀ s, T.geometry.commonStart < s → 1 < T.path.referenceLog j s := fun s hs =>
    T.geometry.reference_positive true j j s (hcst s hs true j)
  have hrpos : ∀ l s, T.geometry.commonStart < s → 0 < T.path.rate l s := fun l s hs =>
    T.geometry.rates_positive true l s (hcst s hs true l)
  have hord : ∀ l l' : Fin m, l < l' → ∀ s, T.geometry.commonStart < s →
      T.path.rate l' s < T.path.rate l s := fun l l' hll s hs =>
    T.geometry.real_rate_order true j l l' s (hcst s hs true j) hll
  have hseg : ∀ s, s ∈ uIcc u u' → T.geometry.commonStart < s := by
    intro s hs
    rcases Set.mem_uIcc.1 hs with h | h
    · exact lt_of_lt_of_le hu h.1
    · exact lt_of_lt_of_le hu' h.1
  have hmonoRe : ∀ e ∈ H.comparisons, ∀ a b : ℝ, T.geometry.commonStart < a → a ≤ b →
      e.1.eval T.path a ≤ e.1.eval T.path b := fun e he a b ha hab =>
    collar_chart_mono T.path hdiff hrpos hord (hHc e he) ha hab
  have hReadySeg : ∀ s, s ∈ uIcc u u' → ∀ e ∈ H.comparisons, e.2 ≤ e.1.eval T.path s := by
    intro s hs e he
    rcases le_total u u' with huu | huu
    · rw [uIcc_of_le huu] at hs
      exact (hRu e he).trans (hmonoRe e he u s hu hs.1)
    · rw [uIcc_of_ge huu] at hs
      exact (hRu' e he).trans (hmonoRe e he u' s hu' hs.1)
  have hReadyS : ∀ s, s ∈ uIcc u u' → Hs.Ready T.path s := fun s hs e he =>
    hReadySeg s hs e ((hHmem e).2 (Or.inl he))
  set x : ℝ → ℝ := fun v : ℝ => (smallPoleLattices S ν).multiple i *
      ((fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
          (T.input (Complex.ofReal v)))).re with hxdef
  have hslopeS : ∀ s, s ∈ uIcc u u' → DifferentiableAt ℝ x s ∧
      |deriv x s| ≤ Cd * T.path.scale j s * T.path.rate j s := fun s hs =>
    hslope T hT i s (hseg s hs) (hReadyS s hs)
  set E := T.path.enteringExceptional j with hEdef
  -- the owning logarithm is large at `u`, which forces the entering constant to be large
  have hmemJ : (RateExpression.logarithm j, max T0 F₀) ∈ H.comparisons :=
    (hHmem _).2 (Or.inr rfl)
  have hJu : max T0 F₀ ≤ T.path.referenceLog j u := by
    have h := hRu _ hmemJ
    simp only [RateExpression.eval] at h
    exact h
  have hfuF : F₀ ≤ T.path.referenceLog j u := le_trans (le_max_right _ _) hJu
  have hfu1 : 1 < T.path.referenceLog j u := hf1 u hu
  have hpowpos : 0 < (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpow7 : (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) ≤
      T.path.referenceLog j u ^ 7 := by
    have h := Real.rpow_le_rpow_of_exponent_le hfu1.le
      (show T.geometry.sidePower + 3 ≤ (7 : ℝ) by linarith [T.geometry.sidePower_upper])
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hactE : Real.exp (T.path.referenceLog j u) <
      E * (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) := by
    have h := (div_lt_iff₀ hpowpos).1 hact
    simpa only [FreePath.scale] using h
  have hL7 : L ≤ Real.exp (T.path.referenceLog j u) / T.path.referenceLog j u ^ 7 :=
    hT0 _ (le_trans (le_max_left _ _) hJu)
  have hLE : L < E := by
    have h1 : Real.exp (T.path.referenceLog j u) / T.path.referenceLog j u ^ 7 ≤
        Real.exp (T.path.referenceLog j u) /
          (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hpowpos hpow7
    have h2 : Real.exp (T.path.referenceLog j u) /
        (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) < E := by
      simpa only [FreePath.scale] using hact
    linarith
  obtain ⟨hE3, hK1le, hK2le⟩ := hL E hLE.le
  have hE3' : 3 ≤ E := le_trans (le_max_left _ _) hE3
  have hEM : M + 1 ≤ E := le_trans (le_max_right _ _) hE3
  have hE0 : 0 < E := by linarith
  have hE1 : 1 < E := by linarith
  have hlogE : 0 < Real.log E := Real.log_pos hE1
  have hlogEE : Real.log E ≤ E := by linarith [Real.log_le_sub_one_of_pos hE0]
  have hlog2E : Real.log (2 + E) ≤ 2 * E := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + E by linarith)
    linarith
  have hfu2 : T.path.referenceLog j u < 2 * Real.log E := by
    have hhalf : Real.exp (T.path.referenceLog j u / 2) < E := by
      have h1 : Real.exp (T.path.referenceLog j u) <
          E * Real.exp (T.path.referenceLog j u / 2) := by
        calc Real.exp (T.path.referenceLog j u)
            < E * (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) := hactE
          _ ≤ E * T.path.referenceLog j u ^ 7 := mul_le_mul_of_nonneg_left hpow7 hE0.le
          _ ≤ E * Real.exp (T.path.referenceLog j u / 2) :=
            mul_le_mul_of_nonneg_left (hF₀ _ hfuF) hE0.le
      have hsplit : Real.exp (T.path.referenceLog j u) =
          Real.exp (T.path.referenceLog j u / 2) * Real.exp (T.path.referenceLog j u / 2) := by
        rw [← Real.exp_add]
        ring_nf
      have hq : 0 < Real.exp (T.path.referenceLog j u / 2) := Real.exp_pos _
      rw [hsplit] at h1
      exact lt_of_mul_lt_mul_right h1 hq.le
    have := (Real.lt_log_iff_exp_lt hE0).2 hhalf
    linarith
  -- the rate of the owning logarithm is polynomial in its value
  have hrate : ∀ s, T.geometry.commonStart < s →
      T.path.rate j s ≤ M * T.path.referenceLog j s ^ (pw + 1) := by
    intro s hs
    have hb := T.geometry.real_rate_bounds true j j s (hcst s hs true j)
    have hf := hf1 s hs
    have hf0 : 0 < T.path.referenceLog j s := by linarith
    have hlog0 : 0 ≤ 1 + Real.log (T.path.referenceLog j s) := by
      linarith [Real.log_nonneg hf.le]
    have hlog1 : 1 + Real.log (T.path.referenceLog j s) ≤ T.path.referenceLog j s := by
      linarith [Real.log_le_sub_one_of_pos hf0]
    have hpowle : (1 + Real.log (T.path.referenceLog j s)) ^ T.geometry.polylogPower ≤
        T.path.referenceLog j s ^ pw :=
      le_trans (pow_le_pow_left₀ hlog0 hlog1 _) (pow_le_pow_right₀ hf.le hQ)
    have hca : T.geometry.constant * T.path.referenceLog j s ≤
        M * T.path.referenceLog j s := mul_le_mul_of_nonneg_right hcM hf0.le
    calc T.path.rate j s ≤ T.geometry.constant * T.path.referenceLog j s *
          (1 + Real.log (T.path.referenceLog j s)) ^ T.geometry.polylogPower := hb.2
      _ ≤ M * T.path.referenceLog j s * T.path.referenceLog j s ^ pw :=
          mul_le_mul hca hpowle (pow_nonneg hlog0 _) (mul_nonneg hM0 hf0.le)
      _ = M * T.path.referenceLog j s ^ (pw + 1) := by ring
  -- the window: the entering logarithm moves fast, so the window is short
  have hcltE : T.geometry.constant < E := lt_of_le_of_lt hcM (by linarith)
  have hspeed : ∀ s, T.geometry.commonStart < s →
      Real.exp E * Real.exp (-floor) / T.geometry.constant ≤
        deriv (T.path.referenceLog ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) s := by
    intro s hs
    have h1 := T.geometry.exceptional_large_speed true j hjpos s (hcst s hs true j) hcltE
    have hanc' : -floor < s - T.path.anchor := by
      have h := hstart true j hjpos
      rw [T.geometry.common_start true j] at h
      linarith
    have h2 : Real.exp (-floor) ≤ Real.exp (s - T.path.anchor) := Real.exp_le_exp.2 hanc'.le
    have h3 : Real.exp E * Real.exp (-floor) / T.geometry.constant ≤
        Real.exp E * Real.exp (s - T.path.anchor) / T.geometry.constant :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hcpos.le
    exact h3.trans h1
  have hm_pos : 0 < Real.exp E * Real.exp (-floor) / T.geometry.constant :=
    div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hcpos
  have hwin' : (Real.exp E * Real.exp (-floor) / T.geometry.constant) * |u' - u| ≤
      W.collarWindowConstant * Real.log (2 + E) :=
    (collar_lower_mvt (F := T.path.referenceLog
      ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩)
      (hdiff _) hspeed hu hu').trans hwin
  have hk0 : 0 ≤ Real.exp floor * Real.exp (-E) :=
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hW0 : 0 ≤ W.collarWindowConstant * Real.log (2 + E) :=
    mul_nonneg hC0 (Real.log_nonneg (by linarith))
  have hδ : |u' - u| ≤ W.collarWindowConstant * Real.log (2 + E) *
      (M * (Real.exp floor * Real.exp (-E))) := by
    have hmk : Real.exp E * Real.exp (-floor) / T.geometry.constant *
        (Real.exp floor * Real.exp (-E)) * T.geometry.constant = 1 := by
      have e1 : Real.exp E * Real.exp (-E) = 1 := by rw [← Real.exp_add]; simp
      have e2 : Real.exp (-floor) * Real.exp floor = 1 := by rw [← Real.exp_add]; simp
      have hcc : T.geometry.constant ≠ 0 := hcpos.ne'
      calc Real.exp E * Real.exp (-floor) / T.geometry.constant *
            (Real.exp floor * Real.exp (-E)) * T.geometry.constant
          = (Real.exp E * Real.exp (-floor) / T.geometry.constant * T.geometry.constant) *
            (Real.exp floor * Real.exp (-E)) := by ring
        _ = (Real.exp E * Real.exp (-E)) * (Real.exp (-floor) * Real.exp floor) := by
            rw [div_mul_cancel₀ _ hcc]; ring
        _ = 1 := by rw [e1, e2, one_mul]
    calc |u' - u|
        = (Real.exp E * Real.exp (-floor) / T.geometry.constant *
            (Real.exp floor * Real.exp (-E)) * T.geometry.constant) * |u' - u| := by
          rw [hmk, one_mul]
      _ = (Real.exp E * Real.exp (-floor) / T.geometry.constant * |u' - u|) *
            ((Real.exp floor * Real.exp (-E)) * T.geometry.constant) := by ring
      _ ≤ (W.collarWindowConstant * Real.log (2 + E)) *
            ((Real.exp floor * Real.exp (-E)) * T.geometry.constant) :=
          mul_le_mul_of_nonneg_right hwin' (mul_nonneg hk0 hcpos.le)
      _ ≤ (W.collarWindowConstant * Real.log (2 + E)) *
            (M * (Real.exp floor * Real.exp (-E))) := by
          refine mul_le_mul_of_nonneg_left ?_ hW0
          rw [mul_comm M]
          exact mul_le_mul_of_nonneg_left hcM hk0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = W.collarWindowConstant * Real.log (2 + E) *
      (M * (Real.exp floor * Real.exp (-E))) := ⟨_, rfl⟩
  have hδ' : |u' - u| ≤ δ := by rw [hδdef]; exact hδ
  have hδle : δ ≤ W.collarWindowConstant * (2 * E) * (M * (Real.exp floor * Real.exp (-E))) := by
    rw [hδdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2E hC0) (mul_nonneg hM0 hk0)
  have hA0 : 0 < (2 * Real.log E) ^ (pw + 1) := pow_pos (by linarith) _
  have hAle : (2 * Real.log E) ^ (pw + 1) ≤ (2 * E) ^ (pw + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  -- the bootstrap condition on the window: the window is short against `(2 log E)^(pw+1)`
  have hboot : 2 * ((pw + 1 : ℕ) : ℝ) * M * δ * (2 * Real.log E) ^ (pw + 1) ≤ 1 := by
    have hY0 : 0 ≤ 2 * ((pw + 1 : ℕ) : ℝ) * M :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hM0
    calc 2 * ((pw + 1 : ℕ) : ℝ) * M * δ * (2 * Real.log E) ^ (pw + 1)
        ≤ 2 * ((pw + 1 : ℕ) : ℝ) * M *
            (W.collarWindowConstant * (2 * E) * (M * (Real.exp floor * Real.exp (-E)))) *
            (2 * E) ^ (pw + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hδle hY0) hAle hA0.le
            (mul_nonneg hY0 (mul_nonneg (mul_nonneg hC0 (by linarith)) (mul_nonneg hM0 hk0)))
      _ = K1 * (E ^ (pw + 1 + 1) * Real.exp (-E)) := by rw [hK1]; ring
      _ ≤ 1 := hK1le
  -- the owning logarithm stays at most four times `log E` on the window
  have hfseg : ∀ s, s ∈ uIcc u u' → T.path.referenceLog j s ≤ 4 * Real.log E := by
    intro s hs
    have hs0 := hseg s hs
    rcases le_total s u with hsu | hus
    · have h1 := collar_mono_of_hasDeriv (F := T.path.referenceLog j) (g := T.path.rate j)
        (fun x _ => (hdiff j x).hasDerivAt) (fun x hx => (hrpos j x hx).le) hs0 hsu
      linarith
    · have hsu' : s - u ≤ δ := by
        have h1 := abs_sub_left_of_mem_uIcc hs
        have h2 : s - u ≤ |s - u| := le_abs_self _
        linarith
      have hbnd := collar_inv_pow_lower (f := T.path.referenceLog j) (r := T.path.rate j)
        (c0 := T.geometry.commonStart) (u := u) (s := s) (M := M) (Q := pw) hM0
        (fun x => (hdiff j x).hasDerivAt) (fun x hx => (hf1 x hx).le)
        (fun x hx => hrate x hx) hu hus
      have hfu_pow : T.path.referenceLog j u ^ (pw + 1) ≤ (2 * Real.log E) ^ (pw + 1) :=
        pow_le_pow_left₀ (by linarith) hfu2.le _
      have hinvu : ((2 * Real.log E) ^ (pw + 1))⁻¹ ≤ (T.path.referenceLog j u ^ (pw + 1))⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) hfu_pow
      have hT1 : ((pw + 1 : ℕ) : ℝ) * M * (s - u) * (2 * (2 * Real.log E) ^ (pw + 1)) ≤ 1 := by
        have hR0 : 0 ≤ ((pw + 1 : ℕ) : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM0
        have hsδ : ((pw + 1 : ℕ) : ℝ) * M * (s - u) ≤ ((pw + 1 : ℕ) : ℝ) * M * δ :=
          mul_le_mul_of_nonneg_left hsu' hR0
        calc ((pw + 1 : ℕ) : ℝ) * M * (s - u) * (2 * (2 * Real.log E) ^ (pw + 1))
            ≤ ((pw + 1 : ℕ) : ℝ) * M * δ * (2 * (2 * Real.log E) ^ (pw + 1)) :=
              mul_le_mul_of_nonneg_right hsδ (mul_nonneg (by norm_num) hA0.le)
          _ = 2 * ((pw + 1 : ℕ) : ℝ) * M * δ * (2 * Real.log E) ^ (pw + 1) := by ring
          _ ≤ 1 := hboot
      have hT1' : ((pw + 1 : ℕ) : ℝ) * M * (s - u) ≤ (2 * (2 * Real.log E) ^ (pw + 1))⁻¹ := by
        rw [← one_div, le_div_iff₀ (mul_pos two_pos hA0)]
        linarith [hT1]
      have hid : ((2 * Real.log E) ^ (pw + 1))⁻¹ - (2 * (2 * Real.log E) ^ (pw + 1))⁻¹ =
          (2 * (2 * Real.log E) ^ (pw + 1))⁻¹ := by
        rw [mul_inv]
        ring
      have hfinv : (2 * (2 * Real.log E) ^ (pw + 1))⁻¹ ≤ (T.path.referenceLog j s ^ (pw + 1))⁻¹ := by
        linarith [hbnd, hinvu, hT1', hid]
      have hfspos : 0 < T.path.referenceLog j s ^ (pw + 1) :=
        pow_pos (by linarith [hf1 s hs0]) _
      have hfs : T.path.referenceLog j s ^ (pw + 1) ≤ 2 * (2 * Real.log E) ^ (pw + 1) :=
        (inv_le_inv₀ (mul_pos two_pos hA0) hfspos).1 hfinv
      by_contra hcon
      rw [not_le] at hcon
      have h4 : (4 * Real.log E) ^ (pw + 1) < T.path.referenceLog j s ^ (pw + 1) :=
        pow_lt_pow_left₀ hcon (by linarith) (Nat.succ_ne_zero pw)
      have h2pow : (2 : ℝ) ≤ 2 ^ (pw + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (pw + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le pw))
      have heq4 : (4 * Real.log E) ^ (pw + 1) = 2 ^ (pw + 1) * (2 * Real.log E) ^ (pw + 1) := by
        rw [← mul_pow]
        congr 1
        ring
      have h2A : 2 * (2 * Real.log E) ^ (pw + 1) ≤ 2 ^ (pw + 1) * (2 * Real.log E) ^ (pw + 1) :=
        mul_le_mul_of_nonneg_right h2pow hA0.le
      linarith
  -- the sweep speed on the window and the mean value estimate
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = Cd * E ^ 4 * (M * (4 * E) ^ (pw + 1)) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hVdef]
    exact mul_nonneg (mul_nonneg hCd (pow_nonneg hE0.le _))
      (mul_nonneg hM0 (pow_nonneg (by linarith) _))
  have hVb : ∀ s, s ∈ uIcc u u' → |deriv x s| ≤ V := by
    intro s hs
    have hs0 := hseg s hs
    have hexp4 : Real.exp (T.path.referenceLog j s) ≤ E ^ 4 := by
      calc Real.exp (T.path.referenceLog j s) ≤ Real.exp (4 * Real.log E) :=
            Real.exp_le_exp.2 (hfseg s hs)
        _ = E ^ 4 := by
          rw [show 4 * Real.log E = ((4 : ℕ) : ℝ) * Real.log E by norm_num,
            Real.exp_nat_mul, Real.exp_log hE0]
    have hrate4 : T.path.rate j s ≤ M * (4 * E) ^ (pw + 1) := by
      have h1 := hrate s hs0
      have hf0 : 0 ≤ T.path.referenceLog j s := by linarith [hf1 s hs0]
      have h2 : T.path.referenceLog j s ^ (pw + 1) ≤ (4 * E) ^ (pw + 1) :=
        le_trans (pow_le_pow_left₀ hf0 (hfseg s hs) _)
          (pow_le_pow_left₀ (by linarith) (by linarith) _)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0)
    have hbound : Cd * T.path.scale j s * T.path.rate j s ≤ V := by
      rw [hVdef]
      have hr0 : 0 ≤ T.path.rate j s := (hrpos j s hs0).le
      have hsc : T.path.scale j s = Real.exp (T.path.referenceLog j s) := rfl
      rw [hsc]
      calc Cd * Real.exp (T.path.referenceLog j s) * T.path.rate j s
          ≤ Cd * E ^ 4 * T.path.rate j s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp4 hCd) hr0
        _ ≤ Cd * E ^ 4 * (M * (4 * E) ^ (pw + 1)) :=
            mul_le_mul_of_nonneg_left hrate4 (mul_nonneg hCd (pow_nonneg hE0.le _))
    exact (hslopeS s hs).2.trans hbound
  have hMVT : |x u' - x u| ≤ V * |u' - u| :=
    collar_upper_mvt (fun s hs => (hslopeS s hs).1) hVb
  have hfinal : |x u' - x u| ≤ V * δ := hMVT.trans (mul_le_mul_of_nonneg_left hδ' hV0)
  have hVδ : V * δ ≤ K2 * (E ^ (pw + 1 + 5) * Real.exp (-E)) := by
    calc V * δ ≤ V * (W.collarWindowConstant * (2 * E) * (M * (Real.exp floor * Real.exp (-E)))) :=
          mul_le_mul_of_nonneg_left hδle hV0
      _ = K2 * (E ^ (pw + 1 + 5) * Real.exp (-E)) := by rw [hVdef, hK2]; ring
  show |x u' - x u| ≤ eta
  calc |x u' - x u| ≤ V * δ := hfinal
    _ ≤ K2 * (E ^ (pw + 1 + 5) * Real.exp (-E)) := hVδ
    _ ≤ eta := hK2le

end Hilbert16.MixedLayers
