import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Derivatives of the free input coordinates along the path

The free input coordinates of a test are `exp (freeLog z q)`; for a free node at or after the band
their derivative along the path is `Z_q · freeLog'`, of logarithmic size at most `log⁺ |Z_q| + log (2 Λ_q)`,
which source dominance makes `o (U)` at a cutoff node.
Source: `06-additive.tex:1519–1550`; `02-flags.tex:352–407`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- A complex derivative `d` of `g` at `z` is the vertical derivative of `g`: the real and imaginary
parts of `I * d` are the vertical derivatives of the real and imaginary parts of `g`. -/
private theorem freeInputDeriv_fderiv_parts {g : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt g d z) :
    fderiv ℝ (fun w => (g w).re) z Complex.I = (Complex.I * d).re ∧
      fderiv ℝ (fun w => (g w).im) z Complex.I = (Complex.I * d).im := by
  have hL : HasFDerivAt g ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ) z :=
    h.hasFDerivAt.restrictScalars ℝ
  constructor
  · have hr := Complex.reCLM.hasFDerivAt.comp z hL
    rw [show (fun w => (g w).re) = Complex.reCLM ∘ g from rfl, hr.fderiv]
    simp
  · have hi := Complex.imCLM.hasFDerivAt.comp z hL
    rw [show (fun w => (g w).im) = Complex.imCLM ∘ g from rfl, hi.fderiv]
    simp

/-- The norm of a complex derivative is at most the sum of the absolute vertical derivatives of the
real and imaginary parts. -/
private theorem freeInputDeriv_norm_le_parts {g : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt g d z) :
    ‖d‖ ≤ |fderiv ℝ (fun w => (g w).re) z Complex.I| +
      |fderiv ℝ (fun w => (g w).im) z Complex.I| := by
  obtain ⟨h1, h2⟩ := freeInputDeriv_fderiv_parts h
  rw [h1, h2]
  have hn : ‖d‖ = ‖Complex.I * d‖ := by simp
  rw [hn]
  exact Complex.norm_le_abs_re_add_abs_im _

/-- One step of the triangular scale system leaves the free coordinates equal to the inputs. -/
private theorem freeInputDeriv_step_free (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (Z : Fin m → ℂ) (q : Fin k) :
    flagScaleStep F B X Z (F.freeNode q) = X q := by
  have hmem : F.freeNode q ∈ Set.range F.freeNode := ⟨q, rfl⟩
  have hq : Classical.choose hmem = q := F.freeNode.injective (Classical.choose_spec hmem)
  simp only [flagScaleStep, dif_pos hmem, hq]

/-- The free coordinates of the solved triangular scale system are the free inputs. -/
private theorem freeInputDeriv_vector_free (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (q : Fin k) :
    flagScaleVector F B X (F.freeNode q) = X q := by
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by have := (F.freeNode q).isLt; omega⟩
  subst hN
  unfold flagScaleVector
  rw [Function.iterate_succ_apply']
  exact freeInputDeriv_step_free F B X _ q

/-- The path derivatives of the free input coordinates of nodes at or after the band are bounded by an
exponential of the logarithmic size of the scales from the band on.

Proof sketch. `deriv (fun ζ => exp (freeLog ζ q)) z = exp (freeLog z q) · deriv (fun ζ => freeLog ζ q) z`
(`freeLog_analytic` at `z ∈ path.domain`, `path_domain`). `exp (freeLog z q) = flagScales E (input z) (F.freeNode q)`
(`PacketTest.input`, `Fin.append_right`), so its norm is at most `exp (logPlusNorm …) ≤ exp (mass)` with
`mass := chartScaleMass E (input z) j` (`l := F.freeNode q ≥ j` is one of its terms). The logarithm of the band
determination at the free node is `freeLog · q` on the room (`free_identity`), holomorphic, so its complex
derivative has norm `‖∂_v ℓ‖ ≤ ‖∂_v Re ℓ‖ + ‖∂_v Im ℓ‖ ≤ (1 + 2 err) Λ ≤ 2 Λ` (`angular_speed`,
`vertical_real_speed`, `err ≤ geometry_error ≤ 1/2` past a logarithm threshold of the last node), and
`Λ ≤ C L (1 + log L)^p` (`real_rate_bounds`) with `L ≤ Re ℓ + err ≤ logPlusNorm (Z_l) + 1 ≤ mass + 1`
(`angular_real`). With `C ≤ commonBound`, `p ≤ polylogBound`: `‖deriv‖ ≤ A₀ exp (B₀ mass)` for
`A₀ := 2 C' (p+2)! `-type constants and `B₀ := p + 3` (use `(1 + x)^r ≤ r! e^x`).
Source: `06-additive.tex:1519–1550`; `02-flags.tex:352–407`. -/
theorem chart_freeInput_deriv {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i)) :
    ∃ A₀ B₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ B₀ ∧ ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i sign (j : Fin m) z,
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        ∀ q : Fin k, j ≤ F.freeNode q →
          ‖deriv (fun ζ => Complex.exp ((T.test i).path.freeLog ζ q)) z‖ ≤
            A₀ * Real.exp (B₀ * chartScaleMass E ((T.test i).input z) j.val) := by
  refine ⟨2 * T.commonBound * Real.exp 1 * (Nat.factorial (T.polylogBound + 1) : ℝ), 2, ?_,
    by norm_num, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) T.commonBound_positive.le)
      (Real.exp_pos 1).le) (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · refine ⟨⟨[]⟩, by simp, ?_⟩
    intro H _ i sign j z _ _ q _
    have hlt := (F.freeNode q).isLt
    exact absurd hlt (by omega)
  obtain ⟨last, hlast_val⟩ : ∃ l : Fin m, l.val + 1 = m :=
    ⟨⟨m - 1, by omega⟩, by show m - 1 + 1 = m; omega⟩
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨⟨[(RateExpression.logarithm last, Real.exp u₀)]⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
    exact ⟨t, ht, hte.symm⟩
  intro H hH i sign j z hz hready q hjq
  have hcomp := hH (RateExpression.logarithm last, Real.exp u₀) (by simp)
  have hz1 : ((T.test i).geometry.room sign j).start < z.re := hz.1
  have hstart : (T.test i).path.start < z.re := by
    have hcs := (T.test i).geometry.common_start sign j
    have hps := (T.test i).geometry.path_start
    linarith
  have hlast : (T.test i).path.smallestNode = last :=
    Fin.ext (by have := (T.test i).path.smallest_last; omega)
  have hreflast : (T.test i).path.referenceLog last z.re = Real.exp z.re := by
    rw [← hlast]
    exact (T.test i).path.smallest_log z.re hstart
  have h1 : Real.exp u₀ ≤ (T.test i).path.referenceLog last z.re := hready _ hcomp
  rw [hreflast, Real.exp_le_exp] at h1
  have hE : (T.test i).geometry.error.value z.re ≤ 1 / 2 :=
    (T.geometry_error_bound i z.re ((T.test i).cut_le_re_of_mem_room hz)).trans (hu₀ z.re h1)
  set P := (T.test i).path with hP
  set geo := (T.test i).geometry with hgeo
  have hdom : z ∈ P.domain := geo.path_domain sign j hz
  have hfreeAn : AnalyticAt ℂ (fun ζ => P.freeLog ζ q) z :=
    analyticAt_pi_iff.1 (P.freeLog_analytic z hdom) q
  have hgd : HasDerivAt (fun ζ => P.freeLog ζ q) (deriv (fun ζ => P.freeLog ζ q) z) z :=
    hfreeAn.differentiableAt.hasDerivAt
  have hderiv : deriv (fun ζ => Complex.exp (P.freeLog ζ q)) z =
      Complex.exp (P.freeLog z q) * deriv (fun ζ => P.freeLog ζ q) z := hgd.cexp.deriv
  rw [hderiv, norm_mul, Complex.norm_exp]
  -- The determination agrees with the free path near `z`, so their vertical derivatives agree.
  have hdetdom : z ∈ (geo.determination sign j).domain := geo.domain_inside sign j hz
  have hfreeEq : ∀ᶠ ζ in nhds z,
      (geo.determination sign j).logarithm (F.freeNode q) ζ = P.freeLog ζ q :=
    Filter.eventually_of_mem ((geo.determination sign j).domain_open.mem_nhds hdetdom)
      (fun ζ hζ => (geo.determination sign j).free_identity ζ hζ q)
  have hre_eq : (fun ζ => ((geo.determination sign j).logarithm (F.freeNode q) ζ).re) =ᶠ[nhds z]
      (fun ζ => (P.freeLog ζ q).re) :=
    hfreeEq.mono fun ζ hζ => by simp only [hζ]
  have him_eq : (fun ζ => ((geo.determination sign j).logarithm (F.freeNode q) ζ).im) =ᶠ[nhds z]
      (fun ζ => (P.freeLog ζ q).im) :=
    hfreeEq.mono fun ζ hζ => by simp only [hζ]
  have hfre : fderiv ℝ (fun ζ => ((geo.determination sign j).logarithm (F.freeNode q) ζ).re) z =
      fderiv ℝ (fun ζ => (P.freeLog ζ q).re) z := hre_eq.fderiv_eq
  have hfim : fderiv ℝ (fun ζ => ((geo.determination sign j).logarithm (F.freeNode q) ζ).im) z =
      fderiv ℝ (fun ζ => (P.freeLog ζ q).im) z := him_eq.fderiv_eq
  have hd : ‖deriv (fun ζ => P.freeLog ζ q) z‖ ≤
      |fderiv ℝ (fun ζ => ((geo.determination sign j).logarithm (F.freeNode q) ζ).re) z
        Complex.I| +
      |fderiv ℝ (fun ζ => ((geo.determination sign j).logarithm (F.freeNode q) ζ).im) z
        Complex.I| := by
    rw [hfre, hfim]
    exact freeInputDeriv_norm_le_parts hgd
  -- Angular speeds, rate bounds and the real logarithm at the free node.
  have hvre := geo.vertical_real_speed sign j (F.freeNode q) z hjq hz
  have hvim := geo.angular_speed sign j (F.freeNode q) z hjq hz
  have hL1 : 1 < P.referenceLog (F.freeNode q) z.re :=
    geo.reference_positive sign j (F.freeNode q) z.re hz1
  obtain ⟨hrlo, hrhi⟩ := geo.real_rate_bounds sign j (F.freeNode q) z.re hz1
  have hcon : 0 < geo.constant := geo.constant_positive
  have hΛ0 : 0 ≤ P.rate (F.freeNode q) z.re :=
    le_trans (div_nonneg (by linarith) hcon.le) hrlo
  have hfz : (geo.determination sign j).logarithm (F.freeNode q) z = P.freeLog z q :=
    (geo.determination sign j).free_identity z hdetdom q
  have hreal := geo.angular_real sign j (F.freeNode q) z hjq hz
  rw [hfz] at hreal
  have hLw : P.referenceLog (F.freeNode q) z.re ≤ (P.freeLog z q).re + 1 / 2 := by
    have := (abs_le.1 hreal).1
    linarith
  -- The scales at the free node are the exponentials of the free logarithms, and bounded by the mass.
  have hX : complexFreePart ((T.test i).input z) = fun l => Complex.exp (P.freeLog z l) := by
    funext l
    simp [complexFreePart, PacketTest.input, Fin.append_right, hP]
  have hZ : flagScales E ((T.test i).input z) (F.freeNode q) = Complex.exp (P.freeLog z q) := by
    unfold flagScales
    rw [freeInputDeriv_vector_free, hX]
  have hmass : logPlusNorm (flagScales E ((T.test i).input z) (F.freeNode q)) ≤
      chartScaleMass E ((T.test i).input z) j.val := by
    unfold chartScaleMass
    have hterm : (|(flagScales E ((T.test i).input z) (F.freeNode q)).re| +
        logPlusNorm (flagScales E ((T.test i).input z) (F.freeNode q))) ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => j.val ≤ l.val),
          (|(flagScales E ((T.test i).input z) l).re| +
            logPlusNorm (flagScales E ((T.test i).input z) l)) :=
      Finset.single_le_sum
        (f := fun l : Fin m => |(flagScales E ((T.test i).input z) l).re| +
          logPlusNorm (flagScales E ((T.test i).input z) l))
        (fun l _ => add_nonneg (abs_nonneg _) (Real.log_nonneg (le_max_left _ _)))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjq⟩)
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) hterm
  have hwre : (P.freeLog z q).re ≤ logPlusNorm (flagScales E ((T.test i).input z) (F.freeNode q)) := by
    rw [hZ]
    unfold logPlusNorm
    rw [Complex.norm_exp]
    calc (P.freeLog z q).re = Real.log (Real.exp (P.freeLog z q).re) := (Real.log_exp _).symm
      _ ≤ Real.log (max 1 (Real.exp (P.freeLog z q).re)) :=
        Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hw_mass : (P.freeLog z q).re ≤ chartScaleMass E ((T.test i).input z) j.val :=
    hwre.trans hmass
  generalize hM : chartScaleMass E ((T.test i).input z) j.val = mass at hw_mass ⊢
  -- The logarithm of the free node's real rate is at most `mass + 1`, so the rate is polynomial in it.
  have hxpos : 0 < mass + 1 := by linarith
  have hLx : P.referenceLog (F.freeNode q) z.re ≤ mass + 1 := by linarith
  have hlogL : 0 ≤ Real.log (P.referenceLog (F.freeNode q) z.re) := Real.log_nonneg hL1.le
  have hlogLx : Real.log (P.referenceLog (F.freeNode q) z.re) ≤ Real.log (mass + 1) :=
    Real.log_le_log (by linarith) hLx
  have hlogx : Real.log (mass + 1) ≤ mass + 1 - 1 := Real.log_le_sub_one_of_pos hxpos
  have hlogx0 : 0 ≤ Real.log (mass + 1) := Real.log_nonneg (by linarith)
  have hpowA : (1 + Real.log (P.referenceLog (F.freeNode q) z.re)) ^ geo.polylogPower ≤
      (1 + Real.log (P.referenceLog (F.freeNode q) z.re)) ^ T.polylogBound :=
    pow_le_pow_right₀ (by linarith) (T.polylog_bound i)
  have hpowB : (1 + Real.log (P.referenceLog (F.freeNode q) z.re)) ^ T.polylogBound ≤
      (1 + Real.log (mass + 1)) ^ T.polylogBound :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpowC : (1 + Real.log (mass + 1)) ^ T.polylogBound ≤ (mass + 1) ^ T.polylogBound :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hsub : P.referenceLog (F.freeNode q) z.re *
      (1 + Real.log (P.referenceLog (F.freeNode q) z.re)) ^ geo.polylogPower ≤
      (mass + 1) ^ (T.polylogBound + 1) := by
    have h := mul_le_mul hLx (hpowA.trans (hpowB.trans hpowC)) (pow_nonneg (by linarith) _)
      hxpos.le
    calc _ ≤ (mass + 1) * (mass + 1) ^ T.polylogBound := h
      _ = (mass + 1) ^ (T.polylogBound + 1) := by ring
  have hfact : (mass + 1) ^ (T.polylogBound + 1) ≤
      Real.exp (mass + 1) * (Nat.factorial (T.polylogBound + 1) : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (mass + 1) hxpos.le (T.polylogBound + 1)
    rw [div_le_iff₀ (by positivity)] at h
    exact h
  have hΛle : P.rate (F.freeNode q) z.re ≤ T.commonBound * (mass + 1) ^ (T.polylogBound + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hsub hcon.le
    have h2 : geo.constant * (mass + 1) ^ (T.polylogBound + 1) ≤
        T.commonBound * (mass + 1) ^ (T.polylogBound + 1) :=
      mul_le_mul_of_nonneg_right (T.geometry_bound i) (pow_nonneg hxpos.le _)
    have h3 := hrhi.trans (le_of_eq (mul_assoc _ _ _))
    linarith
  -- The path derivative of the free coordinate is at most twice its angular rate.
  have hΛ2 : ‖deriv (fun ζ => P.freeLog ζ q) z‖ ≤ 2 * P.rate (F.freeNode q) z.re := by
    have hvimabs := abs_le.1 hvim
    have hvim_abs : |fderiv ℝ (fun w => ((geo.determination sign j).logarithm (F.freeNode q) w).im)
        z Complex.I| ≤ (1 + geo.error.value z.re) * P.rate (F.freeNode q) z.re := by
      rw [abs_le]
      constructor <;> linarith [hvimabs.1, hvimabs.2]
    have hεΛ : geo.error.value z.re * P.rate (F.freeNode q) z.re ≤
        P.rate (F.freeNode q) z.re / 2 := by
      have := mul_le_mul_of_nonneg_right hE hΛ0
      linarith
    linarith [hd, hvre, hvim_abs, hεΛ]
  have hexp_le : Real.exp (P.freeLog z q).re ≤ Real.exp mass := Real.exp_le_exp.2 hw_mass
  calc Real.exp (P.freeLog z q).re * ‖deriv (fun ζ => P.freeLog ζ q) z‖
      ≤ Real.exp mass * (2 * P.rate (F.freeNode q) z.re) :=
        mul_le_mul hexp_le hΛ2 (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp mass * (2 * (T.commonBound * (mass + 1) ^ (T.polylogBound + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛle (by norm_num)) (Real.exp_pos _).le
    _ ≤ Real.exp mass * (2 * (T.commonBound *
          (Real.exp (mass + 1) * (Nat.factorial (T.polylogBound + 1) : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfact T.commonBound_positive.le) (by norm_num))
          (Real.exp_pos _).le
    _ = 2 * T.commonBound * Real.exp 1 * (Nat.factorial (T.polylogBound + 1) : ℝ) *
          Real.exp (2 * mass) := by
        rw [show (2 : ℝ) * mass = mass + mass by ring, Real.exp_add, Real.exp_add]
        ring

end Hilbert16.AdditiveA
