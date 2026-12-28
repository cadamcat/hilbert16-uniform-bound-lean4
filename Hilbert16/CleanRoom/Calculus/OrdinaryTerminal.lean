import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.History
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.RealBranch
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.RootFiberInvariance
import Hilbert16.TerminalModels.StableRealField
/-! # The common analytic terminal branch of the old square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.TerminalModels Filter Set Metric
open scoped Topology ContDiff


/-- Two holomorphic continuations of one real function agree wherever their
real-centered balls overlap. The complex line through a point's real part
and the point itself meets both balls in a neighborhood of the real part. -/
theorem realCenteredSheetOverlap {d q : ℕ}
    (f g : ComplexSpace d → ComplexSpace q)
    (h : Space d → Space q) (a b : Space d) (r s : ℝ)
    (hf : AnalyticOnNhd ℂ f (ball (complexify a) r))
    (hg : AnalyticOnNhd ℂ g (ball (complexify b) s))
    (hfr : ∀ y : Space d, complexify y ∈ ball (complexify a) r →
      f (complexify y) = complexify (h y))
    (hgr : ∀ y : Space d, complexify y ∈ ball (complexify b) s →
      g (complexify y) = complexify (h y)) :
    EqOn f g (ball (complexify a) r ∩ ball (complexify b) s) := by
  intro z hz
  let u : Space d := fun j => (z j).re
  let v : Space d := fun j => (z j).im
  have hdist (c : Space d) : dist (complexify u) (complexify c) ≤ dist z (complexify c) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    refine (le_trans ?_ (dist_le_pi_dist z (complexify c) j))
    rw [dist_eq_norm, dist_eq_norm]
    change ‖((z j).re : ℂ) - (c j : ℂ)‖ ≤ ‖z j - (c j : ℂ)‖
    rw [← Complex.ofReal_sub, Complex.norm_real]
    simpa only [Real.norm_eq_abs, Complex.sub_re, Complex.ofReal_re] using
      Complex.abs_re_le_norm (z j - (c j : ℂ))
  let L : ℂ →L[ℂ] ComplexSpace d := (ContinuousLinearMap.id ℂ ℂ).smulRight (complexify v)
  let line : ℂ → ComplexSpace d := fun w => complexify u + L w
  have hline_analytic (w : ℂ) : AnalyticAt ℂ line w :=
    analyticAt_const.add (L.analyticAt w)
  have hline0 : line 0 = complexify u := by simp [line]
  have hlineI : line Complex.I = z := by
    funext j
    change ((z j).re : ℂ) + Complex.I * (z j).im = z j
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (z j)
  have hline_real (t : ℝ) : line (t : ℂ) = complexify (u + t • v) := by
    funext j
    change (u j : ℂ) + (t : ℂ) * (v j : ℂ) = ((u j + t * v j : ℝ) : ℂ)
    push_cast
    rfl
  let dom := line ⁻¹' (ball (complexify a) r ∩ ball (complexify b) s)
  have h0 : (0 : ℂ) ∈ dom := by
    change line 0 ∈ ball (complexify a) r ∩ ball (complexify b) s
    rw [hline0]
    exact ⟨(hdist a).trans_lt hz.1, (hdist b).trans_lt hz.2⟩
  have hI : Complex.I ∈ dom := by
    change line Complex.I ∈ ball (complexify a) r ∩ ball (complexify b) s
    rwa [hlineI]
  let affine : ℂ →ᵃ[ℝ] ComplexSpace d :=
    ⟨line, (L.restrictScalars ℝ).toLinearMap, fun w p => by
      change complexify u + L (p + w) = L p + (complexify u + L w)
      rw [map_add]
      abel⟩
  have hconvex : Convex ℝ dom :=
    ((convex_ball (complexify a) r).inter (convex_ball (complexify b) s)).affine_preimage affine
  have hopen : IsOpen dom :=
    (isOpen_ball.inter isOpen_ball).preimage (continuous_const.add L.continuous)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, line (t : ℂ) ∈ ball (complexify a) r ∩ ball (complexify b) s :=
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hopen.mem_nhds h0)
  funext i
  have hF : AnalyticOnNhd ℂ (fun w => f (line w) i) dom := by
    intro w hw
    exact (analyticAt_pi_iff.mp ((hf _ hw.1).comp (hline_analytic w))) i
  have hG : AnalyticOnNhd ℂ (fun w => g (line w) i) dom := by
    intro w hw
    exact (analyticAt_pi_iff.mp ((hg _ hw.2).comp (hline_analytic w))) i
  have hreal : ∀ᶠ t : ℝ in 𝓝[>] 0, f (line (t : ℂ)) i = g (line (t : ℂ)) i := by
    filter_upwards [hnear] with t ht
    rw [hline_real] at ht ⊢
    rw [hfr _ ht.1, hgr _ ht.2]
  have hlocal := analytic_complex_germ_eq_of_positive_real_ray _ _
    (hF 0 h0) (hG 0 h0) hreal
  simpa only [hlineI] using hF.eqOn_of_preconnected_of_eventuallyEq hG
    hconvex.isPreconnected h0 hlocal hI

variable {q : ℕ} in
/-- A complex-linear extension of an invertible real Jacobian is invertible. -/
private theorem complex_jacobian_invertible
    (L : ComplexSpace q →L[ℂ] ComplexSpace q) (J : Space q ≃L[ℝ] Space q)
    (hL : ∀ v, L (complexify v) = complexify (J v)) : L.IsInvertible := by
  have hinj : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    change L z = 0 at hz
    let u : Space q := fun j => (z j).re
    let v : Space q := fun j => (z j).im
    have hz_decomp : complexify u + Complex.I • complexify v = z := by
      funext j
      change (z j).re + Complex.I * (z j).im = z j
      rw [mul_comm Complex.I]
      exact Complex.re_add_im (z j)
    have hzero : complexify (J u) + Complex.I • complexify (J v) = 0 := by
      rw [← hL u, ← hL v, ← map_smul, ← map_add, hz_decomp]
      exact hz
    have hu : J u = 0 := by
      funext j
      have h := congrArg (fun w : ComplexSpace q => (w j).re) hzero
      simpa [complexify, Complex.add_re, Complex.mul_re, smul_eq_mul] using h
    have hv : J v = 0 := by
      funext j
      have h := congrArg (fun w : ComplexSpace q => (w j).im) hzero
      simpa [complexify, Complex.add_im, Complex.mul_im, smul_eq_mul] using h
    have hu' : u = 0 := J.injective (hu.trans (map_zero J).symm)
    have hv' : v = 0 := J.injective (hv.trans (map_zero J).symm)
    funext j
    exact Complex.ext
      (by simpa only [u, Pi.zero_apply, Complex.zero_re] using congrFun hu' j)
      (by simpa only [v, Pi.zero_apply, Complex.zero_im] using congrFun hv' j)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨e, by ext z j; rfl⟩

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} (P : OrdinaryImplicitProblem Tag F n q b root)

private def ordinaryTerminalEquation (sign : Bool) (z : ComplexSpace (n + q)) :
    ComplexSpace q :=
  fun i => ((P.equation i).coefficient sign 0).value z

private theorem ordinaryTerminalEquation_real :
    ∀ᶠ t in 𝓝 (Fin.append b root), ∀ sign,
      ordinaryTerminalEquation P sign (complexify t) = complexify (P.limitingEquation t) := by
  apply eventually_all.mpr
  intro sign
  refine (eventually_all.mpr (fun i : Fin q => ?_)).mono fun _ h => funext h
  apply Germ.coe_eq.mp
  change ((fun t : Space (n + q) =>
      ((P.equation i).coefficient sign 0).value (fun j => (t j : ℂ))) :
      Germ (𝓝 (Fin.append b root)) ℂ) =
    ((fun t : Space (n + q) => (P.limitingEquation t i : ℂ)) : Germ (𝓝 (Fin.append b root)) ℂ)
  rw [((P.equation i).coefficient sign 0).coefficient_germ, exponentOfCoordinates_zero,
    ← P.zero_coefficient i sign]
  rfl

private theorem ordinaryTerminalEquation_analytic (sign : Bool) :
    AnalyticAt ℂ (ordinaryTerminalEquation P sign) (complexify (Fin.append b root)) := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact ((P.equation i).coefficient sign 0).analytic _ ((P.equation i).coefficient sign 0).contains_germ

private theorem complexify_append (t : Space n) (v : Space q) :
    complexify (Fin.append t v) = Fin.append (complexify t) (complexify v) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [complexify]

private theorem ordinaryTerminalEquation_agree :
    ordinaryTerminalEquation P false =ᶠ[𝓝 (complexify (Fin.append b root))]
      ordinaryTerminalEquation P true := by
  let x := Fin.append b root
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp
    ((ordinaryTerminalEquation_analytic P false).eventually_analyticAt.and
      (ordinaryTerminalEquation_analytic P true).eventually_analyticAt)
  obtain ⟨s, hs, hsball⟩ := Metric.nhds_basis_ball.mem_iff.mp (ordinaryTerminalEquation_real P)
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have ha (sign : Bool) : AnalyticOnNhd ℂ (ordinaryTerminalEquation P sign) (ball (complexify x) ρ) := by
    intro z hz
    have hz' := hrball (ball_subset_ball (min_le_left r s) hz)
    cases sign
    · exact hz'.1
    · exact hz'.2
  have he (sign : Bool) (y : Space (n + q)) (hy : complexify y ∈ ball (complexify x) ρ) :
      ordinaryTerminalEquation P sign (complexify y) = complexify (P.limitingEquation y) := by
    have hy' := ball_subset_ball (min_le_right r s) hy
    exact hsball (by simpa only [mem_ball, dist_eq_norm, norm_complexify_sub] using hy') sign
  have h := realCenteredSheetOverlap (ordinaryTerminalEquation P false)
    (ordinaryTerminalEquation P true) P.limitingEquation x x ρ ρ
    (ha false) (ha true) (he false) (he true)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ : complexify x ∈ ball (complexify x) ρ)]
    with z hz
  exact h ⟨hz, hz⟩

/-- The regular limiting zero gives the real ordinary graph and a holomorphic
representative that solves both original zero-coefficient equations.
The same representative is unique in an open neighborhood of the limiting root.
Source: `04-calculus.tex:210–220,675–687,922–925`. -/
theorem exists_ordinary_terminal_limit_with_uniqueness :
    ∃ (L : OrdinaryImplicitLimit P) (V : Set (ComplexSpace n × ComplexSpace q)),
      IsOpen V ∧ (complexify b, complexify root) ∈ V ∧
      ∀ sign t x, (t, x) ∈ V →
        (∀ i, ((P.equation i).coefficient sign 0).value (Fin.append t x) = 0) →
        t ∈ L.complexDomain ∧ x = fun i => L.complexInput t (Fin.natAdd n i) := by
  let u : Space n × Space q := (b, root)
  let z : ComplexSpace n × ComplexSpace q := (complexify b, complexify root)
  let KR := fun p : Space n × Space q => P.limitingEquation (Fin.append p.1 p.2)
  let KC := fun p : ComplexSpace n × ComplexSpace q =>
    ordinaryTerminalEquation P false (Fin.append p.1 p.2)
  have hKR : AnalyticAt ℝ KR u := by
    simpa only [KR, u, appendL_apply, Function.comp_def] using
      P.limiting_analytic.comp_of_eq ((appendL ℝ ℝ n q).analyticAt u)
        (appendL_apply ℝ ℝ n q u)
  have hKC : AnalyticAt ℂ KC z := by
    simpa only [KC, appendL_apply, Function.comp_def] using
      (ordinaryTerminalEquation_analytic P false).comp_of_eq ((appendL ℂ ℂ n q).analyticAt z)
        ((appendL_apply ℂ ℂ n q z).trans (complexify_append b root).symm)
  have hKRzero : KR u = 0 := P.limiting_zero
  have hcomplexifyZero : complexify (0 : Space q) = 0 := by
    funext i
    simp [complexify]
  have hKCzero : KC z = 0 := by
    have h := (ordinaryTerminalEquation_real P).self_of_nhds false
    rw [complexify_append, P.limiting_zero, hcomplexifyZero] at h
    exact h
  have hcf (d : ℕ) : Continuous (@complexify d) := by
    simpa only [funext (fun x => complexifyLinear_apply (n := d) x)] using (complexifyLinear d).continuous
  let JR := fderiv ℝ KR u ∘L ContinuousLinearMap.inr ℝ (Space n) (Space q)
  let JC := fderiv ℂ KC z ∘L ContinuousLinearMap.inr ℂ (ComplexSpace n) (ComplexSpace q)
  have hDR : HasFDerivAt (fun v => KR (b, v)) JR root :=
    hKR.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  have hDC : HasFDerivAt (fun v => KC (complexify b, v)) JC (complexify root) :=
    hKC.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  have hJR : Function.Bijective JR := by
    rw [← hDR.fderiv]
    exact P.limiting_regular
  let eR := (LinearEquiv.ofBijective JR.toLinearMap hJR).toContinuousLinearEquiv
  have hIR : JR.IsInvertible := ⟨eR, rfl⟩
  have hfixed_b : Continuous (fun v : Space q => Fin.append b v) := by
    simpa only [Function.comp_def, appendL_apply, id_eq] using
      (appendL ℝ ℝ n q).continuous.comp (continuous_const.prodMk continuous_id)
  have hnear : (fun v : Space q => KC (complexify b, complexify v)) =ᶠ[𝓝 root]
      (fun v => complexify (KR (b, v))) := by
    filter_upwards [hfixed_b.continuousAt.eventually (ordinaryTerminalEquation_real P)] with v hv
    simpa only [KC, KR, complexify_append] using hv false
  have hDC' : HasFDerivAt (fun v : Space q => KC (complexify b, complexify v))
      (JC.restrictScalars ℝ ∘L complexifyLinear q) root := by
    simpa only [Function.comp_def, complexifyLinear_apply] using
      (hDC.restrictScalars ℝ).comp root (complexifyLinear q).hasFDerivAt
  have hDR' : HasFDerivAt (fun v : Space q => complexify (KR (b, v)))
      (complexifyLinear q ∘L JR) root := by
    simpa only [Function.comp_def, complexifyLinear_apply] using
      (complexifyLinear q).hasFDerivAt.comp root hDR
  have hMaps := hDC'.fderiv.symm.trans (hDR'.congr_of_eventuallyEq hnear).fderiv
  have hIC : JC.IsInvertible := complex_jacobian_invertible JC eR (fun v => by
    have h := congrArg (fun A : Space q →L[ℝ] ComplexSpace q => A v) hMaps
    change JC (complexifyLinear q v) = complexifyLinear q (eR v) at h
    simpa only [complexifyLinear_apply] using h)
  let cdr : ContDiffAt ℝ ω KR u := hKR.contDiffAt
  let cdc : ContDiffAt ℂ ω KC z := hKC.contDiffAt
  let r := cdr.implicitFunction (by simp) hIR
  let c := cdc.implicitFunction (by simp) hIC
  have hr : r b = root := cdr.implicitFunction_apply_self (by simp) hIR
  have hc : c (complexify b) = complexify root := cdc.implicitFunction_apply_self (by simp) hIC
  have hra : AnalyticAt ℝ r b :=
    (cdr.contDiffAt_implicitFunction (by simp) hIR).analyticAt
  have hca : AnalyticAt ℂ c (complexify b) :=
    (cdc.contDiffAt_implicitFunction (by simp) hIC).analyticAt
  have hr0 : ∀ᶠ t in 𝓝 b, KR (t, r t) = 0 := by
    simpa only [hKRzero] using cdr.eventually_apply_implicitFunction (by simp) hIR
  have hc0 : ∀ᶠ t in 𝓝 (complexify b), KC (t, c t) = 0 := by
    simpa only [hKCzero] using cdc.eventually_apply_implicitFunction (by simp) hIC
  have hunique : ∀ᶠ p in 𝓝 z, KC p = 0 ↔ c p.1 = p.2 := by
    simpa only [hKCzero] using cdc.eventually_apply_eq_iff_implicitFunction (by simp) hIC
  let realInput := fun t => Fin.append t (r t)
  let complexInput := fun t => Fin.append t (c t)
  have hrealInput : AnalyticAt ℝ realInput b := by
    have h : AnalyticAt ℝ (fun t : Space n => (t, r t)) b := analyticAt_id.prod hra
    simpa only [realInput, Function.comp_def, appendL_apply] using
      AnalyticAt.comp (f := fun t : Space n => (t, r t))
        ((appendL ℝ ℝ n q).analyticAt (b, r b)) h
  have hcomplexInput : AnalyticAt ℂ complexInput (complexify b) := by
    have h : AnalyticAt ℂ (fun t : ComplexSpace n => (t, c t)) (complexify b) :=
      analyticAt_id.prod hca
    simpa only [complexInput, Function.comp_def, appendL_apply] using
      AnalyticAt.comp (f := fun t : ComplexSpace n => (t, c t))
        ((appendL ℂ ℂ n q).analyticAt (complexify b, c (complexify b))) h
  have hrealInput0 : realInput b = Fin.append b root := by simp [realInput, hr]
  have hcomplexInput0 : complexInput (complexify b) = complexify (Fin.append b root) := by
    simp [complexInput, hc, complexify_append]
  have hp : Tendsto (fun t => (complexify t, complexify (r t))) (𝓝 b) (𝓝 z) := by
    have h := ((hcf n).continuousAt.prodMk ((hcf q).continuousAt.comp hra.continuousAt)).tendsto
    simpa only [Function.comp_def, hr, z] using h
  have hreal : ∀ᶠ t in 𝓝 b, complexInput (complexify t) = complexify (realInput t) := by
    have hnear := hrealInput.continuousAt.tendsto.eventually
      (by simpa only [← hrealInput0] using ordinaryTerminalEquation_real P)
    filter_upwards [hp.eventually hunique, hnear, hr0] with t ht he hz
    have h0 : KC (complexify t, complexify (r t)) = 0 := by
      change ordinaryTerminalEquation P false (Fin.append (complexify t) (complexify (r t))) = 0
      rw [← complexify_append, he false, show P.limitingEquation (realInput t) = 0 from hz,
        hcomplexifyZero]
    change Fin.append (complexify t) (c (complexify t)) = complexify (Fin.append t (r t))
    rw [complexify_append, ht.mp h0]
  have hC : Tendsto complexInput (𝓝 (complexify b)) (𝓝 (complexify (Fin.append b root))) := by
    simpa only [hcomplexInput0] using hcomplexInput.continuousAt.tendsto
  have hrooms : ∀ᶠ t in 𝓝 (complexify b), ∀ sign i,
      complexInput t ∈ ((P.equation i).coefficient sign 0).domain := by
    apply eventually_all.mpr
    intro sign
    apply eventually_all.mpr
    intro i
    let K := (P.equation i).coefficient sign 0
    exact hC.eventually (K.domain_open.mem_nhds K.contains_germ)
  have hzero : ∀ᶠ t in 𝓝 (complexify b), ∀ sign,
      ordinaryTerminalEquation P sign (complexInput t) = 0 := by
    filter_upwards [hc0, hC.eventually (ordinaryTerminalEquation_agree P)] with t h0 he sign
    change ordinaryTerminalEquation P false (complexInput t) = 0 at h0
    cases sign
    · exact h0
    · exact he.symm.trans h0
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.mp
    (hcomplexInput.eventually_analyticAt.and (hrooms.and hzero))
  have hrealRoom : ∀ᶠ t in 𝓝 b, complexify t ∈ ball (complexify b) s :=
    (hcf n).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hs))
  obtain ⟨d, hd, hdball⟩ := Metric.mem_nhds_iff.mp (hr0.and (hrealRoom.and hreal))
  let L : OrdinaryImplicitLimit P := {
    realDomain := ball b d
    real_open := isOpen_ball
    real_contains := mem_ball_self hd
    realInput := realInput
    real_analytic := hrealInput
    real_source := fun t j => Fin.append_left _ _ _
    real_base := hrealInput0
    real_equation := fun t ht => (hdball ht).1
    complexDomain := ball (complexify b) s
    complex_open := isOpen_ball
    complex_contains := mem_ball_self hs
    complexInput := complexInput
    complex_analytic := fun t ht => (hsball ht).1
    complex_source := fun t j => Fin.append_left _ _ _
    real_complex_room := fun t ht => (hdball ht).2.1
    reality := fun t ht => (hdball ht).2.2
    equation_room := fun sign i t ht => (hsball ht).2.1 sign i
    equation := fun sign i t ht => congrFun ((hsball ht).2.2 sign) i }
  have hAppend : Tendsto (fun p : ComplexSpace n × ComplexSpace q => Fin.append p.1 p.2)
      (𝓝 z) (𝓝 (complexify (Fin.append b root))) := by
    have happ : (fun p : ComplexSpace n × ComplexSpace q => Fin.append p.1 p.2) =
        (appendL ℂ ℂ n q : (ComplexSpace n × ComplexSpace q) → ComplexSpace (n + q)) :=
      funext fun p => (appendL_apply ℂ ℂ n q p).symm
    rw [happ, complexify_append]
    simpa only [appendL_apply, z] using (appendL ℂ ℂ n q).continuous.tendsto z
  have hcoefficient := hAppend.eventually (ordinaryTerminalEquation_agree P)
  have hsource : ∀ᶠ p in 𝓝 z, p.1 ∈ L.complexDomain :=
    continuous_fst.continuousAt.preimage_mem_nhds (L.complex_open.mem_nhds L.complex_contains)
  obtain ⟨V, hV, hVopen, hp⟩ := _root_.mem_nhds_iff.mp
    (hsource.and (hunique.and hcoefficient))
  refine ⟨L, V, hVopen, hp, fun sign t x htx hz => ?_⟩
  obtain ⟨ht, hu, ha⟩ := hV htx
  have hzero : ordinaryTerminalEquation P sign (Fin.append t x) = 0 := funext hz
  have hKCzero : KC (t, x) = 0 := by
    cases sign
    · exact hzero
    · exact ha.trans hzero
  refine ⟨ht, ?_⟩
  funext i
  have hx := congrFun ((hu.mp hKCzero).symm) i
  simpa only [L, complexInput, Fin.append_right] using hx

/-- The ordinary terminal graph of the regular limiting packet equation. -/
theorem exists_ordinary_terminal_limit : Nonempty (OrdinaryImplicitLimit P) := by
  obtain ⟨L, _, _, _, _⟩ := exists_ordinary_terminal_limit_with_uniqueness P
  exact ⟨L⟩

#print axioms exists_ordinary_terminal_limit_with_uniqueness
#print axioms exists_ordinary_terminal_limit

end Hilbert16.CleanRoom
