import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the lateral profiles and of the field on the lateral domain -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem lateral_cauSeq_tendsto_limit {β : Type*} [NormedRing β]
    [hn : IsAbsoluteValue (norm : β → ℝ)] (f : CauSeq β norm)
    [CauSeq.IsComplete β norm] : Tendsto f atTop (𝓝 f.lim) :=
  tendsto_nhds.mpr <| by
    intro s os lfs
    suffices ∃ a : ℕ, ∀ b : ℕ, b ≥ a → f b ∈ s by simpa using this
    rcases Metric.isOpen_iff.1 os _ lfs with ⟨ε, ⟨hε, hεs⟩⟩
    obtain ⟨N, hN⟩ := Setoid.symm (CauSeq.equiv_lim f) _ hε
    refine ⟨N, fun b hb => hεs ?_⟩
    dsimp [Metric.ball]
    rw [dist_comm, dist_eq_norm]
    exact hN b hb

private theorem lateral_exp_series_summable (z : ℂ) :
    Summable (fun n : ℕ => z ^ n / n.factorial) := by
  let f : ℕ → ℂ := fun n => z ^ n / n.factorial
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1 / 2 : ℝ) < 1) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖z‖)
  filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
  have hden : 2 * ‖z‖ < ((n + 1 : ℕ) : ℝ) := by
    exact lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
  have hratio : ‖z‖ / ((n + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hfactor : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ n
  have hnorm : ‖f (n + 1)‖ = (‖z‖ / ((n + 1 : ℕ) : ℝ)) * ‖f n‖ := by
    dsimp [f]
    rw [pow_succ, hfactor]
    simp only [norm_div, norm_mul, norm_pow, norm_natCast]
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfact0 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn0, hfact0]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)

private theorem lateral_exp_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / n.factorial) (Complex.exp z) := by
  have hsum := lateral_exp_series_summable z
  have hlim : Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, z ^ m / m.factorial)
      atTop (𝓝 (Complex.exp z)) := by
    rw [Complex.exp]
    change Tendsto (Complex.exp' z) atTop (𝓝 (Complex.exp' z).lim)
    exact lateral_cauSeq_tendsto_limit (Complex.exp' z)
  have hsumlim := hsum.hasSum.tendsto_sum_nat
  have heq : Complex.exp z = ∑' n : ℕ, z ^ n / n.factorial :=
    tendsto_nhds_unique hlim hsumlim
  rw [heq]
  exact hsum.hasSum

private theorem lateral_exp_analytic (z : ℂ) : AnalyticAt ℂ Complex.exp z := by
  let c : ℕ → ℂ := fun n => Complex.exp z / n.factorial
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  refine (HasFPowerSeriesAt.analyticAt (p := p) ?_)
  rw [hasFPowerSeriesAt_iff']
  apply Filter.Eventually.of_forall
  intro w
  have h := lateral_exp_hasSum (w - z)
  have hmul := h.mul_left (Complex.exp z)
  have hval : Complex.exp z * Complex.exp (w - z) = Complex.exp w := by
    calc
      Complex.exp z * Complex.exp (w - z) = Complex.exp (z + (w - z)) :=
        (Complex.exp_add z (w - z)).symm
      _ = Complex.exp w := by congr 1; ring
  convert hmul using 1
  · funext n
    have hcoeff : p.coeff n = c n := by simp [p]
    rw [hcoeff]
    simp [c, smul_eq_mul, div_eq_mul_inv]
    ring
  · exact hval.symm

/- Proof sketch. Openness: `G.innerRoom` is open (strict inequalities in continuous
functions, intersected with the open polygon), `G.domain` is a union of an open polygon and
two open balls, `radialProfileBox` is a preimage of open balls under continuous maps. Profiles: `x ↦ x.2.2 (Fin.castAdd _ i)`
is continuous linear, and `x ↦ G.logarithm upper q R x.2.1` and `x ↦ G.logarithm upper q R x.1`
are analytic on the parameter domain (`G.analytic` composed with `x ↦ x.2.1`, `x ↦ x.1`;
`x.1 ∈ innerRoom ⊆ polygon ⊆ domain`); compose with `Complex.exp` and multiply. Field: the
map `y ↦ additiveAArguments G S upper q R y.1 y.2` is analytic coordinatewise (`Fin.append`
coordinates are profiles, `y.2`, or linear coordinates; use `AnalyticAt.pi`-style
`analyticAt_pi_iff` and `Fin.addCases`), lands in `S.field.domain` by `hfield`, and
`S.field.analytic` composes (`AnalyticAt.comp`). -/
/-- The inner room, the extended polygon and the profile box are open, every lateral slow profile is analytic on it,
and the field is analytic in the lateral argument and the state on the field's
state disk. Source: `06-additive.tex:43–61,206–213`. -/
theorem lateral_field_analytic (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius : ℝ) (upper : Bool) (q R : ℝ) (hq : G.threshold < q)
    (hR : 4 * q < R) (hfield : LateralFieldRoom S G profileRadius parameterRadius) :
    IsOpen (G.innerRoom upper q R) ∧ IsOpen (G.domain upper q R) ∧
      IsOpen (radialProfileBox S.slow (complexify S.parameterCenter) profileRadius
        parameterRadius R) ∧
      (∀ i, AnalyticOnNhd ℂ (fun x => lateralSlowProfiles G S.slow upper q R x i)
        (additiveAParameterDomain G S profileRadius parameterRadius upper q R)) ∧
      AnalyticOnNhd ℂ
        (fun y : AdditiveLateralPoint S × ℂ => additiveAFieldValue G S upper q R y.1 y.2)
        {y | y.1 ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R ∧
          ‖y.2‖ < S.stateRadius} := by
  have hpoly' : IsOpen
      ({w : ℂ | -G.factor * R < w.re} ∩ {w | w.re < G.factor * R} ∩
        {w | |w.im| < G.slope * (G.factor * R - |w.re|)} ∩
        {w | G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im}) := by
    have h1 : IsOpen {w : ℂ | -G.factor * R < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {w : ℂ | w.re < G.factor * R} :=
      isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {w : ℂ | |w.im| < G.slope * (G.factor * R - |w.re|)} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im)
        (continuous_const.mul (continuous_const.sub
          (continuous_abs.comp Complex.continuous_re)))
    have hright : Continuous (fun w : ℂ => if upper then w.im else -w.im) := by
      cases upper
      · exact Complex.continuous_im.neg
      · exact Complex.continuous_im
    have h4 : IsOpen
        {w : ℂ | G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im} := by
      exact isOpen_lt
        (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
        hright
    exact ((h1.inter h2).inter h3).inter h4
  have hpoly : IsOpen (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
    rw [show additivePolygon G.factor G.slope G.obstacle G.tilt q R upper =
      ({w : ℂ | -G.factor * R < w.re} ∩ {w | w.re < G.factor * R} ∩
        {w | |w.im| < G.slope * (G.factor * R - |w.re|)} ∩
        {w | G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im}) by
          ext w; simp [additivePolygon, and_assoc]]
    exact hpoly'
  have hinnerSet : G.innerRoom upper q R =
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∩
        {z : ℂ | q / 2 < ‖z‖} ∩ {z | ‖z‖ < 2 * q} := by
    ext z
    change (z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
        q / 2 < ‖z‖ ∧ ‖z‖ < 2 * q) ↔
      ((z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
        q / 2 < ‖z‖) ∧ ‖z‖ < 2 * q)
    exact and_assoc.symm
  have hinner : IsOpen (G.innerRoom upper q R) := by
    rw [hinnerSet]
    exact (hpoly.inter (isOpen_lt continuous_const continuous_norm)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hdomain : IsOpen (G.domain upper q R) := by
    simpa [AdditiveLateralGeometry.domain, additiveExtendedPolygon] using
      (hpoly.union Metric.isOpen_ball).union Metric.isOpen_ball
  have hprofileMap : Continuous (fun z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
      fun i : Fin (S.slow.count + 1) => z (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (Fin.castAdd S.ordinaryDimension i)).mul continuous_const
  have hparameterMap : Continuous
      (fun z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
        (fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter) := by
    apply Continuous.sub
    · apply continuous_pi
      intro i
      exact continuous_apply (Fin.natAdd (S.slow.count + 1) i)
    · exact continuous_const
  have hbox : IsOpen (radialProfileBox S.slow (complexify S.parameterCenter)
      profileRadius parameterRadius R) := by
    have hboxSet : radialProfileBox S.slow (complexify S.parameterCenter)
        profileRadius parameterRadius R =
      {z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) |
        ‖fun i : Fin (S.slow.count + 1) => z (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < profileRadius} ∩
      {z | ‖(fun i : Fin S.ordinaryDimension =>
        z (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < parameterRadius} := by
      ext z
      simp [radialProfileBox]
    rw [hboxSet]
    exact (isOpen_lt (continuous_norm.comp hprofileMap) continuous_const).inter
      (isOpen_lt (continuous_norm.comp hparameterMap) continuous_const)
  have hcoord (x : AdditiveLateralPoint S) (i : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
      AnalyticAt ℂ (fun y : AdditiveLateralPoint S => y.2.2 i) x := by
    let so : AdditiveLateralPoint S →L[ℂ]
        (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
      ContinuousLinearMap.snd ℂ ℂ
        (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    let si : ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →L[ℂ]
        ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
      ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    let pr : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj i
    change AnalyticAt ℂ (pr ∘ si ∘ so) x
    exact (pr.analyticAt _).comp ((si.analyticAt _).comp (so.analyticAt _))
  have hclock (x : AdditiveLateralPoint S) :
      AnalyticAt ℂ (fun y : AdditiveLateralPoint S => y.2.1) x := by
    let so : AdditiveLateralPoint S →L[ℂ] (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :=
      ContinuousLinearMap.snd ℂ ℂ
        (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    let pr : ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →L[ℂ] ℂ :=
      ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    change AnalyticAt ℂ (pr ∘ so) x
    exact (pr.analyticAt _).comp (so.analyticAt _)
  have hbase (x : AdditiveLateralPoint S) (hx :
      x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R) :
      AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
        G.logarithm upper q R y.2.1) x := by
    have hcomp := (G.analytic upper q R hq hR).comp
      (fun (y : AdditiveLateralPoint S) (_hy :
        y ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R) => hclock y)
      (fun (y : AdditiveLateralPoint S) (hy :
        y ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R) => hy.2.1)
    simpa only [Function.comp_def] using hcomp x hx
  have hinnerLog (x : AdditiveLateralPoint S) (hx :
      x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R) :
      AnalyticAt ℂ (fun y : AdditiveLateralPoint S => G.logarithm upper q R y.1) x := by
    have hproj : AnalyticAt ℂ (fun y : AdditiveLateralPoint S => y.1) x := by
      change AnalyticAt ℂ
        (ContinuousLinearMap.fst ℂ ℂ
          (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))) x
      exact (ContinuousLinearMap.fst ℂ ℂ
        (ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))).analyticAt x
    have hlog : AnalyticAt ℂ (G.logarithm upper q R) x.1 :=
      (G.analytic upper q R hq hR) x.1 (Or.inl (Or.inl hx.1.1))
    exact AnalyticAt.comp (g := G.logarithm upper q R)
      (f := fun y : AdditiveLateralPoint S => y.1) (x := x) hlog hproj
  have hprofiles : ∀ i, AnalyticOnNhd ℂ
      (fun x => lateralSlowProfiles G S.slow upper q R x i)
      (additiveAParameterDomain G S profileRadius parameterRadius upper q R) := by
    intro i x hx
    dsimp [lateralSlowProfiles]
    have hcoeff : AnalyticAt ℂ (fun y : AdditiveLateralPoint S =>
        y.2.2 (Fin.castAdd S.ordinaryDimension i)) x := hcoord x (Fin.castAdd S.ordinaryDimension i)
    have hclockLog := hbase x hx
    have hinnerLog := hinnerLog x hx
    have hlog : AnalyticAt ℂ
        (fun y : AdditiveLateralPoint S =>
          if 0 < additiveSlowWeight S.slow i then G.logarithm upper q R y.2.1
          else G.logarithm upper q R y.2.1 - G.logarithm upper q R y.1) x := by
      split_ifs
      · exact hclockLog
      · exact hclockLog.sub hinnerLog
    have harg : AnalyticAt ℂ
        (fun y : AdditiveLateralPoint S => (additiveSlowWeight S.slow i : ℂ) *
          (if 0 < additiveSlowWeight S.slow i then G.logarithm upper q R y.2.1
          else G.logarithm upper q R y.2.1 - G.logarithm upper q R y.1)) x :=
      analyticAt_const.mul hlog
    have hexp : AnalyticAt ℂ (Complex.exp ∘ fun y : AdditiveLateralPoint S =>
        (additiveSlowWeight S.slow i : ℂ) *
          (if 0 < additiveSlowWeight S.slow i then G.logarithm upper q R y.2.1
          else G.logarithm upper q R y.2.1 - G.logarithm upper q R y.1)) x := by
      exact (lateral_exp_analytic _).comp harg
    exact hcoeff.mul hexp
  have hfieldAnalytic : AnalyticOnNhd ℂ
      (fun y : AdditiveLateralPoint S × ℂ =>
        S.field.value (additiveAArguments G S upper q R y.1 y.2))
      {y | y.1 ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R ∧
        ‖y.2‖ < S.stateRadius} := by
    intro y hy
    have hargs : AnalyticAt ℂ
        (fun z : AdditiveLateralPoint S × ℂ => additiveAArguments G S upper q R z.1 z.2) y := by
      apply analyticAt_pi_iff.mpr
      intro j
      change AnalyticAt ℂ (fun z : AdditiveLateralPoint S × ℂ =>
        (Fin.append (Fin.append
          (fun i => lateralSlowProfiles G S.slow upper q R z.1 (Fin.castAdd 1 i))
          (fun _ : Fin 1 => z.2))
          (fun i => z.1.2.2 (Fin.natAdd (S.slow.count + 1) i))) j) y
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · have hfst : AnalyticAt ℂ (fun z : AdditiveLateralPoint S × ℂ => z.1) y :=
            (ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ).analyticAt y
          simpa only [Fin.append_left, Fin.append_right, Fin.addCases_left, Fin.addCases_right,
            Function.comp_def] using
            (hprofiles (Fin.castAdd 1 i) y.1 hy.1).comp hfst
        · simp only [Fin.append_left, Fin.append_right]
          exact (ContinuousLinearMap.snd ℂ (AdditiveLateralPoint S) ℂ).analyticAt y
      · have hfst : AnalyticAt ℂ (fun z : AdditiveLateralPoint S × ℂ => z.1) y :=
          (ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ).analyticAt y
        simpa only [Fin.append_left, Fin.append_right, Fin.addCases_left, Fin.addCases_right,
          Function.comp_def] using
          (hcoord y.1 (Fin.natAdd (S.slow.count + 1) i)).comp hfst
    have hpoint : additiveAArguments G S upper q R y.1 y.2 ∈ S.field.domain :=
      hfield upper q R y.1 y.2 hq hR hy.1 hy.2
    have hval := AnalyticAt.comp (g := S.field.value)
      (f := fun z : AdditiveLateralPoint S × ℂ => additiveAArguments G S upper q R z.1 z.2)
      (x := y) (S.field.analytic _ hpoint) hargs
    simpa only [Function.comp_def, additiveAFieldValue] using hval
  exact ⟨hinner, hdomain, hbox, hprofiles, hfieldAnalytic⟩

end Hilbert16.AdditiveA
