import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.LateralDomainNorm
import Hilbert16.AdditiveA.Pending.LateralPrimitive
import Hilbert16.AdditiveB.ResidualRecursion
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The diagonal residual equation has a zero-data solution -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

private lemma additiveSlowWeight_last (S : SlowProfileList) :
    additiveSlowWeight S (Fin.last S.count) = -1 := by
  have hlast : Fin.last S.count = Fin.natAdd S.count (0 : Fin 1) := by
    ext
    simp
  dsimp [additiveSlowWeight]
  rw [hlast, Fin.append_right]

private lemma lateralSlowProfiles_last (G : AdditiveLateralGeometry) (S : SlowProfileList)
    {p : ℕ} (upper : Bool) (q R : ℝ)
    (x : ℂ × ℂ × ComplexSpace (S.count + 1 + p)) :
    lateralSlowProfiles G S upper q R x (Fin.last S.count) =
      x.2.2 (Fin.castAdd p (Fin.last S.count)) *
        Complex.exp (-(G.logarithm upper q R x.2.1 - G.logarithm upper q R x.1)) := by
  dsimp [lateralSlowProfiles]
  rw [additiveSlowWeight_last]
  have hneg : ¬((0 : ℚ) < -1) := by norm_num
  simp only [hneg, ite_false]
  ring_nf

private lemma innerRoom_subset_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    G.innerRoom upper q R ⊆ G.domain upper q R := by
  intro z hz
  dsimp [AdditiveLateralGeometry.innerRoom] at hz
  dsimp [AdditiveLateralGeometry.domain, additiveExtendedPolygon]
  exact Or.inl (Or.inl hz.1)

private lemma lateralSlowProfiles_last_eq (G : AdditiveLateralGeometry) (S : SlowProfileList)
    {p : ℕ} (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (x : ℂ × ℂ × ComplexSpace (S.count + 1 + p))
    (hz : x.1 ∈ G.innerRoom upper q R) (hw : x.2.1 ∈ G.domain upper q R) :
    lateralSlowProfiles G S upper q R x (Fin.last S.count) =
      x.2.2 (Fin.castAdd p (Fin.last S.count)) * x.1 / x.2.1 := by
  rw [lateralSlowProfiles_last]
  have hz_dom : x.1 ∈ additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt G.vertexRadius q R upper :=
    innerRoom_subset_domain G upper q R hz
  have hw_dom : x.2.1 ∈ additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt G.vertexRadius q R upper := hw
  have hexpz := G.exponential upper q R x.1 hq hR hz_dom
  have hexpw := G.exponential upper q R x.2.1 hq hR hw_dom
  have hsub : -(G.logarithm upper q R x.2.1 - G.logarithm upper q R x.1) =
      G.logarithm upper q R x.1 - G.logarithm upper q R x.2.1 := by ring
  rw [hsub, Complex.exp_sub, hexpz, hexpw]
  ring

private lemma isOpen_additivePolygon (factor slope obstacle tilt q R : ℝ) (upper : Bool) :
    IsOpen (additivePolygon factor slope obstacle tilt q R upper) := by
  have h1 : IsOpen {w : ℂ | -factor * R < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < factor * R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | |w.im| < slope * (factor * R - |w.re|)} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul (continuous_const.sub
        (continuous_abs.comp Complex.continuous_re)))
  have hright : Continuous (fun w : ℂ => if upper then w.im else -w.im) := by
    cases upper
    · exact Complex.continuous_im.neg
    · exact Complex.continuous_im
  have h4 : IsOpen {w : ℂ | obstacle * q - tilt * |w.re| < if upper then w.im else -w.im} :=
    isOpen_lt
      (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
      hright
  have heq : additivePolygon factor slope obstacle tilt q R upper =
      {w : ℂ | -factor * R < w.re} ∩ {w | w.re < factor * R} ∩
      {w | |w.im| < slope * (factor * R - |w.re|)} ∩
      {w | obstacle * q - tilt * |w.re| < if upper then w.im else -w.im} := by
    ext w; simp [additivePolygon, and_assoc]
  rw [heq]
  exact ((h1.inter h2).inter h3).inter h4

private lemma isOpen_innerRoom (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    IsOpen (G.innerRoom upper q R) := by
  have hpoly : IsOpen (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :=
    isOpen_additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
  have h2 : IsOpen {z : ℂ | q / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have h3 : IsOpen {z : ℂ | ‖z‖ < 2 * q} := isOpen_lt continuous_norm continuous_const
  have heq : G.innerRoom upper q R =
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∩
      {z : ℂ | q / 2 < ‖z‖} ∩ {z | ‖z‖ < 2 * q} := by
    ext z
    change (z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
        q / 2 < ‖z‖ ∧ ‖z‖ < 2 * q) ↔
      ((z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
        q / 2 < ‖z‖) ∧ ‖z‖ < 2 * q)
    exact and_assoc.symm
  rw [heq]
  exact (hpoly.inter h2).inter h3

private lemma isOpen_radialProfileBox (S : SlowProfileList) {p : ℕ} (η : ComplexSpace p)
    (profileRadius parameterRadius R : ℝ) :
    IsOpen (radialProfileBox S η profileRadius parameterRadius R) := by
  have hcont1 : Continuous (fun z : ComplexSpace (S.count + 1 + p) =>
      fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (Fin.castAdd p i)).mul continuous_const
  have hcont2 : Continuous (fun z : ComplexSpace (S.count + 1 + p) =>
      (fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η) := by
    apply Continuous.sub
    · apply continuous_pi
      intro i
      exact continuous_apply (Fin.natAdd (S.count + 1) i)
    · exact continuous_const
  have h1 : IsOpen {z : ComplexSpace (S.count + 1 + p) |
      ‖fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ < profileRadius} :=
    isOpen_lt (continuous_norm.comp hcont1) continuous_const
  have h2 : IsOpen {z : ComplexSpace (S.count + 1 + p) |
      ‖(fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η‖ < parameterRadius} :=
    isOpen_lt (continuous_norm.comp hcont2) continuous_const
  have heq : radialProfileBox S η profileRadius parameterRadius R =
      {z | ‖fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ < profileRadius} ∩
      {z | ‖(fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η‖ < parameterRadius} := by
    ext z; rfl
  rw [heq]
  exact h1.inter h2

private abbrev CS (S : AdditiveBSpec) := ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)
private abbrev E (S : AdditiveBSpec) := CS S × ℂ

private def reshuffle (S : AdditiveBSpec) : AdditiveBPoint S ≃L[ℂ] ℂ × ℂ × E S :=
  (ContinuousLinearEquiv.prodAssoc ℂ ℂ (ℂ × CS S) ℂ).trans
    ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr
      (ContinuousLinearEquiv.prodAssoc ℂ ℂ (CS S) ℂ))

private lemma reshuffle_apply (S : AdditiveBSpec) (x : AdditiveBPoint S) :
    reshuffle S x = (x.1.1, x.1.2.1, (x.1.2.2, x.2)) := rfl

private lemma preimage_reshuffle_symm (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) :
    (reshuffle S).symm ⁻¹' (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) =
      G.innerRoom upper q R ×ˢ (G.domain upper q R ×ˢ
        (radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ×ˢ
          Metric.ball (S.stateCenter : ℂ) stateRadius)) := by
  ext ⟨z, w, a, u⟩
  simp only [mem_preimage, mem_prod, Metric.mem_ball, dist_eq_norm]
  change ((z, w, a), u) ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R ↔
    z ∈ G.innerRoom upper q R ∧ w ∈ G.domain upper q R ∧
    a ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ∧
    ‖u - (S.stateCenter : ℂ)‖ < stateRadius
  simp [additiveBParameterDomain]

private def proj_coord (S : AdditiveBSpec) (i : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
    (ℂ × ℂ × E S) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (CS S) ℂ).comp
      ((ContinuousLinearMap.snd ℂ ℂ (E S)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × E S))))

private def proj_z (S : AdditiveBSpec) : (ℂ × ℂ × E S) →L[ℂ] ℂ :=
  ContinuousLinearMap.fst ℂ ℂ (ℂ × E S)

private def proj_w (S : AdditiveBSpec) : (ℂ × ℂ × E S) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (E S)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × E S))

private def Φ (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (z w : ℂ) (a : CS S) : ℂ :=
  (additiveImbalance S μ : ℂ) * w +
    ((additiveImbalance S μ : ℂ) * a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z +
      (additiveFastPower S μ : ℂ)) * G.logarithm upper q R w

private lemma analyticAt_Φ (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (y : ℂ × ℂ × E S) (hy : y.2.1 ∈ G.domain upper q R) :
    AnalyticAt ℂ (fun x : ℂ × ℂ × E S => Φ S G upper q R μ x.1 x.2.1 x.2.2.1) y := by
  have hz : AnalyticAt ℂ (fun x : ℂ × ℂ × E S => x.1) y := (proj_z S).analyticAt y
  have hw : AnalyticAt ℂ (fun x : ℂ × ℂ × E S => x.2.1) y := (proj_w S).analyticAt y
  have hδ : AnalyticAt ℂ (fun x : ℂ × ℂ × E S =>
      x.2.2.1 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))) y :=
    (proj_coord S _).analyticAt y
  have hlog : AnalyticAt ℂ (G.logarithm upper q R) (proj_w S y) :=
    G.analytic upper q R hq hR y.2.1 hy
  have hlog_comp : AnalyticAt ℂ (fun x : ℂ × ℂ × E S => G.logarithm upper q R x.2.1) y :=
    hlog.compContinuousLinearMap (u := proj_w S)
  have hterm1 : AnalyticAt ℂ (fun x : ℂ × ℂ × E S => (additiveImbalance S μ : ℂ) * x.2.1) y :=
    analyticAt_const.mul hw
  have hterm2 : AnalyticAt ℂ (fun x : ℂ × ℂ × E S =>
      ((additiveImbalance S μ : ℂ) *
        x.2.2.1 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * x.1 +
        (additiveFastPower S μ : ℂ)) * G.logarithm upper q R x.2.1) y :=
    ((analyticAt_const.mul hδ).mul hz |>.add analyticAt_const).mul hlog_comp
  exact hterm1.add hterm2

private lemma analyticAt_exp_Φ (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (y : ℂ × ℂ × E S) (hy : y.2.1 ∈ G.domain upper q R) :
    AnalyticAt ℂ (fun x : ℂ × ℂ × E S => Complex.exp (Φ S G upper q R μ x.1 x.2.1 x.2.2.1)) y :=
  (analyticAt_Φ S G upper q R hq hR μ y hy).cexp'

private lemma analyticAt_exp_neg_Φ (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (y : ℂ × ℂ × E S) (hy : y.2.1 ∈ G.domain upper q R) :
    AnalyticAt ℂ (fun x : ℂ × ℂ × E S => Complex.exp (-Φ S G upper q R μ x.1 x.2.1 x.2.2.1)) y :=
  (analyticAt_Φ S G upper q R hq hR μ y hy).neg.cexp'

private lemma hasDerivAt_neg_Φ (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (z : ℂ) (w : ℂ) (hw : w ∈ G.domain upper q R) (a : CS S) :
    HasDerivAt (fun w' => -Φ S G upper q R μ z w' a)
      (-(additiveImbalance S μ : ℂ) -
        ((additiveImbalance S μ : ℂ) * a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z +
          (additiveFastPower S μ : ℂ)) * w⁻¹) w := by
  have h1 : HasDerivAt (fun w' => -(additiveImbalance S μ : ℂ) * w') (-(additiveImbalance S μ : ℂ)) w := by
    simpa using (hasDerivAt_id w).const_mul (-(additiveImbalance S μ : ℂ))
  have hlog : HasDerivAt (G.logarithm upper q R) w⁻¹ w := G.derivative upper q R w hq hR hw
  have h2 : HasDerivAt (fun w' =>
      -(((additiveImbalance S μ : ℂ) * a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z +
        (additiveFastPower S μ : ℂ))) * G.logarithm upper q R w')
      (-(((additiveImbalance S μ : ℂ) * a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z +
        (additiveFastPower S μ : ℂ))) * w⁻¹) w := by
    exact hlog.const_mul _
  have hsum := h1.add h2
  have heq : (fun w' => -Φ S G upper q R μ z w' a) =
      (fun w' => -(additiveImbalance S μ : ℂ) * w' +
        -(((additiveImbalance S μ : ℂ) * a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z +
          (additiveFastPower S μ : ℂ))) * G.logarithm upper q R w') := by
    ext w'
    dsimp [Φ]
    ring
  rw [heq]
  convert hsum using 1
  ring

private lemma hasDerivAt_solution (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (z w : ℂ) (hz : z ∈ G.innerRoom upper q R) (hw : w ∈ G.domain upper q R) (a : CS S) (u : ℂ)
    (F : ℂ × ℂ × E S → ℂ) (f : AdditiveBPoint S → ℂ)
    (hF : HasDerivAt (fun w' => F (z, w', (a, u)))
      (Complex.exp (Φ S G upper q R μ z w a) * f ((z, w, a), u)) w) :
    HasDerivAt (fun w' => Complex.exp (-Φ S G upper q R μ z w' a) * F (z, w', (a, u)))
      (f ((z, w, a), u) -
        ((additiveImbalance S μ : ℂ) *
          (1 + lateralSlowProfiles G S.slow upper q R (z, w, a) (Fin.last S.slow.count)) +
          (additiveFastPower S μ : ℂ) / w) *
        (Complex.exp (-Φ S G upper q R μ z w a) * F (z, w, (a, u)))) w := by
  have hΦ' := hasDerivAt_neg_Φ S G upper q R hq hR μ z w hw a
  have hexp' := hΦ'.cexp
  have hprod := hexp'.mul hF
  have hZ := lateralSlowProfiles_last_eq G S.slow upper q R hq hR (z, w, a) hz hw
  have hmul_cancel : Complex.exp (-Φ S G upper q R μ z w a) * (Complex.exp (Φ S G upper q R μ z w a) * f ((z, w, a), u)) =
      f ((z, w, a), u) := by
    rw [← mul_assoc, ← Complex.exp_add]
    have : -Φ S G upper q R μ z w a + Φ S G upper q R μ z w a = 0 := neg_add_cancel _
    rw [this, Complex.exp_zero, one_mul]
  have h_alg : Complex.exp (-Φ S G upper q R μ z w a) *
        (-(additiveImbalance S μ : ℂ) -
          ((additiveImbalance S μ : ℂ) * a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z +
            (additiveFastPower S μ : ℂ)) * w⁻¹) * F (z, w, (a, u)) +
      Complex.exp (-Φ S G upper q R μ z w a) * (Complex.exp (Φ S G upper q R μ z w a) * f ((z, w, a), u)) =
      f ((z, w, a), u) -
        ((additiveImbalance S μ : ℂ) *
          (1 + lateralSlowProfiles G S.slow upper q R (z, w, a) (Fin.last S.slow.count)) +
          (additiveFastPower S μ : ℂ) / w) *
        (Complex.exp (-Φ S G upper q R μ z w a) * F (z, w, (a, u))) := by
    rw [hmul_cancel, hZ]
    ring
  rw [h_alg] at hprod
  exact hprod

private lemma boundary_vertex_eq (G : AdditiveLateralGeometry) (R : ℝ) (Δ : ℤ) :
    let ε : ℝ := if 0 < Δ then -1 else 1
    ((ε * (G.factor * R) : ℝ) : ℂ) =
      ((if 0 < Δ then -(G.factor * R) else G.factor * R : ℝ) : ℂ) := by
  dsimp
  split_ifs <;> push_cast <;> ring

private lemma analyticOnNhd_t (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (profileRadius parameterRadius stateRadius : ℝ)
    (F : ℂ × ℂ × E S → ℂ)
    (hF_analytic : AnalyticOnNhd ℂ F
      (G.innerRoom upper q R ×ˢ (G.domain upper q R ×ˢ
        (radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ×ˢ
          Metric.ball (S.stateCenter : ℂ) stateRadius)))) :
    AnalyticOnNhd ℂ (fun x : AdditiveBPoint S =>
      Complex.exp (-Φ S G upper q R μ x.1.1 x.1.2.1 x.1.2.2) * F (reshuffle S x))
      (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) := by
  intro x hx
  have hx_dom : x.1.2.1 ∈ G.domain upper q R := hx.2.1
  have hmem : reshuffle S x ∈ G.innerRoom upper q R ×ˢ (G.domain upper q R ×ˢ
      (radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ×ˢ
        Metric.ball (S.stateCenter : ℂ) stateRadius)) := by
    simp only [mem_prod, Metric.mem_ball, dist_eq_norm]
    exact ⟨hx.1, hx_dom, hx.2.2.1, hx.2.2.2⟩
  have hF_at : AnalyticAt ℂ F (reshuffle S x) := hF_analytic _ hmem
  have hF_comp : AnalyticAt ℂ (fun y => F (reshuffle S y)) x :=
    hF_at.compContinuousLinearMap (u := (reshuffle S).toContinuousLinearMap)
  have hexp_at : AnalyticAt ℂ (fun y : ℂ × ℂ × E S => Complex.exp (-Φ S G upper q R μ y.1 y.2.1 y.2.2.1)) (reshuffle S x) :=
    analyticAt_exp_neg_Φ S G upper q R hq hR μ (reshuffle S x) hx_dom
  have hexp_comp : AnalyticAt ℂ (fun y => Complex.exp (-Φ S G upper q R μ y.1.1 y.1.2.1 y.1.2.2)) x :=
    hexp_at.compContinuousLinearMap (u := (reshuffle S).toContinuousLinearMap)
  exact hexp_comp.mul hF_comp

private def f_prim (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (f : AdditiveBPoint S → ℂ) (y : ℂ × ℂ × E S) : ℂ :=
  Complex.exp (Φ S G upper q R μ y.1 y.2.1 y.2.2.1) * f ((reshuffle S).symm y)

private lemma analyticOnNhd_f_prim (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (profileRadius parameterRadius stateRadius : ℝ) (f : AdditiveBPoint S → ℂ)
    (hf : AnalyticOnNhd ℂ f
      (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)) :
    AnalyticOnNhd ℂ (f_prim S G upper q R μ f)
      (G.innerRoom upper q R ×ˢ (G.domain upper q R ×ˢ
        (radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ×ˢ
          Metric.ball (S.stateCenter : ℂ) stateRadius))) := by
  intro y hy
  have hy_dom : y.2.1 ∈ G.domain upper q R := hy.2.1
  have hexp : AnalyticAt ℂ (fun x : ℂ × ℂ × E S => Complex.exp (Φ S G upper q R μ x.1 x.2.1 x.2.2.1)) y :=
    analyticAt_exp_Φ S G upper q R hq hR μ y hy_dom
  have hpre : (reshuffle S).symm y ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R := by
    change y ∈ (reshuffle S).symm ⁻¹' (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)
    rw [preimage_reshuffle_symm]
    exact hy
  have hf_at : AnalyticAt ℂ (fun x => f ((reshuffle S).symm x)) y :=
    (hf _ hpre).compContinuousLinearMap (u := (reshuffle S).symm.toContinuousLinearMap)
  exact hexp.mul hf_at

/-- For an imbalanced index and an analytic forcing on the residual domain, the diagonal
equation has an analytic solution vanishing at the decaying vertex.
Source: `06-additive.tex:262–265,333–347`. -/
theorem exists_residualSolves (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool)
    (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (hμ : additiveImbalance S μ ≠ 0) (f : AdditiveBPoint S → ℂ)
    (hf : AnalyticOnNhd ℂ f
      (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)) :
    ∃ t, ResidualSolves S G profileRadius parameterRadius stateRadius upper q R μ f t := by
  have _ := hμ
  let ε : ℝ := if 0 < additiveImbalance S μ then -1 else 1
  have hε : ε = -1 ∨ ε = 1 := by
    by_cases h : 0 < additiveImbalance S μ
    · left; simp [ε, h]
    · right; simp [ε, h]
  have hZ : IsOpen (G.innerRoom upper q R) := isOpen_innerRoom G upper q R
  have hA : IsOpen (radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ×ˢ
      Metric.ball (S.stateCenter : ℂ) stateRadius) :=
    (isOpen_radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R).prod
      Metric.isOpen_ball
  have hfprim := analyticOnNhd_f_prim S G upper q R hq hR μ profileRadius parameterRadius stateRadius f hf
  obtain ⟨F, hF_an, hF_deriv, hF_zero⟩ :=
    exists_lateral_primitive G hG upper q R hq hR ε hε (E := E S) hZ hA hfprim
  let t : AdditiveBPoint S → ℂ := fun x =>
    Complex.exp (-Φ S G upper q R μ x.1.1 x.1.2.1 x.1.2.2) * F (reshuffle S x)
  refine ⟨t, ?_, ?_, ?_⟩
  · exact analyticOnNhd_t S G upper q R hq hR μ profileRadius parameterRadius stateRadius F hF_an
  · intro x hx
    have hmem : reshuffle S x ∈ G.innerRoom upper q R ×ˢ (G.domain upper q R ×ˢ
        (radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ×ˢ
          Metric.ball (S.stateCenter : ℂ) stateRadius)) := by
      simp only [mem_prod, Metric.mem_ball, dist_eq_norm]
      exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
    have hd := hF_deriv (reshuffle S x) hmem
    dsimp [f_prim] at hd
    have hder := hasDerivAt_solution S G upper q R hq hR μ x.1.1 x.1.2.1 hx.1 hx.2.1 x.1.2.2 x.2 F f hd
    exact hder
  · intro z a u hz ha hu
    have hu_ball : u ∈ Metric.ball (S.stateCenter : ℂ) stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    have ha_mem : (a, u) ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R ×ˢ
        Metric.ball (S.stateCenter : ℂ) stateRadius := ⟨ha, hu_ball⟩
    have hzero := hF_zero z hz (a, u) ha_mem
    dsimp [t]
    have hvert := boundary_vertex_eq G R (additiveImbalance S μ)
    dsimp [ε] at hvert
    change Complex.exp _ * F (reshuffle S ((z, (if 0 < additiveImbalance S μ then -(G.factor * R) else G.factor * R : ℝ), a), u)) = 0
    rw [reshuffle_apply]
    dsimp
    rw [← hvert, hzero, mul_zero]

end Hilbert16.AdditiveB
