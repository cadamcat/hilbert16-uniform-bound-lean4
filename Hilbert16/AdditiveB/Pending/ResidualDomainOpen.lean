import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The residual parameter domain is open -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The domain is the set of `x` with `x.1.1 ∈ G.innerRoom upper q R`,
`x.1.2.1 ∈ G.domain upper q R`, `x.1.2.2 ∈ radialProfileBox …` and
`‖x.2 - S.stateCenter‖ < stateRadius`: an intersection of preimages of open sets under the
continuous projections. `G.innerRoom` and `additivePolygon` are given by strict inequalities
between continuous functions (`Complex.re`, `Complex.im`, `|·|`, `‖·‖`), so `isOpen_lt`;
`G.domain` is the polygon union two open balls; `radialProfileBox` is two strict norm
inequalities of continuous maps. The same openness facts are proved inside
`Hilbert16.AdditiveA.lateral_field_analytic` (`Hilbert16/AdditiveA/Pending/LateralFieldAnalytic.lean:99`);
copy those parts. -/
/-- The residual parameter domain is open. Source: `06-additive.tex:193–213`. -/
theorem isOpen_additiveBParameterDomain (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) :
    IsOpen (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) := by
  have hpoly : IsOpen (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
    dsimp [additivePolygon]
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
        {w : ℂ | G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im} :=
      isOpen_lt
        (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
        hright
    have heq : {w : ℂ | -G.factor * R < w.re ∧ w.re < G.factor * R ∧
        |w.im| < G.slope * (G.factor * R - |w.re|) ∧
        G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im)} =
      {w | -G.factor * R < w.re} ∩ ({w | w.re < G.factor * R} ∩
        ({w | |w.im| < G.slope * (G.factor * R - |w.re|)} ∩
          {w | G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im})) := by
      ext w
      rfl
    rw [heq]
    exact h1.inter (h2.inter (h3.inter h4))
  have hinner : IsOpen (G.innerRoom upper q R) := by
    dsimp [AdditiveLateralGeometry.innerRoom]
    have h1 : IsOpen {z : ℂ | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper} :=
      hpoly
    have h2 : IsOpen {z : ℂ | q / 2 < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have h3 : IsOpen {z : ℂ | ‖z‖ < 2 * q} :=
      isOpen_lt continuous_norm continuous_const
    have heq : {z : ℂ | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
        q / 2 < ‖z‖ ∧ ‖z‖ < 2 * q} =
      {z | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper} ∩
        ({z | q / 2 < ‖z‖} ∩ {z | ‖z‖ < 2 * q}) := by
      ext z
      rfl
    rw [heq]
    exact h1.inter (h2.inter h3)
  have hdomain : IsOpen (G.domain upper q R) := by
    simpa [AdditiveLateralGeometry.domain, additiveExtendedPolygon] using
      (hpoly.union Metric.isOpen_ball).union Metric.isOpen_ball
  have hbox : IsOpen
      (radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R) := by
    have hcont1 : Continuous
        (fun z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
          fun i : Fin (S.slow.count + 1) =>
            z (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by
      apply continuous_pi
      intro i
      exact (continuous_apply (Fin.castAdd S.ordinaryDimension i)).mul continuous_const
    have hcont2 : Continuous
        (fun z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
          (fun i : Fin S.ordinaryDimension =>
            z (Fin.natAdd (S.slow.count + 1) i)) -
            complexify S.parameterCenter) := by
      apply Continuous.sub
      · apply continuous_pi
        intro i
        exact continuous_apply (Fin.natAdd (S.slow.count + 1) i)
      · exact continuous_const
    have h1 : IsOpen {z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) |
        ‖fun i : Fin (S.slow.count + 1) =>
          z (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < profileRadius} :=
      isOpen_lt (continuous_norm.comp hcont1) continuous_const
    have h2 : IsOpen {z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) |
        ‖(fun i : Fin S.ordinaryDimension =>
          z (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter‖ < parameterRadius} :=
      isOpen_lt (continuous_norm.comp hcont2) continuous_const
    have heq : radialProfileBox S.slow (complexify S.parameterCenter)
        profileRadius parameterRadius R =
      {z | ‖fun i : Fin (S.slow.count + 1) =>
          z (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < profileRadius} ∩
      {z | ‖(fun i : Fin S.ordinaryDimension =>
          z (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter‖ < parameterRadius} := by
      ext z
      simp [radialProfileBox]
    rw [heq]
    exact h1.inter h2
  have h1 : IsOpen {x : AdditiveBPoint S | x.1.1 ∈ G.innerRoom upper q R} :=
    hinner.preimage (by fun_prop)
  have h2 : IsOpen {x : AdditiveBPoint S | x.1.2.1 ∈ G.domain upper q R} :=
    hdomain.preimage (by fun_prop)
  have h3 : IsOpen {x : AdditiveBPoint S |
      x.1.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        profileRadius parameterRadius R} :=
    hbox.preimage (by fun_prop)
  have h4 : IsOpen {x : AdditiveBPoint S | ‖x.2 - (S.stateCenter : ℂ)‖ < stateRadius} := by
    exact isOpen_lt
      (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const
  have heq : additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R =
      {x | x.1.1 ∈ G.innerRoom upper q R} ∩
        ({x | x.1.2.1 ∈ G.domain upper q R} ∩
          ({x | x.1.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
              profileRadius parameterRadius R} ∩
            {x | ‖x.2 - (S.stateCenter : ℂ)‖ < stateRadius})) := by
    ext x
    simp only [additiveBParameterDomain, mem_inter_iff]
    rfl
  rw [heq]
  exact h1.inter (h2.inter (h3.inter h4))

end Hilbert16.AdditiveB
