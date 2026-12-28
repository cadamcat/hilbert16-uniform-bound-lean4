import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.RectFieldReal
/-!
# The base flow of a rectified layer solution solves the original layer equation
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `(η, s, y s) ∈ S.base.largerDomain` (`S.base.room`; `|y s - c| < R.stateRadius < S.base.stateRadius` by `R.state_inside`, parameter likewise), so `S.base.flow` is differentiable there (`S.base.flow_analytic`). Chain rule along `t ↦ (η, t, y t)`: the time partial is `S.base.field.realValue (t, flow, η)` (`S.base.solution`), the state partial is `d = (deriv (R.flow (s, ·, η)) y).re` (`rectFlow_deriv_real`), which is the full complex derivative (imaginary part zero) and is nonzero (`R.flow_regular`). By `R.field_identity` and `R.flow_real` the rectified field at this real point is `d⁻¹ * S.field.value P` with `P` the coercion of the real point of `layerRealField` (the profile at `D = q s` is the coercion of `Fin.append (layerProfiles S.left q s e) (layerProfiles S.right q (1 - s) d)`, `Complex.ofReal_exp`), and `S.field.value P` is real. So `d * (q * d⁻¹ * W) = q * W`. -/

private theorem complexify_fin_append {m n : ℕ} (x : Space m) (y : Space n) :
    complexify (Fin.append x y) = Fin.append (complexify x) (complexify y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [complexify, Fin.append_left]
  · simp [complexify, Fin.append_right]
/-- If the real state `y` solves the rectified layer equation in the slow time, then the base flow of `y` solves the original layer equation. -/
theorem baseFlow_layer_hasDerivWithinAt {S : LayerSpec} (R : LayerRectification S) {q : ℝ}
    {e : Space S.left.count} {d : Space S.right.count} {η : Space S.ordinaryDimension}
    {y : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hbox : ((s : ℂ), (y s : ℂ), complexify η) ∈ rectBox R)
    (hfast : ‖layerFastProfile S (q : ℂ) ((q * s : ℝ) : ℂ)
      (complexify e, complexify d, (0 : ℂ), complexify η)‖ < R.fastRadius)
    (hy : HasDerivWithinAt y (q * (R.field (((s : ℂ), (y s : ℂ), complexify η),
      layerFastProfile S (q : ℂ) ((q * s : ℝ) : ℂ)
        (complexify e, complexify d, (0 : ℂ), complexify η))).re) (Ici s) s) :
    HasDerivWithinAt (fun t => S.base.flow (η, t, y t))
      (layerRealField S q e d η s (S.base.flow (η, s, y s))) (Ici s) s := by
  let x : OneRatePoint S.ordinaryDimension :=
    ((s : ℂ), (y s : ℂ), complexify η)
  let E : ComplexSpace (layerFastDimension S) :=
    layerFastProfile S (q : ℂ) ((q * s : ℝ) : ℂ)
      (complexify e, complexify d, (0 : ℂ), complexify η)
  have hbox0 := hbox
  rcases hbox with ⟨htime, hstateBox, hparameterBox⟩
  have hparameterSmall : ‖η - S.base.parameterCenter‖ < R.parameterRadius := by
    apply (pi_norm_lt_iff R.parameter_positive).2
    intro i
    have hi := (pi_norm_lt_iff R.parameter_positive).1 hparameterBox i
    have hi' := hi
    simp only [complexify, Pi.sub_apply] at hi'
    rw [← Complex.ofReal_sub] at hi'
    norm_cast at hi'
  have hstateSmall : |y s - S.base.stateCenter| < R.stateRadius := by
    have hstateBox' := hstateBox
    rw [← Complex.ofReal_sub] at hstateBox'
    norm_cast at hstateBox'
  have hparameterRadiusLe : R.parameterRadius ≤ S.base.parameterRadius := by
    linarith [R.parameter_inside, R.parameter_positive, S.base.parameterRadius_positive]
  have hstateRadiusLe : R.stateRadius ≤ S.base.stateRadius := by
    linarith [R.state_inside, R.state_positive, S.base.stateRadius_positive]
  have hparameterRoom : ‖η - S.base.parameterCenter‖ < S.base.parameterRadius :=
    lt_of_lt_of_le hparameterSmall hparameterRadiusLe
  have hstateRoom : |y s - S.base.stateCenter| < S.base.stateRadius :=
    lt_of_lt_of_le hstateSmall hstateRadiusLe
  have hbaseDomain : (η, s, y s) ∈ S.base.largerDomain :=
    S.base.room η (y s) s hparameterRoom hstateRoom hs

  let δ : ℝ := fderiv ℝ S.base.flow (η, s, y s) (0, 0, 1)
  have hbaseF : HasFDerivAt S.base.flow
      (fderiv ℝ S.base.flow (η, s, y s)) (η, s, y s) :=
    (S.base.flow_analytic _ hbaseDomain).differentiableAt.hasFDerivAt
  have hstatePath : HasDerivAt (fun z : ℝ => (η, s, z)) (0, 0, 1) (y s) := by
    simpa using
      (hasDerivAt_const (y s) η).prodMk
        ((hasDerivAt_const (y s) s).prodMk (hasDerivAt_id (y s)))
  have hstate : HasDerivAt (fun z : ℝ => S.base.flow (η, s, z)) δ (y s) := by
    simpa [δ, Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt (x := y s) hbaseF hstatePath

  let f : ℂ → ℂ := fun z => R.flow ((s : ℂ), z, complexify η)
  have hcomplexF : HasFDerivAt R.flow (fderiv ℂ R.flow x) x :=
    (R.flow_analytic x hbox0).differentiableAt.hasFDerivAt
  have hcomplexPath : HasDerivAt
      (fun z : ℂ => ((s : ℂ), z, complexify η)) (0, 1, 0) (y s : ℂ) := by
    simpa using
      (hasDerivAt_const (y s : ℂ) (s : ℂ)).prodMk
        ((hasDerivAt_id (y s : ℂ)).prodMk
          (hasDerivAt_const (y s : ℂ) (complexify η)))
  have hcomplex : HasDerivAt f
      (fderiv ℂ R.flow x (0, 1, 0)) (y s : ℂ) := by
    simpa [f, x, Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt (x := (y s : ℂ)) hcomplexF hcomplexPath

  have hstateNeighborhood :
      (fun z : ℝ => (z : ℂ)) ⁻¹' Metric.ball (S.base.stateCenter : ℂ) R.stateRadius ∈
        nhds (y s) := by
    apply (Metric.isOpen_ball.preimage Complex.continuous_ofReal).mem_nhds
    simpa [Metric.mem_ball, dist_eq_norm] using hstateBox
  have hboxEventually : ∀ᶠ z : ℝ in nhds (y s),
      ((s : ℂ), (z : ℂ), complexify η) ∈ rectBox R := by
    filter_upwards [hstateNeighborhood] with z hz
    exact ⟨htime, by simpa [Metric.mem_ball, dist_eq_norm] using hz, hparameterBox⟩
  have hrealAgreement :
      (fun z : ℝ => f (z : ℂ)) =ᶠ[nhds (y s)]
        (fun z => (S.base.flow (η, s, z) : ℂ)) := by
    filter_upwards [hboxEventually] with z hz
    simpa [f] using R.flow_real s z η hz
  have hcomplexDef : HasDerivAt f (deriv f (y s : ℂ)) (y s : ℂ) :=
    hcomplex.differentiableAt.hasDerivAt
  have hcomplexReal : HasDerivAt (fun z : ℝ => f (z : ℂ))
      (deriv f (y s : ℂ)) (y s) := hcomplexDef.comp_ofReal
  have hbaseComplex : HasDerivAt
      (fun z : ℝ => (S.base.flow (η, s, z) : ℂ)) (δ : ℂ) (y s) :=
    hstate.ofReal_comp
  have hcomplexMatches : deriv f (y s : ℂ) = (δ : ℂ) :=
    (hcomplexReal.congr_of_eventuallyEq hrealAgreement.symm).unique hbaseComplex

  have hflowValue : R.flow x = (S.base.flow (η, s, y s) : ℂ) :=
    R.flow_real s (y s) η hbox0
  have hcomplexDerivativeNe : deriv f (y s : ℂ) ≠ 0 := by
    intro hzero
    apply R.flow_regular x hbox0
    simpa [f, x] using hzero
  have hδNe : δ ≠ 0 := by
    intro hzero
    apply hcomplexDerivativeNe
    rw [hcomplexMatches, hzero]
    simp

  let realArgs : Space (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => s) (layerProfiles S.left q s e))
      (layerProfiles S.right q (1 - s) d))
      (fun _ : Fin 1 => S.base.flow (η, s, y s))) η
  let complexArgs : ComplexSpace (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => (s : ℂ))
      (fun i => E (Fin.castAdd S.right.count i)))
      (fun i => E (Fin.natAdd S.left.count i)))
      (fun _ : Fin 1 => R.flow x)) (complexify η)

  have hleftProfile :
      (fun i => E (Fin.castAdd S.right.count i)) =
        complexify (layerProfiles S.left q s e) := by
    funext i
    have hexp : -(S.left.weight i : ℂ) * ((q * s : ℝ) : ℂ) =
        ((-(S.left.weight i : ℝ) * q * s : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [E, layerFastProfile, complexify, layerProfiles,
      Fin.append_left]
    rw [hexp, ← Complex.ofReal_exp]
    simp
  have hrightProfile :
      (fun i => E (Fin.natAdd S.left.count i)) =
        complexify (layerProfiles S.right q (1 - s) d) := by
    funext i
    have hexp : -(S.right.weight i : ℂ) *
        ((q : ℂ) - ((q * s : ℝ) : ℂ)) =
          ((-(S.right.weight i : ℝ) * q * (1 - s) : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [E, layerFastProfile, complexify, layerProfiles,
      Fin.append_right]
    rw [hexp, ← Complex.ofReal_exp]
    simp
  have hcomplexArgs : complexArgs = complexify realArgs := by
    simp only [complexArgs, realArgs, complexify_fin_append]
    rw [← hleftProfile, ← hrightProfile, hflowValue]
    rfl

  have hfieldRoom : complexify realArgs ∈ S.field.domain := by
    rw [← hcomplexArgs]
    exact R.field_room x E hbox0 hfast
  have hfieldValue : S.field.value (complexify realArgs) =
      (S.field.realValue realArgs : ℂ) := by
    apply Complex.ext
    · rfl
    · change (S.field.value (fun j => (realArgs j : ℂ))).im = 0
      exact S.field.real_values realArgs hfieldRoom
  have hrectified : R.field (x, E) =
      ((δ : ℂ)⁻¹) * (S.field.realValue realArgs : ℂ) := by
    have hidentity : R.field (x, E) =
        (deriv f (y s : ℂ))⁻¹ * S.field.value complexArgs := by
      simpa [x, E, f, complexArgs] using R.field_identity x E hbox0 hfast
    rw [hidentity, hcomplexMatches, hcomplexArgs, hfieldValue]

  have htime : HasDerivAt (fun t : ℝ => S.base.flow (η, t, y s))
      (S.base.field.realValue (Fin.append
        (Fin.append (fun _ : Fin 1 => s)
          (fun _ : Fin 1 => S.base.flow (η, s, y s))) η)) s :=
    S.base.solution η (y s) s hbaseDomain
  have htimePath : HasDerivAt (fun t : ℝ => (η, t, y s)) (0, 1, 0) s := by
    simpa using
      (hasDerivAt_const s η).prodMk
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (y s)))
  have htimePartial :
      fderiv ℝ S.base.flow (η, s, y s) (0, 1, 0) =
        S.base.field.realValue (Fin.append
          (Fin.append (fun _ : Fin 1 => s)
            (fun _ : Fin 1 => S.base.flow (η, s, y s))) η) := by
    have hc : HasDerivAt (fun t : ℝ => S.base.flow (η, t, y s))
        (fderiv ℝ S.base.flow (η, s, y s) (0, 1, 0)) s := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (x := s) hbaseF htimePath
    exact hc.unique htime

  have hstatePartial :
      fderiv ℝ S.base.flow (η, s, y s) (0, 0, 1) = δ := rfl
  let v : ℝ := q * (R.field (x, E)).re
  have hy' : HasDerivWithinAt y v (Ici s) s := by
    simpa [x, E, v] using hy
  have hpath : HasDerivWithinAt (fun t : ℝ => (η, t, y t)) (0, 1, v) (Ici s) s := by
    have hc : HasDerivWithinAt (fun _ : ℝ => η) 0 (Ici s) s := by
      exact (hasDerivAt_const s η).hasDerivWithinAt
    have ht : HasDerivWithinAt (fun t : ℝ => t) 1 (Ici s) s := by
      exact (hasDerivAt_id s).hasDerivWithinAt
    exact hc.prodMk (ht.prodMk hy')
  have hchain : HasDerivWithinAt (fun t : ℝ => S.base.flow (η, t, y t))
      (fderiv ℝ S.base.flow (η, s, y s) (0, 1, v)) (Ici s) s := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp_hasDerivWithinAt (x := s) hbaseF hpath
  have hsplit : ((0 : Space S.ordinaryDimension), (1 : ℝ), v) =
      ((0 : Space S.ordinaryDimension), (1 : ℝ), (0 : ℝ)) +
        v • ((0 : Space S.ordinaryDimension), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hderivative : fderiv ℝ S.base.flow (η, s, y s) (0, 1, v) =
      layerRealField S q e d η s (S.base.flow (η, s, y s)) := by
    rw [hsplit, map_add, map_smul, htimePartial, hstatePartial]
    dsimp [v, layerRealField]
    have hrectifiedRe : (R.field (x, E)).re = δ⁻¹ * S.field.realValue realArgs := by
      rw [hrectified]
      simp
    rw [hrectifiedRe]
    have hcancel : (q * (δ⁻¹ * S.field.realValue realArgs)) * δ =
        q * S.field.realValue realArgs := by
      field_simp [hδNe]
    rw [hcancel]
  simpa [hderivative] using hchain

end Hilbert16.OneRateLayers
