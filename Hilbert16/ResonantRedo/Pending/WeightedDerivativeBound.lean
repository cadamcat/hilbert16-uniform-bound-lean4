import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.ScalarChartRooms
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
/-! # The weighted state derivative near a linear resonance (HELPER dispatch)

Proof sketch for the helper (calculus; no design choice):
1. By `ScalarSubdivision.scalarCoordinateDomain_fiber_open` and
   `scalarCoordinateDomain_mem_iff`, the points `(τ, τ^α U)` with `U` near
   `U₀ = z / τ^α` are chart images of points `x'` of `Q.region` over the same
   parameter `p`; `N.identity x'` (clock power `0`, state power `1`) gives
   `Q.scalar p (τ, τ^α U) = A₀ · τ^α U · F(X(τ, τ^α U))`.
2. Hence the weighted function equals `U ↦ A₀ U F(X(τ, τ^α U)) - α U` near `U₀`
   (`Filter.EventuallyEq.deriv_eq`).
3. Chain rule: `X_j(τ, τ^α U) = b_j τ^{a_j} (τ^α U)^{β_j}` has `U`-derivative
   `β_j X_j / U`, so the derivative is `A₀ (F + Σ_j β_j X_j ∂_j F) - α`, with `∂_j F`
   the `fderiv` of `Y ↦ N.factor.value p Y 0` in direction `Pi.single j 1`
   (the factor is analytic at the actual arguments, `N.bounds`).
4. `N.bounds`: `|F - 1| + |Σ_j β_j X_j ∂_j F| < η` gives the bound.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Hilbert16.Blueprint

open Hilbert16.ScalarSubdivision Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

private theorem complexify_real_analytic (n : ℕ) (x : Space n) : AnalyticAt ℝ (@complexify n) x := by
  apply AnalyticAt.pi
  intro k
  exact (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj (R := ℝ) k).analyticAt x)

private theorem boundedField_realValue_analytic {n : ℕ} (E : BoundedAnalyticField n)
    (x : Space n) (hx : complexify x ∈ E.domain) : AnalyticAt ℝ E.realValue x :=
  (Complex.reCLM.analyticAt _).comp
    ((E.analytic _ hx).restrictScalars.comp (complexify_real_analytic n x))

private def annulusLogCorrection {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (p : Space a) (τ z : ℝ) : ℝ :=
  ∑ j, (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j *
    fderiv ℝ (fun Y => N.factor.value p Y 0) (N.profiles.value p τ z)
      (Pi.single j 1)

private theorem clm_eq_sum_partial {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  calc
    L v = L (∑ j, v j • Pi.single j 1) := congrArg L (pi_eq_sum_univ' v)
    _ = ∑ j, L (v j • Pi.single j 1) := map_sum L (fun j => v j • Pi.single j 1) Finset.univ
    _ = ∑ j, v j * L (Pi.single j 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]

private theorem profileCoordinate_hasDerivAt {a : ℕ} (X : ScalarProfiles a)
    (p : Space a) (τ : ℝ) {z : ℝ} (hz : 0 < z) (j : Fin X.count) :
    HasDerivAt (fun u => X.value p τ u j)
      ((X.statePower j : ℝ) * X.value p τ z j / z) z := by
  set β : ℝ := (X.statePower j : ℝ)
  set k : ℝ := X.coefficient j p * Real.rpow τ (X.clockPower j : ℝ)
  have hpow : HasDerivAt (fun u => Real.rpow u β) (β * Real.rpow z (β - 1)) z := by
    simpa only [Real.rpow_eq_pow] using
      Real.hasDerivAt_rpow_const (x := z) (p := β) (Or.inl hz.ne')
  have hmul : HasDerivAt (fun u => k * Real.rpow u β)
      (k * (β * Real.rpow z (β - 1))) z := hpow.const_mul k
  have hfun : (fun u => X.value p τ u j) = fun u => k * Real.rpow u β := by
    funext u
    rfl
  rw [hfun]
  convert hmul using 1
  have hvalue : X.value p τ z j = k * Real.rpow z β := rfl
  have hsub : Real.rpow z (β - 1) = Real.rpow z β / z := by
    rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
    exact Real.rpow_sub_one hz.ne' β
  rw [hvalue, hsub]
  field_simp [hz.ne']

private theorem profile_hasDerivAt {a : ℕ} (X : ScalarProfiles a)
    (p : Space a) (τ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun u => X.value p τ u)
      (fun j => (X.statePower j : ℝ) * X.value p τ z j / z) z := by
  rw [hasDerivAt_pi]
  intro j
  exact profileCoordinate_hasDerivAt X p τ hz j

private theorem annulusArgument_differentiableAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (p : Space a) (Y : Space N.profiles.count) :
    DifferentiableAt ℝ (fun Z => N.factor.arguments p Z 0) Y := by
  rw [differentiableAt_pi]
  intro k
  refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k1
    · simp only [ScalarFactor.arguments, Fin.append_left]
      exact differentiableAt_const _
    · simp only [ScalarFactor.arguments, Fin.append_left, Fin.append_right]
      change DifferentiableAt ℝ (fun Z : Space N.profiles.count => Z j) Y
      exact (ContinuousLinearMap.proj (φ := fun _ : Fin N.profiles.count => ℝ) j).differentiableAt
  · simp only [ScalarFactor.arguments, Fin.append_right]
    exact differentiableAt_const _

private theorem annulusFactor_hasFDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (p : Space a) {X : Space N.profiles.count}
    (hmem : complexify (N.factor.arguments p X 0) ∈ N.factor.field.domain) :
    HasFDerivAt (fun Y => N.factor.value p Y 0)
      (fderiv ℝ (fun Y => N.factor.value p Y 0) X) X := by
  have hreal : DifferentiableAt ℝ N.factor.field.realValue
      (N.factor.arguments p X 0) :=
    (boundedField_realValue_analytic _ _ hmem).differentiableAt
  have harg : DifferentiableAt ℝ (fun Z => N.factor.arguments p Z 0) X :=
    annulusArgument_differentiableAt N p X
  have hcomp : DifferentiableAt ℝ (fun Y => N.factor.value p Y 0) X := by
    have hraw := DifferentiableAt.fun_comp'
      (f := fun Z => N.factor.arguments p Z 0)
      (g := N.factor.field.realValue) (x := X) hreal harg
    simpa only [ScalarFactor.value] using hraw
  exact hcomp.hasFDerivAt

private theorem linearAnnulus_formula_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    HasDerivAt (fun u => N.amplitude p * u *
        N.factor.value p (N.profiles.value p τ u) 0)
      (N.amplitude p * (N.factor.value p (N.profiles.value p τ z) 0 +
        annulusLogCorrection N p τ z)) z := by
  intro p τ z
  set X : Space N.profiles.count := N.profiles.value p τ z
  set F : Space N.profiles.count → ℝ := fun Y => N.factor.value p Y 0
  set G : ℝ → ℝ := fun u => F (N.profiles.value p τ u)
  have hz : 0 < z := N.positive_state x hx
  have hX := profile_hasDerivAt N.profiles p τ hz
  have hball := (N.bounds x hx).2.1
  have hradius : N.factor.radius ≤ 2 * N.factor.radius := by
    linarith [N.factor.radius_positive]
  have hmem : complexify (N.factor.arguments p X 0) ∈ N.factor.field.domain :=
    N.factor.larger_room (Metric.ball_subset_ball hradius hball)
  have hF := annulusFactor_hasFDerivAt N p hmem
  have hraw := HasFDerivAt.comp_hasDerivAt
    (f := fun u => N.profiles.value p τ u)
    (f' := fun j => (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z)
    (l := F) (l' := fderiv ℝ F X) (x := z) hF hX
  have hG : HasDerivAt G ((fderiv ℝ F X) (fun j =>
      (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z)) z := by
    have hfun : G = F ∘ fun u => N.profiles.value p τ u := by
      funext u
      rfl
    rw [hfun]
    exact hraw
  have hprod : HasDerivAt (fun u => u * G u)
      (G z + z * ((fderiv ℝ F X) (fun j =>
        (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z))) z := by
    convert (hasDerivAt_id z).mul hG using 1
    · funext u
      simp [id, Pi.mul_apply]
    · simp [id, one_mul]
  have hscaled := hprod.const_mul (N.amplitude p)
  have hlog : z * ((fderiv ℝ F X) (fun j =>
      (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z)) =
      annulusLogCorrection N p τ z := by
    have hdir : (z • fun j => (N.profiles.statePower j : ℝ) *
        N.profiles.value p τ z j / z) =
        fun j => (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have hlin : z * ((fderiv ℝ F X) (fun j =>
        (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z)) =
        (fderiv ℝ F X) (z • fun j => (N.profiles.statePower j : ℝ) *
          N.profiles.value p τ z j / z) := by
      simpa only [smul_eq_mul, mul_comm] using
        ((fderiv ℝ F X).map_smul z (fun j => (N.profiles.statePower j : ℝ) *
          N.profiles.value p τ z j / z)).symm
    rw [hlin, hdir, clm_eq_sum_partial]
    simp only [annulusLogCorrection, F, X, mul_assoc]
  have hGz : G z = N.factor.value p X 0 := rfl
  have hform : (fun u => N.amplitude p * u *
      N.factor.value p (N.profiles.value p τ u) 0) =
      fun u => N.amplitude p * (u * G u) := by
    funext u
    simp only [G, F, mul_assoc]
  rw [hform]
  convert hscaled using 1
  rw [hGz, hlog]

private theorem annulusLogCorrection_near_one {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    |N.factor.value p (N.profiles.value p τ z) 0 + annulusLogCorrection N p τ z - 1| < ε := by
  intro p τ z
  have hb := (N.bounds x hx).2.2
  have htri : |N.factor.value p (N.profiles.value p τ z) 0 - 1 +
      annulusLogCorrection N p τ z| ≤
      |N.factor.value p (N.profiles.value p τ z) 0 - 1| +
        |annulusLogCorrection N p τ z| := abs_add_le _ _
  have hcomm : N.factor.value p (N.profiles.value p τ z) 0 +
      annulusLogCorrection N p τ z - 1 =
      N.factor.value p (N.profiles.value p τ z) 0 - 1 + annulusLogCorrection N p τ z := by
    ring
  rw [hcomm]
  exact htri.trans_lt (by simpa only [annulusLogCorrection] using hb)

/-- In the chart weighted by `U = z / τ^α`, the state derivative of the weighted
field of a linear zero-time annulus differs from `A₀ - α` by at most `|A₀| η`.
Source: 09-subdivision.tex:600–616 (`E_U = A₀F - α + A₀ ∂_{log u} F`). -/
theorem linearAnnulus_weighted_deriv_bound {Q : ScalarIdentityPiece A} {η : ℝ}
    (N : AnnulusForm Q η) (hs : N.statePower = 1) (ht : N.clockPower = 0) (α : ℝ)
    {x : Space (a + 2)} (hx : x ∈ Q.region) :
    |deriv (fun U : ℝ => Q.scalar (fun i => x (Fin.castAdd 2 i))
        ((Q.coordinate x).1, Real.rpow (Q.coordinate x).1 α * U) /
          Real.rpow (Q.coordinate x).1 α - α * U)
        ((Q.coordinate x).2 / Real.rpow (Q.coordinate x).1 α) -
      (N.amplitude (fun i => x (Fin.castAdd 2 i)) - α)| ≤
      |N.amplitude (fun i => x (Fin.castAdd 2 i))| * η := by
  let p : Space a := fun i => x (Fin.castAdd 2 i)
  let τ : ℝ := (Q.coordinate x).1
  let z : ℝ := (Q.coordinate x).2
  let c : ℝ := Real.rpow τ α
  let U₀ : ℝ := z / c
  let g : ℝ → ℝ := fun u => N.amplitude p * u *
    N.factor.value p (N.profiles.value p τ u) 0
  have hpos_τ : 0 < τ := Q.positive_clock x hx
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hpos_τ α
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hU₀_eq : c * U₀ = z := mul_div_cancel₀ z hc_ne
  have heq : (fun U : ℝ => Q.scalar p (τ, c * U) / c - α * U) =ᶠ[𝓝 U₀]
      (fun U : ℝ => g (c * U) / c - α * U) := by
    let w : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
    have hxrec : Fin.append p (planeCoordinates w) = x := physicalTuple_reconstruction x
    have hw : Fin.append p (planeCoordinates w) ∈ Q.region := by rwa [hxrec]
    have hV := ScalarIdentityPiece.coordinate_image_mem_nhds Q p w hw
    rw [hxrec] at hV
    have hcont : ContinuousAt (fun U : ℝ => (τ, c * U)) U₀ :=
      continuousAt_const.prodMk (continuousAt_const.mul continuousAt_id)
    have hval : (fun U : ℝ => (τ, c * U)) U₀ = Q.coordinate x := by
      dsimp
      exact Prod.ext rfl hU₀_eq
    have hnear : (fun U : ℝ => (τ, c * U)) ⁻¹'
        ((fun v : Plane => Q.coordinate (Fin.append p (planeCoordinates v))) ''
          {v | Fin.append p (planeCoordinates v) ∈ Q.region}) ∈ 𝓝 U₀ :=
      hcont.preimage_mem_nhds (by rwa [← hval] at hV)
    filter_upwards [hnear] with U hU
    obtain ⟨w', hw', hcoord⟩ := hU
    let x' : Space (a + 2) := Fin.append p (planeCoordinates w')
    have hx' : x' ∈ Q.region := hw'
    have hp' : (fun i : Fin a => x' (Fin.castAdd 2 i)) = p := by
      funext i
      simp [x', Fin.append_left]
    have hcoord' : Q.coordinate x' = (τ, c * U) := hcoord
    have hτ' : (Q.coordinate x').1 = τ := by rw [hcoord']
    have hz' : (Q.coordinate x').2 = c * U := by rw [hcoord']
    have hid := N.identity x' hx'
    dsimp only at hid
    simp only [hp', hτ', hz', ht, hs, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
      zpow_one, mul_one] at hid
    change Q.scalar p (τ, c * U) / c - α * U = g (c * U) / c - α * U
    rw [hid]
  let D : ℝ := N.amplitude p * (N.factor.value p (N.profiles.value p τ z) 0 +
    annulusLogCorrection N p τ z)
  have hg : HasDerivAt g D z := linearAnnulus_formula_hasDerivAt N hx
  have hscale : HasDerivAt (fun U => c * U) c U₀ := by
    simpa only [mul_one] using (hasDerivAt_id' U₀).const_mul c
  have hgc_comp : HasDerivAt (g ∘ fun U => c * U) (D * c) U₀ := by
    have hg_at : HasDerivAt g D ((fun U => c * U) U₀) := by
      dsimp
      rwa [hU₀_eq]
    exact HasDerivAt.comp U₀ hg_at hscale
  have hgc : HasDerivAt (fun U => g (c * U)) (D * c) U₀ := hgc_comp
  have hdiv : HasDerivAt (fun U => g (c * U) / c) ((D * c) / c) U₀ :=
    hgc.div_const c
  rw [mul_div_cancel_right₀ D hc_ne] at hdiv
  have hlin : HasDerivAt (fun U => α * U) α U₀ := by
    simpa only [mul_one] using (hasDerivAt_id' U₀).const_mul α
  have hsub : HasDerivAt (fun U => g (c * U) / c - α * U) (D - α) U₀ :=
    hdiv.sub hlin
  have hderiv_g : deriv (fun U => g (c * U) / c - α * U) U₀ = D - α :=
    hsub.deriv
  have hderiv_eq : deriv (fun U : ℝ => Q.scalar p (τ, c * U) / c - α * U) U₀ =
      deriv (fun U => g (c * U) / c - α * U) U₀ :=
    heq.deriv_eq
  rw [hderiv_eq, hderiv_g]
  have hdiff : D - α - (N.amplitude p - α) =
      N.amplitude p * (N.factor.value p (N.profiles.value p τ z) 0 +
        annulusLogCorrection N p τ z - 1) := by
    dsimp [D]
    ring
  rw [hdiff, abs_mul]
  have hnear_one := annulusLogCorrection_near_one N hx
  exact mul_le_mul_of_nonneg_left hnear_one.le (abs_nonneg _)

end Hilbert16.ResonantRedo
