import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.AffineStatePieces
import Hilbert16.TerminalModels.RescaledRootFields
/-! # Nozero boxes on state shells around a simple root

On a state slab at distance comparable to `σ` from the root, the state is
measured from the root in units of `σ` and the profiles are divided by `σ`.
The rescaled factor has a bound and room independent of `σ`, and the lower
bound of the old factor, which is proportional to `σ`, becomes a fixed
nozero margin.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Profiles divided by a positive scale. -/
def scaledProfiles {a : ℕ} (X : ScalarProfiles a) (σ : ℝ) : ScalarProfiles a where
  count := X.count
  coefficient := fun j p => X.coefficient j p / σ
  clockPower := X.clockPower
  statePower := X.statePower
  nonconstant := X.nonconstant

theorem scaledProfiles_value {a : ℕ} (X : ScalarProfiles a) {σ : ℝ} (p : Space a) (τ z : ℝ) :
    (scaledProfiles X σ).value p τ z = fun j => X.value p τ z j / σ := by
  funext j
  simp only [ScalarProfiles.value, scaledProfiles]
  ring

/-- The root center `Re R0 (o p)` of a shell chart. -/
def shellCenter {a k : ℕ} (o : Space a → Space k) (R0 : ComplexSpace k → ℂ) (p : Space a) : ℝ :=
  (R0 (complexify (o p))).re

/-- The rescaled factor of a shell, as a scalar factor with the original
ordinary inputs. -/
def shellFactor {a k n : ℕ} (o : Space a → Space k) (F : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) {Rad : ℝ} (hRad : 0 < Rad)
    (hroom : ball C (2 * Rad) ⊆ F.domain) (R0 : ComplexSpace k → ℂ) (c₀ : ComplexSpace k)
    {r : ℝ} (hr : 0 < r) (hR0an : AnalyticOnNhd ℂ R0 (ball c₀ (2 * r)))
    (hR0room : ∀ β ∈ ball c₀ (2 * r), factorArgs β (0 : ComplexSpace n) (R0 β) ∈
      ball C (3 / 2 * Rad))
    (hR0zero : ∀ β ∈ ball c₀ (2 * r), F.value (factorArgs β (0 : ComplexSpace n) (R0 β)) = 0)
    (hR0real : ∀ β : Space k, complexify β ∈ ball c₀ (2 * r) → (R0 (complexify β)).im = 0)
    {σ W : ℝ} (hσ : 0 < σ) (w0 : ℝ) (hw0 : |w0| ≤ W) (hsmall : σ * (W + 2 * r) ≤ Rad / 8) :
    ScalarFactor a n where
  ordinaryCount := k
  ordinary := o
  center := factorArgs c₀ 0 (w0 : ℂ)
  radius := r
  radius_positive := hr
  field := rescaledRootField F C hRad hroom R0 c₀ hr hR0an hR0room hR0zero hR0real hσ w0 hw0
    hsmall
  larger_room := subset_refl _

/-- The rescaled factor is the old factor at the recentered state and the
rescaled profiles, divided by the scale. -/
theorem shellFactor_value {a k n : ℕ} (o : Space a → Space k) (F : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) {Rad : ℝ} (hRad : 0 < Rad)
    (hroom : ball C (2 * Rad) ⊆ F.domain) (R0 : ComplexSpace k → ℂ) (c₀ : ComplexSpace k)
    {r : ℝ} (hr : 0 < r) (hR0an : AnalyticOnNhd ℂ R0 (ball c₀ (2 * r)))
    (hR0room : ∀ β ∈ ball c₀ (2 * r), factorArgs β (0 : ComplexSpace n) (R0 β) ∈
      ball C (3 / 2 * Rad))
    (hR0zero : ∀ β ∈ ball c₀ (2 * r), F.value (factorArgs β (0 : ComplexSpace n) (R0 β)) = 0)
    (hR0real : ∀ β : Space k, complexify β ∈ ball c₀ (2 * r) → (R0 (complexify β)).im = 0)
    {σ W : ℝ} (hσ : 0 < σ) (w0 : ℝ) (hw0 : |w0| ≤ W) (hsmall : σ * (W + 2 * r) ≤ Rad / 8)
    (p : Space a) (hp : (R0 (complexify (o p))).im = 0) (X : Space n) (w : ℝ) :
    (shellFactor o F C hRad hroom R0 c₀ hr hR0an hR0room hR0zero hR0real hσ w0 hw0
        hsmall).value p X w =
      F.realValue (Fin.append (Fin.append (o p) (fun j => σ * X j))
        (fun _ : Fin 1 => shellCenter o R0 p + σ * w)) / σ := by
  have hR : R0 (complexify (o p)) = ((shellCenter o R0 p : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa [shellCenter] using hp)
  have hargs : shellArgs (n := n) R0 σ (complexify (Fin.append (Fin.append (o p) X)
      (fun _ : Fin 1 => w))) = complexify (Fin.append (Fin.append (o p) (fun j => σ * X j))
        (fun _ : Fin 1 => shellCenter o R0 p + σ * w)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp [shellArgs, factorArgs, argsBase, complexify, Fin.append_left]
      · simp [shellArgs, factorArgs, argsProfile, complexify, Fin.append_left, Fin.append_right]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have hl : Fin.last (k + n) = Fin.natAdd (k + n) (0 : Fin 1) := Fin.ext (by simp)
      have hb : argsBase (complexify (Fin.append (Fin.append (o p) X) (fun _ : Fin 1 => w))) =
          complexify (o p) := by
        funext i
        simp [argsBase, complexify, Fin.append_left]
      simp only [shellArgs, factorArgs, argsState, hl, Fin.append_right, hb, hR]
      simp [complexify, Fin.append_right]
  change (shellValue F R0 σ (fun j => ((Fin.append (Fin.append (o p) X)
      (fun _ : Fin 1 => w) j : ℝ) : ℂ))).re = _
  change (F.value (shellArgs R0 σ (complexify (Fin.append (Fin.append (o p) X)
      (fun _ : Fin 1 => w)))) / (σ : ℂ)).re = _
  rw [hargs, Complex.div_ofReal_re]
  rfl


/-- The shell factor at the realized rescaled profiles and state. -/
theorem shellFactor_value_at {Q : ScalarIdentityPiece A} {θ : ℝ} (M : TerminalBoxForm Q θ)
    (R0 : ComplexSpace M.factor.ordinaryCount → ℂ) (c₀ : ComplexSpace M.factor.ordinaryCount)
    {r : ℝ} (hr : 0 < r) (hR0an : AnalyticOnNhd ℂ R0 (ball c₀ (2 * r)))
    (hR0room : ∀ β ∈ ball c₀ (2 * r), factorArgs β (0 : ComplexSpace M.profiles.count) (R0 β) ∈
      ball M.factor.center (3 / 2 * M.factor.radius))
    (hR0zero : ∀ β ∈ ball c₀ (2 * r),
      M.factor.field.value (factorArgs β (0 : ComplexSpace M.profiles.count) (R0 β)) = 0)
    (hR0real : ∀ β : Space M.factor.ordinaryCount, complexify β ∈ ball c₀ (2 * r) →
      (R0 (complexify β)).im = 0)
    {σ W : ℝ} (hσ : 0 < σ) (w0 : ℝ) (hw0 : |w0| ≤ W)
    (hsmall : σ * (W + 2 * r) ≤ M.factor.radius / 8) (p : Space a)
    (hp : complexify (M.factor.ordinary p) ∈ ball c₀ (2 * r)) (τ z : ℝ) :
    (shellFactor M.factor.ordinary M.factor.field M.factor.center M.factor.radius_positive
        M.factor.larger_room R0 c₀ hr hR0an hR0room hR0zero hR0real hσ w0 hw0 hsmall).value p
        (fun j => M.profiles.value p τ 1 j / σ)
        ((z - shellCenter M.factor.ordinary R0 p) / σ) =
      M.factor.value p (M.profiles.value p τ 1) z / σ := by
  rw [shellFactor_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p (hR0real _ hp)]
  have hσ0 : σ ≠ 0 := hσ.ne'
  have h1 : (fun j => σ * (M.profiles.value p τ 1 j / σ)) = M.profiles.value p τ 1 := by
    funext j
    field_simp
  have h2 : shellCenter M.factor.ordinary R0 p +
      σ * ((z - shellCenter M.factor.ordinary R0 p) / σ) = z := by
    field_simp
    ring
  rw [h1, h2]
  rfl

/-- A terminal box on a state slab of a shell around the root, in the affine
chart centered at the root and scaled by `σ`. -/
def shellBox {Q : ScalarIdentityPiece A} {θ : ℝ} (M : TerminalBoxForm Q θ)
    (R0 : ComplexSpace M.factor.ordinaryCount → ℂ) (c₀ : ComplexSpace M.factor.ordinaryCount)
    {r : ℝ} (hr : 0 < r) (hR0an : AnalyticOnNhd ℂ R0 (ball c₀ (2 * r)))
    (hR0room : ∀ β ∈ ball c₀ (2 * r), factorArgs β (0 : ComplexSpace M.profiles.count) (R0 β) ∈
      ball M.factor.center (3 / 2 * M.factor.radius))
    (hR0zero : ∀ β ∈ ball c₀ (2 * r),
      M.factor.field.value (factorArgs β (0 : ComplexSpace M.profiles.count) (R0 β)) = 0)
    (hR0real : ∀ β : Space M.factor.ordinaryCount, complexify β ∈ ball c₀ (2 * r) →
      (R0 (complexify β)).im = 0)
    {σ W : ℝ} (hσ : 0 < σ) (w0 : ℝ) (hw0 : |w0| ≤ W)
    (hsmall : σ * (W + 2 * r) ≤ M.factor.radius / 8)
    (D : AffineStateDomain Q (shellCenter M.factor.ordinary R0)) {η : ℝ} (hηr : η ≤ r)
    (hprof : ∀ x ∈ D.region, ∀ j,
      |M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1 j| < σ * η)
    (hbase : ∀ x ∈ D.region,
      complexify (M.factor.ordinary (fun i => x (Fin.castAdd 2 i))) ∈ ball c₀ r)
    (hslab : ∀ x ∈ D.region, |((Q.coordinate x).2 -
      shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))) / σ - w0| < η)
    {c' : ℝ} (hc' : 0 < c')
    (hlower : ∀ x ∈ D.region, c' * σ ≤ |M.factor.value (fun i => x (Fin.castAdd 2 i))
      (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
      (Q.coordinate x).2|) :
    TerminalBoxForm (affineStatePiece Q (shellCenter M.factor.ordinary R0) hσ D) η where
  profiles := scaledProfiles M.profiles σ
  pure_time := M.pure_time
  factor := shellFactor M.factor.ordinary M.factor.field M.factor.center
    M.factor.radius_positive M.factor.larger_room R0 c₀ hr hR0an hR0room hR0zero hR0real hσ w0
    hw0 hsmall
  amplitude := M.amplitude
  amplitude_positive := fun x hx => M.amplitude_positive x (D.subset hx)
  clockPower := M.clockPower
  profile_small := fun x hx j => by
    change |(scaledProfiles M.profiles σ).value _ (Q.coordinate x).1 1 j| < η
    rw [scaledProfiles_value, abs_div, abs_of_pos hσ, div_lt_iff₀ hσ]
    calc |M.profiles.value _ (Q.coordinate x).1 1 j| < σ * η := hprof x hx j
      _ = η * σ := mul_comm _ _
  room := fun x hx => by
    have hcoord : (affineStatePiece Q (shellCenter M.factor.ordinary R0) hσ D).coordinate x =
        ((Q.coordinate x).1, ((Q.coordinate x).2 -
          shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))) / σ) := rfl
    rw [hcoord, scaledProfiles_value]
    change complexify (Fin.append (Fin.append (M.factor.ordinary _) _) (fun _ : Fin 1 => _)) ∈
      ball (factorArgs c₀ 0 (w0 : ℂ)) r
    dsimp only
    erw [complexify_factorArgs]
    rw [mem_ball, dist_eq_norm, factorArgs_sub]
    refine norm_factorArgs_lt _ _ _ hr ?_ ?_ ?_
    · rw [← dist_eq_norm]
      exact hbase x hx
    · rw [sub_zero]
      refine (pi_norm_lt_iff hr).2 fun j => ?_
      have hj : |M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1 j / σ|
          < η := by
        rw [abs_div, abs_of_pos hσ, div_lt_iff₀ hσ]
        calc |M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1 j|
            < σ * η := hprof x hx j
          _ = η * σ := mul_comm _ _
      simpa [complexify, Complex.norm_real, Real.norm_eq_abs, abs_div] using hj.trans_le hηr
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (hslab x hx).trans_le hηr
  identity := fun x hx => by
    have hp : complexify (M.factor.ordinary (fun i => x (Fin.castAdd 2 i))) ∈ ball c₀ (2 * r) :=
      ball_subset_ball (by linarith) (hbase x hx)
    have hcoord : (affineStatePiece Q (shellCenter M.factor.ordinary R0) hσ D).coordinate x =
        ((Q.coordinate x).1, ((Q.coordinate x).2 -
          shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))) / σ) := rfl
    dsimp only
    rw [hcoord, scaledProfiles_value]
    dsimp only
    erw [shellFactor_value_at M R0 c₀ hr hR0an hR0room hR0zero hR0real hσ w0 hw0 hsmall _ hp]
    change affineStateScalar Q (shellCenter M.factor.ordinary R0) σ _ _ = _
    simp only [affineStateScalar]
    have hz : shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)) +
        σ * (((Q.coordinate x).2 -
          shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))) / σ) =
        (Q.coordinate x).2 := by
      field_simp
      ring
    rw [hz, Prod.mk.eta]
    have hid := M.identity x (D.subset hx)
    dsimp only at hid
    rw [Prod.mk.eta] at hid
    rw [hid]
    ring
  alternative := Or.inl ⟨c', hc', fun x hx => by
    have hp : complexify (M.factor.ordinary (fun i => x (Fin.castAdd 2 i))) ∈ ball c₀ (2 * r) :=
      ball_subset_ball (by linarith) (hbase x hx)
    have hcoord : (affineStatePiece Q (shellCenter M.factor.ordinary R0) hσ D).coordinate x =
        ((Q.coordinate x).1, ((Q.coordinate x).2 -
          shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))) / σ) := rfl
    rw [hcoord, scaledProfiles_value]
    dsimp only
    erw [shellFactor_value_at M R0 c₀ hr hR0an hR0room hR0zero hR0real hσ w0 hw0 hsmall _ hp]
    rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
    exact hlower x hx⟩
