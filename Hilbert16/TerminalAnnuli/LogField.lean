import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedSchwarz
/-!
# The bounded mixed field of a logarithmic annulus

In logarithmic time the state equation of a linear zero-time-power annulus is
`v' = A₀ F(X)`. After removing the mean drift `A₀`, the remaining field is
`A₀ (F(X) - F(0))` where every profile `X_j` is a decaying layer, entered from
the left or from the right endpoint, times `e^{β_j z}`. Subtracting the value
at zero profiles (rather than the normalization `1`) keeps the field
vanishing at zero fast amplitudes for every complex parameter.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {nL nR r k : ℕ}

/-- Profiles reassembled from left and right layers, with state weights. -/
def logProfiles (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ) : ComplexSpace r :=
  fun j => Sum.elim E H (σ.symm j) * Complex.exp ((β j : ℂ) * z)

/-- Real profiles reassembled from left and right layers. -/
def logProfilesReal (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (E : Space nL) (H : Space nR) (z : ℝ) : Space r :=
  fun j => Sum.elim E H (σ.symm j) * Real.exp ((β j : ℝ) * z)

theorem logProfiles_complexify (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (E : Space nL) (H : Space nR) (z : ℝ) :
    logProfiles σ β (complexify E) (complexify H) (z : ℂ) =
      complexify (logProfilesReal σ β E H z) := by
  funext j
  simp only [logProfiles, logProfilesReal, complexify]
  rcases σ.symm j with i | i <;>
    simp [Complex.ofReal_mul, Complex.ofReal_exp] <;> rfl

theorem logProfiles_zero (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ) (z : ℂ) :
    logProfiles σ β 0 0 z = 0 := by
  funext j
  simp only [logProfiles, Pi.zero_apply]
  rcases σ.symm j with i | i <;> simp

section Projections

variable (nL nR k)

def wLeft (w : ComplexSpace (nL + nR + 1 + (k + 1))) : ComplexSpace nL :=
  fun i => w (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ i)))

def wRight (w : ComplexSpace (nL + nR + 1 + (k + 1))) : ComplexSpace nR :=
  fun i => w (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ i)))

def wState (w : ComplexSpace (nL + nR + 1 + (k + 1))) : ℂ :=
  w (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1)))

def wOrd (w : ComplexSpace (nL + nR + 1 + (k + 1))) : ComplexSpace k :=
  fun i => w (Fin.natAdd _ (Fin.castSucc i))

def wAmp (w : ComplexSpace (nL + nR + 1 + (k + 1))) : ℂ :=
  w (Fin.natAdd _ (Fin.last k))

variable {nL nR k}

@[simp] theorem wLeft_append (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (k + 1)) :
    wLeft nL nR k (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) = E := by
  funext i; simp [wLeft]

@[simp] theorem wRight_append (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (k + 1)) :
    wRight nL nR k (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) = H := by
  funext i; simp [wRight]

@[simp] theorem wState_append (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (k + 1)) :
    wState nL nR k (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) = z := by
  simp [wState]

@[simp] theorem wOrd_append (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (k + 1)) :
    wOrd nL nR k (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
      fun i => η (Fin.castSucc i) := by
  funext i; simp [wOrd]

@[simp] theorem wAmp_append (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (k + 1)) :
    wAmp nL nR k (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
      η (Fin.last k) := by
  simp only [wAmp, Fin.append_right]

theorem wCoord_analytic (j : Fin (nL + nR + 1 + (k + 1))) (w : ComplexSpace (nL + nR + 1 + (k + 1))) :
    AnalyticAt ℂ (fun w : ComplexSpace (nL + nR + 1 + (k + 1)) => w j) w :=
  (ContinuousLinearMap.proj j : ComplexSpace (nL + nR + 1 + (k + 1)) →L[ℂ] ℂ).analyticAt w

end Projections

/-- The factor arguments at reassembled profiles. -/
def logArgs (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (w : ComplexSpace (nL + nR + 1 + (k + 1))) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (wOrd nL nR k w)
    (logProfiles σ β (wLeft nL nR k w) (wRight nL nR k w) (wState nL nR k w)))
    (fun _ : Fin 1 => (0 : ℂ))

/-- The factor arguments at zero profiles. -/
def logArgs0 (w : ComplexSpace (nL + nR + 1 + (k + 1))) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (wOrd nL nR k w) (0 : ComplexSpace r)) (fun _ : Fin 1 => (0 : ℂ))

theorem logArgs_analytic (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (w : ComplexSpace (nL + nR + 1 + (k + 1))) : AnalyticAt ℂ (logArgs (k := k) σ β) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [logArgs, Fin.append_left, wOrd]
      exact wCoord_analytic _ w
    · simp only [logArgs, Fin.append_left, Fin.append_right, logProfiles]
      apply AnalyticAt.mul
      · rcases σ.symm m with i | i
        · simp only [Sum.elim_inl, wLeft]; exact wCoord_analytic _ w
        · simp only [Sum.elim_inr, wRight]; exact wCoord_analytic _ w
      · exact (analyticAt_const.mul (wCoord_analytic _ w)).cexp
  · simp only [logArgs, Fin.append_right]
    exact analyticAt_const

theorem logArgs0_analytic (w : ComplexSpace (nL + nR + 1 + (k + 1))) :
    AnalyticAt ℂ (logArgs0 (nL := nL) (nR := nR) (k := k) (r := r)) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [logArgs0, Fin.append_left, wOrd]
      exact wCoord_analytic _ w
    · simp only [logArgs0, Fin.append_left, Fin.append_right, Pi.zero_apply]
      exact analyticAt_const
  · simp only [logArgs0, Fin.append_right]
    exact analyticAt_const

theorem logArgs_continuous (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ) :
    Continuous (logArgs (k := k) σ β) :=
  continuous_iff_continuousAt.mpr fun w => (logArgs_analytic σ β w).continuousAt

theorem logArgs0_continuous :
    Continuous (logArgs0 (nL := nL) (nR := nR) (k := k) (r := r)) :=
  continuous_iff_continuousAt.mpr fun w => (logArgs0_analytic w).continuousAt

/-- The drift-free logarithmic mixed field, bounded on amplitudes below `Amax`. -/
def logField (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (F : BoundedAnalyticField (k + r + 1)) (Amax : ℝ) (hA : 0 < Amax) :
    BoundedAnalyticField (nL + nR + 1 + (k + 1)) where
  domain := {w | ‖wAmp nL nR k w‖ < Amax} ∩ (logArgs σ β ⁻¹' F.domain ∩ logArgs0 ⁻¹' F.domain)
  domain_open := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_lt ((continuous_apply _).norm) continuous_const
    · exact F.domain_open.preimage (logArgs_continuous σ β)
    · exact F.domain_open.preimage logArgs0_continuous
  value := fun w => wAmp nL nR k w * (F.value (logArgs σ β w) - F.value (logArgs0 w))
  analytic := by
    intro w hw
    obtain ⟨_, h1, h2⟩ := hw
    apply (wCoord_analytic _ w).mul
    apply AnalyticAt.sub
    · exact AnalyticAt.comp (g := F.value) (f := logArgs σ β) (F.analytic _ h1)
        (logArgs_analytic σ β w)
    · exact AnalyticAt.comp (g := F.value) (f := logArgs0) (F.analytic _ h2)
        (logArgs0_analytic w)
  bound := Amax * (2 * F.bound)
  bound_positive := mul_pos hA (by linarith [F.bound_positive])
  bounded := by
    intro w hw
    obtain ⟨h0, h1, h2⟩ := hw
    rw [norm_mul]
    apply mul_le_mul h0.le _ (norm_nonneg _) hA.le
    calc ‖F.value (logArgs σ β w) - F.value (logArgs0 w)‖
        ≤ ‖F.value (logArgs σ β w)‖ + ‖F.value (logArgs0 w)‖ := norm_sub_le _ _
      _ ≤ F.bound + F.bound := add_le_add (F.bounded _ h1) (F.bounded _ h2)
      _ = 2 * F.bound := by ring
  real_values := by
    intro x hx
    obtain ⟨_, h1, h2⟩ := hx
    have hreal : ∀ y : ComplexSpace (k + r + 1), (∀ j, (y j).im = 0) →
        (fun j => ((y j).re : ℂ)) = y := by
      intro y hy
      funext j
      exact Complex.ext (by simp) (by simp [hy j])
    have hargs : ∀ j, (logArgs σ β (fun j => (x j : ℂ)) j).im = 0 := by
      intro j
      refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp [logArgs, wOrd]
        · simp only [logArgs, Fin.append_left, Fin.append_right, logProfiles]
          rcases σ.symm m with i | i
          · simp only [Sum.elim_inl, wLeft, wState]
            rw [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
              ← Complex.ofReal_mul, Complex.ofReal_im]
          · simp only [Sum.elim_inr, wRight, wState]
            rw [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
              ← Complex.ofReal_mul, Complex.ofReal_im]
      · simp [logArgs]
    have hargs0 : ∀ j, (logArgs0 (nL := nL) (nR := nR) (r := r) (fun j => (x j : ℂ)) j).im = 0 := by
      intro j
      refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp [logArgs0, wOrd]
        · simp [logArgs0]
      · simp [logArgs0]
    have hv1 : (F.value (logArgs σ β (fun j => (x j : ℂ)))).im = 0 := by
      have h := F.real_values (fun j => (logArgs σ β (fun j => (x j : ℂ)) j).re)
        (by rw [hreal _ hargs]; exact h1)
      rwa [hreal _ hargs] at h
    have hv2 : (F.value (logArgs0 (nL := nL) (nR := nR) (r := r) (fun j => (x j : ℂ)))).im = 0 := by
      have h := F.real_values (fun j => (logArgs0 (nL := nL) (nR := nR) (r := r)
        (fun j => (x j : ℂ)) j).re) (by rw [hreal _ hargs0]; exact h2)
      rwa [hreal _ hargs0] at h
    simp only [Complex.mul_im, Complex.sub_im, hv1, hv2, sub_zero, mul_zero, zero_add]
    simp [wAmp]

/-- The field vanishes at zero layers, for every state and parameter. -/
theorem logField_zero (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (F : BoundedAnalyticField (k + r + 1)) (Amax : ℝ) (hA : 0 < Amax)
    (z : ℂ) (η : ComplexSpace (k + 1)) :
    (logField σ β F Amax hA).value
      (Fin.append (Fin.append (Fin.append (0 : ComplexSpace nL) (0 : ComplexSpace nR))
        (fun _ : Fin 1 => z)) η) = 0 := by
  simp only [logField, logArgs, logArgs0, wLeft_append, wRight_append, wState_append,
    logProfiles_zero, sub_self, mul_zero]

/-- The field at block arguments. -/
theorem logField_value (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (F : BoundedAnalyticField (k + r + 1)) (Amax : ℝ) (hA : 0 < Amax)
    (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ) (η : ComplexSpace (k + 1)) :
    (logField σ β F Amax hA).value
      (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
      η (Fin.last k) * (F.value (Fin.append (Fin.append (fun i => η (Fin.castSucc i))
        (logProfiles σ β E H z)) (fun _ : Fin 1 => (0 : ℂ))) -
        F.value (Fin.append (Fin.append (fun i => η (Fin.castSucc i)) (0 : ComplexSpace r))
          (fun _ : Fin 1 => (0 : ℂ)))) := by
  simp only [logField, logArgs, logArgs0, wLeft_append, wRight_append, wState_append,
    wOrd_append, wAmp_append]

#print axioms logField
#print axioms logField_zero
#print axioms logField_value

end Hilbert16.TerminalAnnuli
