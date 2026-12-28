import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ReadingsAnalytic
/-!
# Branch readings: `readings_regular`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-
Proof sketch:
`rBbar w = re (bbar (complexify w)) = bbar (complexify w)` since `bbar_real`; it is
nonzero by `bbar_ne`. The state slice `z ↦ rLin (update w last z)` is the real part of
`ζ ↦ L.lin (setStateC (complexify w) ζ)` at real `ζ`; its derivative at `w last` is
`re (stateDeriv L.lin (complexify w))` (complex derivative restricted to the real line,
`HasDerivAt.comp_ofReal`, `HasDerivAt.real_of_complex`). The values on the real line are real
(`lin_real`), so that derivative is real and equals `stateDeriv`, nonzero by `lin_regular`.
-/
/-- The real invariant does not vanish and the real linear state is a
regular reading of the state on the reading domain. -/
theorem readings_regular (hC₁ : 1 ≤ C₁) (hρ₁ : 0 < ρ₁) :
    (∀ w ∈ L.tube (7 * ρ₁ / 8), L.rBbar w ≠ 0) ∧
      ∀ w ∈ L.tube (7 * ρ₁ / 8),
        deriv (fun z => L.rLin (Function.update w (Fin.last _) z)) (w (Fin.last _)) ≠ 0 := by
  have hprof_le : profRad ρ₁ ρ₂ C₁ ≤ ρ₁ := by
    unfold profRad
    exact (min_le_left _ _).trans (by linarith)
  have hbase_of_tube {w : Space (N.factor.ordinaryCount + N.profiles.count + 1)}
      (hw : w ∈ L.tube (7 * ρ₁ / 8)) :
      complexify w ∈ baseBoxC (complexify ω₀) ρ₁ := by
    rcases hw with ⟨hω, hX, hstate⟩
    exact complexify_mem_baseBoxC (by linarith) (lt_of_lt_of_le hX hprof_le)
  constructor
  · intro w hw
    have hbase := hbase_of_tube hw
    have hne := L.bbar_ne (complexify w) hbase
    have him := L.bbar_real w hbase
    change (L.bbar (complexify w)).re ≠ 0
    intro hre
    apply hne
    apply Complex.ext
    · simpa using hre
    · simpa using him
  · intro w hw
    have hbase := hbase_of_tube hw
    rcases hw with ⟨hω, hX, hstate⟩
    let x : ℝ := w (Fin.last _)
    have hρ₂ : 0 < ρ₂ := by
      linarith [abs_nonneg (x - L.rRoot w)]
    have hroot_real := L.root_real w hbase
    have hroot : L.root (complexify w) = (L.rRoot w : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa [rRoot] using hroot_real
    have hstate_close :
        ‖complexify w (Fin.last _) - L.root (complexify w)‖ < ρ₂ := by
      rw [show complexify w (Fin.last _) = (x : ℂ) by simp [x, complexify], hroot]
      have hlt : |x - L.rRoot w| < ρ₂ := by linarith
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hlt
    have hlinAt : AnalyticAt ℂ L.lin (complexify w) :=
      L.lin_analytic (complexify w) ⟨hbase, hstate_close⟩
    have hupdate_analytic :
        AnalyticAt ℂ (fun ζ : ℂ => setStateC (complexify w) ζ) (x : ℂ) := by
      apply AnalyticAt.pi
      intro i
      by_cases hi : i = Fin.last _
      · subst i
        have heq :
            (fun ζ : ℂ => setStateC (complexify w) ζ (Fin.last _)) = id := by
          funext ζ
          simp [setStateC]
        rw [heq]
        exact analyticAt_id
      · simpa [setStateC, hi] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => complexify w i) (x : ℂ))
    have hupdate_at : setStateC (complexify w) (x : ℂ) = complexify w := by
      funext i
      by_cases hi : i = Fin.last _
      · subst i
        simp [setStateC, complexify, x]
      · simp [setStateC, complexify, hi]
    have hlinAt_update :
        AnalyticAt ℂ L.lin (setStateC (complexify w) (x : ℂ)) := by
      rw [hupdate_at]
      exact hlinAt
    let slice : ℂ → ℂ := fun ζ => L.lin (setStateC (complexify w) ζ)
    let D : ℂ := stateDeriv L.lin (complexify w)
    have hslice_analytic : AnalyticAt ℂ slice (x : ℂ) := by
      exact hlinAt_update.comp hupdate_analytic
    have hslice : HasDerivAt slice D (x : ℂ) := by
      simpa [slice, D, stateDeriv, complexify, x] using
        hslice_analytic.differentiableAt.hasDerivAt
    have hcomplexify_update (t : ℝ) :
        complexify (Function.update w (Fin.last _) t) =
          Function.update (complexify w) (Fin.last _) (t : ℂ) := by
      funext i
      by_cases hi : i = Fin.last _
      · subst i
        simp [complexify]
      · simp [complexify, Function.update_of_ne hi]
    have hreal_function :
        (fun z : ℝ => L.rLin (Function.update w (Fin.last _) z)) =
          fun t : ℝ => (slice (t : ℂ)).re := by
      funext t
      change (L.lin (complexify (Function.update w (Fin.last _) t))).re =
        (L.lin (setStateC (complexify w) (t : ℂ))).re
      rw [hcomplexify_update t]
      rfl
    have hreal_deriv :
        HasDerivAt (fun z : ℝ => L.rLin (Function.update w (Fin.last _) z)) D.re x := by
      rw [hreal_function]
      exact hslice.real_of_complex
    have hreg : D ≠ 0 := L.lin_regular (complexify w) hbase hstate_close
    let δ : ℝ := ρ₂ / 2 - |x - L.rRoot w|
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    have hargOrd_update (t : ℝ) : argOrd (Function.update w (Fin.last _) t) = argOrd w := by
      funext i
      have hne :
          (Fin.castAdd 1 (Fin.castAdd N.profiles.count i) :
            Fin (N.factor.ordinaryCount + N.profiles.count + 1)) ≠ Fin.last _ := by
        intro he
        have hv := congrArg Fin.val he
        simp at hv
        omega
      simp [argOrd, Function.update_of_ne hne]
    have hargProf_update (t : ℝ) :
        argProf (Function.update w (Fin.last _) t) = argProf w := by
      funext i
      have hne :
          (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount i) :
            Fin (N.factor.ordinaryCount + N.profiles.count + 1)) ≠ Fin.last _ := by
        intro he
        have hv := congrArg Fin.val he
        simp at hv
        omega
      simp [argProf, Function.update_of_ne hne]
    have hroot_update (t : ℝ) :
        L.root (complexify (Function.update w (Fin.last _) t)) = L.root (complexify w) := by
      apply L.root_read
      · calc
          argOrdC (complexify (Function.update w (Fin.last _) t)) =
              complexify (argOrd (Function.update w (Fin.last _) t)) :=
                argOrdC_complexify _
          _ = complexify (argOrd w) := by rw [hargOrd_update]
          _ = argOrdC (complexify w) := (argOrdC_complexify _).symm
      · calc
          argProfC (complexify (Function.update w (Fin.last _) t)) =
              complexify (argProf (Function.update w (Fin.last _) t)) :=
                argProfC_complexify _
          _ = complexify (argProf w) := by rw [hargProf_update]
          _ = argProfC (complexify w) := (argProfC_complexify _).symm
    have hreal_on_interval (t : ℝ) (ht : |t - x| < δ) :
        (slice (t : ℂ)).im = 0 := by
      have hω' : ‖argOrd (Function.update w (Fin.last _) t) - ω₀‖ < ρ₁ := by
        rw [hargOrd_update]
        linarith
      have hX' : ‖argProf (Function.update w (Fin.last _) t)‖ < ρ₁ := by
        rw [hargProf_update]
        exact lt_of_lt_of_le hX hprof_le
      have hbase_t :
          complexify (Function.update w (Fin.last _) t) ∈ baseBoxC (complexify ω₀) ρ₁ :=
        complexify_mem_baseBoxC hω' hX'
      have hdist : |t - L.rRoot w| < ρ₂ / 2 := by
        have htriangle : |t - L.rRoot w| ≤ |t - x| + |x - L.rRoot w| := by
          calc
            |t - L.rRoot w| = |(t - x) + (x - L.rRoot w)| := by congr 1 <;> ring
            _ ≤ |t - x| + |x - L.rRoot w| := abs_add_le _ _
        dsimp [δ] at ht
        linarith
      have hdist_complex :
          ‖complexify (Function.update w (Fin.last _) t) (Fin.last _) -
              L.root (complexify (Function.update w (Fin.last _) t))‖ < ρ₂ := by
        rw [show complexify (Function.update w (Fin.last _) t) (Fin.last _) = (t : ℂ) by
          simp [complexify], hroot_update t, hroot]
        have hlt : |t - L.rRoot w| < ρ₂ := by linarith
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hlt
      have him := L.lin_real (Function.update w (Fin.last _) t) hbase_t hdist_complex
      change (L.lin (Function.update (complexify w) (Fin.last _) (t : ℂ))).im = 0
      rw [← hcomplexify_update t]
      exact him
    have him_eventually :
        (fun t : ℝ => (Complex.I * slice (t : ℂ)).re) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x hδ] with t ht
      have ht' : |t - x| < δ := by
        simpa [Real.dist_eq] using (Metric.mem_ball.mp ht)
      have him := hreal_on_interval t ht'
      simp [him]
    have hzero_deriv :
        HasDerivAt (fun t : ℝ => (Complex.I * slice (t : ℂ)).re) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq him_eventually
    have hI_deriv :
        HasDerivAt (fun t : ℝ => (Complex.I * slice (t : ℂ)).re)
          (Complex.I * D).re x :=
      (hslice.const_mul Complex.I).real_of_complex
    have hD_im : D.im = 0 := by
      have hmul : (Complex.I * D).re = 0 := hI_deriv.unique hzero_deriv
      simpa [Complex.mul_re] using hmul
    have hD_real : D = (D.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hD_im
    have hD_re_ne : D.re ≠ 0 := by
      intro h
      apply hreg
      rw [hD_real, h]
      simp
    rw [hreal_deriv.deriv]
    exact hD_re_ne

end ZeroLinearization

end Hilbert16.BoxKernels
