import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OnBranch
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RealizedGap
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Branch readings: `brPhys_size`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric Filter

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

private theorem stateDeriv_lin_im_zero {x : Space (N.factor.ordinaryCount + N.profiles.count + 1)}
    (hbase : complexify x ∈ baseBoxC (complexify ω₀) ρ₁)
    (hstate : ‖complexify x (Fin.last _) - L.root (complexify x)‖ < ρ₂) :
    (stateDeriv L.lin (complexify x)).im = 0 := by
  let w := complexify x
  let s : ℂ := w (Fin.last _)
  let f : ℂ → ℂ := fun z => L.lin (setStateC w z)
  have han : AnalyticAt ℂ L.lin w := L.lin_analytic w ⟨hbase, hstate⟩
  have hupdate : AnalyticAt ℂ (fun z : ℂ => setStateC w z) s := by
    apply AnalyticAt.pi
    intro i
    by_cases hi : i = Fin.last _
    · subst i
      have heq : (fun z : ℂ => setStateC w z (Fin.last _)) = id := by
        funext z
        simp [setStateC]
      rw [heq]
      exact analyticAt_id
    · have heq : (fun z : ℂ => setStateC w z i) = fun _ : ℂ => w i := by
        funext z
        simp [setStateC, hi]
      rw [heq]
      exact analyticAt_const
  have hslice : AnalyticAt ℂ f s := by
    have han' : AnalyticAt ℂ L.lin (setStateC w s) := by
      simpa [s, w, setStateC] using han
    exact han'.comp hupdate
  have hderiv : HasDerivAt f (deriv f s) s := hslice.differentiableAt.hasDerivAt
  have hneg : HasDerivAt (fun z : ℂ => -Complex.I * f z)
      (-Complex.I * deriv f s) s := hderiv.const_mul _
  have hδ : 0 < ρ₂ - ‖s - L.root w‖ := by
    have hs' : ‖s - L.root w‖ < ρ₂ := by simpa [s, w] using hstate
    linarith
  have himag_zero : ∀ᶠ t : ℝ in nhds (x (Fin.last _)),
      (-Complex.I * f (t : ℂ)).re = 0 := by
    filter_upwards [Metric.ball_mem_nhds _ hδ] with t ht
    let xt := Function.update x (Fin.last _) t
    have hcx : complexify xt = setStateC w (t : ℂ) := by
      funext i
      by_cases hi : i = Fin.last _
      · subst i
        simp [xt, w, setStateC, complexify]
      · simp [xt, w, setStateC, complexify, hi]
    have hord : argOrdC (complexify xt) = argOrdC w := by
      rw [hcx]
      funext i
      simp only [argOrdC, setStateC]
      simp [Function.update_of_ne (by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega : Fin.castAdd 1 (Fin.castAdd N.profiles.count i) ≠ Fin.last _)]
    have hprof : argProfC (complexify xt) = argProfC w := by
      rw [hcx]
      funext i
      simp only [argProfC, setStateC]
      simp [Function.update_of_ne (by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega : Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount i) ≠ Fin.last _)]
    have hbase' : complexify xt ∈ baseBoxC (complexify ω₀) ρ₁ := by
      simpa [baseBoxC, hord, hprof, w] using hbase
    have hroot' : L.root (complexify xt) = L.root w :=
      L.root_read (complexify xt) w hord hprof
    have hdelta : ‖(t : ℂ) - w (Fin.last _)‖ < ρ₂ - ‖s - L.root w‖ := by
      have ht' : |t - x (Fin.last _)| < ρ₂ - ‖s - L.root w‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using ht
      rw [show w (Fin.last _) = (x (Fin.last _) : ℂ) by rfl,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact ht'
    have hstate' : ‖complexify xt (Fin.last _) - L.root (complexify xt)‖ < ρ₂ := by
      have hroot'' : L.root (setStateC w (t : ℂ)) = L.root w := by
        simpa [hcx] using hroot'
      rw [hcx, hroot'', setStateC]
      simp [Function.update]
      have hsum : ‖(t : ℂ) - w (Fin.last _)‖ +
          ‖w (Fin.last _) - L.root w‖ < ρ₂ := by
        rw [show w (Fin.last _) = s by rfl]
        linarith
      calc
        ‖(t : ℂ) - L.root w‖ =
            ‖((t : ℂ) - w (Fin.last _)) + (w (Fin.last _) - L.root w)‖ := by
              congr 1
              ring
        _ ≤ ‖(t : ℂ) - w (Fin.last _)‖ + ‖w (Fin.last _) - L.root w‖ := norm_add_le _ _
        _ < ρ₂ := hsum
    have him : (L.lin (complexify xt)).im = 0 := L.lin_real xt hbase' hstate'
    have hval : f (t : ℂ) = L.lin (complexify xt) := by rw [hcx]
    rw [hval]
    simpa using him
  have hderivReal := hneg.real_of_complex
  have hevent : (fun t : ℝ => (-Complex.I * f (t : ℂ)).re) =ᶠ[nhds (x (Fin.last _))]
      fun _ => 0 := by
    filter_upwards [himag_zero] with t ht
    exact ht
  have hderivZero : deriv (fun t : ℝ => (-Complex.I * f (t : ℂ)).re)
      (x (Fin.last _)) = 0 := by
    rw [hevent.deriv_eq]
    simp
  have hderivValue := hderivReal.deriv
  have heq : (deriv f s).im = 0 := by
    have hval : (-Complex.I * deriv f s).re = 0 := by
      have heq' : deriv (fun t : ℝ => (-Complex.I * f (t : ℂ)).re)
          (x (Fin.last _)) = (-Complex.I * deriv f s).re := by
        simpa [s, w] using hderivValue
      rw [← heq']
      exact hderivZero
    simpa using hval
  change (deriv f s).im = 0
  exact heq

/-
Proof sketch:
The physical profile tuple is the real slice of `profChange`, so `prof_size`
and `realized_prof_norm` give the desired componentwise bound. For the state,
the real root from `hsimple` lies in the linearizer tube around `L.root`.
Reality of `lin` and its state derivative, together with `lin_eq`, shows that
the real derivative margin forces the root to be a zero of the complex factor.
Then `root_unique` identifies it with `L.root`, and `lin_size` gives the state
bound.
-/
/-- Realized profiles and linear states of the branch are below `C₁ ε`. -/
theorem brPhys_size (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N) (hlam : N.clockPower = 0)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) :
    (∀ x ∈ L.brSupp, ∀ j,
      |N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) *
        Real.exp ((N.profiles.clockPower j : ℝ) *
          (Real.log (P.coordinate x).1 +
            L.rPot (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) /
              L.rBbar (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))))| ≤ C₁ * ε) ∧
    ∀ x ∈ L.brSupp,
      |L.rLin (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))| ≤ C₁ * ε := by
  classical
  rcases hsimple with ⟨root, hroot, hroom⟩
  constructor
  · intro x hx j
    rcases hx with ⟨hxRegion, hxTube⟩
    let p : Space a := fun i => x (Fin.castAdd 2 i)
    let q := boxArg N p (P.coordinate x)
    let w := complexify q
    let τ := (P.coordinate x).1
    let X := N.profiles.value p τ 1
    obtain ⟨hzero, hmargin, hnear, _, _⟩ := hroot x hxRegion
    have hεpos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hnear
    have hρ₁pos : 0 < ρ₁ := by linarith
    have hX : ‖argProf q‖ < ε := realized_prof_norm (N := N) hxRegion hεpos
    have hω : ‖argOrd q - ω₀‖ < ρ₁ := by
      have := hxTube.1
      change ‖argOrd q - ω₀‖ < 3 * ρ₁ / 4 at this
      linarith
    have hXρ : ‖argProf q‖ < ρ₁ := lt_trans hX (by linarith)
    have hbase : w ∈ baseBoxC (complexify ω₀) ρ₁ :=
      complexify_mem_baseBoxC hω hXρ
    have hτ : 0 < (P.coordinate x).1 := P.positive_clock x hxRegion
    have hphys : N.profiles.value p (P.coordinate x).1 1 j =
        N.profiles.coefficient j p * Real.exp
          ((N.profiles.clockPower j : ℝ) * Real.log (P.coordinate x).1) := by
      have hv : N.profiles.value p (P.coordinate x).1 1 j =
          N.profiles.coefficient j p * Real.rpow (P.coordinate x).1
            (N.profiles.clockPower j : ℝ) := by
        simp [ScalarProfiles.value]
      rw [hv]
      have hrpow : Real.rpow (P.coordinate x).1
          (N.profiles.clockPower j : ℝ) =
          Real.exp (Real.log (P.coordinate x).1 * (N.profiles.clockPower j : ℝ)) :=
        Real.rpow_def_of_pos hτ _
      calc
        N.profiles.coefficient j p * Real.rpow (P.coordinate x).1
            (N.profiles.clockPower j : ℝ)
            = N.profiles.coefficient j p *
                Real.exp (Real.log (P.coordinate x).1 * (N.profiles.clockPower j : ℝ)) := by
                  rw [hrpow]
        _ = N.profiles.coefficient j p *
              Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (P.coordinate x).1) := by
                apply congrArg (fun y : ℝ => N.profiles.coefficient j p * Real.exp y)
                ring
    have hprof : profChange N.profiles.clockPower L.pot L.bbar w j =
        ((N.profiles.coefficient j p * Real.exp
          ((N.profiles.clockPower j : ℝ) *
            (Real.log (P.coordinate x).1 + L.rPot q / L.rBbar q))) : ℝ) := by
      have harg : argProf q j = N.profiles.value p (P.coordinate x).1 1 j := by
        simp [q, p, boxArg, argProf, ScalarFactor.arguments]
      have hPot : L.pot w = (L.rPot q : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa [w] using L.pot_real q hbase
      have hBbar : L.bbar w = (L.rBbar q : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa [w] using L.bbar_real q hbase
      rw [profChange, argProfC_complexify]
      simp only [complexify]
      rw [harg, hphys, hPot, hBbar]
      simp only [Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_assoc]
      apply congrArg (fun y : ℂ => (N.profiles.coefficient j p : ℂ) * y)
      rw [← Complex.exp_add]
      apply congrArg Complex.exp
      push_cast
      ring
    have hsize := L.prof_size w hbase
    have hbound : |N.profiles.coefficient j p * Real.exp
          ((N.profiles.clockPower j : ℝ) *
            (Real.log (P.coordinate x).1 + L.rPot q / L.rBbar q))| < C₁ * ε := by
      calc
      |N.profiles.coefficient j p * Real.exp
          ((N.profiles.clockPower j : ℝ) *
            (Real.log (P.coordinate x).1 + L.rPot q / L.rBbar q))|
          = ‖profChange N.profiles.clockPower L.pot L.bbar w j‖ := by
              rw [hprof]
              rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖profChange N.profiles.clockPower L.pot L.bbar w‖ := norm_le_pi_norm _ _
      _ ≤ C₁ * ‖argProfC w‖ := hsize
      _ = C₁ * ‖argProf q‖ := by rw [argProfC_complexify, norm_complexify]
      _ < C₁ * ε := mul_lt_mul_of_pos_left hX (by linarith)
    exact (by simpa [p, q] using hbound.le)
  · intro x hx
    rcases hx with ⟨hxRegion, hxTube⟩
    let p : Space a := fun i => x (Fin.castAdd 2 i)
    let q := boxArg N p (P.coordinate x)
    let w := complexify q
    let τ := (P.coordinate x).1
    let X := N.profiles.value p τ 1
    obtain ⟨hzero, hmargin, hnear, _, _⟩ := hroot x hxRegion
    have hεpos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hnear
    have hρ₁pos : 0 < ρ₁ := by linarith
    have hX : ‖argProf q‖ < ε := realized_prof_norm (N := N) hxRegion hεpos
    have hω : ‖argOrd q - ω₀‖ < ρ₁ := by
      have := hxTube.1
      change ‖argOrd q - ω₀‖ < 3 * ρ₁ / 4 at this
      linarith
    have hXρ : ‖argProf q‖ < ρ₁ := lt_trans hX (by linarith)
    have hbase : w ∈ baseBoxC (complexify ω₀) ρ₁ :=
      complexify_mem_baseBoxC hω hXρ
    have hτpos : 0 < τ := P.positive_clock x hxRegion
    have hρ₂pos : 0 < ρ₂ := by
      have hsmall := hxTube.2.2
      have hlast : q (Fin.last _) = (P.coordinate x).2 := by
        simpa [q] using boxArg_last (N := N) p (P.coordinate x)
      rw [show boxArg N p (P.coordinate x) (Fin.last _) = q (Fin.last _) by rfl, hlast] at hsmall
      have hnonneg := abs_nonneg ((P.coordinate x).2 - L.rRoot q)
      linarith
    have hstateTube : |(P.coordinate x).2 - L.rRoot q| < ρ₂ / 2 := by
      have hsmall := hxTube.2.2
      have hlast : q (Fin.last _) = (P.coordinate x).2 := by
        simpa [q] using boxArg_last (N := N) p (P.coordinate x)
      rw [show boxArg N p (P.coordinate x) (Fin.last _) = q (Fin.last _) by rfl, hlast] at hsmall
      exact hsmall
    have hle : ε ≤ C₁ * ε := by
      simpa using mul_le_mul_of_nonneg_right hC₁ hεpos.le
    have hεquarter : 4 * ε < ρ₂ := by nlinarith [hε, hle]
    let r := root p X
    have hnearRev : |r - (P.coordinate x).2| < ε := by
      simpa [r, X, τ, abs_sub_comm] using hnear
    have hrc : |r - L.rRoot q| < ρ₂ := by
      calc
        |r - L.rRoot q| = |(r - (P.coordinate x).2) + ((P.coordinate x).2 - L.rRoot q)| := by
          congr 1
          ring
        _ ≤ |r - (P.coordinate x).2| + |(P.coordinate x).2 - L.rRoot q| := abs_add_le _ _
        _ < ε + ρ₂ / 2 := add_lt_add hnearRev hstateTube
        _ < ρ₂ := by nlinarith [hεquarter, hρ₂pos]
    let qR := N.factor.arguments p X r
    let wR := complexify qR
    have hqR : qR = boxArg N p (τ, r) := rfl
    have hOrdEq : argOrd qR = argOrd q := by
      funext i
      simp [qR, q, X, τ, boxArg, argOrd, ScalarFactor.arguments]
    have hProfEq : argProf qR = argProf q := by
      funext i
      simp [qR, q, X, τ, boxArg, argProf, ScalarFactor.arguments]
    have hOrdR : argOrd qR = N.factor.ordinary p := by
      rw [hqR, boxArg_ord]
    have hωOrd : ‖N.factor.ordinary p - ω₀‖ < ρ₁ := by
      have hω' := hω
      change ‖argOrd (boxArg N p (P.coordinate x)) - ω₀‖ < ρ₁ at hω'
      rw [boxArg_ord] at hω'
      exact hω'
    have hωR : ‖argOrd qR - ω₀‖ < ρ₁ := by rw [hOrdR]; exact hωOrd
    have hXρR : ‖argProf qR‖ < ρ₁ := by simpa [hProfEq] using hXρ
    have hbaseR : wR ∈ baseBoxC (complexify ω₀) ρ₁ := by
      exact complexify_mem_baseBoxC hωR hXρR
    have hrootRead : L.root wR = L.root w := by
      apply L.root_read
      · rw [argOrdC_complexify, argOrdC_complexify, hOrdEq]
      · rw [argProfC_complexify, argProfC_complexify, hProfEq]
    have hrootReal : L.root w = (L.rRoot q : ℂ) := by
      have him := L.root_real q (by simpa [w] using hbase)
      apply Complex.ext
      · rfl
      · simpa [w, rRoot] using him
    have hrootR : L.root wR = (L.rRoot q : ℂ) := hrootRead.trans hrootReal
    have hstateR : ‖wR (Fin.last _) - L.root wR‖ < ρ₂ := by
      have hlast : qR (Fin.last _) = r := by
        simpa [qR, X, τ, boxArg] using boxArg_last (N := N) p (τ, r)
      rw [show wR (Fin.last _) = (qR (Fin.last _) : ℂ) by rfl, hlast, hrootR,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hrc
    have hlinImR : (L.lin wR).im = 0 := L.lin_real qR hbaseR hstateR
    have hlinDerivImR : (stateDeriv L.lin wR).im = 0 :=
      stateDeriv_lin_im_zero L hbaseR hstateR
    let freal : ℝ → ℝ := fun u => N.factor.value p X u
    have hmargin' : F.regularMargin ≤ |deriv freal r| := by
      simpa [freal, r, X] using hmargin
    have hderivNe : deriv freal r ≠ 0 := by
      have hpos := F.regularMargin_positive
      have habs : 0 < |deriv freal r| := lt_of_lt_of_le hpos hmargin'
      exact abs_pos.mp habs
    let δ := ρ₂ - |r - L.rRoot q|
    have hδ : 0 < δ := sub_pos.mpr hrc
    let b : ℂ := stateDeriv N.factor.field.value (setStateC wR (L.root wR))
    have hprops : ∀ u : ℝ, u ∈ Metric.ball r δ →
        (stateDeriv L.lin (complexify (N.factor.arguments p X u))).re ≠ 0 ∧
          (stateDeriv L.lin (complexify (N.factor.arguments p X u))).re * freal u =
            b.re * (L.lin (complexify (N.factor.arguments p X u))).re := by
      intro u hu
      let qU := N.factor.arguments p X u
      let wU := complexify qU
      have hu' : |u - r| < δ := by
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hu
      have hdistU : |u - L.rRoot q| < ρ₂ := by
        calc
          |u - L.rRoot q| = |(u - r) + (r - L.rRoot q)| := by congr 1 <;> ring
          _ ≤ |u - r| + |r - L.rRoot q| := abs_add_le _ _
          _ < δ + |r - L.rRoot q| := by linarith [hu']
          _ = ρ₂ := by simp [δ]
      have hOrdU : argOrd qU = N.factor.ordinary p := by
        change argOrd (boxArg N p (τ, u)) = N.factor.ordinary p
        rw [boxArg_ord]
      have hProfU : argProf qU = X := by
        funext i
        change (Fin.append (Fin.append (N.factor.ordinary p) X)
          (fun _ : Fin 1 => u)) (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount i) :
            Fin (N.factor.ordinaryCount + N.profiles.count + 1)) = X i
        simp
      have hProfRValue : argProf qR = X := by
        funext i
        change (Fin.append (Fin.append (N.factor.ordinary p) X)
          (fun _ : Fin 1 => r)) (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount i) :
            Fin (N.factor.ordinaryCount + N.profiles.count + 1)) = X i
        simp
      have hXnorm : ‖X‖ < ρ₁ := by rw [← hProfRValue]; exact hXρR
      have hbaseU : wU ∈ baseBoxC (complexify ω₀) ρ₁ := by
        apply complexify_mem_baseBoxC
        · rw [hOrdU]
          exact hωOrd
        · rw [hProfU]
          exact hXnorm
      have hordU : argOrdC wU = argOrdC wR := by
        rw [argOrdC_complexify, argOrdC_complexify]
        exact congrArg complexify (hOrdU.trans hOrdR.symm)
      have hprofU : argProfC wU = argProfC wR := by
        rw [argProfC_complexify, argProfC_complexify]
        exact congrArg complexify (hProfU.trans hProfRValue.symm)
      have hrootU : L.root wU = L.root wR := L.root_read wU wR hordU hprofU
      have hlastU : qU (Fin.last _) = u := by
        simpa [qU, boxArg] using boxArg_last (N := N) p (τ, u)
      have hstateU : ‖wU (Fin.last _) - L.root wU‖ < ρ₂ := by
        rw [show wU (Fin.last _) = (qU (Fin.last _) : ℂ) by rfl, hlastU,
          hrootU, hrootR, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hdistU
      have hAIm : (stateDeriv L.lin wU).im = 0 := stateDeriv_lin_im_zero L hbaseU hstateU
      have hLinIm : (L.lin wU).im = 0 := L.lin_real qU hbaseU hstateU
      have hANe : stateDeriv L.lin wU ≠ 0 := L.lin_regular wU hbaseU hstateU
      have hARe : (stateDeriv L.lin wU).re ≠ 0 := by
        intro h
        apply hANe
        apply Complex.ext
        · simpa [h]
        · simpa using hAIm
      have hset : setStateC wU (L.root wU) = setStateC wR (L.root wR) := by
        have hqUpdate : qU = Function.update qR (Fin.last _) u := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · have hne : (Fin.castAdd 1 j : Fin (N.factor.ordinaryCount + N.profiles.count + 1)) ≠
                Fin.last (N.factor.ordinaryCount + N.profiles.count) := by
              intro heq
              have hv := congrArg Fin.val heq
              simp at hv
              omega
            simp [qU, qR, ScalarFactor.arguments, hne]
          · fin_cases j
            change qU (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) =
              Function.update qR (Fin.last _) u
                (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1))
            rw [show (0 : Fin 1) = Fin.last 0 by rfl, Fin.natAdd_last]
            simp only [Nat.add_zero, Function.update_self]
            exact hlastU
        have hcxU : wU = setStateC wR (u : ℂ) := by
          funext i
          by_cases hi : i = Fin.last _
          · subst i
            simp [wU, wR, hqUpdate, setStateC, complexify]
          · simp [wU, wR, hqUpdate, setStateC, complexify, hi]
        rw [hrootU, hcxU]
        funext i
        by_cases hi : i = Fin.last _
        · subst i
          simp [setStateC]
        · simp [setStateC, hi]
      have heqU := L.lin_eq wU hbaseU hstateU
      rw [hset] at heqU
      have hrealU : (N.factor.field.value wU).re = freal u := by
        rfl
      have hrelation : (stateDeriv L.lin wU).re * freal u = b.re * (L.lin wU).re := by
        have hre := congrArg Complex.re heqU
        simpa [b, hrealU, Complex.mul_re, hAIm, hLinIm] using hre
      exact ⟨hARe, hrelation⟩
    have hbre : b.re ≠ 0 := by
      intro hb
      have hzeroEvent : freal =ᶠ[nhds r] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds r hδ] with u hu
        obtain ⟨hA, hrel⟩ := hprops u hu
        have hz : (stateDeriv L.lin (complexify (N.factor.arguments p X u))).re * freal u = 0 := by
          rw [hrel, hb]
          simp
        rcases mul_eq_zero.mp hz with hA' | hval
        · exact (hA hA').elim
        · exact hval
      have hderivZero : deriv freal r = 0 := by
        rw [hzeroEvent.deriv_eq]
        simp
      have hmarginZero : F.regularMargin ≤ 0 := by simpa [hderivZero] using hmargin'
      linarith [F.regularMargin_positive]
    have hfr : freal r = 0 := by simpa [freal, r, X] using hzero
    have hlinZeroRe : (L.lin wR).re = 0 := by
      obtain ⟨_, hrel⟩ := hprops r (by simpa [Metric.mem_ball, dist_self] using hδ)
      have hz : b.re * (L.lin wR).re = 0 := by
        rw [← hrel, hfr]
        ring
      rcases mul_eq_zero.mp hz with hb | hl
      · exact (hbre hb).elim
      · exact hl
    have hlinZero : L.lin wR = 0 := by
      apply Complex.ext
      · simpa using hlinZeroRe
      · simpa using hlinImR
    have hlinEqR := L.lin_eq wR hbaseR hstateR
    have hfieldZeroR : N.factor.field.value wR = 0 := by
      rw [hlinZero, mul_zero] at hlinEqR
      rcases mul_eq_zero.mp hlinEqR with hA | hG
      · exact (L.lin_regular wR hbaseR hstateR hA).elim
      · exact hG
    have hfieldZeroAtR : N.factor.field.value (setStateC wR (r : ℂ)) = 0 := by
      have hlastR : wR (Fin.last _) = (r : ℂ) := by
        have hlastR' : qR (Fin.last _) = r := by
          simpa [qR, X, τ, boxArg] using boxArg_last (N := N) p (τ, r)
        rw [show wR (Fin.last _) = (qR (Fin.last _) : ℂ) by rfl, hlastR']
      have hsetR : setStateC wR (r : ℂ) = wR := by
        funext i
        by_cases hi : i = Fin.last _
        · subst i
          simp [setStateC, hlastR]
        · simp [setStateC, hi]
      simpa [hsetR] using hfieldZeroR
    have hrootNearζ : ‖(r : ℂ) - (ζ₀ : ℂ)‖ < 4 * ρ₂ := by
      have hrootNear := L.root_near w hbase
      have hc : |L.rRoot q - ζ₀| < ρ₂ := by
        rw [hrootReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hrootNear
        exact hrootNear
      calc
        ‖(r : ℂ) - (ζ₀ : ℂ)‖ = |r - ζ₀| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ = |(r - L.rRoot q) + (L.rRoot q - ζ₀)| := by congr 1 <;> ring
        _ ≤ |r - L.rRoot q| + |L.rRoot q - ζ₀| := abs_add_le _ _
        _ < 4 * ρ₂ := by nlinarith [hrc, hc, hρ₂pos]
    have hrootEq : (r : ℂ) = L.root wR :=
      L.root_unique wR hbaseR (r : ℂ) hrootNearζ hfieldZeroAtR
    have hrEqReal : r = L.rRoot q := by
      have hh := hrootEq.trans hrootR
      have hre := congrArg Complex.re hh
      simpa using hre
    have hclose : |(P.coordinate x).2 - L.rRoot q| < ε := by
      calc
        |(P.coordinate x).2 - L.rRoot q| = |(P.coordinate x).2 - r| := by rw [← hrEqReal]
        _ < ε := by simpa [r, X, τ, abs_sub_comm] using hnear
    have hdist : ‖w (Fin.last _) - L.root w‖ = |(P.coordinate x).2 - L.rRoot q| := by
      rw [hrootReal]
      have hlast : q (Fin.last _) = (P.coordinate x).2 := by
        simpa [q] using boxArg_last (N := N) p (P.coordinate x)
      rw [show w (Fin.last _) = (q (Fin.last _) : ℂ) by rfl, hlast]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle : ε ≤ C₁ * ε := by
      simpa using mul_le_mul_of_nonneg_right hC₁ hεpos.le
    have hεlt : ε < ρ₂ := by nlinarith [hε, hle]
    have hstate : ‖w (Fin.last _) - L.root w‖ < ρ₂ := by
      rw [hdist]
      exact hclose.trans hεlt
    have hlin := L.lin_size w hbase hstate
    calc
      |L.rLin q| = |(L.lin w).re| := by rfl
      _ ≤ ‖L.lin w‖ := Complex.abs_re_le_norm _
      _ ≤ C₁ * ‖w (Fin.last _) - L.root w‖ := hlin
      _ = C₁ * |(P.coordinate x).2 - L.rRoot q| := by rw [hdist]
      _ ≤ C₁ * ε := mul_le_mul_of_nonneg_left hclose.le (by linarith)

end ZeroLinearization

end Hilbert16.BoxKernels
