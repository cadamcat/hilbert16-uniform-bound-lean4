import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerFactorSlice
import Hilbert16.BoxKernels.ShortFactorRoom
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.BoxKernels.UniformOriginRoot
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Persistence of realized roots to zero profiles
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-
Proof sketch:
Take `(r, η) := exists_frame_root_tolerance F` (needs `1 ≤ argumentCountBound`, which
follows from `FitsFrame`'s `k + r + 1 ≤ argumentCountBound`; if needed add the case split
or use `max 1`). For `ε ≤ ηr := min η (F.room / 16)` apply
`exists_origin_root_of_realized_root N F hF hx (root p X) r ε` (profiles `|X_j| < ε` from
`N.profile_small`, `|z - root| < ε` from the hypothesis) to get `z₀` with value `0`,
margin `m/2` and `(m/2) |z₀ - root| ≤ |f(0, root)|`; the profile Lipschitz bound
(`factor_value_move_le_of_fits`) gives `|f(0, root)| ≤ L ε` with `L` from the frame, so
`|z₀ - z| ≤ (1 + 2L/m) ε =: Cr ε`. The complex value at real points is real
(`real_values`), so `realValue = 0` gives `value = 0`; `stateDeriv` equals the real
derivative of the real slice (`deriv_value_state_slice` / `hasDerivAt_args_state`).
The polydisc of radius `room/2` around `(ω, 0, z₀)` lies within `room/2 + (1 + Cr) ε`
of the realized argument, hence in `ball center (2 radius) ⊆ domain`
(`F.room ≤ N.factor.radius`, `N.room`, `larger_room`).
-/
/-- At every realized point the realized root persists to a root at zero
profiles, within a frame multiple of the tolerance, with half the margin
and a frame polydisc inside the factor domain.
Source: 09-subdivision.tex:365–401; 10-terminal.tex:199–218. -/
theorem realized_origin_root (F : TerminalAnalyticFrame) :
    ∃ ηr Cr : ℝ, 0 < ηr ∧ 0 < Cr ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε), 0 < ε → ε ≤ ηr →
      N.factor.FitsFrame F → SimpleRootHyp F N → ∀ x ∈ P.region, ∃ ζ₀ : ℝ,
        |ζ₀ - (P.coordinate x).2| ≤ Cr * ε ∧
        polyC (complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))) (ζ₀ : ℂ)
          (F.room / 2) ⊆ N.factor.field.domain ∧
        N.factor.field.value
          (mkArgC (complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))) 0 ζ₀) = 0 ∧
        F.regularMargin / 2 ≤ ‖stateDeriv N.factor.field.value
          (mkArgC (complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))) 0 ζ₀)‖ := by
  by_cases hDnat : 1 ≤ F.argumentCountBound
  · have hD : (1 : ℝ) ≤ (F.argumentCountBound : ℝ) := by
      exact_mod_cast hDnat
    obtain ⟨r, η, hr, hη, hηroom, hinnerT, hΔroomT, hsmallT, hvarT⟩ :=
      exists_frame_root_tolerance F hD
    let D : ℝ := F.argumentCountBound
    let L : ℝ := D * (2 * F.analyticBound / F.room) * D
    let Cr : ℝ := 1 + 2 * L / F.regularMargin
    let ηr : ℝ := min η (F.room / (2 * (1 + Cr)))
    have hDnn : 0 ≤ D := by dsimp [D]; positivity
    have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
    have hBroom : 0 < 2 * F.analyticBound / F.room :=
      div_pos (mul_pos (by norm_num) F.analyticBound_positive) F.room_positive
    have hLpos : 0 < L := by
      dsimp [L]
      exact mul_pos (mul_pos hDpos hBroom) hDpos
    have hCr : 1 ≤ Cr := by
      dsimp [Cr]
      have hterm : 0 < 2 * L / F.regularMargin := div_pos (by positivity)
        F.regularMargin_positive
      linarith
    have hCrnn : 0 ≤ Cr := le_trans (by norm_num) hCr
    have hηr : 0 < ηr := by
      dsimp [ηr]
      exact lt_min hη (div_pos F.room_positive (by positivity))
    refine ⟨ηr, Cr, hηr, by dsimp [Cr]; positivity, ?_⟩
    intro d a A P ε N hε0 hε hF hsimple x hx
    have hεη : ε ≤ η := hε.trans (min_le_left _ _)
    have hεshift : (1 + Cr) * ε ≤ F.room / 2 := by
      have h := hε.trans (min_le_right _ _)
      have hnonneg : 0 ≤ 1 + Cr := by linarith
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + Cr)
      have heq : (1 + Cr) * (F.room / (2 * (1 + Cr))) = F.room / 2 := by
        field_simp
      rw [heq] at hmul
      exact hmul
    have hCrmul : Cr * ε ≤ F.room / 2 := by
      have hle : Cr ≤ 1 + Cr := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hε0.le
      exact hmul.trans (by linarith)
    have hcard : (Fintype.card
        (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) ≤ D := by
      change (Fintype.card
        (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
          ≤ (F.argumentCountBound : ℝ)
      rw [Fintype.card_fin]
      exact_mod_cast hF.1
    rcases hsimple with ⟨root, hroot, _hprofile⟩
    have hdata := hroot x hx
    dsimp at hdata
    rcases hdata with ⟨hzeroX, hmarginX, hclose, _hzeroOrigin, _hmarginOrigin⟩
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let X : Space N.profiles.count :=
      N.profiles.value p (P.coordinate x).1 1
    let zc : ℝ := root p X
    have hX : ∀ j, |X j| ≤ ε := by
      intro j
      exact le_of_lt (N.profile_small x hx j)
    have hzcClose : |zc - (P.coordinate x).2| ≤ ε := by
      rw [abs_sub_comm]
      exact le_of_lt hclose
    have hinner : D * (r + 2 * ε) ≤ N.factor.radius / 2 := by
      have hmono : D * (r + 2 * ε) ≤ D * (r + 2 * η) := by
        apply mul_le_mul_of_nonneg_left _ hDnn
        linarith
      exact hmono.trans (hinnerT N.factor.radius hF.2.2)
    have hΔroom : r + ε ≤ F.room := by linarith [hΔroomT]
    have hsmallArith : D * (2 * F.analyticBound / F.room) * (D * ε)
        < F.regularMargin / 2 * r := by
      have hεD : D * ε ≤ D * η := mul_le_mul_of_nonneg_left hεη hDnn
      have hLipCoeff : 0 ≤ D * (2 * F.analyticBound / F.room) :=
        mul_nonneg hDnn hBroom.le
      have hmono := mul_le_mul_of_nonneg_left hεD hLipCoeff
      exact lt_of_le_of_lt (by simpa [D] using hmono) (by simpa [D] using hsmallT)
    have hvarArith : D * (16 * F.analyticBound / F.room ^ 2) *
        (D * (r + 2 * ε)) ≤ F.regularMargin / 2 := by
      have harg : r + 2 * ε ≤ r + 2 * η := by linarith
      have hargMono : D * (r + 2 * ε) ≤ D * (r + 2 * η) :=
        mul_le_mul_of_nonneg_left harg hDnn
      have hBroom2 : 0 < 16 * F.analyticBound / F.room ^ 2 :=
        div_pos (mul_pos (by norm_num) F.analyticBound_positive)
          (sq_pos_of_pos F.room_positive)
      have hcoeff : 0 ≤ D * (16 * F.analyticBound / F.room ^ 2) :=
        mul_nonneg hDnn hBroom2.le
      have hmono := mul_le_mul_of_nonneg_left hargMono hcoeff
      have hT : D * (16 * F.analyticBound / F.room ^ 2) *
          (D * (r + 2 * η)) ≤ F.regularMargin / 2 := by
        simpa [D] using hvarT
      exact hmono.trans hT
    obtain ⟨ζ₀, hζmem, hzero, hmargin, hrootdist, hdoubled⟩ :=
      exists_origin_root_of_realized_root N F hF hx zc r ε hr hε0.le
        hX (by simpa [zc] using le_of_lt hclose) hzeroX hmarginX
        hinner hΔroom hsmallArith hvarArith
    have hDε : D * ε ≤ D * (r + 2 * ε) := by
      apply mul_le_mul_of_nonneg_left _ hDnn
      linarith
    have hcardε : (Fintype.card
        (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) * ε
        ≤ D * (r + 2 * ε) := by
      exact (mul_le_mul_of_nonneg_right hcard hε0.le).trans hDε
    have hmemBase : complexify (N.factor.arguments p X (P.coordinate x).2) ∈
        Metric.ball N.factor.center N.factor.radius := by
      simpa [p, X] using N.room x hx
    have hmemX : complexify (N.factor.arguments p X zc) ∈
        Metric.ball N.factor.center (3 * N.factor.radius / 2) := by
      rw [Metric.mem_ball] at hmemBase ⊢
      have hmove := dist_factor_arguments_move_le N p X X
        (P.coordinate x).2 zc ε hε0.le (by intro j; simp [hε0.le]) (by
          simpa [zc] using hzcClose)
      have htri := dist_triangle
        (complexify (N.factor.arguments p X zc))
        (complexify (N.factor.arguments p X (P.coordinate x).2)) N.factor.center
      have hdistComplex : dist (complexify (N.factor.arguments p X zc))
          (complexify (N.factor.arguments p X (P.coordinate x).2))
          ≤ D * (r + 2 * ε) := by
        rw [dist_complexify]
        exact hmove.trans hcardε
      have hsum : dist (complexify (N.factor.arguments p X zc)) N.factor.center
          < N.factor.radius / 2 + N.factor.radius := by
        linarith [htri, hdistComplex, hmemBase]
      calc dist (complexify (N.factor.arguments p X zc)) N.factor.center
          < N.factor.radius / 2 + N.factor.radius := hsum
        _ = 3 * N.factor.radius / 2 := by ring
    have hmem0 : complexify (N.factor.arguments p 0 zc) ∈
        Metric.ball N.factor.center (3 * N.factor.radius / 2) := by
      rw [Metric.mem_ball] at hmemBase ⊢
      have hmove := dist_factor_arguments_move_le N p X 0
        (P.coordinate x).2 zc ε hε0.le (by intro j; simpa [zero_sub, abs_neg] using hX j) (by
          simpa [zc] using hzcClose)
      have htri := dist_triangle
        (complexify (N.factor.arguments p 0 zc))
        (complexify (N.factor.arguments p X (P.coordinate x).2)) N.factor.center
      have hdistComplex : dist (complexify (N.factor.arguments p 0 zc))
          (complexify (N.factor.arguments p X (P.coordinate x).2))
          ≤ D * (r + 2 * ε) := by
        rw [dist_complexify]
        exact hmove.trans hcardε
      have hsum : dist (complexify (N.factor.arguments p 0 zc)) N.factor.center
          < N.factor.radius / 2 + N.factor.radius := by
        linarith [htri, hdistComplex, hmemBase]
      calc dist (complexify (N.factor.arguments p 0 zc)) N.factor.center
          < N.factor.radius / 2 + N.factor.radius := hsum
        _ = 3 * N.factor.radius / 2 := by ring
    have hdistX0 : dist (N.factor.arguments p 0 zc)
        (N.factor.arguments p X zc) ≤ D * ε := by
      have hmove := dist_factor_arguments_move_le N p X 0 zc zc ε hε0.le
        (by intro j; simpa [zero_sub, abs_neg] using hX j) (by simp [hε0.le])
      have hcardε' : (Fintype.card
          (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) * ε ≤ D * ε :=
        mul_le_mul_of_nonneg_right hcard hε0.le
      exact hmove.trans hcardε'
    have hvalueLip := factor_value_move_le_of_fits N F hF p 0 X zc zc hmem0 hmemX
    rw [hzeroX, sub_zero] at hvalueLip
    have hvalueSmall : |N.factor.value p 0 zc| ≤ L * ε := by
      have hcoef : 0 ≤ D * (2 * F.analyticBound / F.room) :=
        mul_nonneg hDnn hBroom.le
      calc |N.factor.value p 0 zc|
          ≤ D * (2 * F.analyticBound / F.room) *
              dist (N.factor.arguments p 0 zc) (N.factor.arguments p X zc) := by
            simpa [D] using hvalueLip
        _ ≤ D * (2 * F.analyticBound / F.room) * (D * ε) :=
          mul_le_mul_of_nonneg_left hdistX0 hcoef
        _ = L * ε := by dsimp [L]; ring
    have hrootdist' : |ζ₀ - zc| ≤ (2 * L / F.regularMargin) * ε := by
      have hcoeff : 0 < F.regularMargin / 2 := half_pos F.regularMargin_positive
      have hdiv : |ζ₀ - zc| ≤ |N.factor.value p 0 zc| / (F.regularMargin / 2) :=
        (le_div_iff₀ hcoeff).2 (by nlinarith [hrootdist])
      have hdivle : |N.factor.value p 0 zc| / (F.regularMargin / 2)
          ≤ (L * ε) / (F.regularMargin / 2) :=
        div_le_div_of_nonneg_right hvalueSmall (by positivity)
      have heq : (L * ε) / (F.regularMargin / 2)
          = (2 * L / F.regularMargin) * ε := by
        have hmne : F.regularMargin ≠ 0 := ne_of_gt F.regularMargin_positive
        field_simp
        <;> ring
      exact hdiv.trans (hdivle.trans_eq heq)
    have hζclose : |ζ₀ - (P.coordinate x).2| ≤ Cr * ε := by
      have htri := abs_sub_le ζ₀ zc (P.coordinate x).2
      dsimp [Cr, L] at *
      nlinarith [hrootdist', hzcClose]
    have hp : N.factor.ordinary p =
        N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) := by rfl
    have hdouble : complexify (N.factor.arguments p 0 ζ₀) ∈
        Metric.ball N.factor.center (2 * N.factor.radius) := by
      simpa [powerFactorSlice] using hdoubled
    have hdom0 : complexify (N.factor.arguments p 0 ζ₀) ∈ N.factor.field.domain :=
      N.factor.larger_room hdouble
    have harg : mkArgC (complexify (N.factor.ordinary p))
        (0 : ComplexSpace N.profiles.count) (ζ₀ : ℂ) =
        complexify (N.factor.arguments p 0 ζ₀) := by
      change Fin.append (Fin.append (complexify (N.factor.ordinary p))
          (0 : ComplexSpace N.profiles.count)) (fun _ : Fin 1 => (ζ₀ : ℂ)) =
        complexify (Fin.append (Fin.append (N.factor.ordinary p)
          (0 : Space N.profiles.count)) (fun _ : Fin 1 => ζ₀))
      rw [Hilbert16.TerminalAnnuli.complexify_append,
        Hilbert16.TerminalAnnuli.complexify_append]
      rfl
    have hzeroComplex : N.factor.field.value
        (mkArgC (complexify (N.factor.ordinary p)) 0 (ζ₀ : ℂ)) = 0 := by
      have him := N.factor.field.real_values (N.factor.arguments p 0 ζ₀) hdom0
      rw [harg]
      apply Complex.ext
      · change N.factor.field.realValue (N.factor.arguments p 0 ζ₀) = 0
        exact hzero
      · change (N.factor.field.value
          (fun j => (N.factor.arguments p 0 ζ₀ j : ℂ))).im = 0
        exact him
    let w₀ : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) :=
      complexify (N.factor.arguments p 0 ζ₀)
    let g : ℂ → ℂ := fun ζ => N.factor.field.value (setStateC w₀ ζ)
    have hdomW : w₀ ∈ N.factor.field.domain := hdom0
    have hmap0 : setStateC w₀ (ζ₀ : ℂ) = w₀ := by
      ext j
      by_cases hj : j = Fin.last (N.factor.ordinaryCount + N.profiles.count)
      · subst j
        simp [setStateC, Function.update_self, w₀, ScalarFactor.arguments,
          complexify, Fin.append_right_eq_snoc, Fin.snoc_last]
      · simp [setStateC, hj, Function.update_of_ne hj,
          w₀, ScalarFactor.arguments, complexify]
    have hmap : AnalyticAt ℂ (fun ζ : ℂ => setStateC w₀ ζ) (ζ₀ : ℂ) := by
      apply AnalyticAt.pi
      intro j
      by_cases hj : j = Fin.last (N.factor.ordinaryCount + N.profiles.count)
      · subst j
        simp only [setStateC, Function.update_self]
        exact analyticAt_id
      · simp only [setStateC, Function.update_of_ne hj]
        exact analyticAt_const
    have hgan : AnalyticAt ℂ g (ζ₀ : ℂ) :=
      (N.factor.field.analytic (setStateC w₀ (ζ₀ : ℂ)) (by
        simpa [hmap0] using hdomW)).comp hmap
    have hgderiv : HasDerivAt g (deriv g (ζ₀ : ℂ)) (ζ₀ : ℂ) :=
      hgan.differentiableAt.hasDerivAt
    have hlast : w₀ (Fin.last (N.factor.ordinaryCount + N.profiles.count)) =
        (ζ₀ : ℂ) := by
      simp [w₀, ScalarFactor.arguments, complexify,
        Fin.append_right_eq_snoc, Fin.snoc_last]
    have hstate : stateDeriv N.factor.field.value
        (mkArgC (complexify (N.factor.ordinary p)) 0 (ζ₀ : ℂ)) =
        deriv g (ζ₀ : ℂ) := by
      have hstateBase : stateDeriv N.factor.field.value w₀ = deriv g (ζ₀ : ℂ) := by
        change deriv (fun ζ => N.factor.field.value (setStateC w₀ ζ))
          (w₀ (Fin.last (N.factor.ordinaryCount + N.profiles.count))) =
          deriv (fun ζ => N.factor.field.value (setStateC w₀ ζ)) (ζ₀ : ℂ)
        rw [hlast]
      calc stateDeriv N.factor.field.value
            (mkArgC (complexify (N.factor.ordinary p)) 0 (ζ₀ : ℂ))
          = stateDeriv N.factor.field.value w₀ := by rw [harg]
        _ = deriv g (ζ₀ : ℂ) := hstateBase
    have hargReal (t : ℝ) : setStateC w₀ (t : ℂ) =
        complexify (N.factor.arguments p 0 t) := by
      ext j
      unfold setStateC
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [w₀, ScalarFactor.arguments, complexify, Function.update_self,
          Fin.append_right_eq_snoc, Fin.snoc_last]
      · simp only [Function.update_of_ne (Fin.castSucc_ne_last i)]
        simp_rw [castSucc_eq_castAdd_one i]
        refine Fin.addCases ?_ ?_ i
        · intro q
          simp [w₀, ScalarFactor.arguments, complexify]
        · intro q
          simp [w₀, ScalarFactor.arguments, complexify]
    have hrealFn : (fun t : ℝ => (g (t : ℂ)).re) =
        (fun t => N.factor.value p 0 t) := by
      funext t
      change (N.factor.field.value (setStateC w₀ (t : ℂ))).re = _
      rw [hargReal t]
      rfl
    have hrealDeriv : deriv (fun t => N.factor.value p 0 t) ζ₀ =
        (deriv g (ζ₀ : ℂ)).re := by
      calc deriv (fun t => N.factor.value p 0 t) ζ₀
          = deriv (fun t : ℝ => (g (t : ℂ)).re) ζ₀ := by rw [hrealFn]
        _ = (deriv g (ζ₀ : ℂ)).re := hgderiv.real_of_complex.deriv
    have hdomNhd : N.factor.field.domain ∈ nhds w₀ :=
      N.factor.field.domain_open.mem_nhds hdomW
    have hcont : ContinuousAt (fun t : ℝ => setStateC w₀ (t : ℂ)) ζ₀ :=
      hmap.continuousAt.comp Complex.continuous_ofReal.continuousAt
    have hdomEventual : ∀ᶠ t : ℝ in nhds ζ₀,
        setStateC w₀ (t : ℂ) ∈ N.factor.field.domain :=
      hcont.preimage_mem_nhds (by simpa [hmap0] using hdomNhd)
    have himEventually : (fun t : ℝ => (g (t : ℂ)).im) =ᶠ[nhds ζ₀] fun _ => 0 := by
      filter_upwards [hdomEventual] with t ht
      have hdomt : complexify (N.factor.arguments p 0 t) ∈ N.factor.field.domain := by
        rw [← hargReal t]
        exact ht
      have hreal := N.factor.field.real_values (N.factor.arguments p 0 t) hdomt
      change (N.factor.field.value (setStateC w₀ (t : ℂ))).im = 0
      rw [hargReal t]
      change (N.factor.field.value
        (fun j => (N.factor.arguments p 0 t j : ℂ))).im = 0
      exact hreal
    have himDeriv : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im)
        (deriv g (ζ₀ : ℂ)).im ζ₀ := by
      simpa [Complex.mul_re] using
        (hgderiv.const_mul (-Complex.I)).real_of_complex
    have hzeroImag : (deriv g (ζ₀ : ℂ)).im = 0 := by
      have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ))
          (deriv g (ζ₀ : ℂ)).im ζ₀ :=
        himDeriv.congr_of_eventuallyEq himEventually.symm
      simpa using hconst.deriv.symm
    have hrealAnalytic : AnalyticAt ℝ (fun t : ℝ => N.factor.value p 0 t) ζ₀ := by
      have hslice := (powerFactorSlice_analytic N p) (0, ζ₀) hdoubled
      have hline : AnalyticAt ℝ (fun t : ℝ => ((0 : Space N.profiles.count), t)) ζ₀ :=
        analyticAt_const.prod analyticAt_id
      have hcomp := hslice.comp hline
      simpa [Function.comp_def] using hcomp
    have hrealHas : HasDerivAt (fun t : ℝ => N.factor.value p 0 t)
        (deriv (fun t : ℝ => N.factor.value p 0 t) ζ₀) ζ₀ :=
      hrealAnalytic.differentiableAt.hasDerivAt
    have hcastHas := hrealHas.ofReal_comp
    have hcastDeriv := hcastHas.deriv
    have hcomplexDeriv : deriv g (ζ₀ : ℂ) =
        deriv (fun t : ℝ => ((N.factor.value p 0 t : ℝ) : ℂ)) ζ₀ := by
      apply Complex.ext
      · rw [hcastDeriv]
        simpa only [Complex.ofReal_re] using hrealDeriv.symm
      · rw [hcastDeriv]
        simpa only [Complex.ofReal_im] using hzeroImag
    have hmarginComplex : F.regularMargin / 2 ≤
        ‖stateDeriv N.factor.field.value
          (mkArgC (complexify (N.factor.ordinary p)) 0 (ζ₀ : ℂ))‖ := by
      rw [hstate, hcomplexDeriv, hcastDeriv, Complex.norm_real, Real.norm_eq_abs]
      exact hmargin
    have hpoly : polyC (complexify (N.factor.ordinary p)) (ζ₀ : ℂ)
        (F.room / 2) ⊆ N.factor.field.domain := by
      intro w hw
      rcases hw with ⟨hord, hprof, hstatePoly⟩
      have hmoveCoord : ∀ j,
          ‖w j - complexify (N.factor.arguments p X (P.coordinate x).2) j‖
            ≤ F.room / 2 + Cr * ε := by
        intro j
        unfold ScalarFactor.arguments
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.append_right_eq_snoc, Fin.snoc_last, complexify]
          have hpj := norm_le_pi_norm (w -
            complexify (N.factor.arguments p X (P.coordinate x).2)) (Fin.last _)
          have hwj : ‖w (Fin.last _) - (ζ₀ : ℂ)‖ < F.room / 2 := by
            exact hstatePoly
          have hzj : ‖(ζ₀ : ℂ) - ((P.coordinate x).2 : ℂ)‖
              = |ζ₀ - (P.coordinate x).2| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          calc ‖w (Fin.last _) - ((P.coordinate x).2 : ℂ)‖
              ≤ ‖w (Fin.last _) - (ζ₀ : ℂ)‖ +
                  ‖(ζ₀ : ℂ) - ((P.coordinate x).2 : ℂ)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ F.room / 2 + Cr * ε := by rw [hzj]; exact add_le_add (le_of_lt hwj) hζclose
        · simp_rw [castSucc_eq_castAdd_one i]
          simp_rw [Hilbert16.TerminalAnnuli.complexify_append]
          refine Fin.addCases ?_ ?_ i
          · intro q
            have hq := norm_le_pi_norm (argOrdC w -
              complexify (N.factor.ordinary p)) q
            have hq' : ‖w (Fin.castAdd 1 (Fin.castAdd N.profiles.count q)) -
                complexify (N.factor.ordinary p) q‖ < F.room / 2 := by
              simpa [argOrdC, Pi.sub_apply] using lt_of_le_of_lt hq hord
            have hbase : (Fin.append (Fin.append (complexify (N.factor.ordinary p))
                (complexify X)) (complexify (fun _ : Fin 1 => (P.coordinate x).2))
                (Fin.castAdd 1 (Fin.castAdd N.profiles.count q))) =
                complexify (N.factor.ordinary p) q := by
              simp [Fin.append_left, Fin.append_right]
            rw [hbase]
            exact le_trans (le_of_lt hq') (by
              have hprod : 0 ≤ Cr * ε := mul_nonneg hCrnn hε0.le
              calc F.room / 2
                  = F.room / 2 + 0 := by ring
                _ ≤ F.room / 2 + Cr * ε := by
                  simpa [add_comm] using add_le_add_left hprod (F.room / 2))
          · intro q
            have hq := norm_le_pi_norm (argProfC w) q
            have hq' : ‖w (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount q))‖
                < F.room / 2 := by
              simpa [argProfC] using lt_of_le_of_lt hq hprof
            have hbase : (Fin.append (Fin.append (complexify (N.factor.ordinary p))
                (complexify X)) (complexify (fun _ : Fin 1 => (P.coordinate x).2))
                (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount q))) =
                (X q : ℂ) := by
              simp only [Fin.append_left, Fin.append_right]
              rfl
            rw [hbase]
            have hXc : ‖(X q : ℂ)‖ ≤ ε := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact hX q
            calc ‖w (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount q)) -
                (X q : ℂ)‖
                ≤ ‖w (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount q)) - (0 : ℂ)‖ +
                  ‖(0 : ℂ) - (X q : ℂ)‖ :=
                    norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖w (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount q))‖ +
                  ‖(X q : ℂ)‖ := by simp
              _ ≤ F.room / 2 + Cr * ε := by
                have hεCr : ε ≤ Cr * ε := by
                  have hmul := mul_le_mul_of_nonneg_right hCr hε0.le
                  simpa using hmul
                exact (add_le_add (le_of_lt hq') hXc).trans (by linarith)
      have hmove : dist w
          (complexify (N.factor.arguments p X (P.coordinate x).2))
          ≤ F.room / 2 + Cr * ε := by
        rw [dist_eq_norm]
        have hroomhalf : 0 ≤ F.room / 2 := div_nonneg F.room_positive.le (by norm_num)
        have hboundnn : 0 ≤ F.room / 2 + Cr * ε :=
          add_nonneg hroomhalf (mul_nonneg hCrnn hε0.le)
        apply (pi_norm_le_iff_of_nonneg hboundnn).2
        intro j
        rw [Pi.sub_apply]
        exact hmoveCoord j
      have hbase := hmemBase
      rw [Metric.mem_ball] at hbase
      have hball : w ∈ Metric.ball N.factor.center (2 * N.factor.radius) := by
        rw [Metric.mem_ball]
        have htri := dist_triangle w
          (complexify (N.factor.arguments p X (P.coordinate x).2)) N.factor.center
        have hmoveSmall : F.room / 2 + Cr * ε ≤ F.room := by linarith [hCrmul]
        have hroomRadius : F.room ≤ N.factor.radius := hF.2.2
        linarith [htri, hmove, hbase, hmoveSmall, hroomRadius]
      exact N.factor.larger_room hball
    have hmarginComplex' : F.regularMargin / 2 ≤
        ‖stateDeriv N.factor.field.value
          (mkArgC (complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))))
            0 (ζ₀ : ℂ))‖ := by
      simpa [p] using hmarginComplex
    exact ⟨ζ₀, hζclose, hpoly, hzeroComplex, hmarginComplex'⟩
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro d a A P ε N hε0 hε hF hsimple x hx
    have hpos : 1 ≤ F.argumentCountBound := by
      have hbound := hF.1
      omega
    exact (hDnat hpos).elim

end Hilbert16.BoxKernels
