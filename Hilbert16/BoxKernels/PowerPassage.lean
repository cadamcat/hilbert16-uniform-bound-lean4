import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.NozeroPowerReparam
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
/-!
# Ordinary kernel of a clock-power nozero passage

Normalized logarithmic time turns a nozero subarc into the time-dependent
scalar equation `Z' = amplitude * (v - u) * τ^λ * f(X(s), Z)`, where
`τ = exp (logSegment u v s)`. That coefficient equals
`σ * L * τ_e^λ * exp(-|λ| L s_e)`. The profile, the amplitude, the endpoint
logarithms and the initial state are independent arguments. Analytic
dependence along that trajectory supplies an ordinary kernel whose transfer
at the packed argument is the final chart state.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.ScalarSubdivision
open Set Metric Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Moving clock power `(exp (logSegment u v s))^λ`, read from a passage parameter. -/
def powerPassageClock {r : ℕ} (lam : ℝ)
    (x : Space (r + 3) × ℝ × Space 1) : ℝ :=
  Real.rpow (Real.exp (logSegment (passageStart x.1) (passageFinish x.1) x.2.1)) lam

theorem powerPassageClock_analytic {r : ℕ} (lam : ℝ)
    (x : Space (r + 3) × ℝ × Space 1) : AnalyticAt ℝ (powerPassageClock lam) x := by
  have hu : AnalyticAt ℝ (fun y => passageStart y.1) x :=
    ((ContinuousLinearMap.proj ((Fin.last (r + 1)).castSucc) :
      Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  have hv : AnalyticAt ℝ (fun y => passageFinish y.1) x :=
    ((ContinuousLinearMap.proj (Fin.last (r + 2)) :
      Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun y => y.2.1) x :=
    analyticAt_fst.comp analyticAt_snd
  have hseg : AnalyticAt ℝ
      (fun y => logSegment (passageStart y.1) (passageFinish y.1) y.2.1) x := by
    have hexpanded : AnalyticAt ℝ
        (fun y => (1 - y.2.1) * passageStart y.1 + y.2.1 * passageFinish y.1) x :=
      ((analyticAt_const.sub hs).mul hu).add (hs.mul hv)
    have heq :
        (fun y : Space (r + 3) × ℝ × Space 1 =>
            (1 - y.2.1) * passageStart y.1 + y.2.1 * passageFinish y.1) =
          fun y => logSegment (passageStart y.1) (passageFinish y.1) y.2.1 := by
      ext y
      unfold logSegment
      ring
    exact hexpanded.congr (EventuallyEq.of_eq heq)
  have hexp : AnalyticAt ℝ
      (fun y => Real.exp (logSegment (passageStart y.1) (passageFinish y.1) y.2.1 * lam)) x :=
    (hseg.mul analyticAt_const).rexp'
  have heq :
      (fun y : Space (r + 3) × ℝ × Space 1 =>
          Real.exp (logSegment (passageStart y.1) (passageFinish y.1) y.2.1 * lam)) =
        fun y : Space (r + 3) × ℝ × Space 1 =>
          powerPassageClock (r := r) lam y := by
    ext y
    simp only [powerPassageClock, Real.rpow_eq_pow]
    exact Real.exp_mul _ lam
  exact hexp.congr (EventuallyEq.of_eq heq)

/-- The passage field `amplitude * (v - u) * τ^λ * f(X(s), z)`. -/
def powerPassageField {r : ℕ} (lam : ℝ) (exponent : Fin r → ℝ)
    (g : Space r × ℝ → ℝ)
    (x : Space (r + 3) × ℝ × Space 1) : Space 1 :=
  fun _ =>
    passageSlope x.1 * (passageFinish x.1 - passageStart x.1) *
      powerPassageClock lam x * g (logPassageRead exponent x)

theorem powerPassageField_analytic {r : ℕ} (lam : ℝ) (exponent : Fin r → ℝ)
    (g : Space r × ℝ → ℝ) {Dg : Set (Space r × ℝ)}
    (hg : AnalyticOnNhd ℝ g Dg) {x : Space (r + 3) × ℝ × Space 1}
    (hx : x ∈ logPassageDomain exponent Dg) :
    AnalyticAt ℝ (powerPassageField lam exponent g) x := by
  apply AnalyticAt.pi
  intro _
  have hslope : AnalyticAt ℝ (fun y => passageSlope y.1) x :=
    ((ContinuousLinearMap.proj ((Fin.last r).castSucc.castSucc) :
      Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  have hstart : AnalyticAt ℝ (fun y => passageStart y.1) x :=
    ((ContinuousLinearMap.proj ((Fin.last (r + 1)).castSucc) :
      Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  have hfinish : AnalyticAt ℝ (fun y => passageFinish y.1) x :=
    ((ContinuousLinearMap.proj (Fin.last (r + 2)) :
      Space (r + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  exact ((hslope.mul (hfinish.sub hstart)).mul (powerPassageClock_analytic lam x)).mul
    (AnalyticAt.comp (g := g) (f := logPassageRead exponent) (x := x)
      (hg _ hx) (logPassageRead_analytic exponent x))

/-- A nozero subarc is the reference trajectory of an ordinary kernel. The
stored slope is the amplitude. The kernel field multiplies it by the moving
clock power `(v - u) (exp (logSegment u v s))^λ`. -/
theorem exists_nozero_power_passage_kernel
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) :
    let r := N.profiles.count
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ start)
    let v : ℝ := Real.log (τ finish)
    let c : Space r := fun j => N.profiles.coefficient j (A.parameter V)
    let b : ℝ := N.amplitude (A.parameter V)
    ∃ (center : Space (r + 4)) (ρ : ℝ) (K : ScalarKernel (r + 4))
      (_E : OrdinaryKernelExtension K),
      0 < ρ ∧
      center = Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) (z start) ∧
      center ∈ K.domain ∧
      K.kind = KernelKind.ordinary ∧
      K.transfer center = z finish ∧
      K.field = fun x =>
        passageSlope (Fin.init x.1) *
          (passageFinish (Fin.init x.1) - passageStart (Fin.init x.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init x.1))
            (passageFinish (Fin.init x.1))
            x.2.1)) (N.clockPower : ℝ) *
          N.factor.value (A.parameter V)
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init x.1))
              (passageStart (Fin.init x.1))
              (passageFinish (Fin.init x.1))
              x.2.1)
            x.2.2 := by
  let r := N.profiles.count
  let p := A.parameter V
  let point : ℝ → Space (a + 2) := fun s => Fin.append p (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ start)
  let v : ℝ := Real.log (τ finish)
  let exponent : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  let lam : ℝ := (N.clockPower : ℝ)
  let c : Space r := fun j => N.profiles.coefficient j p
  let b : ℝ := N.amplitude p
  let g : Space r × ℝ → ℝ := fun Xz => N.factor.value p Xz.1 Xz.2
  let read : Space r × ℝ → ComplexSpace (N.factor.ordinaryCount + r + 1) :=
    fun Y => complexify (N.factor.arguments p Y.1 Y.2)
  let Dg : Set (Space r × ℝ) := read ⁻¹' ball N.factor.center N.factor.radius
  have harg (Y : Space r × ℝ) :
      AnalyticAt ℝ (fun W : Space r × ℝ => N.factor.arguments p W.1 W.2) Y := by
    apply AnalyticAt.pi
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [ScalarFactor.arguments, Fin.append_left]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        exact analyticAt_const
      · simp only [Fin.append_right]
        exact ((ContinuousLinearMap.proj j : Space r →L[ℝ] ℝ).analyticAt Y.1).comp
          analyticAt_fst
    · simp only [ScalarFactor.arguments, Fin.append_right]
      exact analyticAt_snd
  have hread (Y : Space r × ℝ) : AnalyticAt ℝ read Y :=
    (complexify_real_analytic _ _).comp (harg Y)
  have hDg : IsOpen Dg := isOpen_ball.preimage
    (continuous_iff_continuousAt.mpr fun Y => (hread Y).continuousAt)
  have hg : AnalyticOnNhd ℝ g Dg := by
    intro Y hY
    have hdom : complexify (N.factor.arguments p Y.1 Y.2) ∈ N.factor.field.domain :=
      N.factor.larger_room
        (ball_subset_ball (by linarith [N.factor.radius_positive]) hY)
    have hreal : AnalyticAt ℝ
        (fun W => N.factor.field.realValue (N.factor.arguments p W.1 W.2)) Y :=
      AnalyticAt.comp (f := fun W : Space r × ℝ => N.factor.arguments p W.1 W.2) (x := Y)
        (boundedField_realValue_analytic N.factor.field _ hdom) (harg Y)
    simpa [g, ScalarFactor.value] using hreal
  obtain ⟨Z, hZ0, hZ1, hZpack⟩ :=
    nozero_power_reparam_hasDerivAt N subarc
  let p₀ : Space (r + 3) := Fin.snoc (Fin.snoc (Fin.snoc c b) u) v
  let zvec : ℝ → Space 1 := fun s _ => Z s
  let D := logPassageDomain (r := r) exponent Dg
  have hD : IsOpen D := isOpen_logPassageDomain exponent hDg
  let f := powerPassageField (r := r) lam exponent g
  have hf : AnalyticOnNhd ℝ f D := fun x hx => powerPassageField_analytic lam exponent g hg hx
  have hslope : passageSlope p₀ = b := by simp [p₀]
  have hcoeff : passageCoeff p₀ = c := by
    funext j
    simp [p₀]
  have hstartp : passageStart p₀ = u := by simp [p₀]
  have hfinishp : passageFinish p₀ = v := by simp [p₀]
  have hroom_traj (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (p₀, s, fun _ : Fin 1 => Z s) ∈ D := by
    change logPassageRead exponent (p₀, s, fun _ : Fin 1 => Z s) ∈ Dg
    obtain ⟨t, ht, hZt, hXt⟩ := (hZpack s hs).2
    have hxmem : point t ∈ P.region := subarc.admissible t ht
    have hball := N.room (point t) hxmem
    have hp : (fun j => (point t) (Fin.castAdd 2 j)) = p := by
      ext j
      simp [point, Fin.append_left]
    have hread_eq : logPassageRead exponent (p₀, s, fun _ : Fin 1 => Z s) =
        (logSegmentProfile exponent c u v s, Z s) := by
      simp [logPassageRead, hcoeff, hstartp, hfinishp]
    rw [hread_eq]
    have hargs : N.factor.arguments (fun j => (point t) (Fin.castAdd 2 j))
        (N.profiles.value (fun j => (point t) (Fin.castAdd 2 j)) (P.coordinate (point t)).1 1)
        (P.coordinate (point t)).2 =
        N.factor.arguments p (logSegmentProfile exponent c u v s) (Z s) := by
      simp only [hp, point, p]
      rw [hXt]
      conv_rhs => rw [hZt]
    simpa [Dg, read, hargs] using hball
  have hderivZ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt Z (f (p₀, s, fun _ : Fin 1 => Z s) 0) s := by
    have hfield : f (p₀, s, fun _ : Fin 1 => Z s) 0 =
        N.amplitude p * (v - u) *
          Real.rpow (Real.exp (logSegment u v s)) lam *
          N.factor.value p (logSegmentProfile exponent c u v s) (Z s) := by
      simp [f, powerPassageField, powerPassageClock, logPassageRead, g, hslope, b,
        hcoeff, hstartp, hfinishp, lam]
    simpa [hfield, point, τ, z, u, v, p, exponent, c, lam] using (hZpack s hs).1
  have hpath : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt zvec (f (p₀, s, zvec s)) s := by
    intro s hs
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    simpa [zvec] using hderivZ s hs
  obtain ⟨U, η, Φ, hU, hbaseU, hη, hΦ, hinitial, hode, htrack⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along hD hf p₀ zvec hroom_traj hpath
  have hone (y : Space 1) : (fun _ : Fin 1 => y 0) = y := by
    funext j
    fin_cases j
    rfl
  let aParam := r + 3
  let F : AnalyticScalarFlow (aParam + 1) := {
    domain := scalarInput aParam ⁻¹' U
    domain_open := hU.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarInput_analytic x).continuousAt))
    stateDomain := scalarState aParam ⁻¹' D
    stateDomain_open := hD.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarState_analytic x).continuousAt))
    field := fun x => f (scalarState aParam x) 0
    field_analytic := by
      intro x hx
      exact analyticAt_pi_iff.mp ((hf _ hx).comp (scalarState_analytic x)) 0
    input := fun x => x (Fin.last aParam)
    input_analytic :=
      (ContinuousLinearMap.proj (Fin.last aParam) : Space (aParam + 1) →L[ℝ] ℝ).analyticOnNhd _
    solution := fun x t => Φ (scalarInput aParam x, t) 0
    initial := by
      intro x hx
      exact congrFun (hinitial _ hx) 0
    room := by
      intro x hx t ht
      change (Fin.init x, t, fun _ : Fin 1 => Φ (scalarInput aParam x, t) 0) ∈ D
      have ht' : t ∈ Ioo (-η) (1 + η) := ⟨by linarith [ht.1, hη], by linarith [ht.2, hη]⟩
      rw [hone]
      exact (hode _ hx t ht').1
    derivative := by
      intro x hx t ht
      have ht' : t ∈ Ioo (-η) (1 + η) := ⟨by linarith [ht.1, hη], by linarith [ht.2, hη]⟩
      have h := hasDerivAt_pi.mp (hode _ hx t ht').2 0
      simpa only [scalarInput, scalarState, hone] using h
    endpoint_analytic := by
      intro x hx
      have htime : (1 : ℝ) ∈ Ioo (-η) (1 + η) := ⟨by linarith [hη], by linarith [hη]⟩
      have hmap : AnalyticAt ℝ (fun y => (scalarInput aParam y, (1 : ℝ))) x :=
        (scalarInput_analytic x).prod analyticAt_const
      have hcomp : AnalyticAt ℝ (fun y : Space (aParam + 1) => Φ (scalarInput aParam y, 1)) x :=
        AnalyticAt.comp (g := Φ) (f := fun y : Space (aParam + 1) =>
          (scalarInput aParam y, (1 : ℝ)))
          (hΦ (scalarInput aParam x, 1) ⟨hx, htime⟩) hmap
      exact analyticAt_pi_iff.mp hcomp 0 }
  have hcenter : Fin.snoc p₀ (Z 0) ∈ F.domain := by
    change scalarInput aParam (Fin.snoc p₀ (Z 0)) ∈ U
    simpa [scalarInput, zvec] using hbaseU
  obtain ⟨ρ, hρ, hinside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (F.domain_open.mem_nhds hcenter)
  let center : Space (r + 4) := Fin.snoc p₀ (Z 0)
  let role : Fin (r + 4) → ArgumentRole :=
    fun j => if j = Fin.last (r + 3) then .inputState else .fieldParameter
  let K := F.kernelOnBall role center ρ hρ hinside
  let E := F.ordinaryExtension role center ρ hρ hinside
  refine ⟨center, ρ, K, E, hρ, ?_, ?_, ?_, ?_, ?_⟩
  · unfold center p₀
    rw [hZ0]
  · unfold K AnalyticScalarFlow.kernelOnBall
    exact mem_ball_self hρ
  · unfold K AnalyticScalarFlow.kernelOnBall
    rfl
  · have htrack1 : Φ ((p₀, zvec 0), 1) = zvec 1 :=
      htrack (1 : ℝ) ⟨zero_le_one, le_rfl⟩
    have hΦ0 : Φ ((p₀, zvec 0), 1) 0 = Z 1 := by
      simpa [zvec] using congrFun htrack1 0
    have hinput : scalarInput aParam center = (p₀, zvec 0) := by
      apply Prod.ext
      · simp [center, scalarInput, Fin.init_snoc]
      · funext j
        fin_cases j
        simp [scalarInput, center, zvec, aParam, Fin.snoc_last]
    have htransfer : K.transfer center = Φ (scalarInput aParam center, 1) 0 := by
      simp [K, AnalyticScalarFlow.kernelOnBall, F]
    rw [htransfer, hinput, hΦ0, hZ1]
  · ext x
    unfold K AnalyticScalarFlow.kernelOnBall F f powerPassageField powerPassageClock
      scalarState logPassageRead g
    rfl

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerPassageClock_analytic
#print axioms Hilbert16.BoxKernels.powerPassageField_analytic
#print axioms Hilbert16.BoxKernels.exists_nozero_power_passage_kernel
