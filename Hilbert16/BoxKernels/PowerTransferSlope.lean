import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermClockRatio
import Hilbert16.BoxKernels.GermProfile
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.PowerHit
import Hilbert16.BoxKernels.PowerReparam
import Hilbert16.BoxKernels.ScaledArgumentAnalytic
import Hilbert16.BoxKernels.ScaledTransferUnique
import Hilbert16.BoxKernels.TransferSlope
import Hilbert16.Challenge
/-!
# Terminal-log derivative of a clock-power transfer

A germ solves the normalized scalar equation on the whole log segment for
any clock power. Every initial fraction of that segment is the transfer of
the clock-power argument whose terminal logarithm is the corresponding
intermediate clock. The kernel domain is open, so the identity persists on
a left neighborhood of the full segment. The two sides are differentiable
at the right endpoint, and therefore have the same derivative there.

The chain rule along the affine clock `u + θ (v - u)` divides out the
increment `v - u`. The quotient is the chart scalar at the flow hit.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:160–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Clock-power packing of a profile coefficient, an amplitude, a start
logarithm, a finish logarithm, and an input chart state. -/
def powerFinishArgument {r : ℕ} (c : Space r) (b u w z0 : ℝ) : Space (r + 4) :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c b) u) w) z0

/-- The clock-power packing is analytic in the finish logarithm. -/
theorem powerFinishArgument_analytic {r : ℕ} (c : Space r) (b u z0 w0 : ℝ) :
    AnalyticAt ℝ (fun w : ℝ => powerFinishArgument c b u w z0) w0 := by
  have hprefix : AnalyticAt ℝ
      (fun _ : ℝ => (Fin.snoc (Fin.snoc c b) u : Space (r + 2))) w0 :=
    analyticAt_const
  have hfinish : AnalyticAt ℝ
      (fun w : ℝ =>
        (Fin.snoc (Fin.snoc (Fin.snoc c b) u) w : Space (r + 3))) w0 := by
    have hraw :=
      (snocSpace_analytic (m := r + 2)
        ((Fin.snoc (Fin.snoc c b) u : Space (r + 2)), w0)).comp_of_eq
        (hprefix.prod analyticAt_id) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have hraw :=
    (snocSpace_analytic (m := r + 3)
      ((Fin.snoc (Fin.snoc (Fin.snoc c b) u) w0 : Space (r + 3)), z0)).comp_of_eq
      (hfinish.prod analyticAt_const) rfl
  rw [Function.comp_def] at hraw
  unfold powerFinishArgument
  exact hraw

/-- The clock-power packing of an initial fraction of a log segment is
analytic in the fraction. -/
theorem powerShortenedArgument_analytic {r : ℕ}
    (c : Space r) (b u Δ z0 θ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => powerFinishArgument c b u (u + t * Δ) z0) θ := by
  let base : ℝ → Space (r + 4) := fun w => powerFinishArgument c b u w z0
  let aff : ℝ → ℝ := fun t => u + t * Δ
  have hbase : AnalyticAt ℝ base (aff θ) :=
    powerFinishArgument_analytic c b u z0 (aff θ)
  have haff : AnalyticAt ℝ aff θ :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hraw := hbase.comp haff
  rw [Function.comp_def] at hraw
  simpa [base, aff] using hraw

/-- A fixed clock-power solution transfers to its value at every fraction
whose packed argument lies in the kernel domain. -/
theorem power_rescaled_transfer_of_solution {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (c : Space N.profiles.count) (b u v z0 : ℝ) (Z : ℝ → ℝ)
    (hZ0 : Z 0 = z0)
    (hZ : ∀ s, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt Z
        (b * (v - u) *
          Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v s)
            (Z s)) s)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (K : ScalarKernel (N.profiles.count + 4))
    (hdom : powerFinishArgument c b u (u + θ * (v - u)) z0 ∈ K.domain)
    (hfield : K.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2)
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3))) :
    K.transfer (powerFinishArgument c b u (u + θ * (v - u)) z0) = Z θ := by
  let vθ : ℝ := u + θ * (v - u)
  let argument := powerFinishArgument c b u vθ z0
  let W : ℝ → ℝ := fun s => Z (θ * s)
  have hinit : Fin.init argument = Fin.snoc (Fin.snoc (Fin.snoc c b) u) vθ := by
    unfold argument powerFinishArgument
    simpa using
      (Fin.init_snoc (Fin.snoc (Fin.snoc (Fin.snoc c b) u) vθ) z0)
  have hslope : passageSlope (Fin.init argument) = b := by
    rw [hinit, passageSlope_snoc]
  have hstartp : passageStart (Fin.init argument) = u := by
    rw [hinit, passageStart_snoc]
  have hfinishp : passageFinish (Fin.init argument) = vθ := by
    rw [hinit, passageFinish_snoc]
  have hcoeff : passageCoeff (Fin.init argument) = c := by
    rw [hinit]
    funext j
    simp [passageCoeff_snoc]
  have harg : argument ∈ K.domain := by
    simpa [argument, vθ] using hdom
  have hW0 : W 0 = K.input argument := by
    have hzero : W 0 = z0 := by
      simp [W, mul_zero, hZ0]
    rw [hzero, hinput]
    unfold argument powerFinishArgument
    simp [Fin.snoc_last]
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt W (K.field (argument, t, W t)) t := by
    intro t ht
    have htθ : θ * t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hθ.1 ht.1, ?_⟩
      calc
        θ * t ≤ θ * 1 := mul_le_mul_of_nonneg_left ht.2 hθ.1
        _ = θ := mul_one θ
        _ ≤ 1 := hθ.2
    have hseg : logSegment u v (θ * t) = logSegment u vθ t := by
      simp only [logSegment, vθ]
      ring
    have hprof :
        logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v (θ * t) =
          logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u vθ t := by
      funext j
      simp [logSegmentProfile, hseg]
    have hlen : vθ - u = θ * (v - u) := by
      simp only [vθ]
      ring
    have hmul : HasDerivAt (fun s : ℝ => θ * s) θ t := hasDerivAt_const_mul θ
    have hcomp := (hZ (θ * t) htθ).comp t hmul
    rw [Function.comp_def] at hcomp
    have hW : HasDerivAt W
        ((b * (v - u) *
          Real.rpow (Real.exp (logSegment u v (θ * t))) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v (θ * t))
            (Z (θ * t))) * θ) t := by
      simpa [W] using hcomp
    have hderiv_eq :
        (b * (v - u) *
          Real.rpow (Real.exp (logSegment u v (θ * t))) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v (θ * t))
            (Z (θ * t))) * θ =
        b * (vθ - u) *
          Real.rpow (Real.exp (logSegment u vθ t)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u vθ t)
            (W t) := by
      rw [hseg, hprof, hlen]
      simp only [W]
      ring
    have hW' := hW.congr_deriv hderiv_eq
    have hval : K.field (argument, t, W t) =
        b * (vθ - u) *
          Real.rpow (Real.exp (logSegment u vθ t)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u vθ t)
            (W t) := by
      rw [hfield]
      dsimp only
      rw [hslope, hstartp, hfinishp, hcoeff]
    rw [hval]
    exact hW'
  have htransfer : W 1 =
      K.transfer (powerFinishArgument c b u (u + θ * (v - u)) z0) := by
    simpa [argument, vθ] using scalarKernel_transfer_unique K harg hW0 hy
  rw [← htransfer]
  simp [W]

/-- The derivative of the clock-power transfer in the terminal logarithm is
the chart scalar at the flow hit. -/
theorem hasDerivAt_power_terminal_log_transfer {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel (N.profiles.count + 4))
    (hfield : K.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2)
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3)))
    (hdom : powerFinishArgument (fun j => N.profiles.coefficient j p) (N.amplitude p)
      (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
      (Real.log (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)
      (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2 ∈ K.domain) :
    HasDerivAt
      (fun w : ℝ =>
        K.transfer (powerFinishArgument (fun j => N.profiles.coefficient j p)
          (N.amplitude p)
          (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
          w
          (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2))
      (P.scalar p (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))))
      (Real.log (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1) := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ 0)
  let v : ℝ := Real.log (τ (G.time x))
  let c : Space N.profiles.count := fun j => N.profiles.coefficient j p
  let b : ℝ := N.amplitude p
  have hΔ : v - u ≠ 0 := by
    have hpack := germ_clock_ratio_strictMono P p G hp hx hroom
    simpa [point, τ, u, v] using hpack.1
  obtain ⟨Z, hZ0, hZ1, hZ⟩ :=
    germ_power_reparam_hasDerivAt N p G hp hx hroom
  have hZ0' : Z 0 = z 0 := by
    simpa [point, τ, z, u, v] using hZ0
  have hZ1' : Z 1 = z (G.time x) := by
    simpa [point, τ, z, u, v] using hZ1
  have hZode : ∀ s, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt Z
        (b * (v - u) *
          Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v s)
            (Z s)) s := by
    intro s hs
    simpa [point, τ, z, u, v, c, b] using (hZ s hs).1
  have hdom' : powerFinishArgument c b u v (z 0) ∈ K.domain := by
    simpa [c, b, point, τ, z, u, v] using hdom
  let φ : ℝ → ℝ := fun t => u + t * (v - u)
  let arg : ℝ → Space (N.profiles.count + 4) :=
    fun t => powerFinishArgument c b u (φ t) (z 0)
  let T : ℝ → ℝ := fun w => K.transfer (powerFinishArgument c b u w (z 0))
  have hφ1 : φ 1 = v := by
    simp [φ]
  have hφderiv : HasDerivAt φ (v - u) 1 := by
    simpa [φ] using (((hasDerivAt_id (1 : ℝ)).mul_const (v - u)).const_add u)
  have harg : AnalyticAt ℝ arg 1 := by
    simpa [arg, φ] using
      powerShortenedArgument_analytic c b u (v - u) (z 0) 1
  have hmem1 : arg 1 ∈ K.domain := by
    simpa [arg, hφ1] using hdom'
  have hnear : ∀ᶠ t in 𝓝[Iic 1] 1, arg t ∈ K.domain :=
    (harg.continuousAt.eventually_mem (K.domain_open.mem_nhds hmem1)).filter_mono
      nhdsWithin_le_nhds
  let argw : ℝ → Space (N.profiles.count + 4) :=
    fun w => powerFinishArgument c b u w (z 0)
  have hinner : AnalyticAt ℝ argw v :=
    powerFinishArgument_analytic c b u (z 0) v
  have hg : AnalyticAt ℝ K.transfer (argw v) := by
    simpa [argw] using K.transfer_analytic _ hdom'
  have hTanal : AnalyticAt ℝ T v := by
    have hraw := hg.comp hinner
    rw [Function.comp_def] at hraw
    simpa [T, argw] using hraw
  have hTd : HasDerivAt T (deriv T v) v := hTanal.differentiableAt.hasDerivAt
  have hTdφ : HasDerivAt T (deriv T (φ 1)) (φ 1) := by
    simpa [← hφ1] using hTd
  have hchain := hTdφ.comp 1 hφderiv
  rw [Function.comp_def] at hchain
  have htransfer_at (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hmem : arg t ∈ K.domain) :
      T (φ t) = Z t := by
    have htr := power_rescaled_transfer_of_solution N p c b u v (z 0) Z hZ0' hZode
      t ht K (by simpa [arg, φ] using hmem) hfield hinput
    simpa [T] using htr
  have hpt : T (φ 1) = Z 1 :=
    htransfer_at 1 ⟨zero_le_one, le_rfl⟩ hmem1
  have heq : (fun t => T (φ t)) =ᶠ[𝓝[Iic 1] 1] Z := by
    filter_upwards [hnear, Icc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with t ht hI
    exact htransfer_at t hI ht
  have hZraw : HasDerivAt Z
      (b * (v - u) *
        Real.rpow (Real.exp (logSegment u v 1)) (N.clockPower : ℝ) *
        N.factor.value p
          (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v 1) (Z 1)) 1 :=
    hZode 1 ⟨zero_le_one, le_rfl⟩
  have hslope : deriv T v * (v - u) =
      b * (v - u) *
        Real.rpow (Real.exp (logSegment u v 1)) (N.clockPower : ℝ) *
        N.factor.value p
          (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v 1) (Z 1) := by
    simpa [hφ1] using hasDerivAt_eq_of_eventuallyEq_Iic hchain hZraw heq hpt
  have hprof : N.profiles.value p (τ (G.time x)) 1 =
      logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v 1 := by
    have hraw := germ_zero_power_profile_on_segment N p G hp hx hroom (G.time x)
      ⟨(G.time_positive x hx).le, le_rfl⟩
    have hratio : (v - u) / (v - u) = 1 := div_self hΔ
    simpa [point, τ, u, v, c, hratio] using hraw
  let hit := point (G.time x)
  have hhit : hit ∈ P.region :=
    hroom (G.time x) ⟨(G.time_positive x hx).le, le_rfl⟩
  have hτpos : 0 < τ (G.time x) := by
    simpa [τ, hit] using P.positive_clock hit hhit
  have hexp : Real.exp (logSegment u v 1) = τ (G.time x) := by
    rw [logSegment_one]
    simpa [v] using Real.exp_log hτpos
  have hrpow : Real.rpow (Real.exp (logSegment u v 1)) (N.clockPower : ℝ) =
      Real.rpow (τ (G.time x)) (N.clockPower : ℝ) := by
    rw [hexp]
  have hraw_id := N.identity hit hhit
  dsimp only at hraw_id
  have hp_hit : (fun j : Fin a => hit (Fin.castAdd 2 j)) = p := by
    ext j
    simp [hit, point, Fin.append_left]
  rw [hp_hit] at hraw_id
  have hscalar0 : P.scalar p (P.coordinate hit) =
      b * Real.rpow (P.coordinate hit).1 (N.clockPower : ℝ) *
        N.factor.value p (N.profiles.value p (P.coordinate hit).1 1)
          (P.coordinate hit).2 := by
    simpa [b, Prod.eta] using hraw_id
  have hscalar : P.scalar p (τ (G.time x), z (G.time x)) =
      b * Real.rpow (τ (G.time x)) (N.clockPower : ℝ) *
        N.factor.value p (N.profiles.value p (τ (G.time x)) 1)
          (z (G.time x)) := by
    simpa [hit, point, τ, z, Prod.eta] using hscalar0
  have hZ'eq : b * (v - u) *
      Real.rpow (Real.exp (logSegment u v 1)) (N.clockPower : ℝ) *
      N.factor.value p
        (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v 1) (Z 1) =
      P.scalar p (τ (G.time x), z (G.time x)) * (v - u) := by
    calc
      b * (v - u) *
          Real.rpow (Real.exp (logSegment u v 1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v 1) (Z 1)
        = b * (v - u) *
            Real.rpow (τ (G.time x)) (N.clockPower : ℝ) *
            N.factor.value p (N.profiles.value p (τ (G.time x)) 1)
              (z (G.time x)) := by
          rw [hZ1', ← hprof, hrpow]
      _ = (b * Real.rpow (τ (G.time x)) (N.clockPower : ℝ) *
            N.factor.value p (N.profiles.value p (τ (G.time x)) 1)
              (z (G.time x))) * (v - u) := by
          ring
      _ = P.scalar p (τ (G.time x), z (G.time x)) * (v - u) := by
          rw [← hscalar]
  have hcancel : deriv T v = P.scalar p (τ (G.time x), z (G.time x)) :=
    mul_right_cancel₀ hΔ (hslope.trans hZ'eq)
  have hfinal : HasDerivAt T (P.scalar p (τ (G.time x), z (G.time x))) v :=
    hTd.congr_deriv hcancel
  simpa [T, c, b, point, τ, z, u, v, Prod.eta] using hfinal

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerFinishArgument_analytic
#print axioms Hilbert16.BoxKernels.powerShortenedArgument_analytic
#print axioms Hilbert16.BoxKernels.power_rescaled_transfer_of_solution
#print axioms Hilbert16.BoxKernels.hasDerivAt_power_terminal_log_transfer
