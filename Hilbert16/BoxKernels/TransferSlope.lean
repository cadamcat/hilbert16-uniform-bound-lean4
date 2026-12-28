import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.GermClockRatio
import Hilbert16.BoxKernels.GermProfile
import Hilbert16.BoxKernels.GermReparam
import Hilbert16.BoxKernels.GermScaledField
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogRescale
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.BoxKernels.ScaledArgumentAnalytic
import Hilbert16.BoxKernels.ScaledBranch
import Hilbert16.BoxKernels.ScaledTransferUnique
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ScalarDependence
/-!
# Terminal-log derivative of a scale-free transfer

A zero-power germ solves the normalized scalar equation on the whole log
segment. Every initial fraction of that segment is the transfer of the
scale-free argument whose terminal logarithm is the corresponding
intermediate clock. The kernel domain is open, so the identity persists on
a left neighborhood of the full segment. The two sides are differentiable
at the right endpoint, and therefore have the same derivative there.

The chain rule along the affine clock `u + θ (v − u)` divides out the
increment `v − u`. For clock power zero that quotient is the chart scalar
at the flow hit.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:160–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Derivatives at a real point agree when the functions agree on a left
neighborhood. -/
theorem hasDerivAt_eq_of_eventuallyEq_Iic {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hfg : f =ᶠ[𝓝[Iic x] x] g) (hx : f x = g x) : f' = g' := by
  have hfW : HasDerivWithinAt f f' (Iic x) x := hf.hasDerivWithinAt
  have hgW : HasDerivWithinAt g g' (Iic x) x := hg.hasDerivWithinAt
  exact (uniqueDiffWithinAt_Iic x).eq_deriv _
    hfW (hgW.congr_of_eventuallyEq hfg hx)

/-- The last coordinate of a scale-free argument is the input chart state. -/
theorem scaledPassageArgument_last {n r : ℕ}
    (ordinary0 : Space n) (c : Space r) (exponent : Fin r → ℝ)
    (amplitude u v zIn : ℝ) :
    scaledPassageArgument ordinary0 c exponent amplitude u v zIn
      (Fin.last (n + (r + 2))) = zIn := by
  simp [scaledPassageArgument, Fin.snoc_last]

/-- The scale-free packing is analytic in the terminal logarithm alone. -/
theorem terminalLogArgument_analytic {n r : ℕ}
    (ordinary0 : Space n) (c : Space r) (exponent : Fin r → ℝ)
    (amplitude u zIn w0 : ℝ) :
    AnalyticAt ℝ (fun w : ℝ =>
      scaledPassageArgument ordinary0 c exponent amplitude u w zIn) w0 := by
  let pack : ℝ × ℝ × ℝ → Space ((n + (r + 2)) + 1) :=
    fun y => scaledPassageArgument ordinary0 c exponent amplitude y.1 y.2.1 y.2.2
  let emb : ℝ → ℝ × ℝ × ℝ := fun w => (u, w, zIn)
  have hpack : AnalyticAt ℝ pack (emb w0) := by
    simpa [pack, emb] using
      scaledPassageArgument_analytic ordinary0 c exponent amplitude (emb w0)
  have hemb : AnalyticAt ℝ emb w0 :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  have hraw := hpack.comp hemb
  rw [Function.comp_def] at hraw
  simpa [pack, emb] using hraw

/-- The scale-free packing of an initial fraction of a log segment is analytic
in the fraction. -/
theorem shortenedArgument_analytic {n r : ℕ}
    (ordinary0 : Space n) (c : Space r) (exponent : Fin r → ℝ)
    (amplitude u Δ zIn θ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ =>
      scaledPassageArgument ordinary0 c exponent amplitude u (u + t * Δ) zIn) θ := by
  let base : ℝ → Space ((n + (r + 2)) + 1) :=
    fun w => scaledPassageArgument ordinary0 c exponent amplitude u w zIn
  let aff : ℝ → ℝ := fun t => u + t * Δ
  have hbase : AnalyticAt ℝ base (aff θ) := by
    simpa [base] using
      terminalLogArgument_analytic ordinary0 c exponent amplitude u zIn (aff θ)
  have haff : AnalyticAt ℝ aff θ :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hraw := hbase.comp haff
  rw [Function.comp_def] at hraw
  simpa [base, aff] using hraw

/-- At a shortened terminal logarithm the scale-free field is the rescaled
scalar `amplitude * θ * (v − u) * factor`. -/
theorem rescaled_kernel_field_eq {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (u v θ s zIn state : ℝ) :
    scaledPassageKernelField (n := N.factor.ordinaryCount) (r := N.profiles.count)
      (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2))
      (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
        (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
        u (u + θ * (v - u)) zIn,
        s, state) =
    N.amplitude p * (θ * (v - u)) *
      N.factor.value p
        (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
          (fun j => N.profiles.coefficient j p) u (u + θ * (v - u)) s)
        state := by
  let n := N.factor.ordinaryCount
  let r := N.profiles.count
  let c : Space r := fun j => N.profiles.coefficient j p
  let exponent : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  let lam : ℝ := u + θ * (v - u)
  let ordinary0 : Space n := N.factor.ordinary p
  let C0 : Space r := fun j => c j * Real.exp (exponent j * u)
  let L0 : ℝ := lam - u
  let b : ℝ := N.amplitude p * L0
  let argument :=
    scaledPassageArgument (n := n) (r := r) ordinary0 c exponent
      (N.amplitude p) u lam zIn
  let g : Space n × (Space r × ℝ) → ℝ :=
    fun Y => N.factor.field.realValue
      (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2)
  let factor : Space r → ℝ → ℝ := fun Y w => N.factor.value p Y w
  have hL0 : L0 = θ * (v - u) := by
    simp [L0, lam]
  let p₀ : Space (n + (r + 2)) := Fin.append ordinary0 (Fin.snoc (Fin.snoc C0 L0) b)
  have hinit : Fin.init argument = p₀ := by
    simp [argument, scaledPassageArgument, p₀, C0, L0, b, ordinary0]
  have hstate : Hilbert16.TerminalModels.scalarState (n + (r + 2))
      (argument, s, state) = (p₀, s, fun _ : Fin 1 => state) := by
    simp [Hilbert16.TerminalModels.scalarState, hinit]
  have htail : scaledTail (n := n) (r := r) p₀ = Fin.snoc (Fin.snoc C0 L0) b :=
    scaledTail_append ordinary0 (Fin.snoc (Fin.snoc C0 L0) b)
  have hord : scaledOrdinary (n := n) (r := r) p₀ = ordinary0 :=
    scaledOrdinary_append ordinary0 (Fin.snoc (Fin.snoc C0 L0) b)
  have hC : scaledStartProfile (Fin.snoc (Fin.snoc C0 L0) b) = C0 := by
    funext j
    simp [scaledStartProfile_snoc]
  have hL : scaledLogLength (Fin.snoc (Fin.snoc C0 L0) b) = L0 := by
    simp [scaledLogLength_snoc]
  have hb : scaledSlope (Fin.snoc (Fin.snoc C0 L0) b) = b := by
    simp [scaledSlope_snoc]
  have hprof : scaledSegmentProfile exponent C0 L0 s =
      logSegmentProfile exponent c u lam s := by
    simpa [C0, L0] using (logSegmentProfile_eq_scaled exponent c u lam s).symm
  have hfield : scaledPassageKernelField (n := n) (r := r) exponent g
      (argument, s, state) =
      N.amplitude p * (θ * (v - u)) *
        factor (logSegmentProfile exponent c u lam s) state := by
    unfold scaledPassageKernelField
    rw [hstate]
    unfold scaledPassageField scaledPassageRead
    rw [hord, htail]
    simp only [hC, hL, hb, g, b, factor]
    rw [hprof, parameterFactorPoint_eq_arguments, hL0]
    rfl
  simpa [n, r, c, exponent, lam, argument, g, factor] using hfield

/-- A fixed normalized solution transfers to its value at every fraction whose
packed argument lies in the kernel domain. -/
theorem germ_rescaled_transfer_of_solution {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (u v z0 : ℝ) (Z : ℝ → ℝ)
    (hZ0 : Z 0 = z0)
    (hZ : ∀ s, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt Z
        (N.amplitude p * (v - u) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (fun j => N.profiles.coefficient j p) u v s) (Z s)) s)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hdom : scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
      (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
      (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
      u (u + θ * (v - u)) z0 ∈ K.domain)
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input
        (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
          (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
          (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
          u (u + θ * (v - u)) z0) = z0) :
    K.transfer
      (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
        (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
        u (u + θ * (v - u)) z0) = Z θ := by
  let n := N.factor.ordinaryCount
  let r := N.profiles.count
  let c : Space r := fun j => N.profiles.coefficient j p
  let exponent : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  let lam : ℝ := u + θ * (v - u)
  let argument :=
    scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
      (N.amplitude p) u lam z0
  have hdom' : argument ∈ K.domain := by
    simpa [n, r, c, exponent, lam, argument] using hdom
  have hfield' : K.field =
      scaledPassageKernelField (n := n) (r := r) exponent
        (fun Y => N.factor.field.realValue
          (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2)) := by
    simpa [n, r, exponent] using hfield
  have hinput' : K.input argument = z0 := by
    simpa [n, r, c, exponent, lam, argument] using hinput
  have hy : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => Z (θ * s)) (K.field (argument, t, Z (θ * t))) t := by
    intro t ht
    have hderiv :=
      hasDerivAt_rescaled_log_segment_on Z (N.amplitude p) (v - u)
        (fun Y w => N.factor.value p Y w) exponent c u v θ hθ hZ t ht
    have hEq := rescaled_kernel_field_eq N p u v θ t z0 (Z (θ * t))
    have hderiv' : HasDerivAt (fun s => Z (θ * s))
        (scaledPassageKernelField (n := n) (r := r) exponent
          (fun Y => N.factor.field.realValue
            (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2))
          (argument, t, Z (θ * t))) t := by
      simpa [n, r, c, exponent, lam, argument] using hderiv.congr_deriv hEq.symm
    rw [← hfield'] at hderiv'
    exact hderiv'
  have hy0 : Z (θ * 0) = K.input argument := by
    rw [mul_zero, hZ0]
    exact hinput'.symm
  have htransfer : Z (θ * 1) = K.transfer argument :=
    scalarKernel_transfer_unique K hdom' hy0 hy
  rw [← htransfer]
  simp

/-- The derivative of the scale-free transfer in the terminal logarithm is the
chart scalar at the flow hit. -/
theorem hasDerivAt_terminal_log_transfer {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input = fun q =>
      q (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2))))
    (hdom : scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
      (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
      (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
      (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
      (Real.log (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)
      (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2 ∈ K.domain) :
    HasDerivAt
      (fun w : ℝ =>
        K.transfer
          (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
            (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
            (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
            (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
            w
            (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2))
      (P.scalar p (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))))
      (Real.log (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1) := by
  let n := N.factor.ordinaryCount
  let r := N.profiles.count
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ 0)
  let v : ℝ := Real.log (τ (G.time x))
  let c : Space r := fun j => N.profiles.coefficient j p
  let exponent : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  have hΔ : v - u ≠ 0 := by
    have hpack := germ_clock_ratio_strictMono P p G hp hx hroom
    simpa [point, τ, u, v] using hpack.1
  obtain ⟨Z, hZ0, hZ1, hZ⟩ :=
    germ_zero_power_reparam_hasDerivAt N hpow p G hp hx hroom
  have hZ0' : Z 0 = z 0 := by
    simpa [point, τ, z, u, v] using hZ0
  have hZ1' : Z 1 = z (G.time x) := by
    simpa [point, τ, z, u, v] using hZ1
  have hZode : ∀ s, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt Z
        (N.amplitude p * (v - u) *
          N.factor.value p (logSegmentProfile exponent c u v s) (Z s)) s := by
    intro s hs
    simpa [point, τ, z, u, v, exponent, c] using (hZ s hs).1
  have hfield' : K.field =
      scaledPassageKernelField (n := n) (r := r) exponent
        (fun Y => N.factor.field.realValue
          (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2)) := by
    simpa [n, r, exponent] using hfield
  have hdom' : scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
      (N.amplitude p) u v (z 0) ∈ K.domain := by
    simpa [n, r, c, exponent, point, τ, z, u, v] using hdom
  have hinput_at (w : ℝ) :
      K.input (scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
        (N.amplitude p) u w (z 0)) = z 0 := by
    rw [hinput]
    simp [n, r, c, exponent, scaledPassageArgument, Fin.snoc_last]
  let φ : ℝ → ℝ := fun t => u + t * (v - u)
  let arg : ℝ → Space ((n + (r + 2)) + 1) := fun t =>
    scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
      (N.amplitude p) u (φ t) (z 0)
  let T : ℝ → ℝ := fun w =>
    K.transfer (scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
      (N.amplitude p) u w (z 0))
  have hφ1 : φ 1 = v := by
    simp [φ, one_mul, add_sub_cancel]
  have hφderiv : HasDerivAt φ (v - u) 1 := by
    simpa [φ, one_mul] using
      (((hasDerivAt_id (1 : ℝ)).mul_const (v - u)).const_add u)
  have harg : AnalyticAt ℝ arg 1 := by
    simpa [arg, φ, n, r, c, exponent] using
      shortenedArgument_analytic (N.factor.ordinary p) c exponent (N.amplitude p)
        u (v - u) (z 0) 1
  have hmem1 : arg 1 ∈ K.domain := by
    simpa [arg, hφ1] using hdom'
  have hnear : ∀ᶠ t in 𝓝[Iic 1] 1, arg t ∈ K.domain :=
    (harg.continuousAt.eventually_mem (K.domain_open.mem_nhds hmem1)).filter_mono
      nhdsWithin_le_nhds
  let argw : ℝ → Space ((n + (r + 2)) + 1) := fun w =>
    scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
      (N.amplitude p) u w (z 0)
  have hinner : AnalyticAt ℝ argw v := by
    simpa [argw, n, r, c, exponent] using
      terminalLogArgument_analytic (N.factor.ordinary p) c exponent (N.amplitude p)
        u (z 0) v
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
    have htr := germ_rescaled_transfer_of_solution N p u v (z 0) Z hZ0' hZode t ht K
      (by simpa [arg] using hmem) hfield' (hinput_at (φ t))
    simpa [T, arg] using htr
  have hpt : T (φ 1) = Z 1 :=
    htransfer_at 1 ⟨zero_le_one, le_rfl⟩ hmem1
  have heq : (fun t => T (φ t)) =ᶠ[𝓝[Iic 1] 1] Z := by
    filter_upwards [hnear, Icc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with t ht hI
    exact htransfer_at t hI ht
  have hZraw : HasDerivAt Z
      (N.amplitude p * (v - u) *
        N.factor.value p (logSegmentProfile exponent c u v 1) (Z 1)) 1 :=
    hZode 1 ⟨zero_le_one, le_rfl⟩
  have hslope : deriv T v * (v - u) =
      N.amplitude p * (v - u) *
        N.factor.value p (logSegmentProfile exponent c u v 1) (Z 1) := by
    simpa [hφ1] using hasDerivAt_eq_of_eventuallyEq_Iic hchain hZraw heq hpt
  have hprof : N.profiles.value p (τ (G.time x)) 1 =
      logSegmentProfile exponent c u v 1 := by
    have hraw := germ_zero_power_profile_on_segment N p G hp hx hroom (G.time x)
      ⟨(G.time_positive x hx).le, le_rfl⟩
    have hratio : (v - u) / (v - u) = 1 := div_self hΔ
    simpa [point, τ, u, v, exponent, c, hratio] using hraw
  let hit := point (G.time x)
  have hhit : hit ∈ P.region :=
    hroom (G.time x) ⟨(G.time_positive x hx).le, le_rfl⟩
  have hraw_id := N.identity hit hhit
  dsimp only at hraw_id
  have hp_hit : (fun j : Fin a => hit (Fin.castAdd 2 j)) = p := by
    ext j
    simp [hit, point, Fin.append_left]
  rw [hp_hit] at hraw_id
  have hscalar : P.scalar p (τ (G.time x), z (G.time x)) =
      N.amplitude p *
        N.factor.value p (N.profiles.value p (τ (G.time x)) 1) (z (G.time x)) := by
    simpa [hit, point, τ, z, hpow, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
      mul_one] using hraw_id
  have hZ'eq : N.amplitude p * (v - u) *
      N.factor.value p (logSegmentProfile exponent c u v 1) (Z 1) =
      P.scalar p (τ (G.time x), z (G.time x)) * (v - u) := by
    calc
      N.amplitude p * (v - u) *
          N.factor.value p (logSegmentProfile exponent c u v 1) (Z 1)
        = N.amplitude p * (v - u) *
            N.factor.value p (N.profiles.value p (τ (G.time x)) 1)
              (z (G.time x)) := by rw [hZ1', ← hprof]
      _ = (N.amplitude p *
            N.factor.value p (N.profiles.value p (τ (G.time x)) 1)
              (z (G.time x))) * (v - u) := by ring
      _ = P.scalar p (τ (G.time x), z (G.time x)) * (v - u) := by rw [← hscalar]
  have hcancel : deriv T v = P.scalar p (τ (G.time x), z (G.time x)) :=
    mul_right_cancel₀ hΔ (hslope.trans hZ'eq)
  have hfinal : HasDerivAt T (P.scalar p (τ (G.time x), z (G.time x))) v :=
    hTd.congr_deriv hcancel
  simpa [T, n, r, c, exponent, point, τ, z, u, v, Prod.eta] using hfinal

#print axioms hasDerivAt_eq_of_eventuallyEq_Iic
#print axioms scaledPassageArgument_last
#print axioms terminalLogArgument_analytic
#print axioms shortenedArgument_analytic
#print axioms rescaled_kernel_field_eq
#print axioms germ_rescaled_transfer_of_solution
#print axioms hasDerivAt_terminal_log_transfer

end Hilbert16.BoxKernels
