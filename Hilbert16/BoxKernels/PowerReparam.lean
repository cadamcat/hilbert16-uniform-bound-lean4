import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Topology.Order.MonotoneContinuity
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermChartDerivative
import Hilbert16.BoxKernels.GermClockRatio
import Hilbert16.BoxKernels.GermLogRatio
import Hilbert16.BoxKernels.GermProfile
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.NozeroNormalized
import Hilbert16.Challenge
/-!
# Chart state in normalized logarithmic time for any clock power

The normalized clock ratio of an endpoint germ is a bijection from the germ
interval onto `[0, 1]`. Extending that inverse by its endpoint tangents makes
the reparameterized chart state `Z(s) = z(φ(s))` differentiable on the closed
interval, with derivative `amplitude * Δ * τ^λ * f(X(s), Z)`.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:146–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Along a solution, the chart state changes at rate
`clockVelocity / τ * amplitude * τ^λ * factor`. -/
theorem nozero_power_state_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) {curve : ℝ → Plane} {t : ℝ}
    (hcurve : HasDerivAt curve ((A.field p).toFun (curve t)) t)
    (hroom : Fin.append p (planeCoordinates (curve t)) ∈ P.region) :
    HasDerivAt
      (fun s => (P.coordinate (Fin.append p (planeCoordinates (curve s)))).2)
      (P.clockVelocity (Fin.append p (planeCoordinates (curve t))) /
          (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1 *
        N.amplitude p *
        Real.rpow (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1
          (N.clockPower : ℝ) *
        N.factor.value p
          (N.profiles.value p
            (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1 1)
          (P.coordinate (Fin.append p (planeCoordinates (curve t)))).2)
      t := by
  have hstate := chartState_scalar_hasDerivAt P p hcurve hroom
  let x := Fin.append p (planeCoordinates (curve t))
  have hraw := N.identity x hroom
  dsimp only at hraw
  have hp : (fun j : Fin a => x (Fin.castAdd 2 j)) = p := by
    ext j
    simp [x, Fin.append_left]
  rw [hp] at hraw
  have hscalar : P.scalar p (P.coordinate x) =
      N.amplitude p * Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) *
        N.factor.value p (N.profiles.value p (P.coordinate x).1 1)
          (P.coordinate x).2 := by
    simpa [Prod.eta] using hraw
  have hcoeff :
      P.clockVelocity x / (P.coordinate x).1 * P.scalar p (P.coordinate x) =
        P.clockVelocity x / (P.coordinate x).1 * N.amplitude p *
          Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) *
          N.factor.value p (N.profiles.value p (P.coordinate x).1 1)
            (P.coordinate x).2 := by
    rw [hscalar]
    ring
  simpa [x, hcoeff] using hstate

/-- The chart state along an endpoint germ obeys the scalar box equation at
every time in the germ interval. -/
theorem germ_power_state_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (G.time x))
    (hroom : Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
    HasDerivAt
      (fun s => (P.coordinate (Fin.append p (planeCoordinates (G.flow x s)))).2)
      (P.clockVelocity (Fin.append p (planeCoordinates (G.flow x t))) /
          (P.coordinate (Fin.append p (planeCoordinates (G.flow x t)))).1 *
        N.amplitude p *
        Real.rpow (P.coordinate (Fin.append p (planeCoordinates (G.flow x t)))).1
          (N.clockPower : ℝ) *
        N.factor.value p
          (N.profiles.value p
            (P.coordinate (Fin.append p (planeCoordinates (G.flow x t)))).1 1)
          (P.coordinate (Fin.append p (planeCoordinates (G.flow x t)))).2)
      t := by
  have hto : (A.field p).toFun (G.flow x t) = V.toFun (G.flow x t) :=
    congrArg (fun W => W.toFun (G.flow x t)) hp
  have hcurve := G.solution x hx t ht
  rw [← hto] at hcurve
  exact nozero_power_state_hasDerivAt N p hcurve hroom

/-- The normalized logarithmic clock of a germ runs from `0` to `1`, and the
chart state has derivative `amplitude * Δ * τ^λ * factor * s'`. -/
theorem germ_power_normalized_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (G.time x)) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let Δ : ℝ := Real.log (τ (G.time x)) - Real.log (τ 0)
    let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ 0)) / Δ
    let factor : ℝ → ℝ := fun s =>
      N.factor.value p (N.profiles.value p (τ s) 1) (z s)
    Δ ≠ 0 ∧ ratio 0 = 0 ∧ ratio (G.time x) = 1 ∧
      HasDerivAt ratio (P.clockVelocity (point t) / τ t / Δ) t ∧
      HasDerivAt z
        (N.amplitude p * Δ *
          Real.rpow (τ t) (N.clockPower : ℝ) * factor t *
          (P.clockVelocity (point t) / τ t / Δ)) t := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let Δ : ℝ := Real.log (τ (G.time x)) - Real.log (τ 0)
  let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ 0)) / Δ
  let factor : ℝ → ℝ := fun s =>
    N.factor.value p (N.profiles.value p (τ s) 1) (z s)
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr <| by
    simpa [Δ, τ, point] using germ_clock_log_ne P p G hp hx hroom
  have hlog := germ_clock_log_hasDerivAt P p G hp hx ht (hroom t ht)
  have hratio : HasDerivAt ratio (P.clockVelocity (point t) / τ t / Δ) t := by
    have hsub := hlog.sub_const (Real.log (τ 0))
    have hdiv := hsub.div_const Δ
    simpa [ratio, τ, point, Δ] using hdiv
  have hstart : ratio 0 = 0 := by simp [ratio]
  have hfinish : ratio (G.time x) = 1 := by
    unfold ratio
    exact div_self hΔ
  have hstate := germ_power_state_hasDerivAt N p G hp hx ht (hroom t ht)
  have hcoeff :
      N.amplitude p * Δ * Real.rpow (τ t) (N.clockPower : ℝ) * factor t *
          (P.clockVelocity (point t) / τ t / Δ) =
        P.clockVelocity (point t) / τ t * N.amplitude p *
          Real.rpow (τ t) (N.clockPower : ℝ) * factor t := by
    have hcancel : Δ * (P.clockVelocity (point t) / τ t / Δ) =
        P.clockVelocity (point t) / τ t := by
      simpa [div_eq_mul_inv, mul_assoc] using
        mul_div_cancel₀ (P.clockVelocity (point t) / τ t) hΔ
    calc
      N.amplitude p * Δ * Real.rpow (τ t) (N.clockPower : ℝ) * factor t *
            (P.clockVelocity (point t) / τ t / Δ)
          = N.amplitude p * Real.rpow (τ t) (N.clockPower : ℝ) * factor t *
              (Δ * (P.clockVelocity (point t) / τ t / Δ)) := by ring
      _ = N.amplitude p * Real.rpow (τ t) (N.clockPower : ℝ) * factor t *
            (P.clockVelocity (point t) / τ t) := by rw [hcancel]
      _ = P.clockVelocity (point t) / τ t * N.amplitude p *
            Real.rpow (τ t) (N.clockPower : ℝ) * factor t := by ring
  have hz : HasDerivAt z
      (N.amplitude p * Δ * Real.rpow (τ t) (N.clockPower : ℝ) * factor t *
        (P.clockVelocity (point t) / τ t / Δ)) t := by
    have hstate' := hstate
    rw [← hcoeff] at hstate'
    exact hstate'
  refine ⟨hΔ, hstart, hfinish, hratio, hz⟩

/-- In physical time, the chart state along a germ has derivative
`amplitude * Δ * τ^λ * f(X(s), z) * s'`, with `X(s)` the logarithmic segment. -/
theorem germ_power_segment_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (G.time x)) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ 0)
    let v : ℝ := Real.log (τ (G.time x))
    let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
    HasDerivAt z
      (N.amplitude p * (v - u) *
        Real.rpow (τ t) (N.clockPower : ℝ) *
        N.factor.value p
          (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
            (fun j => N.profiles.coefficient j p) u v ratio)
          (z t) *
        (P.clockVelocity (point t) / τ t / (v - u))) t := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ 0)
  let v : ℝ := Real.log (τ (G.time x))
  let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
  have hprof := germ_zero_power_profile_on_segment N p G hp hx hroom t ht
  have hz :=
    (germ_power_normalized_hasDerivAt N p G hp hx hroom t ht).2.2.2.2
  simpa [point, τ, z, u, v, ratio, hprof] using hz

/-- Along an endpoint germ, normalized logarithmic time turns the chart state
into a solution of `Z' = amplitude * Δ * τ^λ * f(X(s), Z)`. -/
theorem germ_power_reparam_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ 0)
    let v : ℝ := Real.log (τ (G.time x))
    ∃ Z : ℝ → ℝ, Z 0 = z 0 ∧ Z 1 = z (G.time x) ∧
      ∀ s, s ∈ Icc (0 : ℝ) 1 →
        HasDerivAt Z
          (N.amplitude p * (v - u) *
            Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
            N.factor.value p
              (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
                (fun j => N.profiles.coefficient j p) u v s)
              (Z s))
          s ∧
        ∃ t, t ∈ Icc (0 : ℝ) (G.time x) ∧ Z s = z t ∧
          N.profiles.value p (τ t) 1 =
            logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (fun j => N.profiles.coefficient j p) u v s := by
  let start : ℝ := 0
  let finish : ℝ := G.time x
  have hT : start < finish := G.time_positive x hx
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ start)
  let v : ℝ := Real.log (τ finish)
  let Δ : ℝ := v - u
  let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - u) / Δ
  let vel : ℝ → ℝ := fun s => P.clockVelocity (point s)
  let slope : ℝ → ℝ := fun s => vel s / τ s / Δ
  have hpack := germ_clock_ratio_strictMono P p G hp hx hroom
  have hΔ : Δ ≠ 0 := by
    simpa [point, τ, u, v, Δ, ratio, start, finish] using hpack.1
  have hratio0 : ratio start = 0 := by
    simp [point, τ, u, v, Δ, ratio, start, finish, hpack.2.1]
  have hratio1 : ratio finish = 1 := by
    simpa [point, τ, u, v, Δ, ratio, start, finish] using hpack.2.2.1
  have hmono : StrictMonoOn ratio (Icc start finish) := by
    simpa [point, τ, u, v, Δ, ratio, start, finish] using hpack.2.2.2.1
  obtain ⟨φ, hinv⟩ : ∃ φ : ℝ → ℝ, ∀ s, s ∈ Icc (0 : ℝ) 1 →
      φ s ∈ Icc start finish ∧ ratio (φ s) = s ∧
        ∀ t ∈ Icc start finish, ratio t = s → t = φ s := by
    simpa [point, τ, u, v, Δ, ratio, start, finish] using
      exists_germ_clock_ratio_inverse P p G hp hx hroom
  have hadm (s : ℝ) (hs : s ∈ Icc start finish) : point s ∈ P.region :=
    hroom s hs
  have hratio (s : ℝ) (hs : s ∈ Icc start finish) : HasDerivAt ratio (slope s) s := by
    have hlog := germ_clock_log_hasDerivAt P p G hp hx hs (hadm s hs)
    simpa [ratio, slope, vel, τ, point, u, Δ] using
      (hlog.sub_const u).div_const Δ
  have hτpos (s : ℝ) (hs : s ∈ Icc start finish) : 0 < τ s :=
    P.positive_clock (point s) (hadm s hs)
  have hslope_ne (s : ℝ) (hs : s ∈ Icc start finish) : slope s ≠ 0 :=
    div_ne_zero (div_ne_zero (P.clock_nonzero (point s) (hadm s hs)) (hτpos s hs).ne') hΔ
  have hstartI : start ∈ Icc start finish := ⟨le_rfl, hT.le⟩
  have hfinishI : finish ∈ Icc start finish := ⟨hT.le, le_rfl⟩
  have hzeroI : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have honeI : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 = start :=
    ((hinv 0 hzeroI).2.2 start hstartI hratio0).symm
  have hφ1 : φ 1 = finish :=
    ((hinv 1 honeI).2.2 finish hfinishI hratio1).symm
  have hmonoφ : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have hlt : ratio (φ s) < ratio (φ t) := by
      simpa [(hinv s hs).2.1, (hinv t ht).2.1] using hst
    exact (hmono.lt_iff_lt (hinv s hs).1 (hinv t ht).1).1 hlt
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioo start finish := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hmem := (hinv s (Ioo_subset_Icc_self hs)).1
      have hne0 : φ s ≠ start := by
        intro h
        have hs0 : 0 = s := by
          simpa [h, hratio0] using (hinv s (Ioo_subset_Icc_self hs)).2.1
        exact hs.1.ne hs0
      have hne1 : φ s ≠ finish := by
        intro h
        have hs1 : 1 = s := by
          simpa [h, hratio1] using (hinv s (Ioo_subset_Icc_self hs)).2.1
        exact hs.2.ne hs1.symm
      exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩
    · intro ht
      have htI : t ∈ Icc start finish := Ioo_subset_Icc_self ht
      have hs0 : (0 : ℝ) < ratio t := by
        simpa [hratio0] using (hmono.lt_iff_lt hstartI htI).2 ht.1
      have hs1 : ratio t < 1 := by
        simpa [hratio1] using (hmono.lt_iff_lt htI hfinishI).2 ht.2
      have hsI : ratio t ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
      refine ⟨ratio t, hsI, ?_⟩
      exact ((hinv (ratio t) (Ioo_subset_Icc_self hsI)).2.2 t htI rfl).symm
  let φext : ℝ → ℝ := fun s =>
    if s < 0 then start + s * (slope start)⁻¹
    else if 1 < s then finish + (s - 1) * (slope finish)⁻¹
    else φ s
  have hφext_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : φext s = φ s := by
    have hs0 : ¬ s < 0 := not_lt.mpr hs.1
    have hs1 : ¬ 1 < s := not_lt.mpr hs.2
    simp [φext, hs0, hs1]
  have hφext0 : φext 0 = start := by simpa [hφ0] using hφext_eq 0 hzeroI
  have hφext1 : φext 1 = finish := by simpa [hφ1] using hφext_eq 1 honeI
  have hcont0 : ContinuousWithinAt φ (Ici 0) 0 := by
    refine hmonoφ.continuousWithinAt_right_of_exists_between
      (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)) ?_
    intro b hb
    rw [hφ0] at hb
    by_cases hbf : finish ≤ b
    · refine ⟨1, honeI, ?_, ?_⟩
      · simpa [hφ0, hφ1] using hT
      · simpa [hφ1] using hbf
    · push Not at hbf
      have hbI : b ∈ Ioo start finish := ⟨hb, hbf⟩
      have hs0 : (0 : ℝ) < ratio b := by
        simpa [hratio0] using (hmono.lt_iff_lt hstartI (Ioo_subset_Icc_self hbI)).2 hb
      have hs1 : ratio b < 1 := by
        simpa [hratio1] using
          (hmono.lt_iff_lt (Ioo_subset_Icc_self hbI) hfinishI).2 hbf
      have hbφ : φ (ratio b) = b :=
        ((hinv (ratio b) (Ioo_subset_Icc_self ⟨hs0, hs1⟩)).2.2 b
          (Ioo_subset_Icc_self hbI) rfl).symm
      refine ⟨ratio b, Ioo_subset_Icc_self ⟨hs0, hs1⟩, ?_, ?_⟩
      · simpa [hbφ, hφ0] using hb
      · simp [hbφ]
  have hcont1 : ContinuousWithinAt φ (Iic 1) 1 := by
    refine hmonoφ.continuousWithinAt_left_of_exists_between
      (Icc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)) ?_
    intro b hb
    rw [hφ1] at hb
    by_cases hbs : b ≤ start
    · refine ⟨0, hzeroI, ?_, ?_⟩
      · simpa [hφ0] using hbs
      · simpa [hφ0, hφ1] using hT
    · push Not at hbs
      have hbI : b ∈ Ioo start finish := ⟨hbs, hb⟩
      have hs0 : (0 : ℝ) < ratio b := by
        simpa [hratio0] using (hmono.lt_iff_lt hstartI (Ioo_subset_Icc_self hbI)).2 hbs
      have hs1 : ratio b < 1 := by
        simpa [hratio1] using
          (hmono.lt_iff_lt (Ioo_subset_Icc_self hbI) hfinishI).2 hb
      have hbφ : φ (ratio b) = b :=
        ((hinv (ratio b) (Ioo_subset_Icc_self ⟨hs0, hs1⟩)).2.2 b
          (Ioo_subset_Icc_self hbI) rfl).symm
      refine ⟨ratio b, Ioo_subset_Icc_self ⟨hs0, hs1⟩, ?_, ?_⟩
      · simp [hbφ]
      · simpa [hbφ, hφ1] using hb
  have hderiv_num {t₀ : ℝ} (ht₀ : t₀ ∈ Icc start finish) :
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (slope t₀) (hslope_ne t₀ ht₀))).symm :
          ℝ →L[ℝ] ℝ) 1 = (slope t₀)⁻¹ := by
    let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (slope t₀) (hslope_ne t₀ ht₀))
    have hF : HasFDerivAt ratio (e : ℝ →L[ℝ] ℝ) t₀ :=
      (hratio t₀ ht₀).hasFDerivAt_equiv (hslope_ne t₀ ht₀)
    have h1 : (e : ℝ →L[ℝ] ℝ) 1 = slope t₀ := hF.hasDerivAt.unique (hratio t₀ ht₀)
    have hmul (x : ℝ) : (e : ℝ →L[ℝ] ℝ) x = x * (e : ℝ →L[ℝ] ℝ) 1 := by
      simpa [smul_eq_mul, mul_one] using (e : ℝ →L[ℝ] ℝ).map_smul x (1 : ℝ)
    have happly : (e : ℝ →L[ℝ] ℝ) ((e.symm : ℝ →L[ℝ] ℝ) 1) = 1 :=
      e.apply_symm_apply (1 : ℝ)
    have hprod : (e.symm : ℝ →L[ℝ] ℝ) 1 * slope t₀ = 1 := by
      rw [← h1]
      exact hmul _ ▸ happly
    have hinv_clm := eq_inv_of_mul_eq_one_left hprod
    exact hinv_clm
  have hL0 : HasDerivAt (fun s => start + s * (slope start)⁻¹) (slope start)⁻¹ 0 := by
    simpa [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const ((slope start)⁻¹)).const_add start)
  have hleft0 : HasDerivWithinAt φext (slope start)⁻¹ (Iic 0) 0 := by
    have hEq : ∀ s ∈ Iic (0 : ℝ), φext s = start + s * (slope start)⁻¹ := by
      intro s hs
      by_cases hlt : s < 0
      · simp [φext, hlt]
      · have hs0 : s = 0 := le_antisymm hs (not_lt.mp hlt)
        subst hs0
        simp [hφext0, zero_mul, add_zero]
    exact hL0.hasDerivWithinAt.congr hEq (hEq 0 (mem_Iic.mpr le_rfl))
  have hright0 : HasDerivWithinAt φext (slope start)⁻¹ (Ici 0) 0 := by
    let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (slope start) (hslope_ne start hstartI))
    have hF0 : HasFDerivWithinAt ratio (e : ℝ →L[ℝ] ℝ) univ start :=
      ((hratio start hstartI).hasFDerivAt_equiv (hslope_ne start hstartI)).hasFDerivWithinAt
    have hF : HasFDerivWithinAt ratio (e : ℝ →L[ℝ] ℝ) univ (φ 0) := by
      rw [hφ0]
      exact hF0
    have htend : Tendsto φ (𝓝[Ici (0 : ℝ)] 0) (𝓝[univ] (φ 0)) := by
      rw [nhdsWithin_univ]
      exact hcont0
    have hfg : ∀ᶠ x in 𝓝[Ici 0] 0, ratio (φ x) = x := by
      filter_upwards [Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with x hx
      exact (hinv x hx).2.1
    have hφF := HasFDerivWithinAt.of_local_left_inverse htend hF
      (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) hfg
    have hφd : HasDerivWithinAt φ ((e.symm : ℝ →L[ℝ] ℝ) 1) (Ici 0) 0 :=
      hφF.hasDerivWithinAt
    have hφd' : HasDerivWithinAt φ (slope start)⁻¹ (Ici 0) 0 :=
      hφd.congr_deriv (hderiv_num hstartI)
    have hagree : φext =ᶠ[𝓝[Ici 0] 0] φ := by
      filter_upwards [Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with x hx
      exact hφext_eq x hx
    exact hφd'.congr_of_eventuallyEq_of_mem hagree (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
  have hmem0 : Iic (0 : ℝ) ∪ Ici (0 : ℝ) ∈ 𝓝 (0 : ℝ) := by
    simp [Iic_union_Ici]
  have hderiv0 : HasDerivAt φext (slope start)⁻¹ (0 : ℝ) :=
    (hleft0.union hright0).hasDerivAt hmem0
  have hL1 : HasDerivAt (fun s => finish + (s - 1) * (slope finish)⁻¹) (slope finish)⁻¹ 1 := by
    have hsub : HasDerivAt (fun s : ℝ => s - (1 : ℝ)) (1 : ℝ) (1 : ℝ) :=
      (hasDerivAt_id' (1 : ℝ)).sub_const (1 : ℝ)
    simpa [one_mul] using (hsub.mul_const ((slope finish)⁻¹)).const_add finish
  have hright1 : HasDerivWithinAt φext (slope finish)⁻¹ (Ici 1) 1 := by
    have hEq : ∀ s ∈ Ici (1 : ℝ), φext s = finish + (s - 1) * (slope finish)⁻¹ := by
      intro s hs
      by_cases hgt : 1 < s
      · have hnot : ¬ s < 0 := not_lt.mpr (by linarith)
        simp [φext, hnot, hgt]
      · have hs1 : s = 1 := le_antisymm (not_lt.mp hgt) hs
        subst hs1
        simp [hφext1, sub_self, zero_mul, add_zero]
    exact hL1.hasDerivWithinAt.congr hEq (hEq 1 (mem_Ici.mpr le_rfl))
  have hleft1 : HasDerivWithinAt φext (slope finish)⁻¹ (Iic 1) 1 := by
    let e := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (slope finish) (hslope_ne finish hfinishI))
    have hF1 : HasFDerivWithinAt ratio (e : ℝ →L[ℝ] ℝ) univ finish :=
      ((hratio finish hfinishI).hasFDerivAt_equiv (hslope_ne finish hfinishI)).hasFDerivWithinAt
    have hF : HasFDerivWithinAt ratio (e : ℝ →L[ℝ] ℝ) univ (φ 1) := by
      rw [hφ1]
      exact hF1
    have htend : Tendsto φ (𝓝[Iic (1 : ℝ)] 1) (𝓝[univ] (φ 1)) := by
      rw [nhdsWithin_univ]
      exact hcont1
    have hfg : ∀ᶠ x in 𝓝[Iic 1] 1, ratio (φ x) = x := by
      filter_upwards [Icc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with x hx
      exact (hinv x hx).2.1
    have hφF := HasFDerivWithinAt.of_local_left_inverse htend hF
      (mem_Iic.mpr (le_rfl : (1 : ℝ) ≤ 1)) hfg
    have hφd : HasDerivWithinAt φ ((e.symm : ℝ →L[ℝ] ℝ) 1) (Iic 1) 1 :=
      hφF.hasDerivWithinAt
    have hφd' : HasDerivWithinAt φ (slope finish)⁻¹ (Iic 1) 1 :=
      hφd.congr_deriv (hderiv_num hfinishI)
    have hagree : φext =ᶠ[𝓝[Iic 1] 1] φ := by
      filter_upwards [Icc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with x hx
      exact hφext_eq x hx
    exact hφd'.congr_of_eventuallyEq_of_mem hagree (mem_Iic.mpr (le_rfl : (1 : ℝ) ≤ 1))
  have hmem1 : Iic (1 : ℝ) ∪ Ici (1 : ℝ) ∈ 𝓝 (1 : ℝ) := by
    simp [Iic_union_Ici]
  have hderiv1 : HasDerivAt φext (slope finish)⁻¹ (1 : ℝ) :=
    (hleft1.union hright1).hasDerivAt hmem1
  let Z : ℝ → ℝ := fun s => z (φext s)
  have hZ0 : Z 0 = z start := by simp [Z, hφext0]
  have hZ1 : Z 1 = z finish := by simp [Z, hφext1]
  refine ⟨Z, ?_, ?_, ?_⟩
  · simpa [point, τ, z, u, v, start, finish] using hZ0
  · simpa [point, τ, z, u, v, start, finish] using hZ1
  · intro s hs
    have htI : φext s ∈ Icc start finish := by
      rw [hφext_eq s hs]
      exact (hinv s hs).1
    have hφderiv : HasDerivAt φext (slope (φext s))⁻¹ s := by
      rcases eq_or_ne s 0 with rfl | hs0
      · simpa [hφext0] using hderiv0
      rcases eq_or_ne s 1 with rfl | hs1
      · simpa [hφext1] using hderiv1
      · have hsI : s ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
        have hcont : ContinuousAt φ s := by
          refine StrictMonoOn.continuousAt_of_image_mem_nhds
            (fun _x hx _y hy hxy => hmonoφ (Ioo_subset_Icc_self hx)
              (Ioo_subset_Icc_self hy) hxy)
            (isOpen_Ioo.mem_nhds hsI) ?_
          rw [himg]
          have hφs : φ s ∈ Ioo start finish := by
            have hmem := (hinv s hs).1
            refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
            · intro h
              have hzero : (0 : ℝ) = s := by
                simpa [h.symm, hratio0] using (hinv s hs).2.1
              exact hs0 hzero.symm
            · intro h
              have hone : (1 : ℝ) = s := by
                simpa [h, hratio1] using (hinv s hs).2.1
              exact hs1 hone.symm
          exact isOpen_Ioo.mem_nhds hφs
        have hevent : ∀ᶠ y in 𝓝 s, ratio (φ y) = y := by
          filter_upwards [isOpen_Ioo.mem_nhds hsI] with y hy
          exact (hinv y (Ioo_subset_Icc_self hy)).2.1
        have hφs : HasDerivAt φ (slope (φ s))⁻¹ s :=
          HasDerivAt.of_local_left_inverse hcont
            (hratio (φ s) (hinv s hs).1) (hslope_ne (φ s) (hinv s hs).1) hevent
        have hagree : φext =ᶠ[𝓝 s] φ := by
          filter_upwards [isOpen_Ioo.mem_nhds hsI] with y hy
          exact hφext_eq y (Ioo_subset_Icc_self hy)
        simpa [hφext_eq s hs] using hφs.congr_of_eventuallyEq hagree
    have hprofile : (Real.log (τ (φext s)) - u) / Δ = s := by
      rw [hφext_eq s hs]
      exact (hinv s hs).2.1
    have hz :=
      germ_power_segment_hasDerivAt N p G hp hx hroom (φext s) htI
    have hτeq : τ (φext s) = Real.exp (logSegment u v s) := by
      have hlog : Real.log (τ (φext s)) = logSegment u v s := by
        have hmul : Real.log (τ (φext s)) = u + Δ * s := by
          have hsub : Real.log (τ (φext s)) - u - Δ * s = 0 := by
            have hzero : (Real.log (τ (φext s)) - u) / Δ - s = 0 := by
              rw [hprofile, sub_self]
            field_simp [hΔ] at hzero
            linarith
          linarith
        have hseg : logSegment u v s = u + Δ * s := by
          simp [logSegment, Δ]
          ring
        rw [hmul, hseg]
      rw [← Real.exp_log (hτpos (φext s) htI)]
      exact congrArg Real.exp hlog
    have hz' : HasDerivAt z
        (N.amplitude p * Δ *
          Real.rpow (τ (φext s)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (fun j => N.profiles.coefficient j p) u v s)
            (z (φext s)) *
          slope (φext s)) (φext s) := by
      simpa [start, finish, point, τ, z, u, v, Δ, slope, vel, hprofile] using hz
    have hchain := HasDerivAt.comp_of_eq s hz' hφderiv rfl
    have hcancel :
        N.amplitude p * Δ *
          Real.rpow (τ (φext s)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (fun j => N.profiles.coefficient j p) u v s)
            (z (φext s)) *
          slope (φext s) * (slope (φext s))⁻¹ =
        N.amplitude p * Δ *
          Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (fun j => N.profiles.coefficient j p) u v s)
            (Z s) := by
      have hinvs : slope (φext s) * (slope (φext s))⁻¹ = 1 :=
        mul_inv_cancel₀ (hslope_ne _ htI)
      simp only [Z]
      rw [hτeq]
      calc
        N.amplitude p * Δ *
            Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
            N.factor.value p
              (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
                (fun j => N.profiles.coefficient j p) u v s)
              (z (φext s)) *
            slope (φext s) * (slope (φext s))⁻¹
            = N.amplitude p * Δ *
                Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
                N.factor.value p
                  (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
                    (fun j => N.profiles.coefficient j p) u v s)
                  (z (φext s)) *
                (slope (φext s) * (slope (φext s))⁻¹) := by ring
        _ = N.amplitude p * Δ *
              Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
              N.factor.value p
                (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
                  (fun j => N.profiles.coefficient j p) u v s)
                (z (φext s)) * 1 := by rw [hinvs]
        _ = N.amplitude p * Δ *
              Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
              N.factor.value p
                (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
                  (fun j => N.profiles.coefficient j p) u v s)
                (z (φext s)) := by ring
    refine ⟨?_, φext s, htI, ?_, ?_⟩
    · rw [hcancel] at hchain
      simpa [Z, point, τ, z, u, v, Δ, start, finish, Function.comp_def] using hchain
    · rfl
    · have hprof :=
        germ_zero_power_profile_on_segment N p G hp hx hroom (φext s) htI
      have hratio_s : (Real.log (τ (φext s)) - u) / (v - u) = s := by
        simpa [Δ] using hprofile
      simpa [start, finish, point, τ, u, v, hratio_s] using hprof

#print axioms germ_power_state_hasDerivAt
#print axioms germ_power_normalized_hasDerivAt
#print axioms germ_power_segment_hasDerivAt
#print axioms germ_power_reparam_hasDerivAt

end Hilbert16.BoxKernels
