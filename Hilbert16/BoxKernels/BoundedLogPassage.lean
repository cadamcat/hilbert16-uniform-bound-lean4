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
import Hilbert16.BoxKernels.NozeroReparam
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
/-!
# Scale-free ordinary passage of bounded logarithmic length

A zero-power nozero passage has normalized equation `Z' = b f(X(s), Z)`.
The pure-time profile along the affine logarithmic clock is
`X_j(s) = C_j exp(r_j s L)`, where `C` is the profile at the initial clock
and `L` is the logarithmic length. The absolute clock is not a kernel
argument. Analytic dependence along the actual subarc supplies an ordinary
kernel whose transfer at the packed argument is the final chart state.
Source: 10-terminal.tex:160–173,190–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.ScalarSubdivision
open Set Metric Filter
open scoped Topology

variable {n r : ℕ}

/-- Ordinary factor arguments occupy the first block of a scale-free passage. -/
def scaledOrdinary (x : Space (n + (r + 2))) : Space n :=
  fun j => x (Fin.castAdd (r + 2) j)

/-- Start profile, log-length, and slope occupy the tail. -/
def scaledTail (x : Space (n + (r + 2))) : Space (r + 2) :=
  fun j => x (Fin.natAdd n j)

@[simp] theorem scaledOrdinary_append (o : Space n) (p : Space (r + 2)) :
    scaledOrdinary (Fin.append o p) = o := by
  funext j
  simp [scaledOrdinary, Fin.append_left]

@[simp] theorem scaledTail_append (o : Space n) (p : Space (r + 2)) :
    scaledTail (Fin.append o p) = p := by
  funext j
  simp [scaledTail, Fin.append_right]

theorem scaledOrdinary_analytic (x : Space (n + (r + 2))) :
    AnalyticAt ℝ scaledOrdinary x := by
  apply AnalyticAt.pi
  intro j
  simp only [scaledOrdinary]
  exact ((ContinuousLinearMap.proj (Fin.castAdd (r + 2) j) :
    Space (n + (r + 2)) →L[ℝ] ℝ).analyticAt x)

theorem scaledTail_analytic (x : Space (n + (r + 2))) :
    AnalyticAt ℝ scaledTail x := by
  apply AnalyticAt.pi
  intro j
  simp only [scaledTail]
  exact ((ContinuousLinearMap.proj (Fin.natAdd n j) :
    Space (n + (r + 2)) →L[ℝ] ℝ).analyticAt x)

/-- The profile at the initial clock. -/
def scaledStartProfile (p : Space (r + 2)) : Space r :=
  fun j => p j.castSucc.castSucc

/-- Logarithmic length of the proposed passage. -/
def scaledLogLength (p : Space (r + 2)) : ℝ :=
  p (Fin.last r).castSucc

/-- Normalized slope `b = amplitude * L`. -/
def scaledSlope (p : Space (r + 2)) : ℝ :=
  p (Fin.last (r + 1))

@[simp] theorem scaledStartProfile_snoc (C : Space r) (L b : ℝ) (j : Fin r) :
    scaledStartProfile (Fin.snoc (Fin.snoc C L) b) j = C j := by
  simp [scaledStartProfile, Fin.snoc_castSucc]

@[simp] theorem scaledLogLength_snoc (C : Space r) (L b : ℝ) :
    scaledLogLength (Fin.snoc (Fin.snoc C L) b) = L := by
  simp [scaledLogLength, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem scaledSlope_snoc (C : Space r) (L b : ℝ) :
    scaledSlope (Fin.snoc (Fin.snoc C L) b) = b := by
  simp [scaledSlope, Fin.snoc_last]

/-- Pure-time profile transported by a scale-free logarithmic segment. -/
def scaledSegmentProfile (exponent : Fin r → ℝ) (C : Space r) (L s : ℝ) : Space r :=
  fun j => C j * Real.exp (exponent j * s * L)

/-- The affine logarithmic clock agrees with the scale-free segment. -/
theorem logSegmentProfile_eq_scaled (exponent : Fin r → ℝ) (c : Space r) (u v s : ℝ) :
    logSegmentProfile exponent c u v s =
      scaledSegmentProfile exponent (fun j => c j * Real.exp (exponent j * u)) (v - u) s := by
  funext j
  unfold logSegmentProfile scaledSegmentProfile
  have hseg : logSegment u v s = u + s * (v - u) := by
    unfold logSegment
    ring
  rw [hseg]
  have hsum : exponent j * (u + s * (v - u)) =
      exponent j * u + exponent j * s * (v - u) := by
    ring
  rw [hsum, Real.exp_add]
  ring

/-- Ordinary arguments together with the moving scale-free profile and state. -/
def scaledPassageRead (exponent : Fin r → ℝ)
    (x : Space (n + (r + 2)) × ℝ × Space 1) : Space n × (Space r × ℝ) :=
  (scaledOrdinary x.1,
    scaledSegmentProfile exponent (scaledStartProfile (scaledTail x.1))
      (scaledLogLength (scaledTail x.1)) x.2.1,
    x.2.2 0)

def scaledPassageDomain (exponent : Fin r → ℝ)
    (Dg : Set (Space n × (Space r × ℝ))) :
    Set (Space (n + (r + 2)) × ℝ × Space 1) :=
  scaledPassageRead exponent ⁻¹' Dg

theorem scaledPassageRead_analytic (exponent : Fin r → ℝ)
    (x : Space (n + (r + 2)) × ℝ × Space 1) :
    AnalyticAt ℝ (scaledPassageRead exponent) x := by
  have htail : AnalyticAt ℝ (fun y => scaledTail y.1) x :=
    (scaledTail_analytic x.1).comp analyticAt_fst
  have hord : AnalyticAt ℝ (fun y => scaledOrdinary y.1) x :=
    (scaledOrdinary_analytic x.1).comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun y : Space (n + (r + 2)) × ℝ × Space 1 => y.2.1) x :=
    analyticAt_fst.comp analyticAt_snd
  apply AnalyticAt.prod
  · exact hord
  · apply AnalyticAt.prod
    · apply AnalyticAt.pi
      intro j
      have hC : AnalyticAt ℝ (fun y => scaledStartProfile (scaledTail y.1) j) x :=
        ((ContinuousLinearMap.proj (j.castSucc.castSucc) :
            Space (r + 2) →L[ℝ] ℝ).analyticAt (scaledTail x.1)).comp_of_eq htail rfl
      have hL : AnalyticAt ℝ (fun y => scaledLogLength (scaledTail y.1)) x :=
        ((ContinuousLinearMap.proj ((Fin.last r).castSucc) :
            Space (r + 2) →L[ℝ] ℝ).analyticAt (scaledTail x.1)).comp_of_eq htail rfl
      exact hC.mul (((analyticAt_const.mul hs).mul hL).rexp')
    · exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) 0

/-- The normalized field reads its scale-free arguments from the parameter. -/
def scaledPassageField (exponent : Fin r → ℝ)
    (g : Space n × (Space r × ℝ) → ℝ)
    (x : Space (n + (r + 2)) × ℝ × Space 1) : Space 1 :=
  fun _ => scaledSlope (scaledTail x.1) * g (scaledPassageRead exponent x)

theorem scaledPassageField_analytic (exponent : Fin r → ℝ)
    (g : Space n × (Space r × ℝ) → ℝ)
    {Dg : Set (Space n × (Space r × ℝ))} (hg : AnalyticOnNhd ℝ g Dg)
    {x : Space (n + (r + 2)) × ℝ × Space 1}
    (hx : x ∈ scaledPassageDomain exponent Dg) :
    AnalyticAt ℝ (scaledPassageField exponent g) x := by
  have hmem : scaledPassageRead exponent x ∈ Dg := by
    simpa [scaledPassageDomain] using hx
  apply AnalyticAt.pi
  intro _
  have htail : AnalyticAt ℝ (fun y => scaledTail y.1) x :=
    (scaledTail_analytic x.1).comp analyticAt_fst
  have hslope : AnalyticAt ℝ (fun y => scaledSlope (scaledTail y.1)) x :=
    ((ContinuousLinearMap.proj (Fin.last (r + 1)) :
        Space (r + 2) →L[ℝ] ℝ).analyticAt (scaledTail x.1)).comp_of_eq htail rfl
  exact hslope.mul ((hg _ hmem).comp_of_eq (scaledPassageRead_analytic exponent x) rfl)

/-- The scalar kernel field is that scale-free equation at normalized time. -/
def scaledPassageKernelField (exponent : Fin r → ℝ)
    (g : Space n × (Space r × ℝ) → ℝ)
    (x : Space ((n + (r + 2)) + 1) × ℝ × ℝ) : ℝ :=
  scaledPassageField exponent g (scalarState (n + (r + 2)) x) 0

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A zero-power nozero subarc is the reference trajectory of an ordinary
kernel whose arguments are the start-scaled profile and the log-length.
The transfer at the packed reference argument is the final chart state. -/
theorem exists_bounded_log_passage_kernel
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) :
    let n := N.factor.ordinaryCount
    let r := N.profiles.count
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ start)
    let v : ℝ := Real.log (τ finish)
    let c : Space r := fun j => N.profiles.coefficient j (A.parameter V)
    let L0 : ℝ := v - u
    let C0 : Space r := fun j => c j * Real.exp ((N.profiles.clockPower j : ℝ) * u)
    let b : ℝ := N.amplitude (A.parameter V) * L0
    let ordinary0 : Space n := N.factor.ordinary (A.parameter V)
    ∃ (center : Space ((n + (r + 2)) + 1)) (ρ : ℝ)
      (K : ScalarKernel ((n + (r + 2)) + 1)) (_E : OrdinaryKernelExtension K),
      0 < ρ ∧
      center = Fin.snoc (Fin.append ordinary0 (Fin.snoc (Fin.snoc C0 L0) b)) (z start) ∧
      center ∈ K.domain ∧
      K.kind = KernelKind.ordinary ∧
      K.transfer center = z finish ∧
      K.field = scaledPassageKernelField (n := n) (r := r)
        (fun j => (N.profiles.clockPower j : ℝ))
        (fun Y => N.factor.field.realValue
          (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2)) := by
  let n := N.factor.ordinaryCount
  let r := N.profiles.count
  let p := A.parameter V
  let point : ℝ → Space (a + 2) := fun s => Fin.append p (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ start)
  let v : ℝ := Real.log (τ finish)
  let exponent : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  let c : Space r := fun j => N.profiles.coefficient j p
  let L0 : ℝ := v - u
  let C0 : Space r := fun j => c j * Real.exp (exponent j * u)
  let b : ℝ := N.amplitude p * L0
  let ordinary0 : Space n := N.factor.ordinary p
  let g : Space n × (Space r × ℝ) → ℝ :=
    fun Y => N.factor.field.realValue (parameterFactorPoint Y.1 Y.2.1 Y.2.2)
  let Dg : Set (Space n × (Space r × ℝ)) :=
    {Y | complexify (parameterFactorPoint Y.1 Y.2.1 Y.2.2) ∈ ball N.factor.center N.factor.radius}
  have hpoint : ∀ Y : Space n × Space r × ℝ,
      AnalyticAt ℝ (fun W => parameterFactorPoint W.1 W.2.1 W.2.2) Y :=
    parameterFactorPoint_analytic
  have hDg : IsOpen Dg :=
    isOpen_ball.preimage (continuous_iff_continuousAt.mpr fun Y =>
      ((complexify_real_analytic _ (parameterFactorPoint Y.1 Y.2.1 Y.2.2)).comp_of_eq
        (hpoint Y) rfl).continuousAt)
  have hg : AnalyticOnNhd ℝ g Dg := by
    intro Y hY
    have hsub : ball N.factor.center N.factor.radius ⊆
        ball N.factor.center (2 * N.factor.radius) :=
      ball_subset_ball (by linarith [N.factor.radius_positive])
    have hdom : complexify (parameterFactorPoint Y.1 Y.2.1 Y.2.2) ∈ N.factor.field.domain :=
      N.factor.larger_room (hsub hY)
    have hraw :=
      (boundedField_realValue_analytic N.factor.field _ hdom).comp_of_eq (hpoint Y) rfl
    rw [Function.comp_def] at hraw
    simpa [g] using hraw
  obtain ⟨Z, hZ0, hZ1, hZpack⟩ :=
    nozero_zero_power_reparam_hasDerivAt N hpow subarc
  let packed : Space (r + 2) := Fin.snoc (Fin.snoc C0 L0) b
  let p₀ : Space (n + (r + 2)) := Fin.append ordinary0 packed
  let zvec : ℝ → Space 1 := fun s _ => Z s
  let D := scaledPassageDomain (n := n) (r := r) exponent Dg
  have hread_cont : Continuous (scaledPassageRead (n := n) (r := r) exponent) :=
    continuous_iff_continuousAt.mpr fun x =>
      (scaledPassageRead_analytic (n := n) (r := r) exponent x).continuousAt
  have hD : IsOpen D := by
    simpa [D, scaledPassageDomain] using hDg.preimage hread_cont
  let f := scaledPassageField (n := n) (r := r) exponent g
  have hf : AnalyticOnNhd ℝ f D := fun x hx =>
    scaledPassageField_analytic (n := n) (r := r) exponent g hg hx
  have htail : scaledTail p₀ = packed := scaledTail_append ordinary0 packed
  have hord : scaledOrdinary p₀ = ordinary0 := scaledOrdinary_append ordinary0 packed
  have hC : scaledStartProfile packed = C0 := by
    funext j
    simp [packed, scaledStartProfile_snoc]
  have hL : scaledLogLength packed = L0 := by
    simp [packed, scaledLogLength_snoc]
  have hb : scaledSlope packed = b := by
    simp [packed, scaledSlope_snoc]
  have hprof (s : ℝ) : scaledSegmentProfile exponent C0 L0 s =
      logSegmentProfile exponent c u v s := by
    unfold C0 L0
    exact (logSegmentProfile_eq_scaled exponent c u v s).symm
  have hroom_traj (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (p₀, s, fun _ : Fin 1 => Z s) ∈ D := by
    change scaledPassageRead (n := n) (r := r) exponent (p₀, s, fun _ : Fin 1 => Z s) ∈ Dg
    unfold scaledPassageRead
    obtain ⟨t, ht, hZt, hXt⟩ := (hZpack s hs).2
    have hxmem : point t ∈ P.region := subarc.admissible t ht
    have hball := N.room (point t) hxmem
    have hp : (fun j => (point t) (Fin.castAdd 2 j)) = p := by
      ext j
      simp [point, Fin.append_left]
    rw [hord, htail]
    simp only [hC, hL]
    have hargs : N.factor.arguments (fun j => (point t) (Fin.castAdd 2 j))
        (N.profiles.value (fun j => (point t) (Fin.castAdd 2 j)) (P.coordinate (point t)).1 1)
        (P.coordinate (point t)).2 =
        parameterFactorPoint ordinary0 (scaledSegmentProfile exponent C0 L0 s) (Z s) := by
      rw [parameterFactorPoint_eq_arguments]
      simp only [hp, point, p]
      rw [hXt, ← hprof s]
      conv_rhs => rw [hZt]
    simpa [Dg, hargs] using hball
  have hderivZ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt Z (f (p₀, s, fun _ : Fin 1 => Z s) 0) s := by
    have hfield : f (p₀, s, fun _ : Fin 1 => Z s) 0 =
        N.amplitude p * (v - u) *
          N.factor.value p (logSegmentProfile exponent c u v s) (Z s) := by
      unfold f scaledPassageField scaledPassageRead
      rw [hord, htail]
      simp only [hC, hL, hb, g, b, ordinary0]
      rw [hprof s, parameterFactorPoint_eq_arguments]
      rfl
    simpa [hfield, point, τ, z, u, v, p, exponent, c] using (hZpack s hs).1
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
  let aParam := n + (r + 2)
  let F : AnalyticScalarFlow (aParam + 1) := {
    domain := scalarInput aParam ⁻¹' U
    domain_open := hU.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarInput_analytic x).continuousAt))
    stateDomain := scalarState aParam ⁻¹' D
    stateDomain_open := hD.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarState_analytic x).continuousAt))
    field := scaledPassageKernelField (n := n) (r := r) exponent g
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
      simpa only [scalarInput, scalarState, hone, scaledPassageKernelField] using h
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
  let center : Space ((n + (r + 2)) + 1) := Fin.snoc p₀ (Z 0)
  let role : Fin ((n + (r + 2)) + 1) → ArgumentRole :=
    fun j => if j = Fin.last (n + (r + 2)) then .inputState else .fieldParameter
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
  · unfold K AnalyticScalarFlow.kernelOnBall F
    rfl

#print axioms exists_bounded_log_passage_kernel
#print axioms logSegmentProfile_eq_scaled
#print axioms scaledPassageField_analytic

end Hilbert16.BoxKernels
