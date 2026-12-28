import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.NozeroReparam
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
/-!
# Ordinary passage with field parameters as arguments

A zero-power nozero passage has normalized equation `Z' = b f(X(s), Z)`.
The factor's ordinary arguments are coordinates of that equation, read from
the kernel argument rather than frozen at one polynomial field. Analytic
dependence along the actual subarc supplies an ordinary kernel whose transfer
at the packed argument is the final chart state.
Source: 10-terminal.tex:146–173,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.ScalarSubdivision
open Set Metric Filter
open scoped Topology

variable {n r : ℕ}

/-- Ordinary factor arguments occupy the first block of a passage parameter. -/
def ordinaryBlock (x : Space (n + (r + 3))) : Space n :=
  fun j => x (Fin.castAdd (r + 3) j)

/-- Profile coefficients, slope, and endpoint logarithms occupy the tail. -/
def passageBlock (x : Space (n + (r + 3))) : Space (r + 3) :=
  fun j => x (Fin.natAdd n j)

@[simp] theorem ordinaryBlock_append (o : Space n) (p : Space (r + 3)) :
    ordinaryBlock (Fin.append o p) = o := by
  funext j
  simp [ordinaryBlock, Fin.append_left]

@[simp] theorem passageBlock_append (o : Space n) (p : Space (r + 3)) :
    passageBlock (Fin.append o p) = p := by
  funext j
  simp [passageBlock, Fin.append_right]

theorem ordinaryBlock_analytic (x : Space (n + (r + 3))) :
    AnalyticAt ℝ ordinaryBlock x := by
  apply AnalyticAt.pi
  intro j
  simp only [ordinaryBlock]
  exact ((ContinuousLinearMap.proj (Fin.castAdd (r + 3) j) :
    Space (n + (r + 3)) →L[ℝ] ℝ).analyticAt x)

theorem passageBlock_analytic (x : Space (n + (r + 3))) :
    AnalyticAt ℝ passageBlock x := by
  apply AnalyticAt.pi
  intro j
  simp only [passageBlock]
  exact ((ContinuousLinearMap.proj (Fin.natAdd n j) :
    Space (n + (r + 3)) →L[ℝ] ℝ).analyticAt x)

/-- Real arguments of a bounded analytic factor, with the ordinary block free. -/
def parameterFactorPoint (o : Space n) (X : Space r) (z : ℝ) : Space (n + r + 1) :=
  Fin.append (Fin.append o X) (fun _ : Fin 1 => z)

theorem parameterFactorPoint_eq_arguments {a : ℕ} (f : ScalarFactor a r)
    (p : Space a) (X : Space r) (z : ℝ) :
    parameterFactorPoint (n := f.ordinaryCount) (f.ordinary p) X z = f.arguments p X z :=
  rfl

theorem parameterFactorPoint_analytic (Y : Space n × Space r × ℝ) :
    AnalyticAt ℝ (fun W : Space n × Space r × ℝ =>
      parameterFactorPoint W.1 W.2.1 W.2.2) Y := by
  unfold parameterFactorPoint
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp only [Fin.append_left]
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt Y.1).comp analyticAt_fst
    · intro j
      simp only [Fin.append_right]
      have h2 : AnalyticAt ℝ (fun W : Space n × Space r × ℝ => W.2) Y := analyticAt_snd
      have h21 : AnalyticAt ℝ (fun W : Space r × ℝ => W.1) Y.2 := analyticAt_fst
      exact ((ContinuousLinearMap.proj j : Space r →L[ℝ] ℝ).analyticAt Y.2.1).comp_of_eq
        (h21.comp h2) rfl
  · intro _j
    simp only [Fin.append_right]
    have h2 : AnalyticAt ℝ (fun W : Space n × Space r × ℝ => W.2) Y := analyticAt_snd
    have h22 : AnalyticAt ℝ (fun W : Space r × ℝ => W.2) Y.2 := analyticAt_snd
    exact h22.comp h2

/-- Ordinary arguments together with the moving profile and the current state. -/
def parameterPassageRead (exponent : Fin r → ℝ)
    (x : Space (n + (r + 3)) × ℝ × Space 1) : Space n × (Space r × ℝ) :=
  (ordinaryBlock x.1, logPassageRead exponent (passageBlock x.1, x.2.1, x.2.2))

def parameterPassageDomain (exponent : Fin r → ℝ)
    (Dg : Set (Space n × (Space r × ℝ))) :
    Set (Space (n + (r + 3)) × ℝ × Space 1) :=
  parameterPassageRead exponent ⁻¹' Dg

theorem parameterPassageRead_analytic (exponent : Fin r → ℝ)
    (x : Space (n + (r + 3)) × ℝ × Space 1) :
    AnalyticAt ℝ (parameterPassageRead exponent) x := by
  have hblock : AnalyticAt ℝ (fun y => passageBlock y.1) x :=
    (passageBlock_analytic x.1).comp analyticAt_fst
  have hord : AnalyticAt ℝ (fun y => ordinaryBlock y.1) x :=
    (ordinaryBlock_analytic x.1).comp analyticAt_fst
  have htime : AnalyticAt ℝ (fun y : Space (n + (r + 3)) × ℝ × Space 1 => y.2.1) x :=
    analyticAt_fst.comp analyticAt_snd
  have hstate : AnalyticAt ℝ (fun y : Space (n + (r + 3)) × ℝ × Space 1 => y.2.2) x :=
    analyticAt_snd.comp analyticAt_snd
  have hpack : AnalyticAt ℝ (fun y => (passageBlock y.1, y.2.1, y.2.2)) x :=
    hblock.prod (htime.prod hstate)
  apply AnalyticAt.prod
  · exact hord
  · exact (logPassageRead_analytic exponent (passageBlock x.1, x.2.1, x.2.2)).comp_of_eq
      hpack rfl

/-- The normalized field reads its ordinary arguments from the parameter. -/
def parameterPassageField (exponent : Fin r → ℝ)
    (g : Space n × (Space r × ℝ) → ℝ)
    (x : Space (n + (r + 3)) × ℝ × Space 1) : Space 1 :=
  fun _ => passageSlope (passageBlock x.1) * g (parameterPassageRead exponent x)

theorem parameterPassageField_analytic (exponent : Fin r → ℝ)
    (g : Space n × (Space r × ℝ) → ℝ)
    {Dg : Set (Space n × (Space r × ℝ))} (hg : AnalyticOnNhd ℝ g Dg)
    {x : Space (n + (r + 3)) × ℝ × Space 1}
    (hx : x ∈ parameterPassageDomain exponent Dg) :
    AnalyticAt ℝ (parameterPassageField exponent g) x := by
  have hmem : parameterPassageRead exponent x ∈ Dg := by
    simpa [parameterPassageDomain] using hx
  apply AnalyticAt.pi
  intro _
  have hblock : AnalyticAt ℝ (fun y => passageBlock y.1) x :=
    (passageBlock_analytic x.1).comp analyticAt_fst
  have hslope : AnalyticAt ℝ (fun y => passageSlope (passageBlock y.1)) x :=
    ((ContinuousLinearMap.proj ((Fin.last r).castSucc.castSucc) :
        Space (r + 3) →L[ℝ] ℝ).analyticAt (passageBlock x.1)).comp_of_eq hblock rfl
  exact hslope.mul ((hg _ hmem).comp_of_eq (parameterPassageRead_analytic exponent x) rfl)

/-- The scalar kernel field is that normalized equation at normalized time. -/
def parameterPassageKernelField (exponent : Fin r → ℝ)
    (g : Space n × (Space r × ℝ) → ℝ)
    (x : Space ((n + (r + 3)) + 1) × ℝ × ℝ) : ℝ :=
  parameterPassageField exponent g (scalarState (n + (r + 3)) x) 0

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A zero-power nozero subarc is the reference trajectory of an ordinary
kernel whose ordinary factor arguments vary with the kernel argument. The
transfer at the packed reference argument is the final chart state. -/
theorem exists_parameter_passage_kernel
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
    let b : ℝ := N.amplitude (A.parameter V) * (v - u)
    let ordinary0 : Space n := N.factor.ordinary (A.parameter V)
    ∃ (center : Space ((n + (r + 3)) + 1)) (ρ : ℝ)
      (K : ScalarKernel ((n + (r + 3)) + 1)) (_E : OrdinaryKernelExtension K),
      0 < ρ ∧
      center = Fin.snoc (Fin.append ordinary0
        (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v)) (z start) ∧
      center ∈ K.domain ∧
      K.kind = KernelKind.ordinary ∧
      K.transfer center = z finish ∧
      K.field = parameterPassageKernelField (n := n) (r := r)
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
  let b : ℝ := N.amplitude p * (v - u)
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
  let packed : Space (r + 3) := Fin.snoc (Fin.snoc (Fin.snoc c b) u) v
  let p₀ : Space (n + (r + 3)) := Fin.append ordinary0 packed
  let zvec : ℝ → Space 1 := fun s _ => Z s
  let D := parameterPassageDomain (n := n) (r := r) exponent Dg
  have hread_cont : Continuous (parameterPassageRead (n := n) (r := r) exponent) :=
    continuous_iff_continuousAt.mpr fun x =>
      (parameterPassageRead_analytic (n := n) (r := r) exponent x).continuousAt
  have hD : IsOpen D := by
    simpa [D, parameterPassageDomain] using hDg.preimage hread_cont
  let f := parameterPassageField (n := n) (r := r) exponent g
  have hf : AnalyticOnNhd ℝ f D := fun x hx => parameterPassageField_analytic exponent g hg hx
  have hpass : passageBlock p₀ = packed := passageBlock_append ordinary0 packed
  have hord : ordinaryBlock p₀ = ordinary0 := ordinaryBlock_append ordinary0 packed
  have hslope : passageSlope packed = b := by simp [packed, passageSlope_snoc]
  have hcoeff : passageCoeff packed = c := by
    funext j
    simp [packed, passageCoeff_snoc]
  have hstartp : passageStart packed = u := by simp [packed, passageStart_snoc]
  have hfinishp : passageFinish packed = v := by simp [packed, passageFinish_snoc]
  have hroom_traj (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (p₀, s, fun _ : Fin 1 => Z s) ∈ D := by
    change parameterPassageRead exponent (p₀, s, fun _ : Fin 1 => Z s) ∈ Dg
    unfold parameterPassageRead
    obtain ⟨t, ht, hZt, hXt⟩ := (hZpack s hs).2
    have hxmem : point t ∈ P.region := subarc.admissible t ht
    have hball := N.room (point t) hxmem
    have hp : (fun j => (point t) (Fin.castAdd 2 j)) = p := by
      ext j
      simp [point, Fin.append_left]
    rw [hord, hpass]
    have hread_eq : logPassageRead exponent (packed, s, fun _ : Fin 1 => Z s) =
        (logSegmentProfile exponent c u v s, Z s) := by
      simp [logPassageRead, hcoeff, hstartp, hfinishp]
    rw [hread_eq]
    have hargs : N.factor.arguments (fun j => (point t) (Fin.castAdd 2 j))
        (N.profiles.value (fun j => (point t) (Fin.castAdd 2 j)) (P.coordinate (point t)).1 1)
        (P.coordinate (point t)).2 =
        parameterFactorPoint ordinary0 (logSegmentProfile exponent c u v s) (Z s) := by
      rw [parameterFactorPoint_eq_arguments]
      simp only [hp, point, p]
      rw [hXt]
      conv_rhs => rw [hZt]
    simpa [Dg, hargs] using hball
  have hderivZ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt Z (f (p₀, s, fun _ : Fin 1 => Z s) 0) s := by
    have hfield : f (p₀, s, fun _ : Fin 1 => Z s) 0 =
        N.amplitude p * (v - u) *
          N.factor.value p (logSegmentProfile exponent c u v s) (Z s) := by
      unfold f parameterPassageField parameterPassageRead
      rw [hord, hpass]
      simp only [logPassageRead, hcoeff, hstartp, hfinishp, hslope, g, b]
      rw [parameterFactorPoint_eq_arguments]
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
  let aParam := n + (r + 3)
  let F : AnalyticScalarFlow (aParam + 1) := {
    domain := scalarInput aParam ⁻¹' U
    domain_open := hU.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarInput_analytic x).continuousAt))
    stateDomain := scalarState aParam ⁻¹' D
    stateDomain_open := hD.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarState_analytic x).continuousAt))
    field := parameterPassageKernelField exponent g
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
      simpa only [scalarInput, scalarState, hone, parameterPassageKernelField] using h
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
  let center : Space ((n + (r + 3)) + 1) := Fin.snoc p₀ (Z 0)
  let role : Fin ((n + (r + 3)) + 1) → ArgumentRole :=
    fun j => if j = Fin.last (n + (r + 3)) then .inputState else .fieldParameter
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

#print axioms exists_parameter_passage_kernel
#print axioms parameterPassageField_analytic

end Hilbert16.BoxKernels
