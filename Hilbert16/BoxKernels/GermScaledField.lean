import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.GermReparam
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.MismatchHit
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.BoxKernels.ScaledBranch
import Hilbert16.BoxKernels.ScaledTransferUnique
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ScalarDependence
/-!
# Scale-free field along a reparameterized endpoint germ

The normalized chart state of a zero-power germ solves the scale-free
passage equation at the argument packed from its own endpoint clocks.
Any scalar kernel with that field therefore transfers the initial chart
state to the chart state of the flow hit. When the transverse mismatch
vanishes, that hit is the proposed right endpoint.
Source: 10-terminal.tex:160–173,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The reparameterized chart state of a zero-power germ solves the
scale-free kernel field at the packed flow endpoints. -/
theorem germ_reparam_scaled_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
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
    let argument :=
      scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
        (N.amplitude p) u v (z 0)
    let g : Space n × (Space r × ℝ) → ℝ :=
      fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2)
    ∃ Z : ℝ → ℝ, Z 0 = z 0 ∧ Z 1 = z (G.time x) ∧
      ∀ s, s ∈ Icc (0 : ℝ) 1 →
        HasDerivAt Z
          (scaledPassageKernelField (n := n) (r := r) exponent g
            (argument, s, Z s)) s := by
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
  let ordinary0 : Space n := N.factor.ordinary p
  let C0 : Space r := fun j => c j * Real.exp (exponent j * u)
  let L0 : ℝ := v - u
  let b : ℝ := N.amplitude p * L0
  let argument :=
    scaledPassageArgument (n := n) (r := r) ordinary0 c exponent
      (N.amplitude p) u v (z 0)
  let g : Space n × (Space r × ℝ) → ℝ :=
    fun Y => N.factor.field.realValue
      (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2)
  obtain ⟨Z, hZ0, hZ1, hZ⟩ :=
    germ_zero_power_reparam_hasDerivAt N hpow p G hp hx hroom
  have hZ0' : Z 0 = z 0 := by
    simpa [point, τ, z, u, v] using hZ0
  have hZ1' : Z 1 = z (G.time x) := by
    simpa [point, τ, z, u, v] using hZ1
  refine ⟨Z, hZ0', hZ1', ?_⟩
  intro s hs
  have hderiv : HasDerivAt Z
      (N.amplitude p * (v - u) *
        N.factor.value p (logSegmentProfile exponent c u v s) (Z s)) s := by
    simpa [point, τ, z, u, v, exponent, c] using (hZ s hs).1
  let p₀ : Space (n + (r + 2)) := Fin.append ordinary0 (Fin.snoc (Fin.snoc C0 L0) b)
  have hinit : Fin.init argument = p₀ := by
    simp [argument, scaledPassageArgument, p₀, C0, L0, b, ordinary0]
  have hstate : scalarState (n + (r + 2)) (argument, s, Z s) =
      (p₀, s, fun _ : Fin 1 => Z s) := by
    simp [scalarState, hinit]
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
      logSegmentProfile exponent c u v s := by
    simpa [C0, L0] using (logSegmentProfile_eq_scaled exponent c u v s).symm
  have hfield : scaledPassageKernelField (n := n) (r := r) exponent g
      (argument, s, Z s) =
      N.amplitude p * (v - u) *
        N.factor.value p (logSegmentProfile exponent c u v s) (Z s) := by
    unfold scaledPassageKernelField
    rw [hstate]
    unfold scaledPassageField scaledPassageRead
    rw [hord, htail]
    simp only [hC, hL, hb, g, b]
    rw [hprof, parameterFactorPoint_eq_arguments]
    rfl
  -- The statement lets are zeta-reduced in the goal, so rewrite the
  -- let-form equality first and close by definitional unfolding.
  have hgoal : HasDerivAt Z
      (scaledPassageKernelField (n := n) (r := r) exponent g
        (argument, s, Z s)) s := by
    rw [hfield]
    exact hderiv
  exact hgoal

/-- A kernel with the scale-free germ field transfers the flow's initial
chart state to the chart state of the flow hit. -/
theorem germ_scaled_transfer_eq_hit {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hq : let n := N.factor.ordinaryCount
      let r := N.profiles.count
      let point : ℝ → Space (a + 2) :=
        fun s => Fin.append p (planeCoordinates (G.flow x s))
      let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
      let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
      let u : ℝ := Real.log (τ 0)
      let v : ℝ := Real.log (τ (G.time x))
      let c : Space r := fun j => N.profiles.coefficient j p
      let exponent : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
      let argument :=
        scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
          (N.amplitude p) u v (z 0)
      argument ∈ K.domain)
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input
        (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
          (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
          (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
          (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
          (Real.log (P.coordinate
            (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)
          (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2) =
      (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2) :
    K.transfer
        (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
          (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
          (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
          (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
          (Real.log (P.coordinate
            (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)
          (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2) =
      (P.coordinate (Fin.append p (planeCoordinates (G.flow x (G.time x))))).2 := by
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
  let argument :=
    scaledPassageArgument (n := n) (r := r) (N.factor.ordinary p) c exponent
      (N.amplitude p) u v (z 0)
  let g : Space n × (Space r × ℝ) → ℝ :=
    fun Y => N.factor.field.realValue
      (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2)
  have hq' : argument ∈ K.domain := by
    simpa [n, r, point, τ, z, u, v, c, exponent, argument] using hq
  obtain ⟨Z, hZ0, hZ1, hZ⟩ :=
    germ_reparam_scaled_hasDerivAt N hpow p G hp hx hroom
  have hZ0' : Z 0 = z 0 := by
    simpa [n, r, point, τ, z, u, v, c, exponent, argument, g] using hZ0
  have hZ1' : Z 1 = z (G.time x) := by
    simpa [n, r, point, τ, z, u, v, c, exponent, argument, g] using hZ1
  have hy0 : Z 0 = K.input argument := by
    rw [hZ0']
    exact hinput.symm
  have hfield' : K.field =
      scaledPassageKernelField (n := n) (r := r) exponent g := by
    simpa [n, r, exponent, g] using hfield
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z (K.field (argument, t, Z t)) t := by
    intro t ht
    have hraw : HasDerivAt Z
        (scaledPassageKernelField (n := n) (r := r) exponent g
          (argument, t, Z t)) t := by
      simpa [n, r, point, τ, z, u, v, c, exponent, argument, g] using hZ t ht
    rw [← hfield'] at hraw
    exact hraw
  have htransfer : Z 1 = K.transfer argument :=
    scalarKernel_transfer_unique K hq' hy0 hy
  rw [← htransfer]
  simpa [point, τ, z] using hZ1'

/-- Vanishing mismatch identifies the proposed endpoints with the flow
endpoints, so the scale-free transfer equals the proposed right chart state. -/
theorem germ_zero_mismatch_transfer_eq_right {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hmiss : G.mismatch x = 0)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hq : scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
        (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint x)))).1)
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1)
        (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint x)))).2 ∈
      K.domain)
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input
        (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
          (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
          (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
          (Real.log (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint x)))).1)
          (Real.log (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1)
          (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint x)))).2) =
      (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint x)))).2) :
    K.transfer
        (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
          (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
          (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
          (Real.log (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint x)))).1)
          (Real.log (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1)
          (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint x)))).2) =
      (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).2 := by
  have hleft : G.flow x 0 = leftEndpoint x := G.initial x hx
  have hright : rightEndpoint x = G.flow x (G.time x) :=
    mismatch_zero_right_eq_hit G hx hmiss
  have hq' : scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
      (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
      (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
      (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
      (Real.log (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)
      (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2 ∈ K.domain := by
    simpa [← hleft, hright] using hq
  have hinput' : K.input
      (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
        (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
        (Real.log (P.coordinate
          (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)
        (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2) =
      (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2 := by
    simpa [← hleft, hright] using hinput
  have htransfer :=
    germ_scaled_transfer_eq_hit N hpow p G hp hx hroom K hq' hfield hinput'
  simpa [hleft, ← hright] using htransfer

#print axioms germ_reparam_scaled_hasDerivAt
#print axioms germ_scaled_transfer_eq_hit
#print axioms germ_zero_mismatch_transfer_eq_right

end Hilbert16.BoxKernels
