import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.PowerReparam
import Hilbert16.BoxKernels.ScaledTransferUnique
import Hilbert16.Challenge
/-!
# Clock-power transfer at a flow hit

The reparameterized chart state of an endpoint germ solves the clock-power
passage field. Any scalar kernel with that field and with input equal to the
initial chart state therefore transfers the packed passage point to the chart
state of the flow hit. The reference solution of the kernel supplies the
analytic graph used for uniqueness.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A clock-power kernel transfers a germ's packed passage point to the chart
state of the flow hit. -/
theorem germ_power_transfer_eq_hit
    {P : ScalarIdentityPiece A} {ε : ℝ}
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
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3))) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ 0)
    let v : ℝ := Real.log (τ (G.time x))
    let c : Space N.profiles.count := fun j => N.profiles.coefficient j p
    let b : ℝ := N.amplitude p
    let argument : Space (N.profiles.count + 4) :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) (z 0)
    argument ∈ K.domain →
    K.transfer argument = z (G.time x) := by
  intro point τ z u v c b argument harg
  obtain ⟨Z, hZ0, hZ1, hZ⟩ :=
    germ_power_reparam_hasDerivAt N p G hp hx hroom
  have hZ0' : Z 0 = z 0 := by
    simpa [point, τ, z, u, v] using hZ0
  have hZ1' : Z 1 = z (G.time x) := by
    simpa [point, τ, z, u, v] using hZ1
  have hinit : Fin.init argument = Fin.snoc (Fin.snoc (Fin.snoc c b) u) v := by
    simpa [argument] using
      (Fin.init_snoc (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) (z 0))
  have hslope : passageSlope (Fin.init argument) = N.amplitude p := by
    rw [hinit, passageSlope_snoc]
  have hstartp : passageStart (Fin.init argument) = u := by
    rw [hinit, passageStart_snoc]
  have hfinishp : passageFinish (Fin.init argument) = v := by
    rw [hinit, passageFinish_snoc]
  have hcoeff : passageCoeff (Fin.init argument) = c := by
    rw [hinit]
    funext j
    simp [passageCoeff_snoc]
  have hZ0input : Z 0 = K.input argument := by
    rw [hZ0', hinput]
    simp [argument, Fin.snoc_last]
  have hderivK : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Z (K.field (argument, s, Z s)) s := by
    intro s hs
    have hphys := (hZ s hs).1
    have hval : K.field (argument, s, Z s) =
        N.amplitude p * (v - u) *
          Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ)) c u v s)
            (Z s) := by
      rw [hfield]
      dsimp only
      rw [hslope, hstartp, hfinishp, hcoeff]
    rw [hval]
    simpa [point, τ, z, u, v, c] using hphys
  have htransfer := scalarKernel_transfer_unique K harg hZ0input hderivK
  rw [← htransfer]
  exact hZ1'

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.germ_power_transfer_eq_hit
