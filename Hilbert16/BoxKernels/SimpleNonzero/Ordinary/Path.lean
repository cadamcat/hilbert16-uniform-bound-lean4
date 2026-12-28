import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.LetterDef
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Room
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Path
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.Challenge
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ScalarKernelUniqueness
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableKernel
/-!
# Ordinary passages along actual paths of a root branch

Every ordinary room of an explicit stable spec, oriented in the damped
direction, transfers the actual linear state of the input end of an admitted
bounded-ratio passage to the actual linear state of the output end: in the
normalized clock the actual state solves the same stable vector field.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The passage flow of an ordinary room transfers actual linear states. -/
theorem nz_ord_transfer (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) {σ : ℝ}
    {rev : Bool} {C : StCenter Fm hlam} (M : OrdRoom Fm hlam rev C)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    {tq tp t₁ t₂ : ℝ} (hq : tq ∈ Icc start finish) (hp : tp ∈ Icc start finish)
    (hdir : (σ = -1 ∧ rev = false ∧ t₁ = tq ∧ t₂ = tp) ∨ (σ = 1 ∧ rev = true ∧ t₁ = tp ∧ t₂ = tq))
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (hsig : Fm.sigAt V curve tq = σ)
    (hSpos : 0 < Fm.outerAt V curve tq tp - Fm.actionAt V curve tq)
    (hx : Fm.stPointAt V curve tq tp t₁ ∈ M.domain) :
    M.sol (Fm.stPointAt V curve tq tp t₁) 1 = Fm.vAt V curve t₂ := by
  have hXe := Fm.stPointAt_eq V curve tq tp t₁
  have hx' := hx
  rw [hXe] at hx'
  obtain ⟨-, hδ, hηc⟩ := M.mem_nz hx'
  obtain ⟨W, hW0, hW1, hW⟩ := nz_stable_ode Fm hlam C V hV curve start finish hγ hsupp hq hp
    hdir hlt hsig hδ hSpos (by linarith [stParamR_pos Fm hlam])
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp M.domain_open _ hx
  set K := M.flow.kernelOnBall (stableKernel (nzStableSpec Fm hlam rev C)).role
    (Fm.stPointAt V curve tq tp t₁) (ρ / 2) (by linarith)
    ((closedBall_subset_ball (by linarith)).trans hball) with hK
  have hmem : Fm.stPointAt V curve tq tp t₁ ∈ K.domain := mem_ball_self (by linarith)
  have hstart : W 0 = K.input (Fm.stPointAt V curve tq tp t₁) := by
    show W 0 = Fm.stPointAt V curve tq tp t₁ (Fin.last _)
    rw [hW0, hXe]; exact (stPoint_init _ _ _).2.1.symm
  have htr := scalar_kernel_transfer_eq K _ hmem W (fun u hu => (hW u hu).1)
    (fun u hu => (hW u hu).2) hstart
  rw [← hW1, ← htr]
  rfl

end Hilbert16.BoxKernels
