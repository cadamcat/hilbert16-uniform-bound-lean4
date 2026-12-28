import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The normalized direction kept by a retained comparison

A comparison which keeps the signed arrays of the last stored slot, and sends
the last slot to the last slot, keeps the normalized directional germ: the
zero-exponent coefficient is pulled back through the retained ordinary
coordinates, and its directional derivatives along the retained direction
keep their orders. With the normalization step of the later chart, the
later chart has the normalized direction along the retained direction.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:691–705,710–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology ContDiff

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized directional germ keeps its vanishing lower jets and its
nonzero top directional derivative along the retained direction. -/
theorem normalized_germ_of_arrays {parent r : ℕ} {z : Fin E.n}
    (direction : E.NormalizedDirection parent z r) (retained : p.arrays (Fin.last E.d))
    (last : (p.slot (Fin.last E.d)).val = D.d) :
    ∃ (g : Space D.n → ℝ) (hg : AnalyticAt ℝ g D.b),
      (∀ sign, ((D.slots (Fin.last D.d)).core.tree.array sign).coeff 0 = realCoefficientGerm g hg) ∧
      (∀ j < r, iteratedFDeriv ℝ j g D.b (fun _ => Pi.single (p.ordinary z) 1) = 0) ∧
      iteratedFDeriv ℝ r g D.b (fun _ => Pi.single (p.ordinary z) 1) ≠ 0 := by
  classical
  obtain ⟨_, f, hf, coefficients, lower, top⟩ := direction
  let L : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
  have center : L D.b = E.b := funext p.base
  let g := f ∘ L
  have hg : AnalyticAt ℝ g D.b := hf.comp_of_eq (L.analyticAt _) center
  have single : L (Pi.single (p.ordinary z) 1) = Pi.single z 1 := by
    funext j
    simp [L, Pi.single_apply, p.ordinary.injective.eq_iff]
  have jets (j : ℕ) (hj : j ≤ r) :
      iteratedFDeriv ℝ j g D.b (fun _ => Pi.single (p.ordinary z) 1) =
        iteratedFDeriv ℝ j f E.b (fun _ => Pi.single z 1) := by
    obtain ⟨S, hS, analytic⟩ := hf.exists_mem_nhds_analyticOnNhd
    obtain ⟨U, hUS, hU, hbase⟩ := mem_nhds_iff.mp hS
    have domain : L D.b ∈ U := center.symm ▸ hbase
    have smooth : ContDiffOn ℝ r f U := fun a ha => (analytic a (hUS ha)).contDiffAt.contDiffWithinAt
    have openPre := hU.preimage L.continuous
    have compare := L.iteratedFDerivWithin_comp_right smooth hU.uniqueDiffOn openPre.uniqueDiffOn domain
      (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_of_isOpen j openPre domain, iteratedFDerivWithin_of_isOpen j hU domain] at compare
    unfold g
    rw [compare]
    change iteratedFDeriv ℝ j f (L D.b) (fun _ => L (Pi.single (p.ordinary z) 1)) = _
    rw [center, single]
  refine ⟨g, hg, ?_, fun j lt => (jets j lt.le).trans (lower j lt), (jets r le_rfl).trans_ne top⟩
  intro sign
  have lastEq : p.slot (Fin.last E.d) = Fin.last D.d := Fin.ext last
  have zero : extendScaleCoefficient p.node (0 : Space E.m) = 0 := by
    funext j
    simp [extendScaleCoefficient]
  have eq := retained.1 sign 0
  simp only [zero, exponentOfCoordinates_zero, lastEq, coefficients sign] at eq
  apply Subtype.ext
  refine eq.trans ?_
  apply Germ.coe_eq.mpr
  have rep : Quotient.out (((fun t => (f t : ℂ)) : Space E.n → ℂ) : Germ (𝓝 E.b) ℂ) =ᶠ[𝓝 E.b]
      fun t => (f t : ℂ) :=
    Germ.coe_eq.mp (Quotient.out_eq _)
  have tend : Tendsto L (𝓝 D.b) (𝓝 E.b) := center ▸ L.continuous.continuousAt
  exact rep.comp_tendsto tend

/-- A later chart obtained by the normalization step, compared with a
normalized chart by a comparison which keeps the arrays of the last slot and
sends the last slot to the last slot, has the normalized direction along the
retained direction. -/
theorem normalizedDirection_of_arrays {parent r : ℕ} {z : Fin E.n}
    (direction : E.NormalizedDirection parent z r) (retained : p.arrays (Fin.last E.d))
    (last : (p.slot (Fin.last E.d)).val = D.d)
    (head : Reached source fun X =>
      X.Earlier D ∧ D.d = X.d + 1 ∧
      ∃ (i : Fin (X.d + 1)) (h : ¬ (X.slots i).core.tree.array.IsZero)
        (c : Space X.n) (L : Space X.n ≃L[ℝ] Space X.n),
        i.val = parent ∧
        D.instructions = X.instructions ++ [.absorb (X.division i h), .affine X.b c L]) :
    D.NormalizedDirection parent (p.ordinary z) r :=
  ⟨head, p.normalized_germ_of_arrays direction retained last⟩

#print axioms normalized_germ_of_arrays
#print axioms normalizedDirection_of_arrays

end Hilbert16.CleanRoom.Retention
