import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BoundedCoefficients
import Hilbert16.CleanRoom.Tools.PromotionDerivativeTracking
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.UnboundedLineBounds
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The selected derivative center has vanishing samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

variable {Y : Endpoint source}

/-- Every derivative below the selected directional order tends
to zero at any actual tracked sequence of normalized inputs. -/
theorem NormalizedDirection.lower_jet_tracking {parent p : ℕ} {z : Fin Y.n}
    (h : Y.NormalizedDirection parent z p) {x : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ}
    (track : Tracks Y.anchors.point Y.b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain)
    (q : ℕ) (less : q < p) :
    Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (x a)) atTop (𝓝 0) := by
  obtain ⟨_,g,an,coeff,lower,_⟩ := h
  let f : Y.Expression := (PacketFormula.deriv z)^[q] (.base (Fin.last Y.d))
  have zero : ambientJet (List.replicate q z) g Y.b = 0 := by
    rw [ambientJet_replicate an]
    exact lower q less
  have lim := Y.history.derivative_power_tracking (Fin.last Y.d) z g an coeff q track inside
  rw [zero] at lim
  refine lim.congr fun a => ?_
  simp only [f,StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,PacketFormula.eval]

end Endpoint

namespace InductionCases

variable {X Z : Endpoint source}

/-- The even sum defining the projected derivative center tends to
zero. This conclusion uses the actual normalized directional jets,
including at the physical inputs of the earlier independent chart. -/
theorem projected.center_vanishes {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) :
    Tendsto (Z.samples j) atTop (𝓝 0) := by
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,z,prior,axis,read⟩ := h.center_formula_read
  let Y' := H.endpoint
  let f : PacketFormula (Y'.d+1) Y'.n Y'.m Y'.k := .base (Fin.last Y'.d)
  let x := Y'.inputAt Z prior ∘ Z.anchors.point
  have tr := prior.tracks_anchors
  have inside : ∀ᶠ a in atTop, x a ∈ Y'.field.core.realDomain :=
    Eventually.of_forall fun a => prior.inside _ (Z.anchors.admissible a)
  have samples (a : ℕ) : Z.samples j a =
      ∑ q ∈ Finset.range (p-1), (ambientJet (List.replicate q (Fin.castAdd Y'.k z))
        (Y'.slots (Fin.last Y'.d)).value (x a)) ^ (2*(l/(p-q))) := by
    change (Z.slots j).value (Z.anchors.point a) = _
    rw [read _ (Z.anchors.admissible a)]
    change (f.centerSum z p l (p-1)).eval (fun i => (Y'.slots i).value) Y'.field.scale (x a) = _
    rw [PacketFormula.eval_centerSum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [f,PacketFormula.eval_iterate_deriv,PacketFormula.eval]
  rw [funext samples]
  rw [← Finset.sum_const_zero (s := Finset.range (p-1)) (M := ℝ)]
  apply tendsto_finsetSum
  intro q hq
  have less := Finset.mem_range.mp hq
  have pos : 2*(l/(p-q)) ≠ 0 := by
    have mul := PacketFormula.degree_identity p l h.2.2.2.2.1 q less
    have hl := h.2.2.2.1
    intro zero
    rw [zero,zero_mul] at mul
    omega
  simpa only [zero_pow pos] using
    (axis.2.2.1.lower_jet_tracking tr inside q (by omega)).pow (2*(l/(p-q)))

end InductionCases

#print axioms Endpoint.NormalizedDirection.lower_jet_tracking
#print axioms InductionCases.projected.center_vanishes

end Hilbert16.CleanRoom
