import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionDerivativeTracking
import Hilbert16.CleanRoom.Tools.UnboundedLineBounds
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common top directional derivative at tracked physical hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y : Endpoint source}

/-- Any two admitted tracking sequences of the normalized chart
read the same top directional derivative limit, since the
coefficient at zero is the same real ordinary germ. -/
theorem NormalizedDirection.top_jet_same_limit {parent p : ℕ} {z : Fin Y.n}
    (h : Y.NormalizedDirection parent z p)
    {x y : ℕ → Space (Y.n+Y.k)} {s t : ℕ → ℕ}
    (trackX : Tracks Y.anchors.point Y.b x s)
    (insideX : ∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain)
    (trackY : Tracks Y.anchors.point Y.b y t)
    (insideY : ∀ᶠ a in atTop, y a ∈ Y.field.core.realDomain)
    {g : ℝ} (limit : Tendsto (fun a =>
      ambientJet (List.replicate p (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (x a)) atTop (𝓝 g)) :
    Tendsto (fun a =>
      ambientJet (List.replicate p (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (y a)) atTop (𝓝 g) := by
  obtain ⟨_,f,an,coeff,_,_⟩ := h
  let expr : Y.Expression := (PacketFormula.deriv z)^[p] (.base (Fin.last Y.d))
  let c := ambientJet (List.replicate p z) f Y.b
  have common {a : ℕ → Space (Y.n+Y.k)} {u : ℕ → ℕ} (track : Tracks Y.anchors.point Y.b a u)
      (inside : ∀ᶠ j in atTop, a j ∈ Y.field.core.realDomain) :
      Tendsto (fun j => ambientJet (List.replicate p (Fin.castAdd Y.k z))
        (Y.slots (Fin.last Y.d)).value (a j)) atTop (𝓝 c) := by
    have read := Y.history.derivative_power_tracking (Fin.last Y.d) z f an coeff p track inside
    refine read.congr fun j => ?_
    simp only [expr,StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,PacketFormula.eval]
  have eq := tendsto_nhds_unique (common trackX insideX) limit
  rw [← eq]
  exact common trackY insideY

#print axioms NormalizedDirection.top_jet_same_limit

end Hilbert16.CleanRoom.Endpoint
