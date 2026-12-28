import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CoarseTaylor
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The negligible scalar on selected Taylor segments

The even sum on the zero of the regular derivative and the actual
transverse derivative are both smaller than every prescribed power.
The normalized field then has that property at the other end of the
same ordinary segment. Source: `05-elimination.tex:733–743,878–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.EliminationCenterPackages
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The uniform pointwise Taylor estimate gives all floor powers on
the selected segments; the ordinary segment length tends to zero. -/
theorem coarse_taylor_negligible (Y : Endpoint source) (i : Fin (Y.d+1))
    (j : Fin Y.n) {p l : ℕ} (hp : 1 < p)
    (multiple : ∀ a, 1 ≤ a → a ≤ p → a ∣ l) (positive : 0 < l)
    (δ : NumericalWidth) (x : ℕ → Space (Y.n+Y.k)) (h : ℕ → ℝ)
    {c L B : ℝ} (margin : 0 < c) (nonneg : 0 ≤ L)
    (lim : Tendsto h atTop (𝓝 0))
    (segments : ∀ᶠ a in atTop,
      (∀ t ∈ uIcc (0 : ℝ) (h a),
        coordinateLine (Fin.castAdd Y.k j) (x a) 1 t ∈ (Y.slots i).core.realDomain) ∧
      (∀ t ∈ uIcc (0 : ℝ) (h a),
        |ambientJet (List.replicate (p+1) (Fin.castAdd Y.k j)) (Y.slots i).value
          (coordinateLine (Fin.castAdd Y.k j) (x a) 1 t)| ≤ B) ∧
      (∀ t ∈ uIcc (0 : ℝ) (h a),
        |ambientJet [Fin.castAdd Y.k j] (Y.slots i).value
          (coordinateLine (Fin.castAdd Y.k j) (x a) 1 t)| ≤ L) ∧
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k j)) (Y.slots i).value (x a) = 0 ∧
      c ≤ |ambientJet (List.replicate p (Fin.castAdd Y.k j)) (Y.slots i).value (x a)|)
    (center : FloorNegligible δ (fun a => Y.history.value
      ((PacketFormula.base i).centerSum j p l (p-1)) (x a)))
    (transverse : FloorNegligible δ (fun a =>
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k j)) (Y.slots i).value
        (coordinateLine (Fin.castAdd Y.k j) (x a) 1 (h a)))) :
    FloorNegligible δ (fun a => (Y.slots i).value (coordinateLine (Fin.castAdd Y.k j) (x a) 1 (h a))) := by
  intro M
  have small : Tendsto (fun a => 2 * B * |h a|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using tendsto_const_nhds.mul lim.abs
  have slack : Tendsto (fun a => (1 + L * (2 * 1 / c)) * δ.value a) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul δ.tends_zero
  filter_upwards [segments, center ((M+1)*(2*l)), transverse (M+1),
    small.eventually (gt_mem_nhds margin), slack.eventually (gt_mem_nhds zero_lt_one)] with
    a hs hc ht hh hr
  rw [Real.norm_eq_abs] at hc ht ⊢
  exact Y.coarse_taylor i j hp multiple positive M (x a) (h a)
    (δ.positive a) (δ.small a) margin nonneg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    ((le_abs_self _).trans hc) (by rwa [one_mul]) hh.le hr.le

#print axioms coarse_taylor_negligible

end Hilbert16.CleanRoom.Endpoint
