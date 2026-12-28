import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.VisibleExit
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Multiplicity of the rescaled value at an actual zero -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (Y : Endpoint source) (i : Fin (Y.d+1))

/-- The nonzero lower coefficients and the polynomial limit come
from the same scalar and same sequence of center points. In exact
mode the limit is a root, and the same-dimension descent can use
its strictly smaller order.
Source: `05-elimination.tex:731–743,750–802`. -/
theorem smaller_at_center (j : Fin Y.n) {p l : ℕ} (hp : 1 < p)
    (multiple : ∀ a, 1 ≤ a → a ≤ p → a ∣ l) (positive : 0 < l)
    (x : ℕ → Space (Y.n+Y.k)) (h s : ℕ → ℝ) {g u K : ℝ} {γ : ℕ → ℝ}
    (segment : ∀ a, ∀ t ∈ uIcc (0 : ℝ) (h a),
      coordinateLine (Fin.castAdd Y.k j) (x a) 1 t ∈ (Y.slots i).core.realDomain)
    (bound : ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (h a),
      |ambientJet (List.replicate (p+1) (Fin.castAdd Y.k j)) (Y.slots i).value
        (coordinateLine (Fin.castAdd Y.k j) (x a) 1 t)| ≤ K)
    (gap : ∀ a, ambientJet (List.replicate (p-1) (Fin.castAdd Y.k j))
      (Y.slots i).value (x a) = 0)
    (small : Tendsto h atTop (𝓝 0))
    (input : Tendsto (fun a =>
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k j)) (Y.slots i).value
        (coordinateLine (Fin.castAdd Y.k j) (x a) 1 (h a)) / s a) atTop (𝓝 u))
    (nonzero : g ≠ 0)
    (top : Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd Y.k j))
      (Y.slots i).value (x a)) atTop (𝓝 g))
    (lower : ∀ q < p-1, Tendsto (fun a => ambientJet
      (List.replicate q (Fin.castAdd Y.k j)) (Y.slots i).value (x a) / s a ^ (p-q))
      atTop (𝓝 (γ q)))
    {c : ℂ} (nz : c ≠ 0)
    (unit : Tendsto (fun a =>
      ((Y.history.value ((PacketFormula.base i).centerSum j p l (p-1)) (x a) /
        s a ^ (2*l) : ℝ) : ℂ)) atTop (𝓝 c))
    (zero : ∀ᶠ a in atTop,
      (Y.slots i).value (coordinateLine (Fin.castAdd Y.k j) (x a) 1 (h a)) = 0) :
    (VisibleCenter.polynomial p g g⁻¹ γ).IsRoot u ∧
      (VisibleCenter.polynomial p g g⁻¹ γ).rootMultiplicity u < p := by
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k := .base i
  have survives := f.surviving_coefficient j (fun a => (Y.slots a).value)
    Y.field.scale multiple positive x s γ lower nz unit
  have formula := VisibleCenter.line_limit (Y.slots i).value (Fin.castAdd Y.k j) hp x h s
    (Y.slots i).core.realDomain (Y.slots i).core.realDomain_open (Y.slots i).analytic
    segment bound gap small input nonzero top lower
  exact VisibleCenter.bounded_zero hp nonzero survives _ s formula zero

#print axioms smaller_at_center

end Hilbert16.CleanRoom.Endpoint
