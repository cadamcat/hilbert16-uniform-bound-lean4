import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.CenterRoot
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TaylorScaling
import Hilbert16.CleanRoom.VisibleExit
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The promoted transverse coordinate at an actual center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (Y : Endpoint source) (i : Fin (Y.d+1))

/-- The two cases of promoting a nonzero transverse coordinate
give the same limiting top term. The center may be visible on a
smaller scale or negligible at the promoted scale. In both cases
the bound is on the actual stored even sum of lower derivatives.
Source: `05-elimination.tex:733–743,750–759,818–868`. -/
theorem promoted_limit (j : Fin Y.n) {p l : ℕ} (hp : 1 < p)
    (multiple : ∀ a, 1 ≤ a → a ≤ p → a ∣ l) (positive : 0 < l)
    (x : ℕ → Space (Y.n+Y.k)) (h s ρ : ℕ → ℝ) {g u K B : ℝ}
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
        (coordinateLine (Fin.castAdd Y.k j) (x a) 1 (h a)) / ρ a) atTop (𝓝 u))
    (nonzero : g ≠ 0)
    (top : Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd Y.k j))
      (Y.slots i).value (x a)) atTop (𝓝 g))
    (sign : u ≠ 0) (pos : ∀ a, 0 < ρ a) (scale : ∀ a, 0 ≤ s a)
    (ratio : Tendsto (fun a => s a / ρ a) atTop (𝓝 0)) (constant : 1 ≤ B)
    (center : ∀ᶠ a in atTop,
      Y.history.value ((PacketFormula.base i).centerSum j p l (p-1)) (x a) ≤
        B * s a ^ (2*l)) :
    let value := fun a => (Y.slots i).value
      (coordinateLine (Fin.castAdd Y.k j) (x a) 1 (h a))
    Tendsto (fun a => value a / ρ a ^ p) atTop
      (𝓝 (g * (g⁻¹ * u) ^ p / (p.factorial : ℝ))) ∧
    ∀ᶠ a in atTop, value a ≠ 0 := by
  intro value
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k := .base i
  have lower (q : ℕ) (hq : q < p-1) : Tendsto (fun a => ambientJet
      (List.replicate q (Fin.castAdd Y.k j)) (Y.slots i).value (x a) / ρ a ^ (p-q))
      atTop (𝓝 0) := by
    refine VisibleCenter.smaller_scale (K := B) (by omega) pos ?_ ratio
    filter_upwards [center] with a ha
    exact f.derivative_le_of_center j (inputs := fun v => (Y.slots v).value) (scales := Y.field.scale)
      multiple positive q hq (x a) (scale a) constant ha
  have limit := VisibleCenter.line_limit (Y.slots i).value (Fin.castAdd Y.k j) hp x h ρ
    (γ := fun _ => 0) (Y.slots i).core.realDomain (Y.slots i).core.realDomain_open
    (Y.slots i).analytic segment bound gap small input nonzero top lower
  simp only [VisibleCenter.eval_polynomial,zero_mul,zero_div,Finset.sum_const_zero,zero_add] at limit
  have ne : g * (g⁻¹ * u) ^ p / (p.factorial : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero nonzero
      (pow_ne_zero _ (mul_ne_zero (inv_ne_zero nonzero) sign)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine ⟨limit,?_⟩
  have ev : ∀ᶠ a in atTop, value a / ρ a ^ p ≠ 0 := limit.eventually_ne ne
  exact ev.mono fun a ha hzero => ha (by rw [hzero,zero_div])

#print axioms promoted_limit

end Hilbert16.CleanRoom.Endpoint
