import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Catalog
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.SwapData
import Hilbert16.TerminalAnnuli.SwapPiece
/-!
# The large-amplitude logarithmic letters

A subarc of a logarithmic annulus is a subarc of the piece with clock and
state exchanged, and on that piece its amplitude is the reciprocal one. A
large amplitude therefore becomes a small slope, and the small-slope
letters of the exchanged data, over the exchanged chart atlas, represent
every subarc with large amplitude.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Subarcs of the piece are subarcs of the exchanged piece. -/
theorem swap_subarc {ε : ℝ} (N : AnnulusData P ε) (hm : N.statePower = 1)
    (hc : N.clockPower = 0) (hε : ε ≤ 1 / 2) {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ScalarSubarc P V curve start finish) :
    ScalarSubarc (swapPiece N hm hc hε) V curve start finish :=
  ⟨h.degree, h.solution, h.ordered, h.admissible⟩

set_option maxHeartbeats 1000000 in
/-- Finitely many letters represent every subarc with large amplitude. -/
theorem l1_regime_letters (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hερ : ε < swapRadius N)
    (hη : 2 * ε ≤ l3Eta (swapFrame F))
    (Lit : L3LiteralSystems (swapAtlas (hm := hm) (hc := hc) (hε := hε2) C 1 (Or.inl rfl))
      (swapData N hm hc hε2 hερ))
    (LitNeg : L3LiteralSystems (swapAtlas (hm := hm) (hc := hc) (hε := hε2) C 1
      (Or.inl rfl)).neg (swapData N hm hc hε2 hερ)) :
    ∃ letters : List TerminalLetter, ∀ V curve start finish,
      ScalarSubarc P V curve start finish →
      |(N.amplitude (A.parameter V))⁻¹| * (3 / 2) ≤ l3SlopeBound (swapFrame F) →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  have hfit' := swapData_fits N hm hc hε2 hερ F hfit
  have hsm' := l3_small_of_frame (swapFrame F) (swapData N hm hc hε2 hερ) hfit'
    (by linarith) hη
  have h00 : ∀ j, (swapData N hm hc hε2 hερ).profiles.clockPower j = 0 →
      (swapData N hm hc hε2 hερ).profiles.statePower j ≠ 0 := fun j hj =>
    ((swapData N hm hc hε2 hερ).profiles.nonconstant j).resolve_left (fun h => h hj)
  obtain ⟨letters, hlet⟩ := l3_regime_letters
    (swapAtlas (hm := hm) (hc := hc) (hε := hε2) C 1 (Or.inl rfl))
    (swapData N hm hc hε2 hερ) (swapFrame F) hfit' h00 rfl rfl hsm'.eps_radius hsm' Lit LitNeg
  refine ⟨letters, fun V curve start finish h hA => ?_⟩
  have hxs := h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hne : (N.amplitude (A.parameter V))⁻¹ ≠ 0 := by
    have := N.amplitude_nonzero _ hxs
    rw [append_castAdd_param] at this
    exact inv_ne_zero this
  exact hlet V curve start finish (swap_subarc N hm hc hε2 h) hne hA

#print axioms l1_regime_letters

end Hilbert16.TerminalAnnuli
