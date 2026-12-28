import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L3CoverData
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3LayerFit
import Hilbert16.TerminalAnnuli.L3LayerRoom
import Hilbert16.TerminalAnnuli.L3LayerRoom2
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
/-!
# One-rate rooms of small-slope cells at one-rate centers

At a one-rate center of a straightening cell, the layer datum inherits its
room from the straightened factor, and a library room below prescribed caps
carries the one-rate library. Index and weight data stay variables; room
radii conditions are hypotheses discharged at cover assembly from
compactness.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {nL nR k r : ℕ} {S0 : Finset (Fin r)}

set_option maxHeartbeats 1000000 in
/-- Layer datum and library room at a one-rate center. -/
theorem l3_o_cell_rooms (T : L3Setup k r S0)
    (I : LogLayerIdx nL nR S0.card r)
    (hβI : ∀ j, ((I.β j : ℚ) : ℝ) = T.β j) (hκ : |(I.κ : ℝ)| ≤ 1)
    (hτs : ∀ s, I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (wL : Fin nL → ℕ) (wL_pos : ∀ i, 0 < wL i)
    (wR : Fin nR → ℕ) (wR_pos : ∀ i, 0 < wR i)
    (Da : ℕ) (Da_pos : 0 < Da)
    (o0r : Space k) (ho0r : ‖complexify o0r - T.o0‖ ≤ T.δ / 4)
    (pc Wc : ℝ) (esc : Space S0.card)
    (Amax : ℝ) (hA : 0 < Amax) (sR : ℝ) (hsR : 0 < sR)
    (slack : ℝ) (hslack : 0 < slack)
    (ρη : ℝ) (hρη0 : 0 < ρη) (hρη : ρη ≤ T.δ / 4)
    (hAmax : |pc| + ρη ≤ Amax)
    (ρX : ℝ) (hρX0 : 0 < ρX)
    (hfast : ρX * Real.exp (T.layerExp Wc ρη slack sR) ≤ T.rF)
    (hslow : ∀ s, (|esc s| + ρη) * Real.exp (max 0 ((I.β (I.τ (.inr (.inr s))) : ℝ) *
      (I.κ : ℝ) * Wc) + T.slowSpread Wc ρη slack sR) < T.r0)
    (hbase : ∀ w, (T.layerData2 I hβI hκ hτs wL wL_pos wR wR_pos Da Da_pos o0r ho0r
      pc Wc esc Amax hA sR hsR slack hslack ρη hρη0 hρη hAmax ρX hρX0 hfast
      hslow).spec.base.field.realValue w = 0)
    (θ a i p : ℝ) (hθ : 0 < θ) (ha : 0 < a) (hi : 0 < i)
    (hiR : i < (T.layerData2 I hβI hκ hτs wL wL_pos wR wR_pos Da Da_pos o0r ho0r
      pc Wc esc Amax hA sR hsR slack hslack ρη hρη0 hρη hAmax ρX hρX0 hfast
      hslow).spec.base.stateRadius)
    (hp : 0 < p)
    (hpR : p < (T.layerData2 I hβI hκ hτs wL wL_pos wR wR_pos Da Da_pos o0r ho0r
      pc Wc esc Amax hA sR hsR slack hslack ρη hρη0 hρη hAmax ρX hρX0 hfast
      hslow).spec.base.parameterRadius) :
    ∃ (M : LayerRoom (T.layerData2 I hβI hκ hτs wL wL_pos wR wR_pos Da Da_pos o0r
        ho0r pc Wc esc Amax hA sR hsR slack hslack ρη hρη0 hρη hAmax ρX hρX0 hfast
        hslow).spec)
      (hpos : 0 < M.thr)
      (lib : RetestablePrimitiveLibrary
        (.layer (T.layerData2 I hβI hκ hτs wL wL_pos wR wR_pos Da Da_pos o0r ho0r
          pc Wc esc Amax hA sR hsR slack hslack ρη hρη0 hρη hAmax ρX hρX0 hfast
          hslow).spec (M.certificate hpos))),
      θ ≤ M.thr ∧ M.amp ≤ a ∧ M.inRad ≤ i ∧ M.pSlack ≤ p := by
  obtain ⟨M, hpos, lib, hθM, hampM, hinM, hpsM⟩ := layer_lib_room_exists
    (T.layerData2 I hβI hκ hτs wL wL_pos wR wR_pos Da Da_pos o0r ho0r pc Wc esc Amax
      hA sR hsR slack hslack ρη hρη0 hρη hAmax ρX hρX0 hfast hslow).spec
    hbase θ a i p hθ ha hi hiR hp hpR
  exact ⟨M, hpos, lib, hθM, hampM, hinM, hpsM⟩

#print axioms l3_o_cell_rooms

end Hilbert16.TerminalAnnuli
