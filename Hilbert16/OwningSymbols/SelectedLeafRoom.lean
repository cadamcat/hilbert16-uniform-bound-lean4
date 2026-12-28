import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.Retest.FormalArray
/-!
# Leaf-room cuts at selected labels

A composite tail needs ordinary coefficient bounds at the labels of its concrete
factor requests. Its nested demands may contain other labels, belonging to their
own constructions. Select the labels used by the outer construction while keeping
every item and control of its full demand.
Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:157–158,280–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Cut the room of `R` at the selected labels, retaining all items of `R`.
Source: 03-separation.tex:91–112; 04-calculus.tex:157–158,280–313. -/
def leafRoomRequestSelected (Vs : List (PacketAtlas Tag F n b))
    (labels : Finset (Bool × PacketLabel m)) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  R.withRoom (leafRoomRequestAll Vs { R with labels := labels }).ordinary

/-- Selecting the cut labels still refines the full demand. -/
theorem leafRoomRequestSelected_refines (Vs : List (PacketAtlas Tag F n b))
    (labels : Finset (Bool × PacketLabel m)) (R : PacketRequest m n k b) :
    R.Refines (leafRoomRequestSelected Vs labels R) := by
  rcases leafRoomRequestAll_refines Vs { R with labels := labels } with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hsm, hlg, _⟩
  exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl,
    fun _ => le_rfl, fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl,
    hsm, hlg, fun _ h => h⟩

/-- The selected cut retains the guarded uses of the full demand. -/
theorem leafRoomRequestSelected_guarded (Vs : List (PacketAtlas Tag F n b))
    (labels : Finset (Bool × PacketLabel m)) {R : PacketRequest m n k b}
    (h : TailUsesGuarded R) : TailUsesGuarded (leafRoomRequestSelected Vs labels R) := h

/-- The selected cut changes no demand control. -/
theorem leafRoomRequestSelected_loose (Vs : List (PacketAtlas Tag F n b))
    (labels : Finset (Bool × PacketLabel m)) (R : PacketRequest m n k b) :
    RequestControlsLoose (leafRoomRequestSelected Vs labels R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

/-- Raising the side weight does not change a cut at fixed labels. -/
theorem leafRoomRequestSelected_raiseSideWeight (Vs : List (PacketAtlas Tag F n b))
    (labels : Finset (Bool × PacketLabel m)) (R : PacketRequest m n k b) (W : ℝ) :
    leafRoomRequestSelected Vs labels (R.raiseSideWeight W) =
      (leafRoomRequestSelected Vs labels R).raiseSideWeight W := by
  have ho :
      (leafRoomRequestAll Vs { R.raiseSideWeight W with labels := labels }).ordinary =
        (leafRoomRequestAll Vs { R with labels := labels }).ordinary := by
    change (leafRoomRequestAll Vs (({ R with labels := labels }).raiseSideWeight W)).ordinary = _
    rw [leafRoomRequestAll_raiseSideWeight]
    rfl
  exact congrArg (fun O => (R.raiseSideWeight W).withRoom O) ho

/-- Refining the full demand and enlarging its selected label set shrinks the cut. -/
theorem leafRoomRequestSelected_mono (Vs : List (PacketAtlas Tag F n b))
    {labels labels' : Finset (Bool × PacketLabel m)}
    {L R : PacketRequest m n k b} (hlabels : labels ⊆ labels') (h : L.Refines R) :
    (leafRoomRequestSelected Vs labels L).Refines (leafRoomRequestSelected Vs labels' R) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  have hinput : ({ L with labels := labels }).Refines { R with labels := labels' } :=
    ⟨hlabels, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  rcases leafRoomRequestAll_mono Vs hinput with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hsm, hlg, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsm, hlg, h14⟩

/-- A growth extension remains a growth extension after the selected cut. -/
theorem leafRoomRequestSelected_growthExtension (Vs : List (PacketAtlas Tag F n b))
    {labels labels' : Finset (Bool × PacketLabel m)}
    {L R : PacketRequest m n k b} (hlabels : labels ⊆ labels') (h : L.GrowthExtension R) :
    (leafRoomRequestSelected Vs labels L).GrowthExtension
      (leafRoomRequestSelected Vs labels' R) := by
  exact ⟨leafRoomRequestSelected_mono Vs hlabels h.refines, h.retainedJoins, h.derivatives,
    h.maximumJoinEpsilon, h.normalizations, h.jetOrder, h.taylorOrder, h.backstep,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩

/-- Each selected terminal label has the same compact coefficient-domain witness as
in the full leaf-room cut. Source: 04-calculus.tex:157–158,280–313. -/
theorem leafRoomRequestSelected_terminal {Vs : List (PacketAtlas Tag F n b)}
    {V : PacketAtlas Tag F n b} (hV : V ∈ Vs)
    (labels : Finset (Bool × PacketLabel m)) (R : PacketRequest m n k b)
    (sign : Bool) (ν : Space m) (hmem : (sign, PacketLabel.leaf m ν) ∈ labels) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (leafRoomRequestSelected Vs labels R).ordinary.larger ⊆
        Metric.ball (germPoint b) (2 * ρ) ∧
      Metric.closedBall (germPoint b) (3 * ρ) ⊆ (V.coefficient sign ν).domain :=
  leafRoomRequestAll_terminal hV { R with labels := labels } sign ν hmem

end Hilbert16.OwningSymbols
