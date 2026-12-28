import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Properties
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # Growth independent of ordinary rooms -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  {A : PacketTuple C s} {evalMap : ∀ i, LooseEvaluationMap C (A.core i)}
  {p : PacketPolynomial s} {D : PacketData C}
  (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)

theorem growth_sameShape (L L' : PacketRequest m n k b) (h : L.SameGrowthShape L') :
    growth (A := A) (evalMap := evalMap) (p := p) (D := D) L = growth (A := A) (evalMap := evalMap) (p := p) (D := D) L' := by
  obtain ⟨hgt, hp⟩ := (map (A := A) (evalMap := evalMap) (p := p)).growthControlInvariant L L' h
  change (map (A := A) (evalMap := evalMap) (p := p)).growthTransport L
      (D.uniform_forward_anchors.growthBound ((map (A := A) (evalMap := evalMap) (p := p)).prepare L)) =
    (map (A := A) (evalMap := evalMap) (p := p)).growthTransport L'
      (D.uniform_forward_anchors.growthBound ((map (A := A) (evalMap := evalMap) (p := p)).prepare L'))
  rw [hgt, D.uniform_forward_anchors.growthBound_sameShape _ _ hp]

theorem growthAt_withRoom {R K : PacketRequest m n k b}
    (S : SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R)
    (h : S.GrowthAt K (growth (A := A) (evalMap := evalMap) (p := p) (D := D)))
    (O : OrdinaryRoom n b) : S.GrowthAt (K.withRoom O) (growth (A := A) (evalMap := evalMap) (p := p) (D := D)) := by
  intro L hL
  let L' := L.withRoom K.ordinary
  have heq : (K.withRoom O).withRoom K.ordinary = K := by cases K; rfl
  have hLK : L'.GrowthExtension K := by
    have h₀ := growthExtension_withRoom L (K.withRoom O) K.ordinary hL
    rw [heq] at h₀
    exact h₀
  have hs : L.SameGrowthShape L' := ⟨rfl, rfl, rfl, rfl⟩
  have hgb : growth (A := A) (evalMap := evalMap) (p := p) (D := D) L = growth L' :=
    growth_sameShape L L' hs
  obtain ⟨hf, hstates⟩ := h L' hLK
  rw [hgb]
  exact ⟨PacketLabelGrowth.of_sameShape hs hf,
    fun q => PacketLabelGrowth.of_sameShape hs (hstates q)⟩

end Hilbert16.PacketCalculus.PolyForwardFamilies
