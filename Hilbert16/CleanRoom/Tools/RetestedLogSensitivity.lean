import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
/-! # The retained logarithmic sensitivities

The direct and feedback partials of a width are read at the same
retained inputs and on the same cofinal sequence. Source:
`04-calculus.tex:1121–1133`, `05-elimination.tex:100–175,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention.SameStage

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}

/-- The actual width and its retained directional derivatives
agree on the matched cofinal anchors. -/
theorem width_partials (same : p.SameStage s) (w : StageWidth E) :
    ∀ᶠ a in atTop,
      (p.raiseWidth w).current D (D.anchors.point a) = w.current E (E.anchors.point (s a)) ∧
      ∀ i : Fin (E.n + E.k),
        fderiv ℝ (Real.log ∘ (p.raiseWidth w).current D) (D.anchors.point a) (Pi.single (p.position i) 1) =
          fderiv ℝ (Real.log ∘ w.current E) (E.anchors.point (s a)) (Pi.single i 1) := by
  filter_upwards [same.values w.formula,same.2.1] with a values anchor
  have germ : (p.raiseWidth w).current D =ᶠ[𝓝 (D.anchors.point a)] w.current E ∘ p.project := by
    change ∀ᶠ y in 𝓝 (D.anchors.point a),
      D.history.value (p.raiseWidth w).formula y = E.history.value w.formula (p.project y)
    rw [← Retention.raise_width_formula]
    exact values
  have logGerm : (Real.log ∘ (p.raiseWidth w).current D) =ᶠ[𝓝 (D.anchors.point a)]
      (Real.log ∘ w.current E) ∘ p.project :=
    germ.mono fun _ eq => congrArg Real.log eq
  refine ⟨germ.self_of_nhds.trans (congrArg (w.current E) anchor),fun i => ?_⟩
  exact (p.derivative logGerm i).trans (congrArg (fun x =>
    fderiv ℝ (Real.log ∘ w.current E) x (Pi.single i 1)) anchor)

/-- Under a passive retest the direct and feedback tests retain
their limits and bounds at the original physical observations. -/
theorem raise_width_sensitivity (same : p.SameStage s) (w : StageWidth E)
    {ξ z : Fin (E.n + E.k)} {margin : ℝ} (test : LogSensitivity E w ξ z margin) :
    LogSensitivity D (p.raiseWidth w) (p.position ξ) (p.position z) margin := by
  obtain ⟨lim,K,hK,N,bound⟩ := test
  refine ⟨?_,K,hK,N,?_⟩
  · apply (lim.comp same.1.tendsto_atTop).congr'
    filter_upwards [same.width_partials w] with a ⟨width,part⟩
    change w.current E (E.anchors.point (s a)) *
      fderiv ℝ (Real.log ∘ w.current E) (E.anchors.point (s a)) (Pi.single z 1) =
        (p.raiseWidth w).current D (D.anchors.point a) *
          fderiv ℝ (Real.log ∘ (p.raiseWidth w).current D) (D.anchors.point a) (Pi.single (p.position z) 1)
    rw [width,part z]
  · filter_upwards [same.width_partials w,same.1.tendsto_atTop.eventually bound] with a ⟨width,part⟩ old
    change margin ≤ |fderiv ℝ (Real.log ∘ (p.raiseWidth w).current D) (D.anchors.point a) (Pi.single (p.position ξ) 1)| ∧
      |fderiv ℝ (Real.log ∘ (p.raiseWidth w).current D) (D.anchors.point a) (Pi.single (p.position ξ) 1)| ≤
        K * (1 + |Real.log ((p.raiseWidth w).current D (D.anchors.point a))|)^N
    rw [width,part ξ]
    exact old

#print axioms width_partials
#print axioms raise_width_sensitivity

end Hilbert16.CleanRoom.Retention.SameStage
