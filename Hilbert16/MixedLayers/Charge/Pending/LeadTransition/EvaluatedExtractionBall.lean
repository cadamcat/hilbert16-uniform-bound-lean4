import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ChartRoomCut
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RetainedExtractionBall
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Uniform extraction balls for evaluated leading fringes -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A chart evaluation supplies uniform extraction balls on every leading fringe without an
additional room hypothesis: a chart-room cut keeps the complete fringe and the independent input. -/
theorem evaluated_retained_extraction_ball (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (X.plan array R').working,
          PacketEvaluation ((X.jet array).toCore X.nodes_pos) T →
          T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ∀ sign z, z ∈ (T.geometry.room sign (mixedLeadNode A)).fringe → H.Ready T.path z.re →
            ∀ W : ℝ, 1 ≤ W →
              (∀ l, mixedLeadNode A ≤ l → ‖flagScales X.extension (T.input z) l‖ ≤ W) →
              ∀ x ∈ Metric.ball (T.input z) (ε₀ / (C₀ * W) ^ (m + 1)),
                complexOrdinaryPart x ∈ X.boxRoom ∧
                (∀ c ∈ ((X.plan array R').truncation t ht).terms,
                  ∀ hν : 0 ≤ c / mixedLeadCoeff A, ∀ j : ℕ,
                    x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain j) ∧
                (∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet →
                  ν < (max 0 t.budget + 1) / mixedLeadCoeff A → ∀ j : ℕ,
                    x ∈ (X.pres ν hν).extractDomain j) := by
  obtain ⟨C₀, ε₀, hC₀, hε₀, hε₁, H, hHc, hH⟩ :=
    retained_extraction_ball X array R' t ht hj hpre M (max p 6) ε
  refine ⟨C₀, ε₀, hC₀, hε₀, hε₁, H, hHc, ?_⟩
  intro T Ev hM hb hp hε sign z hz hReady W hW hscales x hx
  obtain ⟨U, hpath, hinput, hconst, herr, hpoly, hbuf, hfringe, _, hrooms⟩ :=
    chart_room_cut X array T Ev
  have hM' : U.geometry.constant ≤ M := by simpa only [hconst] using hM
  have hb' : U.geometry.bufferPower ≤ max p 6 := by
    rw [hbuf]
    exact max_le_max hb le_rfl
  have hp' : U.geometry.polylogPower ≤ max p 6 := by
    rw [hpoly]
    exact hp.trans (le_max_left _ _)
  have hε' : ∀ u, U.geometry.error.value u ≤ ε.value u := by
    simpa only [herr] using hε
  have hz' : z ∈ (U.geometry.room sign (mixedLeadNode A)).domain := by
    have hfr : z ∈ (U.geometry.room sign (mixedLeadNode A)).fringe := by
      rw [hfringe]
      exact hz
    exact hfr.1
  have hReady' : H.Ready U.path z.re := by simpa only [hpath] using hReady
  have hscales' : ∀ l, mixedLeadNode A ≤ l → ‖flagScales X.extension (U.input z) l‖ ≤ W := by
    simpa only [hinput] using hscales
  have hx' : x ∈ Metric.ball (U.input z) (ε₀ / (C₀ * W) ^ (m + 1)) := by
    simpa only [hinput] using hx
  exact hH U hrooms hM' hb' hp' hε' sign z hz' hReady' W hW hscales' x hx'

end Hilbert16.MixedLayers.ChargeLeadTransition
