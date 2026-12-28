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
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FiniteExtractionBall
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RetainedCharge
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Extraction balls for the retained leading children -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Restricting a presentation to an ordinary ball only narrows its extraction domains. -/
theorem raw_extractDomain_subset (X : MixedChargeChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) : (X.rawPres ν hν).extractDomain j ⊆ (X.pres ν hν).extractDomain j := by
  intro x hx
  exact ⟨hx.1.1, hx.2.1⟩

/-- One uniform ball supplies both the retained child domains and every low-charge domain used
by the expansion. -/
theorem retained_extraction_ball (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (X.plan array R').working,
          ChartTestRooms X.extension T → T.geometry.constant ≤ M →
          T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ∀ sign z, z ∈ (T.geometry.room sign (mixedLeadNode A)).domain → H.Ready T.path z.re →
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
  classical
  let terms := ((X.plan array R').truncation t ht).terms
  let charges := terms.image (fun c => c / mixedLeadCoeff A)
  have hlabs : ∀ ν ∈ charges, ∃ lab : Bool × PacketLabel m,
      (X.plan array R').working.RequestedMainLabel lab.1 lab.2 ∧
      mixedLeadCharge A lab.2.2 = ν := by
    intro ν hν
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hν
    exact retained_charge_label X array R' t ht hj hpre c hc
  obtain ⟨C₀, ε₀, hC₀, hε₀, hε₁, H, hHc, hH⟩ :=
    finite_extraction_ball X array R' charges hlabs M p ε
  refine ⟨C₀, ε₀, hC₀, hε₀, hε₁, H, hHc, ?_⟩
  intro T hT hM hb hp hε sign z hz hReady W hW hscales x hx
  obtain ⟨hbox, hdom⟩ := hH T hT hM hb hp hε sign z hz hReady W hW hscales x hx
  have hchild : ∀ c ∈ terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A, ∀ j : ℕ,
      x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain j := by
    intro c hc hν j
    exact raw_extractDomain_subset X _ hν j
      (hdom _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩) hν j)
  refine ⟨hbox, hchild, ?_⟩
  intro ν hν hmem hlt j
  have hc := charge_retained X array R' t ht hj hpre ν hν hmem hlt
  have heq : ν * mixedLeadCoeff A / mixedLeadCoeff A = ν :=
    mul_div_cancel_right₀ ν (mixedLeadCoeff_pos A).ne'
  have hνmem : ν ∈ charges := Finset.mem_image.mpr ⟨ν * mixedLeadCoeff A, hc, heq⟩
  exact raw_extractDomain_subset X ν hν j (hdom ν hνmem hν j)

end Hilbert16.MixedLayers.ChargeLeadTransition
