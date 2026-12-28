import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeTerminalFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalPieceData
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRequest
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.Separation.RateDefects
/-!
# Actual terminal successor pieces with common source data

One certified successor supplies every regular used-band piece, one source
threshold, and common source counts, precisions and prefactors.
Source: 03-separation.tex:174–205,1118–1166,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint Set
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original common control supplies the raw and zeroth-word data at
the same terminal successor, before the family members and source points vary.
The terminal level is new. Source: `03-separation.tex:132–147,1107–1115,1226–1238`. -/
theorem probe_native_terminal_pieces (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S) (p : Fin m) (a : ℝ)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    {G : CoupledFamily S.family S.evaluation p ell} (Q : CoupledQuantitativeControl G)
    (items : ∀ U ∈ firstLeafItemDomains C ell, closure R.ordinary.larger ⊆ U)
    (announced : probeAnnouncedLabels C ell ⊆ R.labels)
    (offset : ℝ) (anchor : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∃ (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R'),
      0 ≤ shift ∧ (probeTerminalRequest C ell R p a).Refines R' ∧
      LaterRequestExtension R R' ∧ OrdinaryRoomFits C R R' ∧
      R'.retainedJoins = R.retainedJoins ∧ 2 ≤ R'.collarWindowConstant ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (probeTerminalRequest C ell R p a) D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      (∀ U ∈ firstLeafItemDomains C ell, closure R'.ordinary.larger ⊆ U) ∧
      ∃ piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
          (coupledFormula sign j p ell)
          (((S'.family.test q).geometry.room sign j).domain ∩
            (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩),
        (∀ q sign j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
          (((S'.family.test q).geometry.room sign j).domain ∩
            (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) ∧
        (∀ q sign (hroot : C.firstBand ≤ p), AnalyticOnNhd ℂ
          ((piece q sign C.firstBand hroot).jet [])
          (((S'.family.test q).geometry.room sign C.firstBand).domain ∩
            (S'.evaluation q).domain sign
              ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)) ∧
        ∃ H₀ : RateThreshold m, Hilbert16.PackageProofs.TerminalIsolation.familyGate S'.family H₀ ∧
          Hilbert16.PackageProofs.TerminalIsolation.ThresholdAbove S'.family H₀ S'.bounds.threshold ∧
          ∃ K : ℝ, 0 < K ∧ ∀ H : RateThreshold m,
            Hilbert16.PackageProofs.TerminalIsolation.ThresholdAbove S'.family H H₀ →
            ∀ q sign (j : Fin m) (hj : j ≤ p),
              ∃ (count : ℕ) (source : Fin count → PacketSource (S'.evaluation q) sign j H),
                count ≤ S'.bounds.sourceCount + m * m * S'.bounds.sourceCount ∧
                (∀ l, Function.support (source l).value ⊆
                  ((S'.family.test q).geometry.room sign j).domain) ∧
                (∀ z ∈ (S'.family.test q).admittedRegion H sign j .band,
                  z ∈ (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ →
                  Hilbert16.Separation.pathDefect ((piece q sign j hj).jet []) z =
                    ∑ l, (source l).value z) ∧
                ∀ l, S'.bounds.sourcePrecision / 2 ≤ (source l).precision ∧
                  (source l).prefactor ≤ K ∧ S'.bounds.sourcePrecision / 2 ≤ (source l).costLower := by
  obtain ⟨R', shift, hshift, _, href, hext, hfits, hjoins, hwindow, hitems, family⟩ :=
    probe_native_terminal_successors C D ell S certified p a joins ha items announced offset anchor
  obtain ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, _⟩ :=
    family shift le_rfl
  have raw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R'.labels :=
    fun sign j hj => hext.1.1 (Q.raw_labels sign j hj)
  have zeroth : [] ∈ R'.derivatives := hext.1.2.2.1 Q.zeroth
  exact ⟨R', shift, S', hshift, href, hext, hfits, hjoins, hwindow, hexact, hfloor,
    hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems,
    probe_terminal_piece_data S' p ell raw zeroth⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
