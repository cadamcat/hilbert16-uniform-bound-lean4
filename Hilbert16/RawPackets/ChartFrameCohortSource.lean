import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.ChartCohortProvenance
/-! # Common-threshold sources on selected chart-frame packets

A concrete dispersal and its full response recipe are retained on the same
selected packet, with its exact core, plan, room predicate and growth data.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`;
`11-counting.tex:838–871`.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C} {V : Set (Space k)}

/-- The selected packet retains a concrete chart dispersal with identical
core, plan, family rooms, growth bound and estimate floors. The common
coverage threshold is supplied before its response restricts any rooms.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
def ChartFrameCohortSource (Q : ChartFramePacket A word E V)
    (array : PairedArray m n b) : Prop :=
  ∃ X : ChartDispersal A word array E,
    Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
    HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (X.plan R).working ι) =>
      ∀ i, ChartTestRooms E (T.test i)) ∧
    Q.growthBound = X.growthBound ∧ Q.growthJetOrder = X.growthJetOrder ∧
    Q.growthSideWeight = X.growthSideWeight ∧
    (∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s) ∧
    ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound

/-- The stronger source retains the original raw-source witness on the same
packet. Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
theorem ChartFrameCohortSource.rawSource {Q : ChartFramePacket A word E V}
    (h : ChartFrameCohortSource Q array) : ChartFrameRawSource E Q.core := by
  obtain ⟨X, hcore, _, _, _, _, _, hretag, _⟩ := h
  exact ⟨a, K, model, A, word, array, X.toFlagRawJet, X.nodes_pos, hcore.symm, hretag⟩

/-- A chart-framed array with the full concrete response source retained on
each packet selected in a smaller chart and free room.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
def ChartFramedWithCohortSource (A : PrimitiveFlagMap model C)
    (word : List (Fin a)) (array : PairedArray m n b) : Prop :=
  ∃ (E₀ : FlagChartExtension C) (V₀ : Set (Space k)), IsOpen V₀ ∧
    (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V₀) ∧
    ∀ E : FlagChartExtension C, E.Inside E₀ →
    ∀ V : Set (Space k), IsOpen V → V ⊆ V₀ →
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
      ∃ Q : ChartFramePacket A word E V,
        Q.core.tree.array = array ∧
        (∀ t, Q.core.transitionDomains t = []) ∧
        (∀ x, Q.core.labelDomains x = []) ∧
        (∀ u, Q.core.useDomains u = []) ∧ ChartFrameCohortSource Q array

/-- Forgetting the response capability preserves all original raw-source
outputs at the same selected packets.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem ChartFramedWithCohortSource.rawSource
    (h : ChartFramedWithCohortSource A word array) : ChartFramedWithRawSource A word array := by
  obtain ⟨E₀, V₀, hopen, href, h⟩ := h
  refine ⟨E₀, V₀, hopen, href, fun E hE V hopen hV href => ?_⟩
  obtain ⟨Q, harray, htransitions, hlabels, huses, hsource⟩ := h E hE V hopen hV href
  exact ⟨Q, harray, htransitions, hlabels, huses, hsource.rawSource⟩

end Hilbert16.RawPackets

namespace Hilbert16.OneRateLayers.ChartDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

end Hilbert16.OneRateLayers.ChartDispersal
