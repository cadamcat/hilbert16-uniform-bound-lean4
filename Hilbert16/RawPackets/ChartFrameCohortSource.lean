import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartCohortProvenance
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameRawSource
/-! # Common-threshold sources on selected chart-frame packets

A concrete dispersal and its full response recipe are retained on the same
selected packet, with its exact core, plan, room predicate and growth data.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`;
`11-counting.tex:838–871`.
-/

set_option autoImplicit false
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

/-- Restriction and packet construction retain the concrete source and its
common-threshold response capability on the same selected packet.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
theorem exists_chartFramePacket_inside_with_cohortSource
    (X : ChartDispersal A word array E)
    (hsource : ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound)
    (hretag : ∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative)
      (t : FlagLift F) x, x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s)
    {E' : FlagChartExtension C} (hE' : E'.Inside E)
    {V : Set (Space k)} (hVopen : IsOpen V) (hV : V ⊆ X.freeDomain)
    (hVref : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    ∃ Q : ChartFramePacket A word E' V,
      Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧ ChartFrameCohortSource Q array := by
  let S : X.toFlagRawJet.ChartShrink E' :=
    { inside := hE'
      free := V
      free_open := hVopen
      free_subset := hV
      free_reference := hVref }
  obtain ⟨Y, hfree, hjet, _, _, _, _, hsourceY⟩ :=
    X.exists_restrict_with_cohortSource S hsource
  obtain ⟨Q, hcore, hplan, hrooms, harray, htransitions, hlabels, huses, hgrowth, hq, hw⟩ :=
    Y.exists_chartFramePacket_with_growthSource
  change Y.freeDomain = V at hfree
  rw [← hfree]
  refine ⟨Q, harray, htransitions, hlabels, huses,
    Y, hcore, hplan, hrooms, hgrowth, hq, hw, ?_, hsourceY⟩
  rw [hjet]
  exact hretag

/-- A concrete chart dispersal retains its full response source on every
packet selected in a smaller chart and free room.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
theorem chartFramed_with_cohortSource
    (X : ChartDispersal A word array E)
    (hsource : ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound)
    (hretag : ∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative)
      (t : FlagLift F) x, x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s) :
    ChartFramedWithCohortSource A word array :=
  ⟨E, X.freeDomain, X.freeDomain_open, X.reference_free,
    fun _ hE _ hopen hV href =>
      X.exists_chartFramePacket_inside_with_cohortSource hsource hretag hE hopen hV href⟩

end Hilbert16.OneRateLayers.ChartDispersal
