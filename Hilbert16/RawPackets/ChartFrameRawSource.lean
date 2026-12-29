import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.RawPackets.ChartFrameProvenance
/-! # Concrete raw sources of chart-frame members

The source raw jet and its exact packet core are retained together with
retagging at every covered raw point. Restricting the chart and free room
keeps this witness on the packet selected by the restricted construction.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`;
`11-counting.tex:838–871`.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- A member core is the exact core of a concrete raw jet whose covered
points admit every prescribed flag lift. This retains the raw source, not
only the real central function or an existential chart-frame realization.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
def ChartFrameRawSource (E : FlagChartExtension C)
    (core : PacketCore (FlagLift F) F n b) : Prop :=
  ∃ (a : ℕ) (K : ScalarKernel a) (model : PrimitiveCertificate K)
    (A : PrimitiveFlagMap model C) (word : List (Fin a))
    (array : PairedArray m n b) (J : FlagRawJet A word array E) (hm : 0 < m),
    J.toCore hm = core ∧
      ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
        x ∈ (J.raw sign α).domain r →
          ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s

/-- A chart-framed array with a concrete raw source on each selected packet.
The chart and free room are chosen before all smaller chart frames; each
packet and its raw source are selected together in that smaller frame.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
def ChartFramedWithRawSource {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} (A : PrimitiveFlagMap model C)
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
        (∀ u, Q.core.useDomains u = []) ∧ ChartFrameRawSource E Q.core

end Hilbert16.RawPackets

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

end Hilbert16.OneRateLayers.ChartDispersal
