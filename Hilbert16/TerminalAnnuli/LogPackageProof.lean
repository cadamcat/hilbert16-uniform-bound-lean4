import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Cases.TerminalLogarithmicAnnuliStatement
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.SwapTransport
import Hilbert16.TerminalAnnuli.MN6
import Hilbert16.TerminalAnnuli.MM6
import Hilbert16.TerminalAnnuli.MO6
import Hilbert16.TerminalAnnuli.MxB6
/-!
# Logarithmic annulus package proof

A logarithmic annulus (state power one, time power zero) splits by its
field-only amplitude into three regimes: small amplitudes use the
straightened small-slope letters, large amplitudes use the same letters after
exchanging clock and state, and the amplitudes in between use the
bounded-slope mixed letters. The thresholds and the tolerance depend on the
analytic frame alone.

The literal chart presentation is the literal chart atlas of the piece. The
finite letter systems of the bounded-slope catalog over it are constructed
directly; the straightened catalogs take their short, one-rate, mixed and
chained systems from the builders below.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A finite literal regular graph of the interface, read as a literal graph
of the logarithmic annulus construction (the two structures have the same
fields). -/
def literalGraphOfAtlas {n h : ℕ} (G : Hilbert16.Blueprint.LiteralGraph n h) :
    Hilbert16.TerminalAnnuli.LiteralGraph n h where
  graph := G.graph
  system := G.system
  equation := G.equation
  margin := G.margin
  equation_identity := G.equation_identity
  margin_identity := G.margin_identity
  equation_regular := G.equation_regular
  margin_regular := G.margin_regular
  domain_graph := G.domain_graph
  graph_points := G.graph_points
  equations := G.equations

/-- A finite literal chart presentation of the interface, read as a literal
chart presentation of the logarithmic annulus construction.
Source: 09-subdivision.tex:192-197,662-666,746-764; 11-counting.tex:304-336. -/
def literalChartPresentationOfAtlas (L : Hilbert16.Blueprint.LiteralChartPresentation P) :
    Hilbert16.TerminalAnnuli.LiteralChartPresentation P where
  paramCount := L.paramCount
  param := L.param
  count := L.count
  aux := L.aux
  chart j := literalGraphOfAtlas (L.chart j)
  clockSlot := L.clockSlot
  stateSlot := L.stateSlot
  identity := L.identity
  covered := L.covered

/-- The straightened literal systems over the atlas of a literal presentation.
The short, one-rate, mixed and chained fields are the proved builders
Hilbert16/TerminalAnnuli/MxB6.lean:112 (`mx_system_exists`),
Hilbert16/TerminalAnnuli/MO6.lean:196 (`o_system_exists`),
Hilbert16/TerminalAnnuli/MM6.lean:199 (`m_system_exists`) and
Hilbert16/TerminalAnnuli/MN6.lean:624 (`n_system_exists`); the negated atlas
uses `litAtlas_neg` (LitAtlasEq.lean:20) and the exchanged atlases reuse the
same presentation through `swapWitness`/`swapAtlas_eq`/`swapAtlas_neg_eq`
(Hilbert16/TerminalAnnuli/SwapTransport.lean). Assembly:
Hilbert16/TerminalAnnuli/LogLitAssembly.lean:27-52. -/
theorem log_straightened_systems_of_presentation (L0 : LiteralChartPresentation P)
    {ε : ℝ} (N : AnnulusForm P ε) :
    Nonempty (L3LitPart (presAtlas L0 N) N) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩
  · intro hε hε0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Z _ _ D M1 Lmax hL h1 i j
      exact Classical.choice (mx_system_exists L0
        (baseWitness L0 N.positive_state 1 (Or.inl rfl)) i j Z hL h1)
    · intro Z _ _ _ _ D M1 M2 Δ LO M hthr lib hΔ h1 h2 i j
      exact Classical.choice (o_system_exists L0
        (baseWitness L0 N.positive_state 1 (Or.inl rfl)) i j M hthr lib hΔ h1 h2)
    · intro Z _ _ D M1 M2 ΔW κr M Tmax lib hΔW hT h1 h2 i j
      exact Classical.choice (m_system_exists L0
        (baseWitness L0 N.positive_state 1 (Or.inl rfl)) i j Z M lib ΔW κr hΔW hT h1 h2)
    · intro Z _ _ _ _ _ _ D M1 M2 Δ LU MU M LO MO ΔW κr hthrU hthrO
        libU libM libO hΔ hΔW h1 h2 i j
      exact Classical.choice (n_system_exists L0
        (baseWitness L0 N.positive_state 1 (Or.inl rfl)) i j M libM LU MU hthrU
        libU LO MO hthrO libO ΔW κr hΔ hΔW h1 h2)
  · intro hε hε0
    have hNeg : (presAtlas L0 N).neg =
        litAtlas L0 (baseWitness L0 N.positive_state (-1) (Or.inr rfl)) := by
      show (litAtlas L0 (baseWitness L0 N.positive_state 1 (Or.inl rfl))).neg = _
      exact litAtlas_neg L0 N.positive_state
    have built : L3LiteralSystems
        (litAtlas L0 (baseWitness L0 N.positive_state (-1) (Or.inr rfl)))
        (formData N hε hε0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro Z _ _ D M1 Lmax hL h1 i j
        exact Classical.choice (mx_system_exists L0
          (baseWitness L0 N.positive_state (-1) (Or.inr rfl)) i j Z hL h1)
      · intro Z _ _ _ _ D M1 M2 Δ LO M hthr lib hΔ h1 h2 i j
        exact Classical.choice (o_system_exists L0
          (baseWitness L0 N.positive_state (-1) (Or.inr rfl)) i j M hthr lib hΔ h1 h2)
      · intro Z _ _ D M1 M2 ΔW κr M Tmax lib hΔW hT h1 h2 i j
        exact Classical.choice (m_system_exists L0
          (baseWitness L0 N.positive_state (-1) (Or.inr rfl)) i j Z M lib ΔW κr hΔW hT h1 h2)
      · intro Z _ _ _ _ _ _ D M1 M2 Δ LU MU M LO MO ΔW κr hthrU hthrO
          libU libM libO hΔ hΔW h1 h2 i j
        exact Classical.choice (n_system_exists L0
          (baseWitness L0 N.positive_state (-1) (Or.inr rfl)) i j M libM LU MU hthrU
          libU LO MO hthrO libO ΔW κr hΔ hΔW h1 h2)
    exact hNeg.symm ▸ built
  · intro hε hε0 hm hc hε2 hερ
    have hEq : swapAtlas (hm := hm) (hc := hc) (hε := hε2) (presAtlas L0 N) 1
        (Or.inl rfl) =
        litAtlas L0 (swapWitness L0 (formData N hε hε0) hm hc hε2 1 (Or.inl rfl)) :=
      swapAtlas_eq L0 N hε hε0 hm hc hε2
    have built : L3LiteralSystems
        (litAtlas L0 (swapWitness L0 (formData N hε hε0) hm hc hε2 1 (Or.inl rfl)))
        (swapData (formData N hε hε0) hm hc hε2 hερ) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro Z _ _ D M1 Lmax hL h1 i j
        exact Classical.choice (mx_system_exists L0
          (swapWitness L0 (formData N hε hε0) hm hc hε2 1 (Or.inl rfl)) i j Z hL h1)
      · intro Z _ _ _ _ D M1 M2 Δ LO M hthr lib hΔ h1 h2 i j
        exact Classical.choice (o_system_exists L0
          (swapWitness L0 (formData N hε hε0) hm hc hε2 1 (Or.inl rfl)) i j M hthr lib hΔ h1 h2)
      · intro Z _ _ D M1 M2 ΔW κr M Tmax lib hΔW hT h1 h2 i j
        exact Classical.choice (m_system_exists L0
          (swapWitness L0 (formData N hε hε0) hm hc hε2 1 (Or.inl rfl)) i j Z M lib ΔW κr hΔW hT h1 h2)
      · intro Z _ _ _ _ _ _ D M1 M2 Δ LU MU M LO MO ΔW κr hthrU hthrO
          libU libM libO hΔ hΔW h1 h2 i j
        exact Classical.choice (n_system_exists L0
          (swapWitness L0 (formData N hε hε0) hm hc hε2 1 (Or.inl rfl)) i j M libM LU MU hthrU
          libU LO MO hthrO libO ΔW κr hΔ hΔW h1 h2)
    exact hEq.symm ▸ built
  · intro hε hε0 hm hc hε2 hερ
    have hEq : (swapAtlas (hm := hm) (hc := hc) (hε := hε2) (presAtlas L0 N) 1
        (Or.inl rfl)).neg =
        litAtlas L0 (swapWitness L0 (formData N hε hε0) hm hc hε2 (-1) (Or.inr rfl)) :=
      swapAtlas_neg_eq L0 N hε hε0 hm hc hε2
    have built : L3LiteralSystems
        (litAtlas L0 (swapWitness L0 (formData N hε hε0) hm hc hε2 (-1) (Or.inr rfl)))
        (swapData (formData N hε hε0) hm hc hε2 hερ) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro Z _ _ D M1 Lmax hL h1 i j
        exact Classical.choice (mx_system_exists L0
          (swapWitness L0 (formData N hε hε0) hm hc hε2 (-1) (Or.inr rfl)) i j Z hL h1)
      · intro Z _ _ _ _ D M1 M2 Δ LO M hthr lib hΔ h1 h2 i j
        exact Classical.choice (o_system_exists L0
          (swapWitness L0 (formData N hε hε0) hm hc hε2 (-1) (Or.inr rfl)) i j M hthr lib hΔ h1 h2)
      · intro Z _ _ D M1 M2 ΔW κr M Tmax lib hΔW hT h1 h2 i j
        exact Classical.choice (m_system_exists L0
          (swapWitness L0 (formData N hε hε0) hm hc hε2 (-1) (Or.inr rfl)) i j Z M lib ΔW κr hΔW hT h1 h2)
      · intro Z _ _ _ _ _ _ D M1 M2 Δ LU MU M LO MO ΔW κr hthrU hthrO
          libU libM libO hΔ hΔW h1 h2 i j
        exact Classical.choice (n_system_exists L0
          (swapWitness L0 (formData N hε hε0) hm hc hε2 (-1) (Or.inr rfl)) i j M libM LU MU hthrU
          libU LO MO hthrO libO ΔW κr hΔ hΔW h1 h2)
    exact hEq.symm ▸ built

end Hilbert16.TerminalAnnuli

namespace Hilbert16.Blueprint.Packages

/-- Linear zero-time-exponent annuli split by slope and generator resonance.
Pure-state invariants, signed endpoint amplitudes and structural fast-layer
vanishing hold on the full independent kernel domain.
Source: 10-terminal.tex:558-762. -/
theorem terminal_logarithmic_annuli_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.terminal_logarithmic_annuli_wiredStatement := by
  intro F
  refine ⟨Hilbert16.TerminalAnnuli.logEta F, Hilbert16.TerminalAnnuli.logEta_pos F,
    fun d a A P ε hε hη N hfit hm hc hchart => ?_⟩
  obtain ⟨L⟩ := hchart
  let L0 := Hilbert16.TerminalAnnuli.literalChartPresentationOfAtlas L
  obtain ⟨H⟩ :=
    Hilbert16.TerminalAnnuli.log_straightened_systems_of_presentation L0 N
  exact Hilbert16.TerminalAnnuli.log_annulus_catalog F hε hη N hfit hm hc
    (Hilbert16.TerminalAnnuli.logLiteralInput_of L0 N H)

end Hilbert16.Blueprint.Packages
