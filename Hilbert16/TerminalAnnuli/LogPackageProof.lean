import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.TerminalLogarithmicAnnuliStatement
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.GenMixedShort
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitAtlasEq
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAnnuli
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogLitAssembly
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MM6
import Hilbert16.TerminalAnnuli.MN6
import Hilbert16.TerminalAnnuli.MO6
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MxB6
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.SwapData
import Hilbert16.TerminalAnnuli.SwapPiece
import Hilbert16.TerminalAnnuli.SwapTransport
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

/-- Every chained mixed letter over the literal atlas of a presentation, with
positive trim lengths, large rooms with state room to spare and the libraries
of its three kernels, has a terminal letter system. (The
chained field of `L3LiteralSystems` needs exactly this literal form.) Source: 10-terminal.tex:634-700. Builders:
Hilbert16/TerminalAnnuli/MN1.lean:1-17 (tie expressions),
Hilbert16/TerminalAnnuli/LMGraph.lean, Hilbert16/TerminalAnnuli/LMData.lean,
Hilbert16/TerminalAnnuli/LMSys.lean, Hilbert16/TerminalAnnuli/LMLetter.lean;
assembly: Hilbert16/TerminalAnnuli/MN6.lean:624 (`n_system_exists`). -/
theorem log_chained_system_exists (L0 : LiteralChartPresentation P)
    {ε : ℝ} (N : AnnulusForm P ε) (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε)
    {mL mR uL uR oL oR : ℕ}
    (D : LogSpecData mL mR (formData N hε hε0).profiles.count
      (formData N hε hε0).factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    (Z : L3CellData (presAtlas L0 N) (formData N hε hε0))
    (LU : LogLayerData uL uR Z.S0.card (formData N hε hε0).profiles.count
      (formData N hε hε0).factor.ordinaryCount)
    (MU : LayerRoom LU.spec) (M : MixedRoom D.spec)
    (LO : LogLayerData oL oR Z.S0.card (formData N hε hε0).profiles.count
      (formData N hε hε0).factor.ordinaryCount)
    (MO : LayerRoom LO.spec) (ΔW κr : ℝ) (hthrU : 0 < MU.thr)
    (hthrO : 0 < MO.thr)
    (libU : RetestablePrimitiveLibrary (.layer LU.spec (MU.certificate hthrU)))
    (libM : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (libO : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthrO)))
    (hΔ : 0 < Δ) (hΔW : 0 < ΔW) (hf1 : RoomFit M1) (hf2 : RoomFit M2)
    (i j : Fin (presAtlas L0 N).count) :
    Nonempty (TerminalLetterSystem
      (gNPresentation Z.G i j Z.T Z.L (l3aq (presAtlas L0 N) (formData N hε hε0)) D M1 M2 Δ LU MU M LO MO
        ΔW κr)) := by
  obtain ⟨S⟩ := n_system_exists L0 (baseWitness L0 N.positive_state 1 (Or.inl rfl)) i j
    M libM LU MU hthrU libU LO MO hthrO libO ΔW κr hΔ hΔW hf1 hf2
  exact ⟨S⟩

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

#print axioms Hilbert16.Blueprint.Packages.terminal_logarithmic_annuli_proof

end Hilbert16.Blueprint.Packages
