import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.CatalogPack
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L2CellBuild
import Hilbert16.TerminalAnnuli.L2CenterSet
import Hilbert16.TerminalAnnuli.L2Orientation
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The bounded-slope logarithmic catalog

The compact set of cell centers is covered by finitely many cell balls, so
finitely many letters represent every increasing subarc of a logarithmic
annulus in the bounded-slope regime. The same construction for the atlas
with the reversed clock covers the decreasing subarcs, and both lists
together give a finite terminal catalog of the piece, given a finite
logarithmic chart atlas and the finite expression systems of its letters.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Finitely many letters represent all increasing subarcs of fields in the
bounded-slope regime. -/
theorem l2_atlas_cover (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm1 : N.statePower = 1) (hc0 : N.clockPower = 0)
    (cs Cs : ℝ) (hcs : 0 < cs)
    (hsm : L2Small N F cs Cs) (Lit : L2LiteralSystems C N) :
    ∃ letters : List TerminalLetter, ∀ V, V.DegreeLE d → ∀ curve start finish,
      ScalarSubarc P V curve start finish →
      cs ≤ |N.amplitude (A.parameter V)| → |N.amplitude (A.parameter V)| ≤ Cs →
      (C.sign : ℝ) * logClockAlong P V curve start <
        (C.sign : ℝ) * logClockAlong P V curve finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  classical
  by_cases hne : (P.region).Nonempty
  swap
  · refine ⟨[], fun V _ curve start finish h _ _ _ => ?_⟩
    exact absurd ⟨_, h.admissible start (left_mem_Icc.mpr h.ordered.le)⟩ hne
  obtain ⟨x0, hx0⟩ := hne
  set K := l2CenterSet C N (l2Margin F cs) cs Cs
  have hcell : ∀ q : Space (N.factor.ordinaryCount + 1), q ∈ K →
      ∃ rad > 0, ∃ letters : List TerminalLetter, ∀ V, V.DegreeLE d → ∀ curve start finish,
        ScalarSubarc P V curve start finish →
        |N.amplitude (A.parameter V)| ≤ Cs →
        ‖l2Pair C N (A.parameter V) - q‖ < rad →
        (C.sign : ℝ) * logClockAlong P V curve start <
          (C.sign : ℝ) * logClockAlong P V curve finish →
        ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) :=
    fun q hq => l2_cell C N F hfit hm1 hc0 cs Cs hcs hsm Lit x0 hx0 q hq
  choose! rad hrad lets hlets using hcell
  obtain ⟨t, htK, hcover⟩ := (l2CenterSet_compact C N (l2Margin F cs) cs Cs).elim_nhds_subcover
    (fun q => ball q (rad q)) (fun q hq => ball_mem_nhds q (hrad q hq))
  refine ⟨t.toList.flatMap lets, fun V hV curve start finish h hlo hhi hinc => ?_⟩
  have hxs : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ P.region :=
    h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hpair : l2Pair C N (A.parameter V) ∈ K := by
    have := l2Pair_mem (cs := cs) (Cs := Cs) C N F hfit hm1 hc0 hcs.le _ hxs
      (by rw [append_castAdd_param]; exact hlo) (by rw [append_castAdd_param]; exact hhi)
    rw [append_castAdd_param] at this
    exact this
  have hmem := hcover hpair
  simp only [mem_iUnion] at hmem
  obtain ⟨q, hqt, hball⟩ := hmem
  rw [mem_ball, dist_eq_norm] at hball
  obtain ⟨L, hL, hrep⟩ := hlets q (htK q hqt) V hV curve start finish h hhi hball hinc
  exact ⟨L, List.mem_flatMap.mpr ⟨q, Finset.mem_toList.mpr hqt, hL⟩, hrep⟩

/-- Finitely many letters represent every subarc of a field in the
bounded-slope regime, in both clock orientations. -/
theorem l2_regime_letters (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm1 : N.statePower = 1) (hc0 : N.clockPower = 0)
    (cs Cs : ℝ) (hcs : 0 < cs)
    (hsm : L2Small N F cs Cs) (Lit : L2LiteralSystems C N)
    (LitNeg : L2LiteralSystems C.neg N) :
    ∃ letters : List TerminalLetter, ∀ V curve start finish,
      ScalarSubarc P V curve start finish →
      cs ≤ |N.amplitude (A.parameter V)| → |N.amplitude (A.parameter V)| ≤ Cs →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  obtain ⟨l1, h1⟩ := l2_atlas_cover C N F hfit hm1 hc0 cs Cs hcs hsm Lit
  obtain ⟨l2, h2⟩ := l2_atlas_cover C.neg N F hfit hm1 hc0 cs Cs hcs hsm LitNeg
  refine ⟨l1 ++ l2, fun V curve start finish h hlo hhi => ?_⟩
  rcases subarc_orientation C N hm1 hc0 V h.degree curve start finish h with hinc | hdec
  · obtain ⟨L, hL, hrep⟩ := h1 V h.degree curve start finish h hlo hhi hinc
    exact ⟨L, List.mem_append_left _ hL, hrep⟩
  · have hinc' : (C.neg.sign : ℝ) * logClockAlong P V curve start <
        (C.neg.sign : ℝ) * logClockAlong P V curve finish := by
      show ((-C.sign : ℚ) : ℝ) * _ < ((-C.sign : ℚ) : ℝ) * _
      push_cast
      linarith
    obtain ⟨L, hL, hrep⟩ := h2 V h.degree curve start finish h hlo hhi hinc'
    exact ⟨L, List.mem_append_right _ hL, hrep⟩

/-- The bounded-slope logarithmic catalog, given a finite logarithmic chart
atlas and the finite expression systems of its letters in both clock
orientations, when every field of the piece is in the bounded-slope regime. -/
theorem l2_catalog (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm1 : N.statePower = 1) (hc0 : N.clockPower = 0)
    (cs Cs : ℝ) (hcs : 0 < cs)
    (hreg : ∀ x ∈ P.region, cs ≤ |N.amplitude (fun i => x (Fin.castAdd 2 i))| ∧
      |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ Cs)
    (hsm : L2Small N F cs Cs) (Lit : L2LiteralSystems C N)
    (LitNeg : L2LiteralSystems C.neg N) :
    Nonempty (TerminalPieceCatalog P) := by
  obtain ⟨l, hl⟩ := l2_regime_letters C N F hfit hm1 hc0 cs Cs hcs hsm Lit LitNeg
  refine catalog_of_covering l (fun V curve start finish h => ?_)
  have hxs := h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hr := hreg _ hxs
  rw [append_castAdd_param] at hr
  exact hl V curve start finish h hr.1 hr.2

#print axioms l2_atlas_cover
#print axioms l2_regime_letters
#print axioms l2_catalog

end Hilbert16.TerminalAnnuli
