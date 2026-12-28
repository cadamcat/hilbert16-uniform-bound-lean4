import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.CatalogPack
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3Center
import Hilbert16.TerminalAnnuli.L3Compact
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The small-slope logarithmic letters

Finitely many frame cell centers cover the compact set of ordinary blocks,
so for each amplitude sign finitely many letters represent every
increasing small-slope subarc. Both signs together cover every nonzero
small amplitude, and the atlas with the reversed clock covers decreasing
subarcs.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

set_option maxHeartbeats 1000000 in
/-- For one amplitude sign, finitely many letters represent every
increasing small-slope subarc. -/
theorem l3_sign_cover (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (h00 : ∀ j, N.profiles.clockPower j = 0 → N.profiles.statePower j ≠ 0)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2) (hsm : L3Small N F) (Lit : L3LiteralSystems C N)
    (κ : ℚ) (hκ : κ = 1 ∨ κ = -1) :
    ∃ letters : List TerminalLetter, ∀ V, V.DegreeLE d →
      ∀ curve start finish, ScalarSubarc P V curve start finish →
      0 < (κ : ℝ) * signedAmpD C N (A.parameter V) →
      |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ l3SlopeBound F →
      (C.sign : ℝ) * logClockAlong P V curve start <
        (C.sign : ℝ) * logClockAlong P V curve finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  classical
  have hεR : ε ≤ N.factor.radius / 2 := hε.le
  have hε0 : 0 ≤ ε := hsm.eps_pos.le
  have hcell : ∀ q ∈ l3OrdSet N, ∃ rad > 0, ∃ letters : List TerminalLetter,
      ∀ V, V.DegreeLE d → ∀ curve start finish, ScalarSubarc P V curve start finish →
      ‖N.factor.ordinary (A.parameter V) - q‖ < rad →
      0 < (κ : ℝ) * signedAmpD C N (A.parameter V) →
      |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ l3SlopeBound F →
      (C.sign : ℝ) * logClockAlong P V curve start <
        (C.sign : ℝ) * logClockAlong P V curve finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := l3_closure_facts N q hq
    exact l3_center C N F hfit h00 hm hc hε hsm Lit q hq1 hq2 κ hκ
  choose! rad hrad lets hlets using hcell
  obtain ⟨t, htK, hcover⟩ := (l3OrdSet_compact N).elim_nhds_subcover
    (fun q => ball q (rad q)) (fun q hq => ball_mem_nhds q (hrad q hq))
  refine ⟨t.toList.flatMap lets, fun V hV curve start finish h hsgn hslope hinc => ?_⟩
  have hxs : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ P.region :=
    h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hord : N.factor.ordinary (A.parameter V) ∈ l3OrdSet N :=
    subset_closure ⟨A.parameter V, ⟨curve start, hxs⟩, rfl⟩
  have hmem := hcover hord
  simp only [mem_iUnion] at hmem
  obtain ⟨q, hqt, hball⟩ := hmem
  rw [mem_ball, dist_eq_norm] at hball
  obtain ⟨L, hL, hrep⟩ := hlets q (htK q hqt) V hV curve start finish h hball hsgn hslope
    hinc
  exact ⟨L, List.mem_flatMap.mpr ⟨q, Finset.mem_toList.mpr hqt, hL⟩, hrep⟩

set_option maxHeartbeats 1000000 in
/-- Finitely many letters represent every increasing subarc with nonzero
small amplitude. -/
theorem l3_atlas_cover (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (h00 : ∀ j, N.profiles.clockPower j = 0 → N.profiles.statePower j ≠ 0)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2) (hsm : L3Small N F) (Lit : L3LiteralSystems C N) :
    ∃ letters : List TerminalLetter, ∀ V, V.DegreeLE d →
      ∀ curve start finish, ScalarSubarc P V curve start finish →
      N.amplitude (A.parameter V) ≠ 0 →
      |N.amplitude (A.parameter V)| * (3 / 2) ≤ l3SlopeBound F →
      (C.sign : ℝ) * logClockAlong P V curve start <
        (C.sign : ℝ) * logClockAlong P V curve finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  obtain ⟨l1, h1⟩ := l3_sign_cover C N F hfit h00 hm hc hε hsm Lit 1 (Or.inl rfl)
  obtain ⟨l2, h2⟩ := l3_sign_cover C N F hfit h00 hm hc hε hsm Lit (-1) (Or.inr rfl)
  refine ⟨l1 ++ l2, fun V hV curve start finish h hne hslope hinc => ?_⟩
  have hsabs : |(C.sign : ℝ)| = 1 := by rcases C.sign_cases with h | h <;> simp [h]
  have habs : |signedAmpD C N (A.parameter V)| = |N.amplitude (A.parameter V)| := by
    unfold signedAmpD; rw [abs_mul, hsabs, one_mul]
  have hsne : signedAmpD C N (A.parameter V) ≠ 0 := by
    unfold signedAmpD
    exact mul_ne_zero (by intro h0; rw [h0, abs_zero] at hsabs; norm_num at hsabs) hne
  have hslope' : |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ l3SlopeBound F := by
    rw [habs]; exact hslope
  rcases lt_or_gt_of_ne hsne with hneg | hpos
  · obtain ⟨L, hL, hrep⟩ := h2 V hV curve start finish h
      (by push_cast; linarith) hslope' hinc
    exact ⟨L, List.mem_append_right _ hL, hrep⟩
  · obtain ⟨L, hL, hrep⟩ := h1 V hV curve start finish h
      (by push_cast; linarith) hslope' hinc
    exact ⟨L, List.mem_append_left _ hL, hrep⟩

set_option maxHeartbeats 1000000 in
/-- Finitely many letters represent every subarc with nonzero small
amplitude, in both clock orientations. -/
theorem l3_regime_letters (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (h00 : ∀ j, N.profiles.clockPower j = 0 → N.profiles.statePower j ≠ 0)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2) (hsm : L3Small N F) (Lit : L3LiteralSystems C N)
    (LitNeg : L3LiteralSystems C.neg N) :
    ∃ letters : List TerminalLetter, ∀ V curve start finish,
      ScalarSubarc P V curve start finish →
      N.amplitude (A.parameter V) ≠ 0 →
      |N.amplitude (A.parameter V)| * (3 / 2) ≤ l3SlopeBound F →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  obtain ⟨l1, h1⟩ := l3_atlas_cover C N F hfit h00 hm hc hε hsm Lit
  obtain ⟨l2, h2⟩ := l3_atlas_cover C.neg N F hfit h00 hm hc hε hsm LitNeg
  refine ⟨l1 ++ l2, fun V curve start finish h hne hslope => ?_⟩
  rcases subarc_orientationD C N hm hc V h.degree curve start finish h with hinc | hdec
  · obtain ⟨L, hL, hrep⟩ := h1 V h.degree curve start finish h hne hslope hinc
    exact ⟨L, List.mem_append_left _ hL, hrep⟩
  · have hinc' : (C.neg.sign : ℝ) * logClockAlong P V curve start <
        (C.neg.sign : ℝ) * logClockAlong P V curve finish := by
      show ((-C.sign : ℚ) : ℝ) * _ < ((-C.sign : ℚ) : ℝ) * _
      push_cast
      linarith
    obtain ⟨L, hL, hrep⟩ := h2 V h.degree curve start finish h hne hslope hinc'
    exact ⟨L, List.mem_append_right _ hL, hrep⟩

#print axioms l3_sign_cover
#print axioms l3_atlas_cover
#print axioms l3_regime_letters

end Hilbert16.TerminalAnnuli
