import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2TrimLen
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3MCell
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
/-!
# Finite slope-center grids for trimmed mixed letters

Slope centers near an ordinary center with bounded slope form a compact
set. At each center the mixed rooms and the trim length are fixed;
finitely many centers cover the set, so every slope pair is near a center
whose letters apply. The letters of a cell also depend on a bound for the
trim clock length, chosen at cover assembly. Index, rate and cell data stay
variables.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Slope centers near an ordinary center. -/
def l3SlopeSet (F : TerminalAnalyticFrame) {k : ℕ} (q : Space k) (sl : ℝ) :
    Set (Space (k + 1)) :=
  {c | ‖(c ∘ Fin.castSucc) - q‖ ≤ frameDelta F / 8 ∧ |c (Fin.last _)| ≤ sl}

set_option maxHeartbeats 4000000 in
/-- Restriction to an initial block does not increase the norm. -/
theorem norm_castSucc_le {n : ℕ} (g : Space (n + 1)) :
    ‖g ∘ Fin.castSucc‖ ≤ ‖g‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr fun l => ?_
  have h := norm_le_pi_norm g (Fin.castSucc l)
  simpa using h

/-- Data of one slope-grid cell: rooms of the cell spec, trim length,
radius and the room facts used at routing. -/
structure L3MCell (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame)
    (Z : L3CellData C N) {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (sl mB B₀ : ℝ)
    (hρη : frameDelta F / 4 ≤ Z.T.δ / 4)
    (hρX : frameRhoX3 F * Real.exp (Z.T.βmax * 1) ≤ min Z.T.r0 Z.T.rF) where
  o0r : Space N.factor.ordinaryCount
  pc : ℝ
  ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4
  hAmax : |pc| + frameDelta F / 4 ≤ frameAmax F
  hpc : |pc| ≤ sl
  M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
    (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
    (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX hAmax).spec
  M2 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
    (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
    (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX hAmax).reverse.spec
  M : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
    (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
    (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX hAmax).spec
  lib : RetestablePrimitiveLibrary (.mixed (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
    (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
    (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX hAmax).spec
    (M.certificate rfl))
  ΔW : ℝ
  ΔW_pos : 0 < ΔW
  fit1 : RoomFit M1
  fit2 : RoomFit M2
  hcap : B₀ * Real.exp (-(mB / 2) * ΔW) ≤ M.amp / 2
  rad : ℝ
  rad_pos : 0 < rad
  rad_cap : rad ≤ M.pSlack
  rad_cap1 : rad ≤ M1.pSlack
  rad_cap2 : rad ≤ M2.pSlack
  hamp1 : frameBigC F * ε ≤ M1.amp
  hamp2 : frameBigC F * ε ≤ M2.amp
  hp1 : M1.pSlack = frameDelta F / 4 / 2
  hm1 : M1.maxSlope = sl + 2
  hp2 : M2.pSlack = frameDelta F / 4 / 2
  hm2 : M2.maxSlope = sl + 2
  hMs : M.maxSlope = sl + 2

theorem l3SlopeSet_compact (F : TerminalAnalyticFrame) {k : ℕ} (q : Space k) (sl : ℝ)
    (hsl0 : 0 ≤ sl) :
    IsCompact (l3SlopeSet F q sl) := by
  have hrSM : 0 < frameDelta F / 8 := by
    have := frameDelta_pos F
    positivity
  apply isCompact_of_isClosed_isBounded
  · have hcont1 : Continuous (fun c : Space (k + 1) => (c ∘ Fin.castSucc) - q) :=
      ((continuous_pi fun l => continuous_apply (Fin.castSucc l)).sub continuous_const)
    have hcont2 : Continuous (fun c : Space (k + 1) => |c (Fin.last _)|) :=
      (continuous_apply _).abs
    simp only [l3SlopeSet, Set.setOf_and]
    exact IsClosed.inter (isClosed_le hcont1.norm continuous_const)
      (isClosed_Iic.preimage hcont2)
  · rw [isBounded_iff_subset_closedBall 0]
    refine ⟨‖q‖ + frameDelta F / 8 + sl, fun c hc => ?_⟩
    obtain ⟨hord, hslope⟩ := hc
    have hR : 0 ≤ ‖q‖ + frameDelta F / 8 + sl := by
      have hq0 := norm_nonneg q
      linarith [hrSM.le, hsl0]
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_
    refine Fin.lastCases ?_ (fun l => ?_) i
    · rw [Real.norm_eq_abs]
      have hq0 := norm_nonneg q
      linarith [hslope, hq0, hrSM.le]
    · have h1 : ‖c (Fin.castSucc l) - q l‖ ≤ frameDelta F / 8 := by
        have h2 := norm_le_pi_norm ((c ∘ Fin.castSucc) - q) l
        simpa using le_trans h2 hord
      have h3 : ‖q l‖ ≤ ‖q‖ := norm_le_pi_norm q l
      have h4 : ‖c (Fin.castSucc l)‖ ≤ ‖q‖ + frameDelta F / 8 := by
        have h5 := norm_add_le (c (Fin.castSucc l) - q l) (q l)
        rw [sub_add_cancel] at h5
        linarith
      linarith [h4, hsl0]

/-- Trimmed mixed letters over all chart pairs. -/
def l3MList (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Z : L3CellData C N) (κ : ℚ)
    {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
    (ΔW : ℝ) (M : MixedRoom D.spec) (Tmax : ℝ)
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (hΔW : 0 < ΔW) (hT : 0 < Tmax) (hf1 : RoomFit M1) (hf2 : RoomFit M2)
    (Lit : L3LiteralSystems C N) : List TerminalLetter :=
  (List.product (List.finRange C.count) (List.finRange C.count)).map
    (fun ij : Fin C.count × Fin C.count =>
    gMLetter (G := Z.G) (i := ij.1) (j := ij.2) (T := Z.T) (L := Z.L) (aq := l3aq C N)
      (D := D) (M1 := M1) (M2 := M2) (ΔW := ΔW) (κ := (κ : ℝ)) (M := M) (Tmax := Tmax) lib
      (Lit.mixed Z D M1 M2 ΔW (κ : ℝ) M Tmax lib hΔW hT hf1 hf2 ij.1 ij.2)
      N.factor.ordinary (signedAmpD C N) (annulusChiD N))

set_option maxHeartbeats 100000 in
/-- Every chart pair has its trimmed mixed letter in the list. -/
theorem l3MList_mem (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Z : L3CellData C N) (κ : ℚ)
    {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
    (ΔW : ℝ) (M : MixedRoom D.spec) (Tmax : ℝ)
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (hΔW : 0 < ΔW) (hT : 0 < Tmax) (hf1 : RoomFit M1) (hf2 : RoomFit M2)
    (Lit : L3LiteralSystems C N) (i j : Fin C.count) :
    gMLetter (G := Z.G) (i := i) (j := j) (T := Z.T) (L := Z.L) (aq := l3aq C N)
        (D := D) (M1 := M1) (M2 := M2) (ΔW := ΔW) (κ := (κ : ℝ)) (M := M) (Tmax := Tmax) lib
        (Lit.mixed Z D M1 M2 ΔW (κ : ℝ) M Tmax lib hΔW hT hf1 hf2 i j)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N) ∈
      l3MList C N Z κ D M1 M2 ΔW M Tmax lib hΔW hT hf1 hf2 Lit :=
  List.mem_map.mpr ⟨(i, j),
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Finite slope-grid data covering the slope centers. -/
theorem l3_grid_m (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (Z : L3CellData C N) (q : Space N.factor.ordinaryCount)
    (hT0 : Z.T.o0 = complexify q)
    {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (sl : ℝ) (hsl : 0 < sl) (hRslope : R.slope = sl) (hRam : R.am = frameAlphaMin F)
    (hδ : frameDelta F ≤ Z.T.δ) (hρη : frameDelta F / 4 ≤ Z.T.δ / 4)
    (hρX : frameRhoX3 F * Real.exp (Z.T.βmax * 1) ≤ min Z.T.r0 Z.T.rF)
    (hcount : (N.profiles.count : ℝ) ≤ F.profileCountBound)
    (hFb : Z.T.field.bound ≤ 4 * F.analyticBound / 3)
    (hsm : L3Small N F)
    (hslAmax : sl + frameDelta F / 4 ≤ frameAmax F) :
    ∃ cells : List (L3MCell C N F Z R sl
        (2 * min (frameBetaMin F) (frameAlphaMin F / (2 * sl)))
        (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am))) hρη hρX),
      ∀ c ∈ l3SlopeSet F q sl, ∃ B ∈ cells,
        dist c (Fin.snoc (α := fun _ => ℝ) B.o0r B.pc) < B.rad := by
  have hsl0 := hsl.le
  have hmB : 0 < 2 * min (frameBetaMin F) (frameAlphaMin F / (2 * sl)) := by
    have h1 := frameBetaMin_pos F
    have h2 : 0 < frameAlphaMin F / (2 * sl) := by
      have hA := frameAlphaMin_pos F
      positivity
    positivity
  have hB₀ : 0 ≤ Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)) := by
    have hy0 : 0 ≤ Z.y0 := by
      unfold L3CellData.y0
      have := hsm.eps_pos
      positivity
    positivity
  have hcell : ∀ c ∈ l3SlopeSet F q sl, ∃ B : L3MCell C N F Z R sl
      (2 * min (frameBetaMin F) (frameAlphaMin F / (2 * sl)))
      (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am))) hρη hρX,
      B.o0r = (fun l => c (Fin.castSucc l)) ∧ B.pc = c (Fin.last _) := by
    intro c hc
    obtain ⟨hcord, hcpc⟩ := hc
    have ho0r : ‖complexify (fun l => c (Fin.castSucc l)) - Z.T.o0‖ ≤ Z.T.δ / 4 := by
      have e1 : complexify (fun l => c (Fin.castSucc l)) - Z.T.o0 =
          complexify ((fun l => c (Fin.castSucc l)) - q) := by
        rw [hT0]
        ext l
        simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
      rw [e1, norm_complexify]
      have e2 : ‖(fun l => c (Fin.castSucc l)) - q‖ ≤ frameDelta F / 8 := hcord
      have e3 : frameDelta F / 8 ≤ Z.T.δ / 4 := by
        have hd := Z.T.δ_pos
        linarith [hδ]
      exact le_trans e2 e3
    have hAmax : |c (Fin.last _)| + frameDelta F / 4 ≤ frameAmax F := by
      have h1 : |c (Fin.last _)| ≤ sl := hcpc
      linarith [hslAmax]
    obtain ⟨M1, M2, M, lib, h1, h2, hp1, hm1, hp2, hm2, hMi, hMp, hMs, hf1, hf2⟩ :=
      l3_m_cell_rooms C N F hfit Z R sl hRslope hRam
        (fun l => c (Fin.castSucc l)) (c (Fin.last _)) ho0r hρη hρX hAmax hcount hFb hsm
    have hC₁ : 0 < M.amp / 2 := by
      have := M.amp_pos
      linarith
    obtain ⟨ΔW, hΔW, hcap⟩ := trim_length_exists
      (2 * min (frameBetaMin F) (frameAlphaMin F / (2 * sl)))
      (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am))) (M.amp / 2) hmB hB₀ hC₁
    refine ⟨⟨(fun l => c (Fin.castSucc l)), c (Fin.last _), ho0r, hAmax, hcpc, M1, M2, M, lib,
      ΔW, hΔW, hf1, hf2, hcap, min M1.pSlack (min M2.pSlack M.pSlack), ?_, ?_, ?_, ?_,
      h1, h2, hp1, hm1, hp2, hm2, hMs⟩, rfl, rfl⟩
    · exact lt_min M1.pSlack_pos (lt_min M2.pSlack_pos M.pSlack_pos)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
  choose! B ho hpc using hcell
  have hsub : l3SlopeSet F q sl ⊆
      ⋃ c : l3SlopeSet F q sl, Metric.ball
        (Fin.snoc (α := fun _ => ℝ) (B c.1 c.2).o0r (B c.1 c.2).pc)
        (B c.1 c.2).rad := by
    intro c₀ hc₀
    rw [mem_iUnion]
    refine ⟨⟨c₀, hc₀⟩, ?_⟩
    have hsnoc : Fin.snoc (α := fun _ => ℝ) (fun l => c₀ (Fin.castSucc l))
        (c₀ (Fin.last _)) = c₀ := Fin.snoc_init_self c₀
    rw [mem_ball, (ho c₀ hc₀), (hpc c₀ hc₀), hsnoc, dist_self]
    exact (B c₀ hc₀).rad_pos
  obtain ⟨t, hcover⟩ := IsCompact.elim_finite_subcover (l3SlopeSet_compact F q sl hsl0)
    (fun c : l3SlopeSet F q sl => Metric.ball
      (Fin.snoc (α := fun _ => ℝ) (B c.1 c.2).o0r (B c.1 c.2).pc) (B c.1 c.2).rad)
    (fun c => isOpen_ball) hsub
  refine ⟨t.toList.map (fun c => B c.1 c.2), fun c₀ hc₀ => ?_⟩
  have hmem := hcover hc₀
  simp only [mem_iUnion] at hmem
  obtain ⟨c, hmem_t, hball⟩ := hmem
  exact ⟨B c.1 c.2, List.mem_map.mpr
    ⟨c, Finset.mem_toList.mpr (Finset.mem_coe.mp hmem_t), rfl⟩, hball⟩

end Hilbert16.TerminalAnnuli
