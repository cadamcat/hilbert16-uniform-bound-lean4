import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2TrimLen
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3GridM
import Hilbert16.TerminalAnnuli.L3LayerRoom
import Hilbert16.TerminalAnnuli.L3LayerRoom2
import Hilbert16.TerminalAnnuli.L3OCell
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.RoomFit
/-!
# Finite one-rate grids for mixed-trimmed one-rate letters

One-rate centers extend slope centers by slow amplitudes and a clock
length. Slow amplitudes are bounded together with their growth along the
main passage, so the center set is compact; its parameter radius shrinks
with the largest clock length. At each center the layer datum, its library
room and a sufficient trim length are fixed; finitely many centers cover
the set. Letters over all chart pairs are listed for a given trim length.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Growth rate of a slow layer along the main passage. -/
def slowRate {nL nR ns r : ℕ} (I : LogLayerIdx nL nR ns r) (s : Fin ns) : ℝ :=
  ((I.β (I.τ (.inr (.inr s))) : ℚ) : ℝ) * (I.κ : ℝ)

/-- One-rate centers: slope centers, slow amplitudes bounded with their
growth, and bounded clock lengths. -/
def l3OneSet (F : TerminalAnalyticFrame) {k nL nR ns r : ℕ} (I : LogLayerIdx nL nR ns r)
    (q : Space k) (sl y1 Wmax : ℝ) : Set (Space (k + 1) × Space ns × ℝ) :=
  {t | t.1 ∈ l3SlopeSet F q sl ∧
    (∀ s, |t.2.1 s| * Real.exp (max 0 (slowRate I s * t.2.2)) ≤ y1) ∧
    t.2.2 ∈ Icc 0 Wmax}

set_option maxHeartbeats 1000000 in
/-- One-rate centers form a compact set. -/
theorem l3OneSet_compact (F : TerminalAnalyticFrame) {k nL nR ns r : ℕ}
    (I : LogLayerIdx nL nR ns r) (q : Space k)
    (sl y1 Wmax : ℝ) (hsl0 : 0 ≤ sl) (hy1 : 0 ≤ y1) :
    IsCompact (l3OneSet F I q sl y1 Wmax) := by
  apply IsCompact.of_isClosed_subset ((l3SlopeSet_compact F q sl hsl0).prod
    ((isCompact_closedBall (0 : Space ns) y1).prod isCompact_Icc))
  · have h1 : IsClosed {t : Space (k + 1) × Space ns × ℝ | t.1 ∈ l3SlopeSet F q sl} :=
      (l3SlopeSet_compact F q sl hsl0).isClosed.preimage continuous_fst
    have h2 : IsClosed {t : Space (k + 1) × Space ns × ℝ |
        ∀ s, |t.2.1 s| * Real.exp (max 0 (slowRate I s * t.2.2)) ≤ y1} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun s => isClosed_le ?_ continuous_const
      exact (((continuous_apply s).comp continuous_snd.fst).abs).mul
        (Real.continuous_exp.comp (continuous_const.max
          (continuous_const.mul continuous_snd.snd)))
    have h3 : IsClosed {t : Space (k + 1) × Space ns × ℝ | t.2.2 ∈ Icc 0 Wmax} :=
      isClosed_Icc.preimage continuous_snd.snd
    exact h1.inter (h2.inter h3)
  · rintro t ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hy1).mpr fun s => ?_
    have hg : 1 ≤ Real.exp (max 0 (slowRate I s * t.2.2)) :=
      Real.one_le_exp (le_max_left _ _)
    have h := h2 s
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (t.2.1 s)]

set_option maxHeartbeats 1000000 in
/-- One-rate parameters are no farther apart than their centers. -/
theorem layerPar_sub_norm_le {k ns : ℕ} (o : Space k) (p : ℝ) (e : Space ns) (w : ℝ)
    (t : Space (k + 1) × Space ns × ℝ) :
    ‖layerPar o p e w - layerPar (fun l => t.1 (Fin.castSucc l)) (t.1 (Fin.last _))
      t.2.1 t.2.2‖ ≤ dist (Fin.snoc (α := fun _ => ℝ) o p, e, w) t := by
  have hd1 : dist (Fin.snoc (α := fun _ => ℝ) o p) t.1 ≤
      dist (Fin.snoc (α := fun _ => ℝ) o p, e, w) t := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist e t.2.1 ≤ dist (Fin.snoc (α := fun _ => ℝ) o p, e, w) t := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hd3 : dist w t.2.2 ≤ dist (Fin.snoc (α := fun _ => ℝ) o p, e, w) t := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun l => ?_
  refine Fin.lastCases ?_ (fun l => ?_) l
  · have h : (layerPar o p e w - layerPar (fun l => t.1 (Fin.castSucc l)) (t.1 (Fin.last _))
        t.2.1 t.2.2) (Fin.last _) = w - t.2.2 := by
      simp [layerPar]
    rw [h, Real.norm_eq_abs, ← Real.dist_eq]
    exact hd3
  · refine Fin.addCases (fun m => ?_) (fun n => ?_) l
    · refine Fin.lastCases ?_ (fun m => ?_) m
      · have h : (layerPar o p e w - layerPar (fun l => t.1 (Fin.castSucc l))
            (t.1 (Fin.last _)) t.2.1 t.2.2) (Fin.castSucc (Fin.castAdd ns (Fin.last _))) =
            Fin.snoc (α := fun _ => ℝ) o p (Fin.last _) - t.1 (Fin.last _) := by
          simp [layerPar]
        rw [h, Real.norm_eq_abs, ← Real.dist_eq]
        exact le_trans (dist_le_pi_dist _ _ _) hd1
      · have h : (layerPar o p e w - layerPar (fun l => t.1 (Fin.castSucc l))
            (t.1 (Fin.last _)) t.2.1 t.2.2)
            (Fin.castSucc (Fin.castAdd ns (Fin.castSucc m))) =
            Fin.snoc (α := fun _ => ℝ) o p (Fin.castSucc m) - t.1 (Fin.castSucc m) := by
          simp [layerPar]
        rw [h, Real.norm_eq_abs, ← Real.dist_eq]
        exact le_trans (dist_le_pi_dist _ _ _) hd1
    · have h : (layerPar o p e w - layerPar (fun l => t.1 (Fin.castSucc l))
          (t.1 (Fin.last _)) t.2.1 t.2.2) (Fin.castSucc (Fin.natAdd (k + 1) n)) =
          e n - t.2.1 n := by
        simp only [layerPar, Pi.sub_apply]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right, Fin.append_right]
      rw [h, Real.norm_eq_abs, ← Real.dist_eq]
      exact le_trans (dist_le_pi_dist _ _ _) hd2

/-- One-rate center data: layer datum, library room, a sufficient trim
length and radius. Index and weights stay variables; letters are built at
routing, once a trim length common to all centers is fixed. -/
structure L3OCell {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε}
    (Z : L3CellData C N) (mB₀ am : ℝ)
    {nL nR : ℕ} (I : LogLayerIdx nL nR Z.S0.card N.profiles.count)
    (wL : Fin nL → ℕ) (wR : Fin nR → ℕ) (Da : ℕ) where
  t : Space (N.factor.ordinaryCount + 1) × Space Z.S0.card × ℝ
  LO : LogLayerData nL nR Z.S0.card N.profiles.count N.factor.ordinaryCount
  hI : LO.I = I
  hwL : LO.wL = wL
  hwR : LO.wR = wR
  hDa : LO.Da = Da
  hfac : LO.factor = Z.T.flatField
  hcen : LO.parameterCenter =
    layerPar (fun l => t.1 (Fin.castSucc l)) (t.1 (Fin.last _)) t.2.1 t.2.2
  M : LayerRoom LO.spec
  hpos : 0 < M.thr
  lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hpos))
  Δ : ℝ
  Δ_pos : 0 < Δ
  hcapO : mB₀ * Real.exp (-(am / 2) * Δ) ≤ M.amp / 2
  rad : ℝ
  rad_pos : 0 < rad
  rad_cap : rad ≤ M.pSlack

/-- Mixed-trimmed one-rate letters over all chart pairs. -/
def l3OList (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Z : L3CellData C N)
    {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    {oL oR : ℕ} (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (M : LayerRoom LO.spec) (hpos : 0 < M.thr)
    (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hpos)))
    (hΔ : 0 < Δ) (hf1 : RoomFit M1) (hf2 : RoomFit M2)
    (Lit : L3LiteralSystems C N) : List TerminalLetter :=
  (List.product (List.finRange C.count) (List.finRange C.count)).map
    (fun ij : Fin C.count × Fin C.count =>
    gOLetter (G := Z.G) (i := ij.1) (j := ij.2) (T := Z.T) (L := Z.L) (aq := l3aq C N)
      (D := D) (M1 := M1) (M2 := M2) (Δ := Δ) (LO := LO) (M := M) hpos lib
      (Lit.one Z D M1 M2 Δ LO M hpos lib hΔ hf1 hf2 ij.1 ij.2)
      N.factor.ordinary (signedAmpD C N) (annulusChiD N))

set_option maxHeartbeats 100000 in
/-- Every chart pair has its letter in the list. -/
theorem l3OList_mem (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (Z : L3CellData C N)
    {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)
    {oL oR : ℕ} (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (M : LayerRoom LO.spec) (hpos : 0 < M.thr)
    (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hpos)))
    (hΔ : 0 < Δ) (hf1 : RoomFit M1) (hf2 : RoomFit M2)
    (Lit : L3LiteralSystems C N) (i j : Fin C.count) :
    gOLetter (G := Z.G) (i := i) (j := j) (T := Z.T)
        (L := Z.L) (aq := l3aq C N) (D := D) (M1 := M1) (M2 := M2) (Δ := Δ) (LO := LO)
        (M := M) hpos lib (Lit.one Z D M1 M2 Δ LO M hpos lib hΔ hf1 hf2 i j)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N) ∈
      l3OList C N Z D M1 M2 Δ LO M hpos lib hΔ hf1 hf2 Lit :=
  List.mem_map.mpr ⟨(i, j),
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Finite one-rate grid data covering the one-rate centers. -/
theorem l3_grid_o (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame)
    (Z : L3CellData C N) (q : Space N.factor.ordinaryCount)
    (hT0 : Z.T.o0 = complexify q)
    (hδ : frameDelta F ≤ Z.T.δ)
    (hr0 : frameR0 F ≤ Z.T.r0) (hrF : frameRF F ≤ Z.T.rF)
    (hβm : Z.T.βmax = frameBetaMax F)
    {nL nR : ℕ} (I : LogLayerIdx nL nR Z.S0.card N.profiles.count)
    (hβI : ∀ j, ((I.β j : ℚ) : ℝ) = Z.T.β j) (hκI : |(I.κ : ℝ)| ≤ 1)
    (hτs : ∀ s, I.τ (.inr (.inr s)) = (Z.S0.orderIsoOfFin rfl s).1)
    (wL : Fin nL → ℕ) (wL_pos : ∀ i, 0 < wL i)
    (wR : Fin nR → ℕ) (wR_pos : ∀ i, 0 < wR i)
    (Da : ℕ) (Da_pos : 0 < Da)
    (sl : ℝ) (hsl : 0 < sl) (am : ℝ) (ham : 0 < am) (mB₀ : ℝ) (hmB₀ : 0 ≤ mB₀)
    (y1 Wmax : ℝ) (hy10 : 0 ≤ y1) (hy1 : y1 ≤ frameRhoX3 F / 8) (hWmax : 0 ≤ Wmax) :
    ∃ cells : List (L3OCell Z mB₀ am I wL wR Da),
      ∀ t ∈ l3OneSet F I q sl y1 Wmax, ∃ B ∈ cells, dist t B.t < B.rad := by
  have hsl0 := hsl.le
  have hβ0 := (frameBetaMax_pos F).le
  have hδ0 := frameDelta_pos F
  obtain ⟨ρη, hρηd⟩ : ∃ ρη : ℝ, ρη = min (min (frameDelta F / 8) (1 / 4))
      (frameRhoX3 F * Real.exp (-(frameBetaMax F * Wmax)) / 8) := ⟨_, rfl⟩
  have hρη0 : 0 < ρη := by
    rw [hρηd]
    have := frameRhoX3_pos F
    refine lt_min (lt_min (by linarith) (by norm_num)) ?_
    positivity
  have hρη1 : ρη ≤ frameDelta F / 8 := by
    rw [hρηd]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hρη2 : ρη ≤ 1 / 4 := by
    rw [hρηd]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hρη3 : ρη * Real.exp (frameBetaMax F * Wmax) ≤ frameRhoX3 F / 8 := by
    have h : ρη ≤ frameRhoX3 F * Real.exp (-(frameBetaMax F * Wmax)) / 8 := by
      rw [hρηd]; exact min_le_right _ _
    have he : frameRhoX3 F * Real.exp (-(frameBetaMax F * Wmax)) / 8 *
        Real.exp (frameBetaMax F * Wmax) = frameRhoX3 F / 8 := by
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one]
    calc ρη * Real.exp (frameBetaMax F * Wmax)
        ≤ frameRhoX3 F * Real.exp (-(frameBetaMax F * Wmax)) / 8 *
          Real.exp (frameBetaMax F * Wmax) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = frameRhoX3 F / 8 := he
  have hρη : ρη ≤ Z.T.δ / 4 := by linarith [Z.T.δ_pos]
  obtain ⟨slack, hslackd⟩ : ∃ slack : ℝ, slack = 1 / (8 * (Wmax + 1)) := ⟨_, rfl⟩
  have hslack0 : 0 < slack := by rw [hslackd]; positivity
  have hslack1 : slack ≤ 1 / 8 := by
    rw [hslackd]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hslack2 : Wmax * slack ≤ 1 / 8 := by
    rw [hslackd]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcell : ∀ t ∈ l3OneSet F I q sl y1 Wmax,
      ∃ B : L3OCell Z mB₀ am I wL wR Da, B.t = t := by
    intro t ht
    obtain ⟨hc, hesc, hW⟩ := ht
    obtain ⟨hcord, hcpc⟩ := hc
    have hW0 : 0 ≤ t.2.2 := (mem_Icc.mp hW).1
    have hW1 : t.2.2 ≤ Wmax := (mem_Icc.mp hW).2
    have ho0r : ‖complexify (fun l => t.1 (Fin.castSucc l)) - Z.T.o0‖ ≤ Z.T.δ / 4 := by
      have e1 : complexify (fun l => t.1 (Fin.castSucc l)) - Z.T.o0 =
          complexify ((fun l => t.1 (Fin.castSucc l)) - q) := by
        rw [hT0]
        ext l
        simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
      rw [e1, norm_complexify]
      have e2 : ‖(fun l => t.1 (Fin.castSucc l)) - q‖ ≤ frameDelta F / 8 := hcord
      have e3 : frameDelta F / 8 ≤ Z.T.δ / 4 := by
        have hd := Z.T.δ_pos
        linarith [hδ]
      exact le_trans e2 e3
    have hAmax : |t.1 (Fin.last _)| + ρη ≤ sl + 1 := by
      have h1 : |t.1 (Fin.last _)| ≤ sl := hcpc
      linarith
    have hA : 0 < sl + 1 := by linarith
    obtain ⟨ρX, hρXd⟩ : ∃ ρX : ℝ, ρX = frameRF F * Real.exp (-(Z.T.layerExp t.2.2
        ρη slack (1 / 8))) := ⟨_, rfl⟩
    have hρX0 : 0 < ρX := by
      rw [hρXd]
      exact mul_pos (frameRF_pos F) (Real.exp_pos _)
    have hfast : ρX * Real.exp (Z.T.layerExp t.2.2 ρη slack (1 / 8)) ≤ Z.T.rF := by
      rw [hρXd, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      exact hrF
    have hspread : Z.T.slowSpread t.2.2 ρη slack (1 / 8) ≤ frameBetaMax F * 1 := by
      unfold L3Setup.slowSpread
      rw [hβm]
      apply mul_le_mul_of_nonneg_left _ hβ0
      have h1 : |t.2.2| * slack ≤ 1 / 8 := by
        rw [abs_of_nonneg hW0]
        nlinarith
      have h2 : ρη * (1 + slack) ≤ 1 / 4 * (1 + 1 / 8) :=
        mul_le_mul hρη2 (by linarith) (by linarith) (by norm_num)
      linarith
    have hslow : ∀ s, (|t.2.1 s| + ρη) * Real.exp
        (max 0 ((I.β (I.τ (.inr (.inr s))) : ℝ) * (I.κ : ℝ) * t.2.2) +
        Z.T.slowSpread t.2.2 ρη slack (1 / 8)) < Z.T.r0 := by
      intro s
      have hes := hesc s
      have hrate : |slowRate I s| ≤ frameBetaMax F := by
        unfold slowRate
        rw [abs_mul, hβI, ← hβm]
        have h1 := Z.T.β_le (I.τ (.inr (.inr s)))
        have h2 := abs_nonneg (Z.T.β (I.τ (.inr (.inr s))))
        nlinarith
      have hmax : max 0 (slowRate I s * t.2.2) ≤ frameBetaMax F * Wmax := by
        refine max_le (mul_nonneg hβ0 hWmax) ?_
        have h1 := le_abs_self (slowRate I s)
        nlinarith
      have hg1 : 1 ≤ Real.exp (max 0 (slowRate I s * t.2.2)) :=
        Real.one_le_exp (le_max_left _ _)
      have hg2 : Real.exp (max 0 (slowRate I s * t.2.2)) ≤
          Real.exp (frameBetaMax F * Wmax) := Real.exp_le_exp.mpr hmax
      have hsum : (|t.2.1 s| + ρη) * Real.exp (max 0 (slowRate I s * t.2.2)) ≤
          frameRhoX3 F / 4 := by
        have h1 : ρη * Real.exp (max 0 (slowRate I s * t.2.2)) ≤ frameRhoX3 F / 8 :=
          le_trans (mul_le_mul_of_nonneg_left hg2 hρη0.le) hρη3
        nlinarith
      have hrho : frameRhoX3 F / 4 * Real.exp (frameBetaMax F * 1) ≤ frameR0 F / 4 := by
        unfold frameRhoX3
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one]
        have := min_le_left (frameR0 F) (frameRF F)
        linarith
      have hsp : Real.exp (Z.T.slowSpread t.2.2 ρη slack (1 / 8)) ≤
          Real.exp (frameBetaMax F * 1) := Real.exp_le_exp.mpr hspread
      have e : (|t.2.1 s| + ρη) * Real.exp
          (max 0 ((I.β (I.τ (.inr (.inr s))) : ℝ) * (I.κ : ℝ) * t.2.2) +
          Z.T.slowSpread t.2.2 ρη slack (1 / 8)) =
          ((|t.2.1 s| + ρη) * Real.exp (max 0 (slowRate I s * t.2.2))) *
          Real.exp (Z.T.slowSpread t.2.2 ρη slack (1 / 8)) := by
        rw [Real.exp_add]
        unfold slowRate
        ring
      rw [e]
      have hpos0 : 0 ≤ (|t.2.1 s| + ρη) * Real.exp (max 0 (slowRate I s * t.2.2)) := by
        positivity
      have hR0 := frameR0_pos F
      calc ((|t.2.1 s| + ρη) * Real.exp (max 0 (slowRate I s * t.2.2))) *
            Real.exp (Z.T.slowSpread t.2.2 ρη slack (1 / 8))
          ≤ frameRhoX3 F / 4 * Real.exp (frameBetaMax F * 1) :=
            mul_le_mul hsum hsp (Real.exp_pos _).le (by have := frameRhoX3_pos F; positivity)
        _ ≤ frameR0 F / 4 := hrho
        _ < frameR0 F := by linarith
        _ ≤ Z.T.r0 := hr0
    have hbase := LogLayerData.spec_base_zero (Z.T.layerData2 I hβI hκI hτs wL wL_pos
      wR wR_pos Da Da_pos (fun l => t.1 (Fin.castSucc l)) ho0r (t.1 (Fin.last _)) t.2.2
      t.2.1 (sl + 1) hA (1 / 8) (by norm_num) slack hslack0 ρη hρη0 hρη hAmax ρX hρX0
      hfast hslow)
    have hiR : (1 / 16 : ℝ) < (Z.T.layerData2 I hβI hκI hτs wL wL_pos
        wR wR_pos Da Da_pos (fun l => t.1 (Fin.castSucc l)) ho0r (t.1 (Fin.last _))
        t.2.2 t.2.1 (sl + 1) hA (1 / 8) (by norm_num) slack hslack0 ρη hρη0 hρη hAmax ρX
        hρX0 hfast hslow).spec.base.stateRadius := by
      show (1 / 16 : ℝ) < 1 / 8
      norm_num
    have hpR : ρη / 2 < (Z.T.layerData2 I hβI hκI hτs wL wL_pos
        wR wR_pos Da Da_pos (fun l => t.1 (Fin.castSucc l)) ho0r (t.1 (Fin.last _))
        t.2.2 t.2.1 (sl + 1) hA (1 / 8) (by norm_num) slack hslack0 ρη hρη0 hρη hAmax ρX
        hρX0 hfast hslow).spec.base.parameterRadius := by
      show ρη / 2 < ρη
      linarith
    obtain ⟨M, hpos, lib, -, -, -, -⟩ := l3_o_cell_rooms Z.T I hβI hκI hτs
      wL wL_pos wR wR_pos Da Da_pos (fun l => t.1 (Fin.castSucc l)) ho0r
      (t.1 (Fin.last _)) t.2.2 t.2.1 (sl + 1) hA (1 / 8) (by norm_num)
      slack hslack0 ρη hρη0 hρη hAmax ρX hρX0 hfast hslow hbase 1 1 (1 / 16) (ρη / 2)
      (by norm_num) (by norm_num) (by norm_num) hiR (by linarith) hpR
    have hC₁ : 0 < M.amp / 2 := by
      have := M.amp_pos
      linarith
    obtain ⟨Δ, hΔ, hcap⟩ := trim_length_exists am mB₀ (M.amp / 2) ham hmB₀ hC₁
    exact ⟨⟨t, Z.T.layerData2 I hβI hκI hτs wL wL_pos
        wR wR_pos Da Da_pos (fun l => t.1 (Fin.castSucc l)) ho0r (t.1 (Fin.last _))
        t.2.2 t.2.1 (sl + 1) hA (1 / 8) (by norm_num) slack hslack0 ρη hρη0 hρη hAmax ρX
        hρX0 hfast hslow, rfl, rfl, rfl, rfl, rfl, rfl, M, hpos, lib, Δ, hΔ, hcap,
        M.pSlack, M.pSlack_pos, le_rfl⟩, rfl⟩
  choose B hBt using hcell
  have hsub : l3OneSet F I q sl y1 Wmax ⊆
      ⋃ t : l3OneSet F I q sl y1 Wmax, Metric.ball (B t.1 t.2).t (B t.1 t.2).rad := by
    intro t₀ ht₀
    rw [mem_iUnion]
    refine ⟨⟨t₀, ht₀⟩, ?_⟩
    rw [mem_ball, (hBt t₀ ht₀), dist_self]
    exact (B t₀ ht₀).rad_pos
  obtain ⟨s, hcover⟩ := IsCompact.elim_finite_subcover
    (l3OneSet_compact F I q sl y1 Wmax hsl0 hy10)
    (fun t : l3OneSet F I q sl y1 Wmax => Metric.ball (B t.1 t.2).t (B t.1 t.2).rad)
    (fun t => isOpen_ball) hsub
  refine ⟨s.toList.map (fun t => B t.1 t.2), fun t₀ ht₀ => ?_⟩
  have hmem := hcover ht₀
  simp only [mem_iUnion] at hmem
  obtain ⟨t, hmem_t, hball⟩ := hmem
  exact ⟨B t.1 t.2, List.mem_map.mpr
    ⟨t, Finset.mem_toList.mpr (Finset.mem_coe.mp hmem_t), rfl⟩, hball⟩

end Hilbert16.TerminalAnnuli
