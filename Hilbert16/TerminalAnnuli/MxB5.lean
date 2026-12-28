import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedShort
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxB4
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortAdm
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Straightened short letters: system points over admitted base points

Over an admitted base point of a short mixed letter, the system point with
the graph values lies in the admitted set: the slow-curve points lie in the
ball of the shift (chart domains of the straightened atlas), the rescaled
average argument in the ball of the average (inverse ball of the base), and
the passage tower margins are positive for fitted step boxes. The output tie
is the mismatch of the letter.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

theorem complexify_mem_ball {n : ℕ} (x c : Space n) (ρ : ℝ)
    (h : complexify x ∈ ball (complexify c) ρ) : x ∈ ball c ρ := by
  rw [mem_ball, dist_eq_norm] at h ⊢
  have e : complexify x - complexify c = complexify (x - c) := by
    funext l; simp [complexify]
  rw [e, norm_complexify] at h
  exact h

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (M1 : MixedRoom D.spec) (Lmax : ℝ)
variable (R : ℝ) (hR : 0 < R) (B : StepBox D.spec) (Nst : ℕ)

local notation "Q" => mbQ L0 hu i j N Z

/-- Fitted passage data of a short mixed letter. -/
structure MxFit : Prop where
  f : GFit B Nst M1 Lmax R
  d : ∀ l : Fin mR, (D.κ : ℝ) ≠ 0 →
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * Lmax) ≤ R * |(D.κ : ℝ)|

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

/-- The auxiliary tie values over a base point. -/
abbrev mbVA : Space 3 := fun q => (mbψB L0 hu i j N Z q).eval
  (mbPt L0 hu i j N Z xp e (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
    (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e)) 0 0)

/-- The system point over a base point. -/
abbrev mbZA : Space (mbDim L0 hu i j N Z) :=
  mbPt L0 hu i j N Z xp e (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
    (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e)) (mbVA L0 hu i j N Z xp e) 0

theorem mbVA_vals :
    mbVA L0 hu i j N Z xp e 0 = gΥL (G := Z.G) i (Fin.append xp e) ∧
    mbVA L0 hu i j N Z xp e 1 = gΥR (G := Z.G) j (Fin.append xp e) ∧
    mbVA L0 hu i j N Z xp e 2 = gPhat Z.G i Z.T Z.L (l3aq (shortAtlas L0 hu) N) (Fin.append xp e) :=
  ⟨mbSt_left L0 hu i j N Z xp e _ _ 0 0, mbSt_right L0 hu i j N Z xp e _ _ 0 0,
    mbPhat_eq L0 hu i j N Z xp e _ _ 0 0⟩

theorem mb_room :
    bundleRoom ((mbXd L0 hu i j N Z).bundle (Qc := Q) D R hR) (mbZA L0 hu i j N Z xp e) =
      gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D (Fin.append xp e) := by
  obtain ⟨h0, -, h2⟩ := mbVA_vals L0 hu i j N Z xp e
  rw [ArgsData.bundleRoom_eq]
  simp only [mbXd, SForm.eval, mbZA, mbPt, lgPt_tie, lgPt_b, lgPt_p, one_mul, add_zero]
  rw [h0, h2, mb_lg0, mb_lg2]
  have ho : (fun t => xp (mbLO L0 hu N Z t)) = gord (G := Z.G) (Fin.append xp e) := by
    funext t; rw [mb_gord]
  have hc : (fun c => xp (mbLC L0 hu N Z c)) = gchi (G := Z.G) (Fin.append xp e) := by
    funext c; rw [mb_gchi]
  rw [ho, hc]
  rfl

variable {M1 Lmax}

theorem mbZA_extB (hx : Fin.append xp e ∈ gMxBase Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D M1 Lmax) :
    mbZA L0 hu i j N Z xp e ∈ mbExtB L0 hu i j N Z := by
  obtain ⟨⟨⟨hch, hψ⟩, -⟩, -, -⟩ := hx
  have hshift : ∀ (jj : Fin L0.count) (x : Space (l3ParamCount (shortAtlas L0 hu)
      (k := N.factor.ordinaryCount) (r := N.profiles.count) + 2)),
      x ∈ Z.G.domain jj → shiftReal (shortAtlas L0 hu) Z.T jj x ∈
        ball (shiftOp Z.T).center (shiftOp Z.T).radius := by
    intro jj x hx
    have h := hx.2.1
    apply complexify_mem_ball
    rw [shiftOp_center, shiftOp_radius, complexify_w0Real]
    convert h using 1
    exact (shiftpt_eq (shortAtlas L0 hu) Z.T jj x).symm
  refine ⟨?_, ?_, ?_⟩
  · refine (ballM_iff _ _ (shiftOp Z.T).radius_positive _).mpr ?_
    rw [mbSArgs_eval, mbSPt_left]
    exact hshift i _ hch.1
  · refine (ballM_iff _ _ (shiftOp Z.T).radius_positive _).mpr ?_
    rw [mbSArgs_eval, mbSPt_right]
    exact hshift j _ hch.2
  · refine (ballM_iff _ _ (bOp Z.T).radius_positive _).mpr ?_
    rw [mbBArgs_eval, mbYs_eq]
    simp only [lgPt_p]
    have ho : (fun l => xp (mbLO L0 hu N Z l)) = gord (G := Z.G) (Fin.append xp e) := by
      funext l; rw [mb_gord]
    rw [ho]
    apply bArg_mem
    have h := hψ
    simp only [mem_preimage, gPsiPt, complexifyLinear_apply] at h
    exact h

theorem mbZA_ext (hfit : MxFit N D M1 Lmax R B Nst)
    (hx : Fin.append xp e ∈ gMxBase Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D M1 Lmax) :
    mbZA L0 hu i j N Z xp e ∈ mbExt L0 hu i j N Z D R hR B Nst := by
  refine ⟨mbZA_extB L0 hu i j N Z D xp e hx, ?_⟩
  have hroom := mb_room L0 hu i j N Z D R hR xp e
  have hdom : gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D (Fin.append xp e) ∈
      M1.domain := hx.2.1
  have hlen : gLen (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count) i j
      (Fin.append xp e) < Lmax := hx.2.2
  have hroom' : bundleRoom (mbTw L0 hu i j N Z D R hR).G (mbZA L0 hu i j N Z xp e) =
      gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D (Fin.append xp e) := hroom
  refine gV_actual _ B Nst M1 Lmax hfit.f _ (by rw [hroom']; exact hdom) ?_ ?_
  · rw [hroom']
    simp only [gMxBranch, argsFrom_length]
    exact hlen
  · intro l
    obtain ⟨hL0, hW0, hWs, -⟩ := hdom
    have hL0' : 0 < sLen D.spec (gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D
      (Fin.append xp e)) := hL0
    have hW0' : 0 < sSl D.spec (gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D
      (Fin.append xp e)) := hW0
    have hWs' : sSl D.spec (gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D
        (Fin.append xp e)) < M1.maxSlope * sLen D.spec (gMxBranch Z.G i j Z.T Z.L
          (l3aq (shortAtlas L0 hu) N) D (Fin.append xp e)) := hWs
    have eL : sLen D.spec (gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D
        (Fin.append xp e)) = gLen (G := Z.G) (k := N.factor.ordinaryCount)
          (r := N.profiles.count) i j (Fin.append xp e) := by
      simp only [gMxBranch, argsFrom_length]; rfl
    have eW : sSl D.spec (gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D
        (Fin.append xp e)) = (D.κ : ℝ) * (gPhat Z.G i Z.T Z.L (l3aq (shortAtlas L0 hu) N)
          (Fin.append xp e) * gLen (G := Z.G) (k := N.factor.ordinaryCount)
            (r := N.profiles.count) i j (Fin.append xp e)) := by
      simp only [gMxBranch, argsFrom_slope]; unfold gLen; ring
    rw [eL] at hL0' hWs'
    obtain ⟨h0, -, h2⟩ := mbVA_vals L0 hu i j N Z xp e
    have ed : ((mbTw L0 hu i j N Z D R hR).DR l).eval (mbZA L0 hu i j N Z xp e) =
        (D.β (D.σ (.inr l)) : ℝ) * (gPhat Z.G i Z.T Z.L (l3aq (shortAtlas L0 hu) N)
          (Fin.append xp e) * gLen (G := Z.G) (k := N.factor.ordinaryCount)
            (r := N.profiles.count) i j (Fin.append xp e)) := by
      simp only [mbTw, ArgsData.tower, ArgsData.driftE, ArgsData.A0e, ArgsData.lenE, mbXd,
        SForm.expr_eval, SForm.eval, TerminalExpression.eval, mbZA, mbPt, lgPt_b, lgPt_tie]
      rw [h2, mb_lg0, mb_lg2]
      unfold gLen
      ring
    rw [ed]
    exact drift_abs_lt hR eW hW0' hWs' hlen hL0' (hfit.d l)

theorem mb_out (hfit : MxFit N D M1 Lmax R B Nst)
    (hx : Fin.append xp e ∈ gMxBase Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D M1 Lmax) :
    (mbOutPsi L0 hu i j N Z D R hR B Nst).eval (mbZA L0 hu i j N Z xp e) =
      gMxMismatch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D M1 (Fin.append xp e) := by
  have hroom := mb_room L0 hu i j N Z D R hR xp e
  have hdom : gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D (Fin.append xp e) ∈
      M1.domain := hx.2.1
  have hlen : gLen (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count) i j
      (Fin.append xp e) < Lmax := hx.2.2
  have hms : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  have eL : sLen D.spec (gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D
      (Fin.append xp e)) = gLen (G := Z.G) (k := N.factor.ordinaryCount)
        (r := N.profiles.count) i j (Fin.append xp e) := by
    simp only [gMxBranch, argsFrom_length]; rfl
  have hit : (mbIt L0 hu i j N Z D R hR B Nst).eval (mbZA L0 hu i j N Z xp e) =
      M1.kernel.transfer (gMxBranch Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D
        (Fin.append xp e)) := by
    refine iterTransferX B _ R hR Nst hfit.f.N_pos M1 _ hdom _ hroom ?_ ?_ hfit.f.amp
      hfit.f.param ?_
    · rw [eL]; exact lt_of_lt_of_le hlen hfit.f.len
    · rw [eL]
      exact le_trans (mul_le_mul_of_nonneg_left hlen.le hms.le) hfit.f.slope
    · have := hfit.f.state
      have hz : 0 ≤ B.wZ := by
        have h1 := M1.inRad_pos
        have h2 := M1.inRad_small
        linarith
      linarith
  obtain ⟨h0, h1, h2⟩ := mbVA_vals L0 hu i j N Z xp e
  simp only [mbOutPsi, TerminalExpression.eval, mbZA, mbPt, lgPt_b, lgPt_tie]
  rw [show (mbIt L0 hu i j N Z D R hR B Nst).eval _ = _ from hit, h0, h1, h2, mb_lg0, mb_lg2]
  unfold gMxMismatch gLen
  ring

#print axioms mbZA_ext
#print axioms mb_out

end Hilbert16.TerminalAnnuli
