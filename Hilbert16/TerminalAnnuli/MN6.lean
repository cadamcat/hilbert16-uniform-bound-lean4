import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.CompIn6
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LMData
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LMLetter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerMargins
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MN1
import Hilbert16.TerminalAnnuli.MN2
import Hilbert16.TerminalAnnuli.MN3
import Hilbert16.TerminalAnnuli.MN4
import Hilbert16.TerminalAnnuli.MN5
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.RoomMargins
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepAct
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Chained mixed letters: letter systems

The letter-specific data of a chained mixed letter over the literal atlas
of a presentation, its terminal letter system, and existence of fitted step
boxes for every positive trim length and large rooms with state room to
spare.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR uL uR oL oR : ℕ}
variable (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
variable (M : MixedRoom D.spec)
  (libM : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
variable (MU : LayerRoom LU.spec) (hthrU : 0 < MU.thr)
  (libU : RetestablePrimitiveLibrary (.layer LU.spec (MU.certificate hthrU)))
variable (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
variable (MO : LayerRoom LO.spec) (hthrO : 0 < MO.thr)
  (libO : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthrO)))
variable (Δ ΔW κr : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R1 : ℝ) (hR1 : 0 < R1) (R2 : ℝ) (hR2 : 0 < R2)
  (R3 : ℝ) (hR3 : 0 < R3)
variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

local notation "Q" => mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
local notation "NU" => mnU L0 hu N Z uL uR
local notation "NM" => mnM N mL mR
local notation "NO" => mnO L0 hu N Z oL oR
local notation "XX" => Fin.append xp e
local notation "AQ" => l3aq (shortAtlas L0 hu) N

/-- Graph points over the admitted base lie in the admitted set. The later
blocks are the library argument points. -/
theorem mnExt_actual (hfit : MnFit L0 hu N Z D M1 M2 LU LO Δ Bf Nf Rf Bb Nb Rb R1 R2 R3)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hR3 : 0 < R3) (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (vc : Space NU) (vd : Space NM) (w : Space (NO + 1))
    (hvc : vc = gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (hvd : vd = gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) :
    mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w ∈
      mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf
        Bb Nb Rb hRb R1 R2 R3 := by
  have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.1.1.2.1
  have hxU : gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX ∈ MU.domain := hx.1.1.2
  have hxM : gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX ∈ M.domain := hx.1.2
  have hC := mnExtC_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 xp e hfit hR1 hΔ hx vc vd w
  have eC : (fun q => mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr xp e vc vd w (mnC L0 hu i j N Z q)) =
      gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX := by
    rw [hvc]
    funext q
    exact mnC_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w q
  have hU : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) :=
    (lroomM_iff (Qc := Q) _ MU _).mpr (eC.symm ▸ hxU)
  have eXD : (mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) +
        MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) := by
    rw [hvc]
    exact mnXD_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf xp e hfit.fF hΔ hxF hxU vd w
  have hballM : ∀ ι, 0 < (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R2 ι).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) := by
    have hb1 := transfer_abs_lt M1 _ hxF
    have hbU := mnMU_transfer_bound L0 hu N Z LU MU hxU
    have hXDle : |M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) +
        MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)| ≤
        (D.spec.stateRadius + |D.spec.stateCenter|) +
          (|LU.spec.base.stateCenter| + LU.spec.base.stateBound) :=
      le_trans (abs_add_le _ _) (add_le_add hb1.le hbU)
    intro ι
    rcases ι with ⟨q, _ | _⟩ <;>
    · have hβ : |(D.β q : ℝ) * (M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) +
        MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX))| < R2 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hXDle (abs_nonneg _)) (hfit.ballM q)
      simp only [mnBallM, posOne_eval, negOne_eval]
      first
        | show 0 < 1 + ((D.β q : ℝ) *
          ((mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
            (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w)) *
          R2⁻¹)
        | show 0 < 1 + -1 * ((D.β q : ℝ) *
          ((mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
            (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w)) *
          R2⁻¹)
      rw [eXD]
      first
        | exact (ratePairs_of_abs hR2 hβ).2
        | exact (ratePairs_of_abs hR2 hβ).1
  have eD : (fun q => mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr xp e vc vd w (mnD L0 hu i j N Z q)) =
      gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX := by
    rw [hvd]
    funext q
    exact mnD_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w q
  have hM : ∀ ι, 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) :=
    (roomM_iff (Qc := Q) _ M _).mpr (eD.symm ▸ hxM)
  have eXE : (mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) +
        (MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) +
          M.kernel.transfer (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX)) := by
    rw [hvc, hvd]
    exact mnXE_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf xp e hfit.fF hΔ hxF hxU hxM w
  have hballO : ∀ ι, 0 < (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R3 ι).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) := by
    have hb1 := transfer_abs_lt M1 _ hxF
    have hbU := mnMU_transfer_bound L0 hu N Z LU MU hxU
    have hbM := transfer_abs_lt M _ hxM
    have hXEbd : |M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) +
        (MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) +
          M.kernel.transfer (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX))| ≤
        ((D.spec.stateRadius + |D.spec.stateCenter|) +
          (|LU.spec.base.stateCenter| + LU.spec.base.stateBound)) +
          (D.spec.stateRadius + |D.spec.stateCenter|) := by
      have h1 := abs_add_le (M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX))
        (MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) +
          M.kernel.transfer (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX))
      have h2 := abs_add_le (MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX))
        (M.kernel.transfer (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX))
      have h3 := add_le_add (add_le_add hb1.le hbU) hbM.le
      linarith
    intro ι
    rcases ι with ⟨q, _ | _⟩ <;>
    · have hβ : |((LO.I.β q : ℚ) : ℝ) * (M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) +
        (MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) +
          M.kernel.transfer (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX)))| < R3 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hXEbd (abs_nonneg _)) (hfit.ballO q)
      simp only [mnBallO, posOne_eval, negOne_eval]
      first
        | show 0 < 1 + (((LO.I.β q : ℚ) : ℝ) *
          ((mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
            (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w)) *
          R3⁻¹)
        | show 0 < 1 + -1 * (((LO.I.β q : ℚ) : ℝ) *
          ((mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
            (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w)) *
          R3⁻¹)
      rw [eXE]
      first
        | exact (ratePairs_of_abs hR3 hβ).2
        | exact (ratePairs_of_abs hR3 hβ).1
  exact ⟨⟨hC, hU, hballM⟩, hM, hballO⟩

/-- The third-stage graph values are the left library arguments. -/
theorem mnGraphVC (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0) :
    (fun q => (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
        (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
          (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
          (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
          (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
          (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0)) 0 0 0)) =
        gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr (Fin.append xp e) :=
      mnψC_vec L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e hF hΔ hxF hk 0 0 0

/-- The fourth-stage graph values are the middle library arguments. -/
theorem mnGraphVD (hNf : 0 < Nf) (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0) :
    (fun q => (mnψD (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 q).eval
        (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
          (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
          (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
          (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
          (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0))
          (fun q => (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
              (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
                (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
                  (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
                  (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
                  (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0)) 0 0 0)) 0 0)) =
        gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr (Fin.append xp e) := by
      have h2 := mnψD_vec L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ ΔW κr Bf Nf Rf hRf R2 hR2 xp e hNf hF hΔ hx hk 0 0
      have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.1.1.2.1
      funext q
      have eP : (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
          (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
          (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
          (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
          (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0))
          (fun q => (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
              (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
                (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
                  (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
                  (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
                  (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0)) 0 0 0)) 0 0) =
          (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
            (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr (Fin.append xp e)) 0 0) := by
        rw [mnGraphVC L0 hu i j N Z D M1 M libM LU MU hthrU libU LO MO hthrO libO
          Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e hF hΔ hxF hk]
      rw [eP]
      exact congrFun h2 q


/-- The kernel admission margins hold at graph system points. -/
theorem mnAdmW (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (vc : Space NU) (vd : Space NM)
    (hvc : vc = gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (hvd : vd = gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) :
    ∀ ι, 0 < (lroomM (Qc := Q) (mnArgIdx L0 hu i j N Z) MO ι).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd
        (fun q => (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb
          R3 hR3 q).eval
          (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd 0))) := by
  have hxM0 : gNMain Z.G i j Z.T Z.L AQ D M1 Δ LU MU M LO ΔW κr XX ∈ MO.domain := hx.2.1
  have hv := mnArgs_vec L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf R3 hR3 xp e hF hΔ hx hk 0
  rw [hvc, hvd]
  refine (lroomM_iff (Qc := Q) _ MO _).mpr ?_
  have eS := mnS_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
    (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX)
    (fun q => (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb
      R3 hR3 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) 0))
  have e1 : (fun q => mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
      (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX)
      (fun q => (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb
        R3 hR3 q).eval
        (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
          (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
          (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) 0))
      (mnArgIdx L0 hu i j N Z q)) =
      fun (q : Fin NO) => (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3
        q).eval
        (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
          (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
          (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) 0) := by
    funext qq
    show mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX)
        (fun q => (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb
          R3 hR3 q).eval
          (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
            (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
            (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) 0))
        (mnS L0 hu i j N Z (Fin.castAdd 1 qq)) = _
    rw [eS]
    simp only [mnψE, Fin.append_left]
  exact cast (congrArg (fun v => v ∈ MO.domain) (e1.trans hv)).symm hxM0

/-- Kernel-argument ties evaluated at graph system points. -/
theorem mnArgEval (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (vc : Space NU) (vd : Space NM) (w : Space (NO + 1))
    (hvc : vc = gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (hvd : vd = gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX)
    (q : Fin NO) :
    (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gNMain Z.G i j Z.T Z.L AQ D M1 Δ LU MU M LO ΔW κr XX q := by
  rw [hvc, hvd]
  exact congrFun (mnArgs_vec L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf R3 hR3 xp e hF hΔ hx hk w) q

/-- Output tie evaluated at graph system points. -/
theorem mnOutEval (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hB : GFit Bb Nb M2 (2 * Δ) Rb)
    (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (vc : Space NU) (vd : Space NM) (w : Space (NO + 1))
    (hvc : vc = gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (hvd : vd = gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) :
    (mnOut (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf Bb Nb Rb hRb).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gNOutput Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M ΔW κr XX := by
  rw [hvc, hvd]
  exact mnOut_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb xp e hF hB hΔ hx hk w

set_option synthInstance.maxSize 256 in
/-- The letter-specific data of a chained mixed letter. -/
def mnInput (hfit : MnFit L0 hu N Z D M1 M2 LU LO Δ Bf Nf Rf Bb Nb Rb R1 R2 R3)
    (hΔ : 0 < Δ) :
    LMInput L0 hu i j (3 + 3) NU NM NO (mbι L0 hu N Z)
      (gNPresentation Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr) where
  cc := 3
  Qc := Q
  ExtB := mnExtB L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr
  ExtB_open := mnExtB_open L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr
  ExtC := mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf
    Bb Nb Rb hRb R1
  ExtC_open := mnExtC_open L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 hfit.fF.N_pos hfit.fB.N_pos
  ExtD := mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf
    Bb Nb Rb hRb R1 R2
  ExtD_open := mnExtD_open L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 hfit.fF.N_pos hfit.fB.N_pos
  Ext := mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf
    Bb Nb Rb hRb R1 R2 R3
  Ext_open := mnExt_open L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hfit.fF.N_pos hfit.fB.N_pos
  subC := mnSubC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 hfit.fF.N_pos hfit.fB.N_pos
  subD := mnSubD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 hfit.fF.N_pos hfit.fB.N_pos
  subE := mnSubE L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hfit.fF.N_pos hfit.fB.N_pos
  ψB := mnψB L0 hu i j N Z Δ ΔW κr
  ψC := mnψC L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1
  ψD := mnψD L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2
  ψE := mnψE L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb R3 hR3
  ψB_reg := mnψB_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr
  ψC_reg := mnψC_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R1 hR1 hfit.fF.N_pos hfit.fB.N_pos
  ψD_reg := mnψD_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 hR2 hfit.fF.N_pos hfit.fB.N_pos
  ψ_reg := mnψE_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hR3 hfit.fF.N_pos hfit.fB.N_pos
  ψB_inv := fun xp e bi bj lg vb vc vd w vb' vc' vd' w' q =>
    mnψB_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e bi bj lg
      vb vb' vc vc' vd vd' w w' q
  ψC_inv := fun xp e bi bj lg vb vc vd w vc' vd' w' q =>
    mnψC_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e bi bj lg hfit.fF.N_pos vb vc vc' vd vd' w w' q
  ψD_inv := fun xp e bi bj lg vb vc vd w vd' w' q =>
    mnψD_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R2 hR2 xp e bi bj lg hfit.fF.N_pos vb vc vd vd' w w' q
  ψ_inv := fun xp e bi bj lg vb vc vd w w' q =>
    mnψE_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R3 hR3 xp e bi bj lg
      hfit.fF.N_pos hfit.fB.N_pos vb vc vd w w' q
  ExtB_inv := fun xp e bi bj lg vb vc vd w vb' vc' vd' w' h =>
    mnExtB_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      κr xp e bi bj lg vb vb' vc vc' vd vd' w w' h
  ExtC_inv := fun xp e bi bj lg vb vc vd w vc' vd' w' h =>
    mnExtC_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 xp e bi bj lg hfit.fF.N_pos hfit.fB.N_pos vb vc vc' vd vd'
      w w' h
  ExtD_inv := fun xp e bi bj lg vb vc vd w vd' w' h =>
    mnExtD_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 xp e bi bj lg hfit.fF.N_pos hfit.fB.N_pos vb vc vd vd'
      w w' h
  Ext_inv := fun xp e bi bj lg vb vc vd w w' h =>
    mnExt_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 xp e bi bj lg hfit.fF.N_pos hfit.fB.N_pos vb vc vd
      w w' h
  Adm := mnAdm L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
  Adm_open := mnAdm_open L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
  T0 := mnT0 L0 hu i j N Z
  T0_reg := fun z _ hA => mnT0_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO z hA
  T0_eval := fun xp e bi bj lg vb vc vd w _ _ => mnT0_eval L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO xp e bi bj lg vb vc vd w
  kernel_adm := fun xp e bi bj lg vb vc vd w hA => by
    have h := mnAdm_args L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO _ hA
    simp only [mnArgIdx, mnS, lmPt_s2] at h
    exact h
  mCount := Fintype.card (mnMIdx (N.factor.ordinaryCount + Z.S0.card) mL mR
    N.factor.ordinaryCount N.profiles.count Nf Nb LU.spec D.spec)
  m := fun q => mnMargin L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr
    Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ((Fintype.equivFin _).symm q)
  m_reg := fun z hz q => mnM_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hfit.fF.N_pos hfit.fB.N_pos z hz _
  m_pos := fun z hz q => mnM_pos L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hfit.fF.N_pos hfit.fB.N_pos z hz _
  complete := fun zs b _ hlim hm => mnExt_complete L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hfit.fF.N_pos hfit.fB.N_pos zs b hlim
    fun ι => by
      obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
      exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := Fintype.card (LRoomIdx LO.spec)
  am := fun q => lroomM (Qc := Q) (mnArgIdx L0 hu i j N Z) MO ((Fintype.equivFin _).symm q)
  am_reg := fun z _ q => lroomM_regular _ MO z _
  am_pos := fun z hz q => hz _
  am_complete := fun zs b _ hlim hm ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    refine pos_of_limit ((lroomM_cont (Qc := Q) _ MO ι).continuousAt) hlim ⟨c, hc, fun n => ?_⟩
    have := h n
    simp only [Equiv.symm_apply_apply] at this
    exact this
  base_charts := fun x hx => by
    rw [← blk_append_eq x] at hx ⊢
    have hch : Fin.append (blk1 _ 4 x) (blk2 _ 4 x) ∈ genChartSet (G := Z.G) i j :=
      hx.1.1.1.1.1.1.1
    refine ⟨?_, ?_⟩
    · rw [← mb_cpt_left]; exact hch.1.1
    · rw [← mb_cpt_right]; exact hch.2.1
  act_ext := fun xp e hx => by
    have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ (Fin.append xp e) ∈ M1.domain := hx.1.1.1.2.1
    have hk : κr * gPhat Z.G i Z.T Z.L AQ (Fin.append xp e) ≠ 0 :=
      ne_of_gt hx.1.1.1.1.2
    have hvc : (fun q => (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
        (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
          (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
          (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
          (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
          (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0)) 0 0 0)) =
        gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr (Fin.append xp e) :=
      mnψC_vec L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e hfit.fF hΔ hxF hk 0 0 0
    have hvd : (fun q => (mnψD (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 q).eval
        (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
          (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
          (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
          (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
          (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0))
          (fun q => (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
              (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
                (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
                  (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
                  (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
                  (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0)) 0 0 0)) 0 0)) =
        gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr (Fin.append xp e) := by
      have h2 := mnψD_vec L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ ΔW κr Bf Nf Rf hRf R2 hR2 xp e hfit.fF.N_pos hfit.fF hΔ hx hk 0 0
      funext q
      have eP : (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
          (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
          (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
          (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
          (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0))
          (fun q => (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
            (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
              (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
              (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
              (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
              (fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
                (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
                  (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
                  (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
                  (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) 0 0 0 0)) 0 0 0)) 0 0) =
          (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
            (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr (Fin.append xp e)) 0 0) := by
        rw [hvc]
      rw [eP]
      exact congrFun h2 q
    exact mnExt_actual L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 xp e hfit hR1 hR2 hR3 hΔ hx _ _ 0
      hvc hvd
  act_adm := fun xp e hx => by
    have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ (Fin.append xp e) ∈ M1.domain := hx.1.1.1.2.1
    have hk : κr * gPhat Z.G i Z.T Z.L AQ (Fin.append xp e) ≠ 0 :=
      ne_of_gt hx.1.1.1.1.2
    have hvc := mnGraphVC L0 hu i j N Z D M1 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e hfit.fF hΔ hxF hk
    have hvd := mnGraphVD L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1 R2 hR2 xp e hfit.fF.N_pos hfit.fF hΔ hx hk
    exact mnAdmW L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R3 hR3 xp e hfit.fF hΔ hx hk _ _ hvc hvd
  arg_id := fun xp e hx q => by
    have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ (Fin.append xp e) ∈ M1.domain := hx.1.1.1.2.1
    have hk : κr * gPhat Z.G i Z.T Z.L AQ (Fin.append xp e) ≠ 0 :=
      ne_of_gt hx.1.1.1.1.2
    have hvc := mnGraphVC L0 hu i j N Z D M1 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e hfit.fF hΔ hxF hk
    have hvd := mnGraphVD L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1 R2 hR2 xp e hfit.fF.N_pos hfit.fF hΔ hx hk
    simp only [mnψE, Fin.append_left]
    exact mnArgEval L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R3 hR3 xp e hfit.fF hΔ hx hk _ _ _ hvc hvd _
  out_id := fun xp e hx => by
    have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ (Fin.append xp e) ∈ M1.domain := hx.1.1.1.2.1
    have hk : κr * gPhat Z.G i Z.T Z.L AQ (Fin.append xp e) ≠ 0 :=
      ne_of_gt hx.1.1.1.1.2
    have hvc := mnGraphVC L0 hu i j N Z D M1 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e hfit.fF hΔ hxF hk
    have hvd := mnGraphVD L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1 R2 hR2 xp e hfit.fF.N_pos hfit.fF hΔ hx hk
    simp only [mnψE, Fin.append_right]
    exact mnOutEval L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb xp e hfit.fF hfit.fB hΔ hx hk _ _ _ hvc hvd
def mnSystem (hfit : MnFit L0 hu N Z D M1 M2 LU LO Δ Bf Nf Rf Bb Nb Rb R1 R2 R3)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hR3 : 0 < R3) (hΔ : 0 < Δ) :
    TerminalLetterSystem (gNPresentation Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr) :=
  lmSystem L0 hu i j (3 + 3) NU NM NO (mbι L0 hu N Z)
    (mnInput L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R1 hR1 R2 hR2 R3 hR3 hfit hΔ)

variable {N Z D M1 M2 Δ}

theorem exists_mnFit (hΔ : 0 < Δ) (h1 : RoomFit M1) (h2 : RoomFit M2) :
    ∃ (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (_ : 0 < Rf) (Bb : StepBox D.reverse.spec) (Nb : ℕ)
      (Rb : ℝ) (_ : 0 < Rb) (R1 : ℝ) (_ : 0 < R1) (R2 : ℝ) (_ : 0 < R2) (R3 : ℝ) (_ : 0 < R3),
        MnFit L0 hu N Z D M1 M2 LU LO Δ Bf Nf Rf Bb Nb Rb R1 R2 R3 := by
  have h2Δ : 0 < 2 * Δ := by linarith
  set tF : Fin mR → ℝ := fun l =>
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Δ)) / |(D.κ : ℝ)|
  set tB : Fin mL → ℝ := fun l =>
    |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Δ)) / |(D.reverse.κ : ℝ)|
  have hms1 : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  have hms2 : 0 < M2.maxSlope := by
    linarith [M2.maxSlope_large, D.reverse.spec.slopeLimit_nonnegative]
  have htF : ∀ l, 0 ≤ tF l := fun l => by simp only [tF]; positivity
  have htB : ∀ l, 0 ≤ tB l := fun l => by simp only [tB]; positivity
  obtain ⟨Bf, Nf, Rf, hRf0, hF⟩ := exists_gFit M1 (2 * Δ) (∑ l, tF l) h2Δ
    (Finset.sum_nonneg fun l _ => htF l) h1
  obtain ⟨Bb, Nb, Rb, hRb0, hB⟩ := exists_gFit M2 (2 * Δ) (∑ l, tB l) h2Δ
    (Finset.sum_nonneg fun l _ => htB l) h2
  have hRf : 0 < Rf := lt_of_le_of_lt (Finset.sum_nonneg fun l _ => htF l) hRf0
  have hRb : 0 < Rb := lt_of_le_of_lt (Finset.sum_nonneg fun l _ => htB l) hRb0
  set tU : Fin N.profiles.count → ℝ := fun q =>
    |((LU.I.β q : ℚ) : ℝ)| * (D.spec.stateRadius + |D.spec.stateCenter|)
  have htU : ∀ q, 0 ≤ tU q := fun q => by
    have := D.spec.stateRadius_positive
    simp only [tU]; positivity
  set tM : Fin N.profiles.count → ℝ := fun q =>
    |(D.β q : ℝ)| * ((D.spec.stateRadius + |D.spec.stateCenter|) +
      (|LU.spec.base.stateCenter| + LU.spec.base.stateBound))
  have htM : ∀ q, 0 ≤ tM q := fun q => by
    have hR := D.spec.stateRadius_positive
    have hb : 0 ≤ LU.spec.base.stateBound := LU.spec.base.stateBound_positive.le
    simp only [tM]; positivity
  set tO : Fin N.profiles.count → ℝ := fun q =>
    |((LO.I.β q : ℚ) : ℝ)| * (((D.spec.stateRadius + |D.spec.stateCenter|) +
      (|LU.spec.base.stateCenter| + LU.spec.base.stateBound)) +
        (D.spec.stateRadius + |D.spec.stateCenter|))
  have htO : ∀ q, 0 ≤ tO q := fun q => by
    have hR := D.spec.stateRadius_positive
    have hb : 0 ≤ LU.spec.base.stateBound := LU.spec.base.stateBound_positive.le
    simp only [tO]; positivity
  have hsU := Finset.sum_nonneg (fun q (_ : q ∈ Finset.univ) => htU q)
  have hsM := Finset.sum_nonneg (fun q (_ : q ∈ Finset.univ) => htM q)
  have hsO := Finset.sum_nonneg (fun q (_ : q ∈ Finset.univ) => htO q)
  refine ⟨Bf, Nf, Rf, hRf, Bb, Nb, Rb, hRb, 1 + ∑ q, tU q, by linarith,
    1 + ∑ q, tM q, by linarith, 1 + ∑ q, tO q, by linarith, ⟨hF, hB, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l hκ
    have hκp : 0 < |(D.κ : ℝ)| := abs_pos.mpr hκ
    have hle : tF l ≤ Rf := le_trans (Finset.single_le_sum (fun l _ => htF l) (Finset.mem_univ l))
      hRf0.le
    have e : |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Δ)) = tF l * |(D.κ : ℝ)| := by
      simp only [tF]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hle hκp.le
  · intro l hκ
    have hκp : 0 < |(D.reverse.κ : ℝ)| := abs_pos.mpr hκ
    have hle : tB l ≤ Rb := le_trans (Finset.single_le_sum (fun l _ => htB l) (Finset.mem_univ l))
      hRb0.le
    have e : |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Δ)) =
        tB l * |(D.reverse.κ : ℝ)| := by
      simp only [tB]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hle hκp.le
  · intro q
    have := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => htU q) (Finset.mem_univ q)
    show tU q < _
    linarith
  · intro q
    have := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => htM q) (Finset.mem_univ q)
    show tM q < _
    linarith
  · intro q
    have := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => htO q) (Finset.mem_univ q)
    show tO q < _
    linarith

include libM libU libO in
/-- Every chained mixed letter over a literal atlas, with positive trim
lengths, large rooms with state room to spare and the libraries of its three
kernels, has a terminal letter system. -/
theorem n_system_exists (hΔ : 0 < Δ) (hΔW : 0 < ΔW) (h1 : RoomFit M1) (h2 : RoomFit M2) :
    Nonempty (TerminalLetterSystem
      (gNPresentation Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)) := by
  obtain ⟨Bf, Nf, Rf, hRf, Bb, Nb, Rb, hRb, R1, hR1, R2, hR2, R3, hR3, hfit⟩ :=
    exists_mnFit L0 hu LU LO hΔ h1 h2
  exact ⟨mnSystem L0 hu i j N Z D M1 M2 M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hfit hR1 hR2 hR3 hΔ⟩

#print axioms n_system_exists

end Hilbert16.TerminalAnnuli
