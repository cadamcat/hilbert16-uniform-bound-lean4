import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerMargins
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MH1
import Hilbert16.TerminalAnnuli.MH3
import Hilbert16.TerminalAnnuli.MN1
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.RoomMargins
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Chained mixed letters: admitted sets, margins and regularity

The auxiliary admitted set: the operation balls and a positive signed
straightened slope. The first-stage set adds both clock-trim towers and the
exponential balls of the forward trim transfer. The second-stage set adds
the left one-rate library domain and the exponential balls of the middle
transfer. The admitted set adds the backward trim tower, the middle mixed
library domain and the exponential balls of the last transfer. The ties of
each stage are regular on their set, and the sets are open and complete for
finitely many margins.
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

local notation "Q" => mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
local notation "DIM" => mnDim L0 hu i j N Z mL mR uL uR oL oR
local notation "NU" => mnU L0 hu N Z uL uR
local notation "NM" => mnM N mL mR
local notation "NO" => mnO L0 hu N Z oL oR

/-- The margin index of the admitted set. -/
abbrev mnMIdx (K mL mR k r Nf Nb : ℕ) (SL : LayerSpec) (SM : MixedSpec) : Type :=
  (((((Fin K × Bool) ⊕ ((Fin K × Bool) ⊕ (Fin K × Bool))) ⊕ Unit) ⊕
    (((UIdx mL mR (k + 1) Nf ⊕ (Fin Nf ⊕ Fin Nf)) ⊕
      ((UIdx mR mL (k + 1) Nb ⊕ (Fin Nb ⊕ Fin Nb)) ⊕ (Fin r × Bool))))) ⊕
  (((LRoomIdx SL) ⊕ (Fin r × Bool)) ⊕ ((RoomIdx SM) ⊕ (Fin r × Bool))))

/-- The auxiliary admitted set: operation balls and a positive slope. -/
def mnExtB : Set (Space DIM) :=
  {z | z ∈ mhExtB L0 hu i j N Z 3 NU NM NO (Qc := Q) ∧
    0 < (mnKP (Qc := Q) L0 hu i j N Z κr).eval z}

#check @mnExtB

theorem mnKP_reg (z : Space DIM)
    (hz : z ∈ mhExtB L0 hu i j N Z 3 NU NM NO (Qc := Q)) :
    (mnKP (Qc := Q) L0 hu i j N Z κr).RegularAt z :=
  ⟨trivial, mhψ3_reg L0 hu i j N Z 3 NU NM NO (Qc := Q) z hz 2⟩

theorem mnKP_contAt (z : Space DIM)
    (hz : z ∈ mhExtB L0 hu i j N Z 3 NU NM NO (Qc := Q)) :
    ContinuousAt (fun z => (mnKP (Qc := Q) L0 hu i j N Z κr).eval z) z :=
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (mnKP_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr z hz)).continuousAt

theorem mnExtB_open : IsOpen (mnExtB L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr) := by
  have hc : ContinuousOn (fun z => (mnKP (Qc := Q) L0 hu i j N Z κr).eval z)
      (mhExtB L0 hu i j N Z 3 NU NM NO (Qc := Q)) := fun z hz =>
    (mnKP_contAt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr z hz).continuousWithinAt
  exact hc.isOpen_inter_preimage
    (mhExtB_open L0 hu i j N Z 3 NU NM NO (Qc := Q)) isOpen_Ioi

theorem mnψB_reg (z : Space DIM)
    (hz : z ∈ mnExtB L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr) (q : Fin (3 + 3)) :
    (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).RegularAt z := by
  have hK := mnKP_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr z hz.1
  have hne : (mnKP (Qc := Q) L0 hu i j N Z κr).eval z ≠ 0 := ne_of_gt hz.2
  have hP := mhψ3_reg L0 hu i j N Z 3 NU NM NO (Qc := Q) z hz.1 2
  refine Fin.addCases (fun q3 => ?_) (fun q' => ?_) q
  · simp only [mnψB, Fin.append_left]
    exact mhψ3_reg L0 hu i j N Z 3 NU NM NO (Qc := Q) z hz.1 q3
  · simp only [mnψB, Fin.append_right]
    fin_cases q'
    · exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨hK, hne⟩⟩⟩⟩
    · exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hK, hne⟩⟩⟩⟩⟩
    · exact ⟨⟨hP, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩, trivial⟩

section Reg

variable (hNf : 0 < Nf) (hNb : 0 < Nb)
include hNf

/-- The forward trim transfer is regular on its tower. -/
theorem mnXC_reg (z : Space DIM)
    (hz : z ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf) :
    (mnXC (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).RegularAt z :=
  (gV_reg (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf hNf Nf le_rfl).2 z hz

/-- The exponential-ball margins of the forward trim transfer. -/
def mnBallU : Fin N.profiles.count × Bool → TerminalExpression Q
  | (q, true) => negOne (.mul (.mul (.constant ((LU.I.β q : ℚ) : ℝ))
      (mnXC (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf)) (.constant R1⁻¹))
  | (q, false) => posOne (.mul (.mul (.constant ((LU.I.β q : ℚ) : ℝ))
      (mnXC (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf)) (.constant R1⁻¹))

theorem mnBallU_contAt (z : Space DIM)
    (hz : z ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf) (ι) :
    ContinuousAt (fun z => (mnBallU L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 ι).eval z) z := by
  have h := (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (mnXC_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hz)).continuousAt
  rcases ι with ⟨l, _ | _⟩
  · simp only [mnBallU, posOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add ((continuousAt_const.mul h).mul continuousAt_const)
  · simp only [mnBallU, negOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.mul h).mul continuousAt_const))

theorem mnBallU_lt (z : Space DIM)
    (hz : ∀ ι, 0 < (mnBallU L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 ι).eval z)
    (q : Fin N.profiles.count) :
    (fun _ : Fin 1 => ((LU.I.β q : ℚ) : ℝ) * (mnXC (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval z) ∈
      ball (expOp R1 hR1).center (expOp R1 hR1).radius := by
  have h0 := hz (q, true)
  have h1 := hz (q, false)
  simp only [mnBallU, negOne_eval, posOne_eval, TerminalExpression.eval] at h0 h1
  have habs := abs_lt_one_of_pairs _ h0 h1
  rw [abs_mul, abs_inv, abs_of_pos hR1, ← div_eq_mul_inv, div_lt_one hR1] at habs
  rw [expOp_mem]
  exact habs

/-- The left one-rate library arguments read admitted layer points. -/
theorem mnArgsU_mem (z : Space DIM)
    (hz : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z) :
    (fun q => z (mnC L0 hu i j N Z q)) ∈ MU.domain := by
  have h : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z (mL := mL) (mR := mR)
    (uL := uL) (uR := uR) (oL := oL) (oR := oR)) MU ι).eval z := hz
  exact (lroomM_iff (Qc := Q) (mnC L0 hu i j N Z) MU z).mp h

/-- The first library call is regular at admitted layer points. -/
theorem mnPrimU_reg (z : Space DIM)
    (hz : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z) :
    (TerminalExpression.primitive (P := Q) 0 []).RegularAt z := by
  have hmem := mnArgsU_mem L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Nf hNf z hz
  have hker : (mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO 0).primitive.kernel.domain =
      MU.domain := by
    show MU.kernel.domain = MU.domain
    exact LayerRoom.kernel_domain MU
  show (mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO 0).arguments z ∈
    (mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO 0).primitive.kernel.domain
  rw [hker]
  have harg : (mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO 0).arguments z =
      fun q => z (mnC L0 hu i j N Z q) := rfl
  rw [harg]
  exact hmem

/-- The middle transfer is regular on the first-stage set. -/
theorem mnXD_reg (z : Space DIM)
    (hzT : z ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf)
    (hzU : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z) :
    (mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).RegularAt z :=
  ⟨mnXC_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hzT,
    mnPrimU_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Nf hNf z hzU⟩

/-- The exponential-ball margins of the middle transfer. -/
def mnBallM : Fin N.profiles.count × Bool → TerminalExpression Q
  | (q, true) => negOne (.mul (.mul (.constant (D.β q : ℝ))
      (mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf)) (.constant R2⁻¹))
  | (q, false) => posOne (.mul (.mul (.constant (D.β q : ℝ))
      (mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf)) (.constant R2⁻¹))

theorem mnBallM_contAt (z : Space DIM)
    (hzT : z ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf)
    (hzU : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z) (ι) :
    ContinuousAt (fun z => (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R2 ι).eval z) z := by
  have h := (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (mnXD_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hzT hzU)).continuousAt
  rcases ι with ⟨l, _ | _⟩
  · simp only [mnBallM, posOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add ((continuousAt_const.mul h).mul continuousAt_const)
  · simp only [mnBallM, negOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.mul h).mul continuousAt_const))

theorem mnBallM_lt (z : Space DIM)
    (hz : ∀ ι, 0 < (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R2 ι).eval z)
    (q : Fin N.profiles.count) :
    (fun _ : Fin 1 => (D.β q : ℝ) * (mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval z) ∈
      ball (expOp R2 hR2).center (expOp R2 hR2).radius := by
  have h0 := hz (q, true)
  have h1 := hz (q, false)
  simp only [mnBallM, negOne_eval, posOne_eval, TerminalExpression.eval] at h0 h1
  have habs := abs_lt_one_of_pairs _ h0 h1
  rw [abs_mul, abs_inv, abs_of_pos hR2, ← div_eq_mul_inv, div_lt_one hR2] at habs
  rw [expOp_mem]
  exact habs

/-- The middle mixed library arguments read admitted mixed points. -/
theorem mnArgsM_mem (z : Space DIM)
    (hz : ∀ ι, 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι).eval z) :
    (fun q => z (mnD L0 hu i j N Z q)) ∈ M.domain := by
  have h : ∀ ι, 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z (mL := mL) (mR := mR)
    (uL := uL) (uR := uR) (oL := oL) (oR := oR)) M ι).eval z := hz
  exact (roomM_iff (Qc := Q) (mnD L0 hu i j N Z) M z).mp h

/-- The second library call is regular at admitted mixed points. -/
theorem mnPrimM_reg (z : Space DIM)
    (hz : ∀ ι, 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι).eval z) :
    (TerminalExpression.primitive (P := Q) 1 []).RegularAt z := by
  have hmem := mnArgsM_mem L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Nf hNf z hz
  have hker : (mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO 1).primitive.kernel.domain =
      M.domain := by
    show M.kernel.domain = M.domain
    exact MixedRoom.kernel_domain M
  show (mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO 1).arguments z ∈
    (mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO 1).primitive.kernel.domain
  rw [hker]
  have harg : (mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO 1).arguments z =
      fun q => z (mnD L0 hu i j N Z q) := rfl
  rw [harg]
  exact hmem

/-- The last transfer is regular on the second-stage set. -/
theorem mnXE_reg (z : Space DIM)
    (hzT : z ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf)
    (hzU : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z)
    (hzM : ∀ ι, 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι).eval z) :
    (mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).RegularAt z :=
  ⟨mnXC_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hzT,
    mnPrimU_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Nf hNf z hzU,
    mnPrimM_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Nf hNf z hzM⟩

/-- The exponential-ball margins of the last transfer. -/
def mnBallO : Fin N.profiles.count × Bool → TerminalExpression Q
  | (q, true) => negOne (.mul (.mul (.constant ((LO.I.β q : ℚ) : ℝ))
      (mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf)) (.constant R3⁻¹))
  | (q, false) => posOne (.mul (.mul (.constant ((LO.I.β q : ℚ) : ℝ))
      (mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf)) (.constant R3⁻¹))

theorem mnBallO_contAt (z : Space DIM)
    (hzT : z ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf)
    (hzU : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z)
    (hzM : ∀ ι, 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι).eval z) (ι) :
    ContinuousAt (fun z => (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R3 ι).eval z) z := by
  have h := (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (mnXE_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hzT hzU hzM)).continuousAt
  rcases ι with ⟨l, _ | _⟩
  · simp only [mnBallO, posOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add ((continuousAt_const.mul h).mul continuousAt_const)
  · simp only [mnBallO, negOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.mul h).mul continuousAt_const))

theorem mnBallO_lt (z : Space DIM)
    (hz : ∀ ι, 0 < (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R3 ι).eval z)
    (q : Fin N.profiles.count) :
    (fun _ : Fin 1 => ((LO.I.β q : ℚ) : ℝ) * (mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval z) ∈
      ball (expOp R3 hR3).center (expOp R3 hR3).radius := by
  have h0 := hz (q, true)
  have h1 := hz (q, false)
  simp only [mnBallO, negOne_eval, posOne_eval, TerminalExpression.eval] at h0 h1
  have habs := abs_lt_one_of_pairs _ h0 h1
  rw [abs_mul, abs_inv, abs_of_pos hR3, ← div_eq_mul_inv, div_lt_one hR3] at habs
  rw [expOp_mem]
  exact habs

include hNb

/-- The first-stage admitted set: operation balls, slope, both trim towers
and the forward trim amplitude balls. -/
def mnExtC : Set (Space DIM) :=
  {z | z ∈ mnExtB L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr ∧
    z ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf ∧
    z ∈ gV (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb Nb ∧
    ∀ ι, 0 < (mnBallU L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 ι).eval z}

/-- The second-stage admitted set adds the left library domain and the
middle amplitude balls. -/
def mnExtD : Set (Space DIM) :=
  {z | z ∈ mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 ∧
    (∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z) ∧
    ∀ ι, 0 < (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R2 ι).eval z}

/-- The admitted set adds the middle library domain and the last amplitude
balls. -/
def mnExt : Set (Space DIM) :=
  {z | z ∈ mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 ∧
    (∀ ι, 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι).eval z) ∧
    ∀ ι, 0 < (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R3 ι).eval z}

theorem mnExtC_open : IsOpen (mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1) := by
  set Vf := gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf with hVf_eq
  have hVf : IsOpen Vf := (gV_reg _ Bf Nf hNf Nf le_rfl).1
  have hVb := (gV_reg (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb hNb Nb le_rfl).1
  have hball : ∀ ι, IsOpen (Vf ∩ (fun z => (mnBallU L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 ι).eval z) ⁻¹' Ioi 0) := fun ι =>
    ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (mnBallU_contAt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 hNf z hz ι).continuousWithinAt)
      hVf isOpen_Ioi
  have e : mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 =
      mnExtB L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr ∩
        (Vf ∩ (gV (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb Nb ∩
          ⋂ ι, (Vf ∩ (fun z => (mnBallU L0 hu i j N Z D M libM LU MU hthrU libU
            LO MO hthrO libO Δ Bf Nf Rf hRf R1
            ι).eval z) ⁻¹' Ioi 0))) := by
    ext z
    simp only [mnExtC, hVf_eq, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_Ioi]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h0, h1, h2, fun ι => ⟨h1, h3 ι⟩⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h0, h1, h2, fun ι => (h3 ι).2⟩
  rw [e]
  exact (mnExtB_open L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr).inter
    (hVf.inter (hVb.inter (isOpen_iInter_of_finite hball)))

theorem mnExtD_open : IsOpen (mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2) := by
  set Vf := gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf with hVf
  set UU : Set (Space DIM) :=
    ⋂ ι, {z | 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z} with hUU
  have hVf_open : IsOpen Vf := (gV_reg _ Bf Nf hNf Nf le_rfl).1
  have hUU_open : IsOpen UU :=
    isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (lroomM_cont _ MU ι)
  have hVU : IsOpen (Vf ∩ UU) := hVf_open.inter hUU_open
  have hball : ∀ ι, IsOpen ((Vf ∩ UU) ∩ (fun z => (mnBallM L0 hu i j N Z D M libM LU MU
      hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R2 ι).eval z) ⁻¹' Ioi 0) := fun ι => by
    have hc : ContinuousOn (fun z => (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU
        LO MO hthrO libO Δ Bf Nf Rf hRf R2 ι).eval z) (Vf ∩ UU) := by
      intro z hz
      rw [hUU] at hz
      exact (mnBallM_contAt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ Bf Nf Rf hRf R2 hNf z hz.1
        (fun ι' => mem_iInter.mp hz.2 ι') ι).continuousWithinAt
    exact hc.isOpen_inter_preimage hVU isOpen_Ioi
  have e : mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 =
      mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 ∩
        (UU ∩ ⋂ ι, ((Vf ∩ UU) ∩ (fun z => (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU
          LO MO hthrO libO Δ Bf Nf Rf hRf R2 ι).eval z) ⁻¹' Ioi 0)) := by
    ext z
    simp only [mnExtD, hVf, hUU, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_Ioi]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, (fun ι => h1 ι), fun ι => ⟨⟨h0.2.1, (fun ι => h1 ι)⟩, h2 ι⟩⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0, (fun ι => h1 ι), (fun ι => (h2 ι).2)⟩
  rw [e]
  exact (mnExtC_open L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 hNf hNb).inter
    (hUU_open.inter (isOpen_iInter_of_finite hball))

theorem mnExt_open : IsOpen (mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3) := by
  set Vf := gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf with hVf
  set UU : Set (Space DIM) :=
    ⋂ ι, {z | 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval z} with hUU
  set UM : Set (Space DIM) :=
    ⋂ ι, {z | 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι).eval z} with hUM
  have hVUU : IsOpen (Vf ∩ UU ∩ UM) :=
    ((gV_reg _ Bf Nf hNf Nf le_rfl).1.inter
      (isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (lroomM_cont _ MU ι))).inter
      (isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (roomM_cont _ M ι))
  have hball : ∀ ι, IsOpen ((Vf ∩ UU ∩ UM) ∩ (fun z => (mnBallO L0 hu i j N Z D M libM LU MU
      hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R3 ι).eval z) ⁻¹' Ioi 0) := fun ι => by
    have hc : ContinuousOn (fun z => (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO
        hthrO libO Δ Bf Nf Rf hRf R3 ι).eval z) (Vf ∩ UU ∩ UM) := by
      intro z hz
      obtain ⟨⟨hzT, hzU⟩, hzM⟩ := hz
      rw [hUU] at hzU
      rw [hUM] at hzM
      exact (mnBallO_contAt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ Bf Nf Rf hRf R3 hNf z hzT
        (fun ι' => mem_iInter.mp hzU ι') (fun ι' => mem_iInter.mp hzM ι') ι).continuousWithinAt
    exact hc.isOpen_inter_preimage hVUU isOpen_Ioi
  have e : mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 =
      mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 ∩
        (UM ∩ ⋂ ι, ((Vf ∩ UU ∩ UM) ∩ (fun z => (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU
          LO MO hthrO libO Δ Bf Nf Rf hRf R3 ι).eval z) ⁻¹' Ioi 0)) := by
    ext z
    simp only [mnExt, hVf, hUU, hUM, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_Ioi]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, (fun ι => h1 ι), fun ι => ⟨⟨⟨h0.1.2.1, (fun ι => h0.2.1 ι)⟩,
        (fun ι => h1 ι)⟩, h2 ι⟩⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0, (fun ι => h1 ι), (fun ι => (h2 ι).2)⟩
  rw [e]
  exact (mnExtD_open L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 hNf hNb).inter
    ((isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (roomM_cont _ M ι)).inter
      (isOpen_iInter_of_finite hball))

theorem mnSubC : mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 ⊆
    mnExtB L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr :=
  fun _ hz => hz.1

theorem mnSubD : mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 ⊆
    mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 :=
  fun _ hz => hz.1

theorem mnSubE : mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ⊆
    mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 :=
  fun _ hz => hz.1

/-- The left one-rate amplitude ties are regular on the first-stage set. -/
theorem mnAmpU_reg (z : Space DIM)
    (hz : z ∈ mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1)
    (c : ℝ) (w : Space DIM) (q : Fin N.profiles.count) :
    (mnAmp (Qc := Q) L0 hu i j N Z R1 hR1
      (mnXC (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf) c w
      ((LU.I.β q : ℚ) : ℝ) q).RegularAt z :=
  ⟨trivial, ⟨trivial, ⟨fun _ => ⟨trivial, mnXC_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hz.2.1⟩,
    mnBallU_lt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 hR1 hNf z hz.2.2.2 q⟩⟩⟩

theorem mnψC_reg (z : Space DIM)
    (hz : z ∈ mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1) (q : Fin NU) :
    (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).RegularAt z := by
  have hA := mnAmpU_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 hR1 hNf hNb z hz
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_) (Fin.addCases (fun l => ?_)
    (Fin.addCases (fun _ => ?_) (fun s => ?_)))) q
  · simp only [mnψC, Fin.addCases_left]
    exact ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩
  · simp only [mnψC, Fin.addCases_left, Fin.addCases_right]
    exact hA _ _ _
  · simp only [mnψC, Fin.addCases_left, Fin.addCases_right]
    exact hA _ _ _
  · simp only [mnψC, Fin.addCases_left, Fin.addCases_right]
    trivial
  · simp only [mnψC, Fin.addCases_right]
    induction s using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; trivial
    | cast t =>
      simp only [Fin.lastCases_castSucc]
      refine Fin.addCases (fun u => ?_) (fun _ => ?_) t
      · simp only [Fin.addCases_left]
        induction u using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; trivial
        | cast v =>
          simp only [Fin.lastCases_castSucc]
          trivial
      · simp only [Fin.addCases_right]
        exact hA _ _ _

/-- The middle mixed amplitude ties are regular on the second-stage set. -/
theorem mnAmpM_reg (z : Space DIM)
    (hz : z ∈ mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2)
    (c : ℝ) (w : Space DIM) (q : Fin N.profiles.count) :
    (mnAmp (Qc := Q) L0 hu i j N Z R2 hR2
      (mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf) c w (D.β q : ℝ) q).RegularAt z :=
  ⟨trivial, ⟨trivial, ⟨fun _ => ⟨trivial, mnXD_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf
      z hz.1.2.1 hz.2.1⟩,
    mnBallM_lt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R2 hR2 hNf z hz.2.2 q⟩⟩⟩

theorem mnψD_reg (z : Space DIM)
    (hz : z ∈ mnExtD L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2) (q : Fin NM) :
    (mnψD (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 q).RegularAt z := by
  have hA := mnAmpM_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 hR2 hNf hNb z hz
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_)
    (Fin.addCases (fun l => ?_) (Fin.addCases (fun _ => ?_) (fun s => ?_))))) q
  · simp only [mnψD, Fin.addCases_left]
    exact ⟨trivial, ⟨trivial, trivial⟩⟩
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    exact ⟨trivial, trivial⟩
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    exact hA _ _ _
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    exact hA _ _ _
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    trivial
  · simp only [mnψD, Fin.addCases_right]
    induction s using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; trivial
    | cast t =>
      simp only [Fin.lastCases_castSucc]
      trivial

/-- The last one-rate amplitude ties are regular on the admitted set. -/
theorem mnAmpO_reg (z : Space DIM)
    (hz : z ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3)
    (c : ℝ) (w : Space DIM) (q : Fin N.profiles.count) :
    (mnAmp (Qc := Q) L0 hu i j N Z R3 hR3
      (mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf) c w
      ((LO.I.β q : ℚ) : ℝ) q).RegularAt z :=
  ⟨trivial, ⟨trivial, ⟨fun _ => ⟨trivial, mnXE_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf
      z hz.1.1.2.1 hz.1.2.1 hz.2.1⟩,
    mnBallO_lt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R3 hR3 hNf z hz.2.2 q⟩⟩⟩

theorem mnOut_reg (z : Space DIM)
    (hz : z ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3) :
    (mnOut (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf Bb Nb Rb hRb).RegularAt z := by
  have hF := mnXC_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hz.1.1.2.1
  have hB : (mnIB (Qc := Q) L0 hu i j N Z Δ D Bb Nb Rb hRb).RegularAt z :=
    (gV_reg (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb hNb Nb le_rfl).2 z hz.1.1.2.2.1
  have hU := hz.1.2.1
  have hM := hz.2.1
  have h0 := mnPrimU_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Nf hNf z hU
  have h1 := mnPrimM_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Nf hNf z hM
  simp only [mnOut, mnV2, mnG4, mnG1, TerminalExpression.RegularAt]
  repeat (first | trivial | assumption | constructor)

#check @mnOut_reg

theorem mnψE_reg (z : Space DIM)
    (hz : z ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3) (q : Fin (NO + 1)) :
    (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb R3 hR3 q).RegularAt z := by
  have hA := mnAmpO_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hR3 hNf hNb z hz
  have hO := mnOut_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hNf hNb z hz
  refine Fin.addCases (fun q1 => ?_) (fun _ => ?_) q
  · simp only [mnψE, Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_) (Fin.addCases (fun l => ?_)
      (Fin.addCases (fun _ => ?_) (fun s => ?_)))) q1
    · simp only [mnArgs, Fin.addCases_left]
      exact ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩
    · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
      exact hA _ _ _
    · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
      exact hA _ _ _
    · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
      trivial
    · simp only [mnArgs, Fin.addCases_right]
      induction s using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; trivial
      | cast t =>
        simp only [Fin.lastCases_castSucc]
        refine Fin.addCases (fun u => ?_) (fun _ => ?_) t
        · simp only [Fin.addCases_left]
          induction u using Fin.lastCases with
          | last => simp only [Fin.lastCases_last]; trivial
          | cast v =>
            simp only [Fin.lastCases_castSucc]
            trivial
        · simp only [Fin.addCases_right]
          exact hA _ _ _
  · simp only [mnψE, Fin.append_right]
    exact hO

/-- The margins of the admitted set. -/
def mnMargin : mnMIdx (N.factor.ordinaryCount + Z.S0.card) mL mR N.factor.ordinaryCount
    N.profiles.count Nf Nb LU.spec D.spec → TerminalExpression Q
  | .inl (.inl (.inl (.inl ι))) => mhSM (Qc := Q) L0 hu i j N Z 3 NU NM NO 1 ι
  | .inl (.inl (.inl (.inr (.inl ι)))) => mhSM (Qc := Q) L0 hu i j N Z 3 NU NM NO 3 ι
  | .inl (.inl (.inl (.inr (.inr ι)))) => mhBM (Qc := Q) L0 hu i j N Z 3 NU NM NO ι
  | .inl (.inl (.inr _)) => mnKP (Qc := Q) L0 hu i j N Z κr
  | .inl (.inr (.inl (.inl ι))) => uM (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf ι
  | .inl (.inr (.inl (.inr (.inl m)))) => inNeg (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf m
  | .inl (.inr (.inl (.inr (.inr m)))) => inPos (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf m
  | .inl (.inr (.inr (.inl (.inl ι)))) => uM (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb ι
  | .inl (.inr (.inr (.inl (.inr (.inl m))))) =>
      inNeg (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb m
  | .inl (.inr (.inr (.inl (.inr (.inr m))))) =>
      inPos (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb m
  | .inl (.inr (.inr (.inr ι))) => mnBallU L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 ι
  | .inr (.inl (.inl ι)) => lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι
  | .inr (.inl (.inr ι)) => mnBallM L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R2 ι
  | .inr (.inr (.inl ι)) => roomM (Qc := Q) (mnD L0 hu i j N Z) M ι
  | .inr (.inr (.inr ι)) => mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R3 ι

theorem mnM_pos (z : Space DIM)
    (hz : z ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3) (ι) :
    0 < (mnMargin L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ι).eval z := by
  obtain ⟨⟨⟨⟨⟨h1, h3, hb⟩, hk⟩, hf, hbw, hballU⟩, hU, hballM⟩, hM, hballO⟩ := hz
  rcases ι with ((((ι | ι | ι) | _) | ((ι | m | m) | ((ι | m | m) | ι))) |
      ((ι | ι) | (ι | ι)))
  · exact h1 ι
  · exact h3 ι
  · exact hb ι
  · exact hk
  · exact hf.1 ι
  · exact (hf.2 m m.isLt).1
  · exact (hf.2 m m.isLt).2
  · exact hbw.1 ι
  · exact (hbw.2 m m.isLt).1
  · exact (hbw.2 m m.isLt).2
  · exact hballU ι
  · exact hU ι
  · exact hballM ι
  · exact hM ι
  · exact hballO ι

theorem mnExt_iff (z : Space DIM) :
    z ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ↔
      ∀ ι, 0 < (mnMargin L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ι).eval z := by
  refine ⟨fun hz ι => mnM_pos L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hNf hNb z hz ι, fun h => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · exact ⟨fun ι => h (.inl (.inl (.inl (.inl ι)))),
            fun ι => h (.inl (.inl (.inl (.inr (.inl ι))))),
            fun ι => h (.inl (.inl (.inl (.inr (.inr ι)))))⟩
        · exact h (.inl (.inl (.inr ())))
      · refine ⟨?_, ?_⟩
        · exact fun ι => h (.inl (.inr (.inl (.inl ι))))
        · exact fun m _ => ⟨h (.inl (.inr (.inl (.inr (.inl m))))),
            h (.inl (.inr (.inl (.inr (.inr m)))))⟩
      · refine ⟨?_, ?_⟩
        · exact fun ι => h (.inl (.inr (.inr (.inl (.inl ι)))))
        · exact fun m _ => ⟨h (.inl (.inr (.inr (.inl (.inr (.inl m)))))),
            h (.inl (.inr (.inr (.inl (.inr (.inr m))))))⟩
      · exact fun ι => h (.inl (.inr (.inr (.inr ι))))
    · exact fun ι => h (.inr (.inl (.inl ι)))
    · exact fun ι => h (.inr (.inl (.inr ι)))
  · exact fun ι => h (.inr (.inr (.inl ι)))
  · exact fun ι => h (.inr (.inr (.inr ι)))

theorem mnM_reg (z : Space DIM)
    (hz : z ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3) (ι) :
    (mnMargin L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ι).RegularAt z := by
  have hF := mnXC_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hz.1.1.2.1
  have hK := mnKP_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr z hz.1.1.1.1
  have h1 : ∀ ι, 0 < (mhSM (Qc := Q) L0 hu i j N Z 3 NU NM NO 1 ι).eval z := hz.1.1.1.1.1
  have hf : z ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf := hz.1.1.2.1
  have hbw : z ∈ gV (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb Nb := hz.1.1.2.2.1
  have hD : (mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).RegularAt z :=
    mnXD_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hz.1.1.2.1 hz.1.2.1
  have hE : (mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).RegularAt z :=
    mnXE_reg L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf hNf z hz.1.1.2.1 hz.1.2.1 hz.2.1
  rcases ι with ((((ι | ι | ι) | _) | ((ι | m | m) | ((ι | m | m) | ⟨l, _ | _⟩))) |
      ((ι | ⟨l, _ | _⟩) | (ι | ⟨l, _ | _⟩)))
  · exact ballM_reg _ _ _ z (mhSArgs_reg L0 hu i j N Z 3 NU NM NO (Qc := Q) 1 z) ι
  · exact ballM_reg _ _ _ z (mhSArgs_reg L0 hu i j N Z 3 NU NM NO (Qc := Q) 3 z) ι
  · exact ballM_reg _ _ _ z (mhBArgs_reg L0 hu i j N Z 3 NU NM NO (Qc := Q) z h1) ι
  · exact hK
  · exact uM_regular _ Bf Nf z hf.1 ι
  · exact (inputs_regular _ Bf Nf hNf z hf m).1
  · exact (inputs_regular _ Bf Nf hNf z hf m).2
  · exact uM_regular _ Bb Nb z hbw.1 ι
  · exact (inputs_regular _ Bb Nb hNb z hbw m).1
  · exact (inputs_regular _ Bb Nb hNb z hbw m).2
  · exact posOne_reg ⟨⟨trivial, hF⟩, trivial⟩
  · exact negOne_reg ⟨⟨trivial, hF⟩, trivial⟩
  · exact lroomM_regular _ MU z ι
  · exact posOne_reg ⟨⟨trivial, hD⟩, trivial⟩
  · exact negOne_reg ⟨⟨trivial, hD⟩, trivial⟩
  · exact roomM_regular _ M z ι
  · exact posOne_reg ⟨⟨trivial, hE⟩, trivial⟩
  · exact negOne_reg ⟨⟨trivial, hE⟩, trivial⟩

theorem mnExt_complete (zs : ℕ → Space DIM) (b : Space DIM)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ (mnMargin L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ι).eval (zs n)) :
    b ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 := by
  have h1 : ∀ ι, 0 < (mhSM (Qc := Q) L0 hu i j N Z 3 NU NM NO 1 ι).eval b := fun ι =>
    pos_of_limit ((mhSM_cont L0 hu i j N Z 3 NU NM NO (Qc := Q) 1 ι).continuousAt) hlim
      (hm (.inl (.inl (.inl (.inl ι)))))
  have h3 : ∀ ι, 0 < (mhSM (Qc := Q) L0 hu i j N Z 3 NU NM NO 3 ι).eval b := fun ι =>
    pos_of_limit ((mhSM_cont L0 hu i j N Z 3 NU NM NO (Qc := Q) 3 ι).continuousAt) hlim
      (hm (.inl (.inl (.inl (.inr (.inl ι))))))
  have hb : ∀ ι, 0 < (mhBM (Qc := Q) L0 hu i j N Z 3 NU NM NO ι).eval b := fun ι =>
    pos_of_limit (ballM_contAt _ _ _ b (mhBArgs_reg L0 hu i j N Z 3 NU NM NO (Qc := Q) b h1) ι)
      hlim (hm (.inl (.inl (.inl (.inr (.inr ι))))))
  have hE : b ∈ mhExtB L0 hu i j N Z 3 NU NM NO (Qc := Q) := ⟨h1, h3, hb⟩
  have hk : 0 < (mnKP (Qc := Q) L0 hu i j N Z κr).eval b :=
    pos_of_limit (mnKP_contAt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO κr b hE) hlim
      (hm (.inl (.inl (.inr ()))))
  have hf : b ∈ gV (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf Nf :=
    gV_complete _ Bf Nf hNf zs b hlim (fun ι => hm (.inl (.inr (.inl (.inl ι)))))
      (fun m => hm (.inl (.inr (.inl (.inr (.inl m))))))
      (fun m => hm (.inl (.inr (.inl (.inr (.inr m))))))
  have hbw : b ∈ gV (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb Nb :=
    gV_complete _ Bb Nb hNb zs b hlim (fun ι => hm (.inl (.inr (.inr (.inl (.inl ι))))))
      (fun m => hm (.inl (.inr (.inr (.inl (.inr (.inl m)))))))
      (fun m => hm (.inl (.inr (.inr (.inl (.inr (.inr m)))))))
  have hballU : ∀ ι, 0 < (mnBallU L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 ι).eval b := fun ι => pos_of_limit
    (mnBallU_contAt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R1 hNf b hf ι) hlim
      (hm (.inl (.inr (.inr (.inr ι)))))
  have hU : ∀ ι, 0 < (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι).eval b := fun ι =>
    pos_of_limit (lroomM_cont _ MU ι).continuousAt hlim (hm (.inr (.inl (.inl ι))))
  have hballM : ∀ ι, 0 < (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R2 ι).eval b := fun ι => pos_of_limit
    (mnBallM_contAt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R2 hNf b hf hU ι) hlim
      (hm (.inr (.inl (.inr ι))))
  have hM : ∀ ι, 0 < (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι).eval b := fun ι =>
    pos_of_limit (roomM_cont _ M ι).continuousAt hlim (hm (.inr (.inr (.inl ι))))
  have hballO : ∀ ι, 0 < (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R3 ι).eval b := fun ι => pos_of_limit
    (mnBallO_contAt L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R3 hNf b hf hU hM ι) hlim
      (hm (.inr (.inr (.inr ι))))
  exact ⟨⟨⟨⟨hE, hk⟩, hf, hbw, hballU⟩, hU, hballM⟩, hM, hballO⟩

end Reg

end Hilbert16.TerminalAnnuli
