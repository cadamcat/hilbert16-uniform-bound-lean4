import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG3
import Hilbert16.TerminalAnnuli.MM1
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Trimmed mixed letters: admitted sets, margins and regularity

The auxiliary admitted set: the operation balls and a positive signed
straightened slope. The admitted set adds both trim towers and the
exponential balls of the trimmed amplitudes. The ties are regular there, and
the sets are open and complete for finitely many margins.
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
variable {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (ΔW κr : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => mmCall L0 hu i j N Z D M lib
local notation "NA" => cNa mL mR N.factor.ordinaryCount

/-- The auxiliary admitted set. -/
def mmExtB : Set (Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR))) :=
  {z | z ∈ mgExtB L0 hu i j N Z 3 NA Q ∧ 0 < (mmKP L0 hu i j N Z D M lib κr).eval z}

/-- The exponential-ball margins of the trimmed amplitudes. -/
def mmBall : Fin N.profiles.count × Bool → TerminalExpression Q
  | (q, true) => negOne (.mul (.mul (.constant (D.β q : ℝ))
      (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf)) (.constant R'⁻¹))
  | (q, false) => posOne (.mul (.mul (.constant (D.β q : ℝ))
      (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf)) (.constant R'⁻¹))

/-- The admitted set. -/
def mmExt : Set (Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR))) :=
  {z | z ∈ mmExtB L0 hu i j N Z D M lib κr ∧
    z ∈ gV (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf Nf ∧
    z ∈ gV (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb Nb ∧
    ∀ ι, 0 < (mmBall L0 hu i j N Z D M lib Bf Nf Rf hRf R' ι).eval z}

theorem mmKP_reg (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mgExtB L0 hu i j N Z 3 NA Q) : (mmKP L0 hu i j N Z D M lib κr).RegularAt z :=
  ⟨trivial, mgψ3_reg L0 hu i j N Z 3 NA Q z hz 2⟩

theorem mmKP_contAt (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mgExtB L0 hu i j N Z 3 NA Q) :
    ContinuousAt (fun z => (mmKP L0 hu i j N Z D M lib κr).eval z) z :=
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (mmKP_reg L0 hu i j N Z D M lib κr z hz)).continuousAt

theorem mmExtB_open : IsOpen (mmExtB L0 hu i j N Z D M lib κr) := by
  have hc : ContinuousOn (fun z => (mmKP L0 hu i j N Z D M lib κr).eval z)
      (mgExtB L0 hu i j N Z 3 NA Q) := fun z hz =>
    (mmKP_contAt L0 hu i j N Z D M lib κr z hz).continuousWithinAt
  exact hc.isOpen_inter_preimage (mgExtB_open L0 hu i j N Z 3 NA Q) isOpen_Ioi

theorem mmψB_reg (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mmExtB L0 hu i j N Z D M lib κr) (q : Fin (3 + 3)) :
    (mmψB L0 hu i j N Z D M lib ΔW κr q).RegularAt z := by
  have hK := mmKP_reg L0 hu i j N Z D M lib κr z hz.1
  have hne : (mmKP L0 hu i j N Z D M lib κr).eval z ≠ 0 := ne_of_gt hz.2
  have hP := mgψ3_reg L0 hu i j N Z 3 NA Q z hz.1 2
  refine Fin.addCases (fun q3 => ?_) (fun q' => ?_) q
  · simp only [mmψB, Fin.append_left]
    exact mgψ3_reg L0 hu i j N Z 3 NA Q z hz.1 q3
  · simp only [mmψB, Fin.append_right]
    fin_cases q'
    · exact ⟨trivial, ⟨trivial, ⟨hK, hne⟩⟩⟩
    · exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨hK, hne⟩⟩⟩⟩
    · exact ⟨⟨hP, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩

section Reg

variable (hNf : 0 < Nf) (hNb : 0 < Nb)
include hNf

theorem mmIF_reg (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ gV (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf Nf) :
    (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf).RegularAt z :=
  (gV_reg (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf hNf Nf le_rfl).2 z hz

theorem mmBall_contAt (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ gV (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf Nf) (ι) :
    ContinuousAt (fun z => (mmBall L0 hu i j N Z D M lib Bf Nf Rf hRf R' ι).eval z) z := by
  have h := (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (mmIF_reg L0 hu i j N Z D M lib Bf Nf Rf hRf hNf z hz)).continuousAt
  rcases ι with ⟨l, _ | _⟩
  · simp only [mmBall, posOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add ((continuousAt_const.mul h).mul continuousAt_const)
  · simp only [mmBall, negOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.mul h).mul continuousAt_const))

include hNb

theorem mmExt_open :
    IsOpen (mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R') := by
  set Vf := gV (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf Nf
  have hVf : IsOpen Vf := (gV_reg _ Bf Nf hNf Nf le_rfl).1
  have hVb := (gV_reg (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb hNb Nb le_rfl).1
  have hball : ∀ ι, IsOpen (Vf ∩ (fun z => (mmBall L0 hu i j N Z D M lib Bf Nf Rf hRf R'
      ι).eval z) ⁻¹' Ioi 0) := fun ι =>
    ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (mmBall_contAt L0 hu i j N Z D M lib Bf Nf Rf hRf R' hNf z hz ι).continuousWithinAt)
      hVf isOpen_Ioi
  have e : mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' =
      mmExtB L0 hu i j N Z D M lib κr ∩ (Vf ∩ (gV (mmTb L0 hu i j N Z D M lib Rb hRb)
        Bb Nb Nb ∩ ⋂ ι, (Vf ∩ (fun z => (mmBall L0 hu i j N Z D M lib Bf Nf Rf hRf R'
          ι).eval z) ⁻¹' Ioi 0))) := by
    ext z
    simp only [mmExt, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h0, h1, h2, fun ι => ⟨h1, h3 ι⟩⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h0, h1, h2, fun ι => (h3 ι).2⟩
  rw [e]
  exact (mmExtB_open L0 hu i j N Z D M lib κr).inter
    (hVf.inter (hVb.inter (isOpen_iInter_of_finite hball)))

end Reg

theorem mmBall_lt (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : ∀ ι, 0 < (mmBall L0 hu i j N Z D M lib Bf Nf Rf hRf R' ι).eval z)
    (q : Fin N.profiles.count) :
    (fun _ : Fin 1 => (D.β q : ℝ) * (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf).eval z) ∈
      ball (expOp R' hR').center (expOp R' hR').radius := by
  have h0 := hz (q, true)
  have h1 := hz (q, false)
  simp only [mmBall, negOne_eval, posOne_eval, TerminalExpression.eval] at h0 h1
  have habs := abs_lt_one_of_pairs _ h0 h1
  rw [abs_mul, abs_inv, abs_of_pos hR', ← div_eq_mul_inv, div_lt_one hR'] at habs
  rw [expOp_mem]
  exact habs

theorem mmAmp_reg (hNf : 0 < Nf) (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R')
    (c : ℝ) (w : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR))) (q : Fin N.profiles.count) :
    (mmAmp L0 hu i j N Z D M lib Bf Nf Rf hRf R' hR' c w q).RegularAt z :=
  ⟨trivial, ⟨trivial, ⟨fun _ => ⟨trivial, mmIF_reg L0 hu i j N Z D M lib Bf Nf Rf hRf hNf z hz.2.1⟩,
    mmBall_lt L0 hu i j N Z D M lib Bf Nf Rf hRf R' hR' z hz.2.2.2 q⟩⟩⟩

theorem mmψE_reg (hNf : 0 < Nf) (hNb : 0 < Nb) (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R') (q : Fin (NA + 1)) :
    (mmψE L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).RegularAt z := by
  have hF := mmIF_reg L0 hu i j N Z D M lib Bf Nf Rf hRf hNf z hz.2.1
  have hB : (mmIB L0 hu i j N Z D M lib Bb Nb Rb hRb).RegularAt z :=
    (gV_reg (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb hNb Nb le_rfl).2 z hz.2.2.1
  have hA := mmAmp_reg L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR' hNf z hz
  refine Fin.addCases (fun q1 => ?_) (fun _ => ?_) q
  · simp only [mmψE, Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_)
      (Fin.addCases (fun l => ?_) (Fin.addCases (fun _ => ?_) (fun s => ?_))))) q1
    · simp only [mmArgs, Fin.addCases_left]
      exact ⟨trivial, ⟨trivial, trivial⟩⟩
    · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right]
      exact ⟨trivial, trivial⟩
    · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right, mmAmpL]
      exact hA _ _ _
    · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right, mmAmpR]
      exact hA _ _ _
    · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right]
      trivial
    · simp only [mmArgs, Fin.addCases_right]
      induction s using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; trivial
      | cast t => simp only [Fin.lastCases_castSucc]; trivial
  · simp only [mmψE, Fin.append_right]
    exact ⟨⟨trivial, ⟨trivial, hB⟩⟩, ⟨⟨trivial, ⟨trivial, ⟨trivial, hF⟩⟩⟩, ⟨trivial, trivial⟩⟩⟩

/-- The margin index of the admitted set. -/
abbrev mmMIdx (K mL mR k r Nf Nb : ℕ) : Type :=
  (((Fin K × Bool) ⊕ (Fin K × Bool) ⊕ (Fin K × Bool)) ⊕ Unit) ⊕
    ((UIdx mL mR (k + 1) Nf ⊕ Fin Nf ⊕ Fin Nf) ⊕ (UIdx mR mL (k + 1) Nb ⊕ Fin Nb ⊕ Fin Nb) ⊕
      (Fin r × Bool))

/-- The margins of the admitted set. -/
def mmM : mmMIdx (N.factor.ordinaryCount + Z.S0.card) mL mR N.factor.ordinaryCount
    N.profiles.count Nf Nb → TerminalExpression Q
  | .inl (.inl (.inl ι)) => mgSM (Qc := Q) L0 hu i j N Z 3 NA 1 ι
  | .inl (.inl (.inr (.inl ι))) => mgSM (Qc := Q) L0 hu i j N Z 3 NA 3 ι
  | .inl (.inl (.inr (.inr ι))) => mgBM (Qc := Q) L0 hu i j N Z 3 NA ι
  | .inl (.inr _) => mmKP L0 hu i j N Z D M lib κr
  | .inr (.inl (.inl ι)) => uM (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf ι
  | .inr (.inl (.inr (.inl m))) => inNeg (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf m
  | .inr (.inl (.inr (.inr m))) => inPos (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf m
  | .inr (.inr (.inl (.inl ι))) => uM (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb ι
  | .inr (.inr (.inl (.inr (.inl m)))) => inNeg (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb m
  | .inr (.inr (.inl (.inr (.inr m)))) => inPos (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb m
  | .inr (.inr (.inr ι)) => mmBall L0 hu i j N Z D M lib Bf Nf Rf hRf R' ι

theorem mmM_pos (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R') (ι) :
    0 < (mmM L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval z := by
  obtain ⟨⟨⟨h1, h3, hb⟩, hk⟩, hf, hbw, hball⟩ := hz
  rcases ι with ((ι | ι | ι) | _) | ((ι | m | m) | (ι | m | m) | ι)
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
  · exact hball ι

theorem mmExt_iff (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR))) :
    z ∈ mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' ↔
      ∀ ι, 0 < (mmM L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval z := by
  refine ⟨fun hz ι => mmM_pos L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' z hz ι,
    fun h => ?_⟩
  exact ⟨⟨⟨fun ι => h (.inl (.inl (.inl ι))), fun ι => h (.inl (.inl (.inr (.inl ι)))),
    fun ι => h (.inl (.inl (.inr (.inr ι))))⟩, h (.inl (.inr ()))⟩,
    ⟨fun ι => h (.inr (.inl (.inl ι))),
      fun m _ => ⟨h (.inr (.inl (.inr (.inl m)))), h (.inr (.inl (.inr (.inr m))))⟩⟩,
    ⟨fun ι => h (.inr (.inr (.inl (.inl ι)))),
      fun m _ => ⟨h (.inr (.inr (.inl (.inr (.inl m))))), h (.inr (.inr (.inl (.inr (.inr m)))))⟩⟩,
    fun ι => h (.inr (.inr (.inr ι)))⟩

theorem mmM_reg (hNf : 0 < Nf) (hNb : 0 < Nb) (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R') (ι) :
    (mmM L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' ι).RegularAt z := by
  have hF := mmIF_reg L0 hu i j N Z D M lib Bf Nf Rf hRf hNf z hz.2.1
  have hK := mmKP_reg L0 hu i j N Z D M lib κr z hz.1.1
  obtain ⟨⟨⟨h1, -, -⟩, -⟩, hf, hbw, -⟩ := hz
  rcases ι with ((ι | ι | ι) | _) | ((ι | m | m) | (ι | m | m) | ⟨l, _ | _⟩)
  · exact ballM_reg _ _ _ z (mgSArgs_reg L0 hu i j N Z 3 NA Q 1 z) ι
  · exact ballM_reg _ _ _ z (mgSArgs_reg L0 hu i j N Z 3 NA Q 3 z) ι
  · exact ballM_reg _ _ _ z (mgBArgs_reg L0 hu i j N Z 3 NA Q z h1) ι
  · exact hK
  · exact uM_regular _ Bf Nf z hf.1 ι
  · exact (inputs_regular _ Bf Nf hNf z hf m).1
  · exact (inputs_regular _ Bf Nf hNf z hf m).2
  · exact uM_regular _ Bb Nb z hbw.1 ι
  · exact (inputs_regular _ Bb Nb hNb z hbw m).1
  · exact (inputs_regular _ Bb Nb hNb z hbw m).2
  · exact posOne_reg ⟨⟨trivial, hF⟩, trivial⟩
  · exact negOne_reg ⟨⟨trivial, hF⟩, trivial⟩

theorem mmExt_complete (hNf : 0 < Nf) (hNb : 0 < Nb)
    (zs : ℕ → Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR))) (b)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ (mmM L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval (zs n)) :
    b ∈ mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  have h1 : ∀ ι, 0 < (mgSM (Qc := Q) L0 hu i j N Z 3 NA 1 ι).eval b := fun ι =>
    pos_of_limit ((mgSM_cont L0 hu i j N Z 3 NA Q 1 ι).continuousAt) hlim
      (hm (.inl (.inl (.inl ι))))
  have h3 : ∀ ι, 0 < (mgSM (Qc := Q) L0 hu i j N Z 3 NA 3 ι).eval b := fun ι =>
    pos_of_limit ((mgSM_cont L0 hu i j N Z 3 NA Q 3 ι).continuousAt) hlim
      (hm (.inl (.inl (.inr (.inl ι)))))
  have hb : ∀ ι, 0 < (mgBM (Qc := Q) L0 hu i j N Z 3 NA ι).eval b := fun ι =>
    pos_of_limit (ballM_contAt _ _ _ b (mgBArgs_reg L0 hu i j N Z 3 NA Q b h1) ι) hlim
      (hm (.inl (.inl (.inr (.inr ι)))))
  have hE : b ∈ mgExtB L0 hu i j N Z 3 NA Q := ⟨h1, h3, hb⟩
  have hk : 0 < (mmKP L0 hu i j N Z D M lib κr).eval b :=
    pos_of_limit (mmKP_contAt L0 hu i j N Z D M lib κr b hE) hlim (hm (.inl (.inr ())))
  have hf : b ∈ gV (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf Nf :=
    gV_complete _ Bf Nf hNf zs b hlim (fun ι => hm (.inr (.inl (.inl ι))))
      (fun m => hm (.inr (.inl (.inr (.inl m))))) (fun m => hm (.inr (.inl (.inr (.inr m)))))
  have hbw : b ∈ gV (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb Nb :=
    gV_complete _ Bb Nb hNb zs b hlim (fun ι => hm (.inr (.inr (.inl (.inl ι)))))
      (fun m => hm (.inr (.inr (.inl (.inr (.inl m))))))
      (fun m => hm (.inr (.inr (.inl (.inr (.inr m))))))
  exact ⟨⟨hE, hk⟩, hf, hbw, fun ι => pos_of_limit
    (mmBall_contAt L0 hu i j N Z D M lib Bf Nf Rf hRf R' hNf b hf ι) hlim
      (hm (.inr (.inr (.inr ι))))⟩

end Hilbert16.TerminalAnnuli
