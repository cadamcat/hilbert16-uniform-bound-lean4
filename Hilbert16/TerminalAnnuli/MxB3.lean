import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Straightened short letters: operation balls and admitted sets

Ball margins of a vector of expressions are linear pairs per coordinate;
their positivity is membership of the evaluated vector in the open ball.
The auxiliary ties are regular where both slow-curve points lie in the ball
of the straightening shift and the rescaled average argument lies in the
ball of the average operation. The passage tower is the tower of the
logarithmic passage bundle reading the logarithmic clocks, the left
straightened state and the slope tie.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

section BallM

variable {Dm c n : ℕ} {Qc : Fin c → PrimitiveCall Dm}

/-- The ball margins of a vector of expressions. -/
def ballM (args : Fin n → TerminalExpression Qc) (ctr : Space n) (ρ : ℝ) :
    Fin n × Bool → TerminalExpression Qc
  | (l, true) => negOne (.mul (.add (args l) (.constant (-ctr l))) (.constant ρ⁻¹))
  | (l, false) => posOne (.mul (.add (args l) (.constant (-ctr l))) (.constant ρ⁻¹))

theorem ballM_iff (args : Fin n → TerminalExpression Qc) (ctr : Space n) {ρ : ℝ} (hρ : 0 < ρ)
    (z : Space Dm) :
    (∀ ι, 0 < (ballM args ctr ρ ι).eval z) ↔ (fun l => (args l).eval z) ∈ ball ctr ρ := by
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
  constructor
  · intro h l
    have h0 := h (l, true)
    have h1 := h (l, false)
    simp only [ballM, negOne_eval, posOne_eval, TerminalExpression.eval] at h0 h1
    have habs := abs_lt_one_of_pairs _ h0 h1
    rw [abs_mul, abs_inv, abs_of_pos hρ, ← div_eq_mul_inv, div_lt_one hρ] at habs
    simpa [Real.norm_eq_abs, sub_eq_add_neg] using habs
  · intro h ι
    obtain ⟨l, b⟩ := ι
    have hl := h l
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hl
    have hq : |((args l).eval z + -ctr l) * ρ⁻¹| < 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hρ, ← div_eq_mul_inv, div_lt_one hρ, ← sub_eq_add_neg]
      exact hl
    rcases b with _ | _
    · simp only [ballM, posOne_eval, TerminalExpression.eval]
      linarith [(abs_lt.mp hq).1]
    · simp only [ballM, negOne_eval, TerminalExpression.eval]
      linarith [(abs_lt.mp hq).2]

theorem ballM_reg (args : Fin n → TerminalExpression Qc) (ctr : Space n) (ρ : ℝ) (z : Space Dm)
    (h : ∀ l, (args l).RegularAt z) (ι) : (ballM args ctr ρ ι).RegularAt z := by
  obtain ⟨l, b⟩ := ι
  rcases b with _ | _
  · exact posOne_reg ⟨⟨h l, trivial⟩, trivial⟩
  · exact negOne_reg ⟨⟨h l, trivial⟩, trivial⟩

theorem ballM_contAt (args : Fin n → TerminalExpression Qc) (ctr : Space n) (ρ : ℝ) (z : Space Dm)
    (h : ∀ l, (args l).RegularAt z) (ι) :
    ContinuousAt (fun z => (ballM args ctr ρ ι).eval z) z :=
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (ballM_reg args ctr ρ z h ι)).continuousAt

theorem ballM_avoid (args : Fin n → TerminalExpression Qc) (ctr : Space n) (ρ : ℝ) {s : Fin Dm}
    (h : ∀ l, AvoidsCoord (args l) s) (ι) : AvoidsCoord (ballM args ctr ρ ι) s := by
  obtain ⟨l, b⟩ := ι
  rcases b with _ | _
  · exact avoidsCoord_add (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_add (h l) (avoidsCoord_constant _ _)) (avoidsCoord_constant _ _))
  · exact avoidsCoord_add (avoidsCoord_constant _ _) (avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_add (h l) (avoidsCoord_constant _ _)) (avoidsCoord_constant _ _)))

end BallM

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)

local notation "Q" => mbQ L0 hu i j N Z

section Sets

/-- The shift-ball margins at the end with logarithmic state tie `t`. -/
abbrev mbSM (t : Fin 4) : Fin (N.factor.ordinaryCount + Z.S0.card) × Bool → TerminalExpression Q :=
  ballM (mbSArgs L0 hu i j N Z t) (w0Real Z.T) (Z.T.δ / 2)

/-- The average-ball margins. -/
abbrev mbBM : Fin (N.factor.ordinaryCount + Z.S0.card) × Bool → TerminalExpression Q :=
  ballM (mbBArgs L0 hu i j N Z) 0 (1 / 2)

/-- The auxiliary-tie admitted set. -/
def mbExtB : Set (Space (mbDim L0 hu i j N Z)) :=
  {z | (∀ ι, 0 < (mbSM L0 hu i j N Z 1 ι).eval z) ∧ (∀ ι, 0 < (mbSM L0 hu i j N Z 3 ι).eval z) ∧
    ∀ ι, 0 < (mbBM L0 hu i j N Z ι).eval z}

theorem mbSArgs_reg (t : Fin 4) (z : Space (mbDim L0 hu i j N Z)) (c) :
    (mbSArgs L0 hu i j N Z t c).RegularAt z := by
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mbSArgs, Fin.addCases_left]; trivial
  · simp only [mbSArgs, Fin.addCases_right]; exact ⟨trivial, trivial⟩

theorem mbSM_cont (t : Fin 4) (ι) : Continuous (fun z => (mbSM L0 hu i j N Z t ι).eval z) :=
  ArgsData.cont_of_reg (fun z => ballM_reg _ _ _ z (mbSArgs_reg L0 hu i j N Z t z) ι)

theorem mbS_ball (t : Fin 4) (z : Space (mbDim L0 hu i j N Z))
    (h : ∀ ι, 0 < (mbSM L0 hu i j N Z t ι).eval z) :
    (fun c => (mbSArgs L0 hu i j N Z t c).eval z) ∈
      ball (shiftOp Z.T).center (shiftOp Z.T).radius :=
  (ballM_iff _ _ (shiftOp Z.T).radius_positive z).mp h

theorem mbBArgs_reg (z : Space (mbDim L0 hu i j N Z))
    (h : ∀ ι, 0 < (mbSM L0 hu i j N Z 1 ι).eval z) (c) :
    (mbBArgs L0 hu i j N Z c).RegularAt z := by
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mbBArgs, Fin.addCases_left]; exact ⟨trivial, ⟨trivial, trivial⟩⟩
  · simp only [mbBArgs, Fin.addCases_right]
    exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨mbSArgs_reg L0 hu i j N Z 1 z,
      mbS_ball L0 hu i j N Z 1 z h⟩⟩⟩⟩

theorem mbExtB_open : IsOpen (mbExtB L0 hu i j N Z) := by
  set S1 := {z : Space (mbDim L0 hu i j N Z) | ∀ ι, 0 < (mbSM L0 hu i j N Z 1 ι).eval z}
  have hS : ∀ t : Fin 4, IsOpen {z : Space (mbDim L0 hu i j N Z) |
      ∀ ι, 0 < (mbSM L0 hu i j N Z t ι).eval z} := fun t => by
    have e : {z : Space (mbDim L0 hu i j N Z) | ∀ ι, 0 < (mbSM L0 hu i j N Z t ι).eval z} =
        ⋂ ι, {z | 0 < (mbSM L0 hu i j N Z t ι).eval z} := by ext z; simp
    rw [e]
    exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (mbSM_cont L0 hu i j N Z t ι)
  have hB : ∀ ι, IsOpen (S1 ∩ (fun z => (mbBM L0 hu i j N Z ι).eval z) ⁻¹' Ioi 0) := fun ι =>
    ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (ballM_contAt _ _ _ z (mbBArgs_reg L0 hu i j N Z z hz) ι).continuousWithinAt) (hS 1) isOpen_Ioi
  have e : mbExtB L0 hu i j N Z = S1 ∩
      ({z | ∀ ι, 0 < (mbSM L0 hu i j N Z 3 ι).eval z} ∩
        ⋂ ι, (S1 ∩ (fun z => (mbBM L0 hu i j N Z ι).eval z) ⁻¹' Ioi 0)) := by
    ext z
    simp only [mbExtB, S1, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨h1, h3, hb⟩
      exact ⟨h1, h3, fun ι => ⟨h1, hb ι⟩⟩
    · rintro ⟨h1, h3, hb⟩
      exact ⟨h1, h3, fun ι => (hb ι).2⟩
  rw [e]
  exact (hS 1).inter ((hS 3).inter (isOpen_iInter_of_finite hB))

/-- On the auxiliary-tie admitted set the average operation is at least
`2/3`. -/
theorem mbBOp_ge (z : Space (mbDim L0 hu i j N Z)) (hz : z ∈ mbExtB L0 hu i j N Z) :
    2 / 3 ≤ (bOp Z.T).value (fun c => (mbBArgs L0 hu i j N Z c).eval z) :=
  bOp_value_ge Z.T _ ((ballM_iff _ _ (by norm_num) z).mp hz.2.2)

theorem mbψB_reg (z : Space (mbDim L0 hu i j N Z)) (hz : z ∈ mbExtB L0 hu i j N Z) (q : Fin 3) :
    (mbψB L0 hu i j N Z q).RegularAt z := by
  have hst : ∀ t : Fin 4, (∀ ι, 0 < (mbSM L0 hu i j N Z t ι).eval z) →
      (mbStPsi L0 hu i j N Z t).RegularAt z := fun t h =>
    ⟨trivial, ⟨mbSArgs_reg L0 hu i j N Z t z, mbS_ball L0 hu i j N Z t z h⟩⟩
  fin_cases q
  · exact hst 1 hz.1
  · exact hst 3 hz.2.1
  · refine ⟨trivial, ⟨⟨mbBArgs_reg L0 hu i j N Z z hz.1,
      (ballM_iff _ _ (bOp Z.T).radius_positive z).mp hz.2.2⟩, ?_⟩⟩
    have := mbBOp_ge L0 hu i j N Z z hz
    show (bOp Z.T).value (fun c => (mbBArgs L0 hu i j N Z c).eval z) ≠ 0
    linarith

end Sets

section Tower

variable (R : ℝ) (hR : 0 < R) (B : StepBox D.spec) (Nst : ℕ)

/-- The logarithmic passage of the whole letter. -/
def mbXd : ArgsData (mbDim L0 hu i j N Z) N.profiles.count N.factor.ordinaryCount where
  θL := ⟨1, mbT L0 hu i j N Z 0, 0⟩
  θR := ⟨1, mbT L0 hu i j N Z 2, 0⟩
  vL := ⟨1, mbB L0 hu i j N Z 0, 0⟩
  sA := 1
  iA := mbB L0 hu i j N Z 2
  iχ := fun c => mbX L0 hu i j N Z (mbLC L0 hu N Z c)
  iord := fun l => mbX L0 hu i j N Z (mbLO L0 hu N Z l)

/-- The passage tower. -/
abbrev mbTw : TowerData Q D.spec := (mbXd L0 hu i j N Z).tower D R hR

/-- The substituted passage. -/
abbrev mbIt : TerminalExpression Q := iterExprX B (mbTw L0 hu i j N Z D R hR).G R hR Nst Nst

/-- The output tie: straightened displacement minus slope drift and passage. -/
def mbOutPsi : TerminalExpression Q :=
  .add (.add (.coordinate (mbB L0 hu i j N Z 1)) (.mul (.constant (-1)) (.coordinate (mbB L0 hu i j N Z 0))))
    (.add (.mul (.constant (-1)) (.mul (.coordinate (mbB L0 hu i j N Z 2))
        (.add (.coordinate (mbT L0 hu i j N Z 2)) (.mul (.constant (-1)) (.coordinate (mbT L0 hu i j N Z 0))))))
      (.mul (.constant (-1)) (mbIt L0 hu i j N Z D R hR B Nst)))

/-- The second-stage ties. -/
def mbψE : Fin (0 + 1) → TerminalExpression Q := fun _ => mbOutPsi L0 hu i j N Z D R hR B Nst

/-- The admitted set. -/
def mbExt : Set (Space (mbDim L0 hu i j N Z)) :=
  {z | z ∈ mbExtB L0 hu i j N Z ∧ z ∈ gV (mbTw L0 hu i j N Z D R hR) B Nst Nst}

theorem mbExt_open (hN : 0 < Nst) : IsOpen (mbExt L0 hu i j N Z D R hR B Nst) :=
  (mbExtB_open L0 hu i j N Z).inter
    ((gV_reg (mbTw L0 hu i j N Z D R hR) B Nst hN Nst le_rfl).1)

theorem mbIt_reg (hN : 0 < Nst) (z : Space (mbDim L0 hu i j N Z))
    (hz : z ∈ gV (mbTw L0 hu i j N Z D R hR) B Nst Nst) :
    (mbIt L0 hu i j N Z D R hR B Nst).RegularAt z :=
  (gV_reg (mbTw L0 hu i j N Z D R hR) B Nst hN Nst le_rfl).2 z hz

theorem mbψE_reg (hN : 0 < Nst) (z : Space (mbDim L0 hu i j N Z))
    (hz : z ∈ mbExt L0 hu i j N Z D R hR B Nst) (q : Fin (0 + 1)) :
    (mbψE L0 hu i j N Z D R hR B Nst q).RegularAt z :=
  ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨trivial, mbIt_reg L0 hu i j N Z D R hR B Nst hN z hz.2⟩⟩⟩

end Tower

#print axioms mbExtB_open
#print axioms mbψB_reg

end Hilbert16.TerminalAnnuli
