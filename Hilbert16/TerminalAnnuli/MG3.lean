import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGAvoid
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG2
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxB5
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Straightened letters with further ties: operation balls

The auxiliary-tie admitted set of the operation ties (both slow-curve
points in the ball of the shift, the rescaled average argument in the ball
of the average), its openness, the regularity of the operation ties there,
their block invariance, and membership of the system points over the
analytic-slope base.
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
variable (m na : ℕ) {cc : ℕ} (Qc : Fin cc → PrimitiveCall (mgDim L0 hu i j N Z m na))

section Sets

/-- The shift-ball margins at the end with logarithmic state tie `t`. -/
abbrev mgSM (t : Fin 4) : Fin (N.factor.ordinaryCount + Z.S0.card) × Bool → TerminalExpression Qc :=
  ballM (mgSArgs (Qc := Qc) L0 hu i j N Z m na t) (w0Real Z.T) (Z.T.δ / 2)

/-- The average-ball margins. -/
abbrev mgBM : Fin (N.factor.ordinaryCount + Z.S0.card) × Bool → TerminalExpression Qc :=
  ballM (mgBArgs (Qc := Qc) L0 hu i j N Z m na) 0 (1 / 2)

/-- The auxiliary-tie admitted set. -/
def mgExtB : Set (Space (mgDim L0 hu i j N Z m na)) :=
  {z | (∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc 1 ι).eval z) ∧ (∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc 3 ι).eval z) ∧
    ∀ ι, 0 < (mgBM L0 hu i j N Z m na Qc ι).eval z}

theorem mgSArgs_reg (t : Fin 4) (z : Space (mgDim L0 hu i j N Z m na)) (c) :
    (mgSArgs (Qc := Qc) L0 hu i j N Z m na t c).RegularAt z := by
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mgSArgs, Fin.addCases_left]; trivial
  · simp only [mgSArgs, Fin.addCases_right]; exact ⟨trivial, trivial⟩

theorem mgSM_cont (t : Fin 4) (ι) : Continuous (fun z => (mgSM L0 hu i j N Z m na Qc t ι).eval z) :=
  ArgsData.cont_of_reg (fun z => ballM_reg _ _ _ z (mgSArgs_reg L0 hu i j N Z m na Qc t z) ι)

theorem mgS_ball (t : Fin 4) (z : Space (mgDim L0 hu i j N Z m na))
    (h : ∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc t ι).eval z) :
    (fun c => (mgSArgs (Qc := Qc) L0 hu i j N Z m na t c).eval z) ∈
      ball (shiftOp Z.T).center (shiftOp Z.T).radius :=
  (ballM_iff _ _ (shiftOp Z.T).radius_positive z).mp h

theorem mgBArgs_reg (z : Space (mgDim L0 hu i j N Z m na))
    (h : ∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc 1 ι).eval z) (c) :
    (mgBArgs (Qc := Qc) L0 hu i j N Z m na c).RegularAt z := by
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mgBArgs, Fin.addCases_left]; exact ⟨trivial, ⟨trivial, trivial⟩⟩
  · simp only [mgBArgs, Fin.addCases_right]
    exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨mgSArgs_reg L0 hu i j N Z m na Qc 1 z,
      mgS_ball L0 hu i j N Z m na Qc 1 z h⟩⟩⟩⟩

theorem mgExtB_open : IsOpen (mgExtB L0 hu i j N Z m na Qc) := by
  set S1 := {z : Space (mgDim L0 hu i j N Z m na) | ∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc 1 ι).eval z}
  have hS : ∀ t : Fin 4, IsOpen {z : Space (mgDim L0 hu i j N Z m na) |
      ∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc t ι).eval z} := fun t => by
    have e : {z : Space (mgDim L0 hu i j N Z m na) | ∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc t ι).eval z} =
        ⋂ ι, {z | 0 < (mgSM L0 hu i j N Z m na Qc t ι).eval z} := by ext z; simp
    rw [e]
    exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (mgSM_cont L0 hu i j N Z m na Qc t ι)
  have hB : ∀ ι, IsOpen (S1 ∩ (fun z => (mgBM L0 hu i j N Z m na Qc ι).eval z) ⁻¹' Ioi 0) := fun ι =>
    ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (ballM_contAt _ _ _ z (mgBArgs_reg L0 hu i j N Z m na Qc z hz) ι).continuousWithinAt) (hS 1) isOpen_Ioi
  have e : mgExtB L0 hu i j N Z m na Qc = S1 ∩
      ({z | ∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc 3 ι).eval z} ∩
        ⋂ ι, (S1 ∩ (fun z => (mgBM L0 hu i j N Z m na Qc ι).eval z) ⁻¹' Ioi 0)) := by
    ext z
    simp only [mgExtB, S1, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨h1, h3, hb⟩
      exact ⟨h1, h3, fun ι => ⟨h1, hb ι⟩⟩
    · rintro ⟨h1, h3, hb⟩
      exact ⟨h1, h3, fun ι => (hb ι).2⟩
  rw [e]
  exact (hS 1).inter ((hS 3).inter (isOpen_iInter_of_finite hB))

/-- On the auxiliary-tie admitted set the average operation is at least
`2/3`. -/
theorem mgBOp_ge (z : Space (mgDim L0 hu i j N Z m na)) (hz : z ∈ mgExtB L0 hu i j N Z m na Qc) :
    2 / 3 ≤ (bOp Z.T).value (fun c => (mgBArgs (Qc := Qc) L0 hu i j N Z m na c).eval z) :=
  bOp_value_ge Z.T _ ((ballM_iff _ _ (by norm_num) z).mp hz.2.2)

theorem mgψ3_reg (z : Space (mgDim L0 hu i j N Z m na)) (hz : z ∈ mgExtB L0 hu i j N Z m na Qc) (q : Fin 3) :
    (mgψ3 (Qc := Qc) L0 hu i j N Z m na q).RegularAt z := by
  have hst : ∀ t : Fin 4, (∀ ι, 0 < (mgSM L0 hu i j N Z m na Qc t ι).eval z) →
      (mgStPsi (Qc := Qc) L0 hu i j N Z m na t).RegularAt z := fun t h =>
    ⟨trivial, ⟨mgSArgs_reg L0 hu i j N Z m na Qc t z, mgS_ball L0 hu i j N Z m na Qc t z h⟩⟩
  fin_cases q
  · exact hst 1 hz.1
  · exact hst 3 hz.2.1
  · refine ⟨trivial, ⟨⟨mgBArgs_reg L0 hu i j N Z m na Qc z hz.1,
      (ballM_iff _ _ (bOp Z.T).radius_positive z).mp hz.2.2⟩, ?_⟩⟩
    have := mgBOp_ge L0 hu i j N Z m na Qc z hz
    show (bOp Z.T).value (fun c => (mgBArgs (Qc := Qc) L0 hu i j N Z m na c).eval z) ≠ 0
    linarith

end Sets

section Avoid

variable {s : Fin (mgDim L0 hu i j N Z m na)}
  (hT : ∀ t, mgT L0 hu i j N Z m na t ≠ s) (hX : ∀ q, mgX L0 hu i j N Z m na q ≠ s)
include hT hX

theorem mgSArgs_avoid (t : Fin 4) (c) : AvoidsCoord (mgSArgs (Qc := Qc) L0 hu i j N Z m na t c) s := by
  refine Fin.addCases (fun l => ?_) (fun q => ?_) c
  · simp only [mgSArgs, Fin.addCases_left]; exact avoidsCoord_coordinate (hX _)
  · simp only [mgSArgs, Fin.addCases_right]
    exact avoidsCoord_mul (avoidsCoord_coordinate (hX _))
      (avoidsCoord_affine (supp1_avoid (hT t) _))

theorem mgBArgs_avoid (c) : AvoidsCoord (mgBArgs (Qc := Qc) L0 hu i j N Z m na c) s := by
  refine Fin.addCases (fun l => ?_) (fun q => ?_) c
  · simp only [mgBArgs, Fin.addCases_left]
    exact avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_add (avoidsCoord_coordinate (hX _)) (avoidsCoord_constant _ _))
  · simp only [mgBArgs, Fin.addCases_right]
    refine avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_coordinate (hX _)) (avoidsCoord_mul
        (avoidsCoord_affine ?_) (avoidsCoord_analytic fun c => mgSArgs_avoid L0 hu i j N Z m na Qc hT hX 1 c)))
    simp [supp1_avoid (hT 0), supp1_avoid (hT 1)]

theorem mgψ3_avoid (q : Fin 3) : AvoidsCoord (mgψ3 (Qc := Qc) L0 hu i j N Z m na q) s := by
  have hst : ∀ t, AvoidsCoord (mgStPsi (Qc := Qc) L0 hu i j N Z m na t) s := fun t =>
    avoidsCoord_add (avoidsCoord_coordinate (hT t))
      (avoidsCoord_analytic fun c => mgSArgs_avoid L0 hu i j N Z m na Qc hT hX t c)
  fin_cases q
  · exact hst 1
  · exact hst 3
  · exact avoidsCoord_mul (avoidsCoord_coordinate (hX _))
      (avoidsCoord_inv (avoidsCoord_analytic fun c => mgBArgs_avoid L0 hu i j N Z m na Qc hT hX c))

end Avoid

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)

theorem mgExtB_inv (v v' : Space (3 + m)) (w w' : Space (na + 1))
    (hz : lgPt L0 i j (mbP L0 hu N Z) (3 + m) na xp e bi bj lg v w ∈ mgExtB L0 hu i j N Z m na Qc) :
    lgPt L0 i j (mbP L0 hu N Z) (3 + m) na xp e bi bj lg v' w' ∈ mgExtB L0 hu i j N Z m na Qc := by
  have gen : ∀ (E : TerminalExpression Qc), (∀ q, AvoidsCoord E (lgB L0 i j (mbP L0 hu N Z) (3 + m) na q)) →
      (∀ q, AvoidsCoord E (lgS2 L0 i j (mbP L0 hu N Z) (3 + m) na q)) →
      E.eval (lgPt L0 i j (mbP L0 hu N Z) (3 + m) na xp e bi bj lg v w) =
        E.eval (lgPt L0 i j (mbP L0 hu N Z) (3 + m) na xp e bi bj lg v' w') := fun E hB hS =>
    lg_eval_blocks_irrel L0 i j _ (3 + m) na E hB hS xp e bi bj lg v v' w w'
  have hTB : ∀ q t, mgT L0 hu i j N Z m na t ≠ lgB L0 i j (mbP L0 hu N Z) (3 + m) na q :=
    fun q t => lgTieI_ne_B L0 i j _ (3 + m) na t q
  have hXB : ∀ q p, mgX L0 hu i j N Z m na p ≠ lgB L0 i j (mbP L0 hu N Z) (3 + m) na q :=
    fun q p => lgP_ne_B L0 i j _ (3 + m) na p q
  have hTS : ∀ q t, mgT L0 hu i j N Z m na t ≠ lgS2 L0 i j (mbP L0 hu N Z) (3 + m) na q :=
    fun q t => lgTieI_ne_S2 L0 i j _ (3 + m) na t q
  have hXS : ∀ q p, mgX L0 hu i j N Z m na p ≠ lgS2 L0 i j (mbP L0 hu N Z) (3 + m) na q :=
    fun q p => lgP_ne_S2 L0 i j _ (3 + m) na p q
  obtain ⟨h1, h3, hb⟩ := hz
  refine ⟨fun ι => ?_, fun ι => ?_, fun ι => ?_⟩
  · rw [← gen _ (fun q => ballM_avoid _ _ _ (mgSArgs_avoid L0 hu i j N Z m na Qc (hTB q) (hXB q) 1) ι)
      (fun q => ballM_avoid _ _ _ (mgSArgs_avoid L0 hu i j N Z m na Qc (hTS q) (hXS q) 1) ι)]
    exact h1 ι
  · rw [← gen _ (fun q => ballM_avoid _ _ _ (mgSArgs_avoid L0 hu i j N Z m na Qc (hTB q) (hXB q) 3) ι)
      (fun q => ballM_avoid _ _ _ (mgSArgs_avoid L0 hu i j N Z m na Qc (hTS q) (hXS q) 3) ι)]
    exact h3 ι
  · rw [← gen _ (fun q => ballM_avoid _ _ _ (mgBArgs_avoid L0 hu i j N Z m na Qc (hTB q) (hXB q)) ι)
      (fun q => ballM_avoid _ _ _ (mgBArgs_avoid L0 hu i j N Z m na Qc (hTS q) (hXS q)) ι)]
    exact hb ι


theorem mgPt_extB (v : Space (3 + m)) (w : Space (na + 1))
    (hx : Fin.append xp e ∈ gUBase Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N)) :
    mgPt L0 hu i j N Z m na xp e bi bj v w ∈ mgExtB L0 hu i j N Z m na Qc := by
  obtain ⟨⟨hch, hψ⟩, -⟩ := hx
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
    rw [mgSArgs_eval, mgSPt_left]
    exact hshift i _ hch.1
  · refine (ballM_iff _ _ (shiftOp Z.T).radius_positive _).mpr ?_
    rw [mgSArgs_eval, mgSPt_right]
    exact hshift j _ hch.2
  · refine (ballM_iff _ _ (bOp Z.T).radius_positive _).mpr ?_
    rw [mgBArgs_eval, mgYs_eq]
    simp only [lgPt_p]
    have ho : (fun l => xp (mbLO L0 hu N Z l)) = gord (G := Z.G) (Fin.append xp e) := by
      funext l; rw [mb_gord]
    rw [ho]
    apply bArg_mem
    have h := hψ
    simp only [mem_preimage, gPsiPt, complexifyLinear_apply] at h
    exact h


end Hilbert16.TerminalAnnuli
