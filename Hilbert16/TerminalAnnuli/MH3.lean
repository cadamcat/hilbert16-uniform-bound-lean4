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
import Hilbert16.TerminalAnnuli.LMAvoid
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MH1
import Hilbert16.TerminalAnnuli.MH2
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxB5
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Straightened letters with three auxiliary stages: operation balls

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
variable (m nc nd na : ℕ) {cc : ℕ} (Qc : Fin cc → PrimitiveCall (mhDim L0 hu i j N Z m nc nd na))

section Sets

/-- The shift-ball margins at the end with logarithmic state tie `t`. -/
abbrev mhSM (t : Fin 4) : Fin (N.factor.ordinaryCount + Z.S0.card) × Bool → TerminalExpression Qc :=
  ballM (mhSArgs (Qc := Qc) L0 hu i j N Z m nc nd na t) (w0Real Z.T) (Z.T.δ / 2)

/-- The average-ball margins. -/
abbrev mhBM : Fin (N.factor.ordinaryCount + Z.S0.card) × Bool → TerminalExpression Qc :=
  ballM (mhBArgs (Qc := Qc) L0 hu i j N Z m nc nd na) 0 (1 / 2)

/-- The auxiliary-tie admitted set. -/
def mhExtB : Set (Space (mhDim L0 hu i j N Z m nc nd na)) :=
  {z | (∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc 1 ι).eval z) ∧ (∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc 3 ι).eval z) ∧
    ∀ ι, 0 < (mhBM L0 hu i j N Z m nc nd na Qc ι).eval z}

theorem mhSArgs_reg (t : Fin 4) (z : Space (mhDim L0 hu i j N Z m nc nd na)) (c) :
    (mhSArgs (Qc := Qc) L0 hu i j N Z m nc nd na t c).RegularAt z := by
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mhSArgs, Fin.addCases_left]; trivial
  · simp only [mhSArgs, Fin.addCases_right]; exact ⟨trivial, trivial⟩

theorem mhSM_cont (t : Fin 4) (ι) : Continuous (fun z => (mhSM L0 hu i j N Z m nc nd na Qc t ι).eval z) :=
  ArgsData.cont_of_reg (fun z => ballM_reg _ _ _ z (mhSArgs_reg L0 hu i j N Z m nc nd na Qc t z) ι)

theorem mhS_ball (t : Fin 4) (z : Space (mhDim L0 hu i j N Z m nc nd na))
    (h : ∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc t ι).eval z) :
    (fun c => (mhSArgs (Qc := Qc) L0 hu i j N Z m nc nd na t c).eval z) ∈
      ball (shiftOp Z.T).center (shiftOp Z.T).radius :=
  (ballM_iff _ _ (shiftOp Z.T).radius_positive z).mp h

theorem mhBArgs_reg (z : Space (mhDim L0 hu i j N Z m nc nd na))
    (h : ∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc 1 ι).eval z) (c) :
    (mhBArgs (Qc := Qc) L0 hu i j N Z m nc nd na c).RegularAt z := by
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mhBArgs, Fin.addCases_left]; exact ⟨trivial, ⟨trivial, trivial⟩⟩
  · simp only [mhBArgs, Fin.addCases_right]
    exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨mhSArgs_reg L0 hu i j N Z m nc nd na Qc 1 z,
      mhS_ball L0 hu i j N Z m nc nd na Qc 1 z h⟩⟩⟩⟩

theorem mhExtB_open : IsOpen (mhExtB L0 hu i j N Z m nc nd na Qc) := by
  set S1 := {z : Space (mhDim L0 hu i j N Z m nc nd na) | ∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc 1 ι).eval z}
  have hS : ∀ t : Fin 4, IsOpen {z : Space (mhDim L0 hu i j N Z m nc nd na) |
      ∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc t ι).eval z} := fun t => by
    have e : {z : Space (mhDim L0 hu i j N Z m nc nd na) | ∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc t ι).eval z} =
        ⋂ ι, {z | 0 < (mhSM L0 hu i j N Z m nc nd na Qc t ι).eval z} := by ext z; simp
    rw [e]
    exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (mhSM_cont L0 hu i j N Z m nc nd na Qc t ι)
  have hB : ∀ ι, IsOpen (S1 ∩ (fun z => (mhBM L0 hu i j N Z m nc nd na Qc ι).eval z) ⁻¹' Ioi 0) := fun ι =>
    ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (ballM_contAt _ _ _ z (mhBArgs_reg L0 hu i j N Z m nc nd na Qc z hz) ι).continuousWithinAt) (hS 1) isOpen_Ioi
  have e : mhExtB L0 hu i j N Z m nc nd na Qc = S1 ∩
      ({z | ∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc 3 ι).eval z} ∩
        ⋂ ι, (S1 ∩ (fun z => (mhBM L0 hu i j N Z m nc nd na Qc ι).eval z) ⁻¹' Ioi 0)) := by
    ext z
    simp only [mhExtB, S1, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨h1, h3, hb⟩
      exact ⟨h1, h3, fun ι => ⟨h1, hb ι⟩⟩
    · rintro ⟨h1, h3, hb⟩
      exact ⟨h1, h3, fun ι => (hb ι).2⟩
  rw [e]
  exact (hS 1).inter ((hS 3).inter (isOpen_iInter_of_finite hB))

/-- On the auxiliary-tie admitted set the average operation is at least
`2/3`. -/
theorem mhBOp_ge (z : Space (mhDim L0 hu i j N Z m nc nd na)) (hz : z ∈ mhExtB L0 hu i j N Z m nc nd na Qc) :
    2 / 3 ≤ (bOp Z.T).value (fun c => (mhBArgs (Qc := Qc) L0 hu i j N Z m nc nd na c).eval z) :=
  bOp_value_ge Z.T _ ((ballM_iff _ _ (by norm_num) z).mp hz.2.2)

theorem mhψ3_reg (z : Space (mhDim L0 hu i j N Z m nc nd na)) (hz : z ∈ mhExtB L0 hu i j N Z m nc nd na Qc) (q : Fin 3) :
    (mhψ3 (Qc := Qc) L0 hu i j N Z m nc nd na q).RegularAt z := by
  have hst : ∀ t : Fin 4, (∀ ι, 0 < (mhSM L0 hu i j N Z m nc nd na Qc t ι).eval z) →
      (mhStPsi (Qc := Qc) L0 hu i j N Z m nc nd na t).RegularAt z := fun t h =>
    ⟨trivial, ⟨mhSArgs_reg L0 hu i j N Z m nc nd na Qc t z, mhS_ball L0 hu i j N Z m nc nd na Qc t z h⟩⟩
  fin_cases q
  · exact hst 1 hz.1
  · exact hst 3 hz.2.1
  · refine ⟨trivial, ⟨⟨mhBArgs_reg L0 hu i j N Z m nc nd na Qc z hz.1,
      (ballM_iff _ _ (bOp Z.T).radius_positive z).mp hz.2.2⟩, ?_⟩⟩
    have := mhBOp_ge L0 hu i j N Z m nc nd na Qc z hz
    show (bOp Z.T).value (fun c => (mhBArgs (Qc := Qc) L0 hu i j N Z m nc nd na c).eval z) ≠ 0
    linarith

end Sets

section Avoid

variable {s : Fin (mhDim L0 hu i j N Z m nc nd na)}
  (hT : ∀ t, mhT L0 hu i j N Z m nc nd na t ≠ s) (hX : ∀ q, mhX L0 hu i j N Z m nc nd na q ≠ s)
include hT hX

theorem mhSArgs_avoid (t : Fin 4) (c) : AvoidsCoord (mhSArgs (Qc := Qc) L0 hu i j N Z m nc nd na t c) s := by
  refine Fin.addCases (fun l => ?_) (fun q => ?_) c
  · simp only [mhSArgs, Fin.addCases_left]; exact avoidsCoord_coordinate (hX _)
  · simp only [mhSArgs, Fin.addCases_right]
    exact avoidsCoord_mul (avoidsCoord_coordinate (hX _))
      (avoidsCoord_affine (supp1_avoid (hT t) _))

theorem mhBArgs_avoid (c) : AvoidsCoord (mhBArgs (Qc := Qc) L0 hu i j N Z m nc nd na c) s := by
  refine Fin.addCases (fun l => ?_) (fun q => ?_) c
  · simp only [mhBArgs, Fin.addCases_left]
    exact avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_add (avoidsCoord_coordinate (hX _)) (avoidsCoord_constant _ _))
  · simp only [mhBArgs, Fin.addCases_right]
    refine avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_coordinate (hX _)) (avoidsCoord_mul
        (avoidsCoord_affine ?_) (avoidsCoord_analytic fun c => mhSArgs_avoid L0 hu i j N Z m nc nd na Qc hT hX 1 c)))
    simp [supp1_avoid (hT 0), supp1_avoid (hT 1)]

theorem mhψ3_avoid (q : Fin 3) : AvoidsCoord (mhψ3 (Qc := Qc) L0 hu i j N Z m nc nd na q) s := by
  have hst : ∀ t, AvoidsCoord (mhStPsi (Qc := Qc) L0 hu i j N Z m nc nd na t) s := fun t =>
    avoidsCoord_add (avoidsCoord_coordinate (hT t))
      (avoidsCoord_analytic fun c => mhSArgs_avoid L0 hu i j N Z m nc nd na Qc hT hX t c)
  fin_cases q
  · exact hst 1
  · exact hst 3
  · exact avoidsCoord_mul (avoidsCoord_coordinate (hX _))
      (avoidsCoord_inv (avoidsCoord_analytic fun c => mhBArgs_avoid L0 hu i j N Z m nc nd na Qc hT hX c))

end Avoid

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)

theorem mhExtB_inv (vb vb' : Space (3 + m)) (vc vc' : Space nc) (vd vd' : Space nd)
    (w w' : Space (na + 1))
    (hz : lmPt L0 i j (mbP L0 hu N Z) (3 + m) nc nd na xp e bi bj lg vb vc vd w ∈
      mhExtB L0 hu i j N Z m nc nd na Qc) :
    lmPt L0 i j (mbP L0 hu N Z) (3 + m) nc nd na xp e bi bj lg vb' vc' vd' w' ∈
      mhExtB L0 hu i j N Z m nc nd na Qc := by
  have gen : ∀ (E : TerminalExpression Qc),
      (∀ s, (∀ t, mhT L0 hu i j N Z m nc nd na t ≠ s) → (∀ p, mhX L0 hu i j N Z m nc nd na p ≠ s) →
        AvoidsCoord E s) →
      E.eval (lmPt L0 i j (mbP L0 hu N Z) (3 + m) nc nd na xp e bi bj lg vb vc vd w) =
        E.eval (lmPt L0 i j (mbP L0 hu N Z) (3 + m) nc nd na xp e bi bj lg vb' vc' vd' w') :=
    fun E hE => lm_eval_bcds_irrel L0 i j _ (3 + m) nc nd na xp e bi bj lg E
      (fun q => hE _ (fun t => lmTieI_ne_B L0 i j _ _ _ _ _ t q) (fun p => lmP_ne_B L0 i j _ _ _ _ _ p q))
      (fun q => hE _ (fun t => lmTieI_ne_C L0 i j _ _ _ _ _ t q) (fun p => lmP_ne_C L0 i j _ _ _ _ _ p q))
      (fun q => hE _ (fun t => lmTieI_ne_D L0 i j _ _ _ _ _ t q) (fun p => lmP_ne_D L0 i j _ _ _ _ _ p q))
      (fun q => hE _ (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q)) vb vb' vc vc' vd vd' w w'
  obtain ⟨h1, h3, hb⟩ := hz
  refine ⟨fun ι => ?_, fun ι => ?_, fun ι => ?_⟩
  · rw [← gen _ (fun s hT hX => ballM_avoid _ _ _ (mhSArgs_avoid L0 hu i j N Z m nc nd na Qc hT hX 1) ι)]
    exact h1 ι
  · rw [← gen _ (fun s hT hX => ballM_avoid _ _ _ (mhSArgs_avoid L0 hu i j N Z m nc nd na Qc hT hX 3) ι)]
    exact h3 ι
  · rw [← gen _ (fun s hT hX => ballM_avoid _ _ _ (mhBArgs_avoid L0 hu i j N Z m nc nd na Qc hT hX) ι)]
    exact hb ι

theorem mhPt_extB (vb : Space (3 + m)) (vc : Space nc) (vd : Space nd) (w : Space (na + 1))
    (hx : Fin.append xp e ∈ gUBase Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N)) :
    mhPt L0 hu i j N Z m nc nd na xp e bi bj vb vc vd w ∈ mhExtB L0 hu i j N Z m nc nd na Qc := by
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
    rw [mhSArgs_eval, mhSPt_left]
    exact hshift i _ hch.1
  · refine (ballM_iff _ _ (shiftOp Z.T).radius_positive _).mpr ?_
    rw [mhSArgs_eval, mhSPt_right]
    exact hshift j _ hch.2
  · refine (ballM_iff _ _ (bOp Z.T).radius_positive _).mpr ?_
    rw [mhBArgs_eval, mhYs_eq]
    simp only [lmPt_p]
    have ho : (fun l => xp (mbLO L0 hu N Z l)) = gord (G := Z.G) (Fin.append xp e) := by
      funext l; rw [mb_gord]
    rw [ho]
    apply bArg_mem
    have h := hψ
    simp only [mem_preimage, gPsiPt, complexifyLinear_apply] at h
    exact h


end Hilbert16.TerminalAnnuli
