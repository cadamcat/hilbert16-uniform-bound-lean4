import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LGAvoid
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Straightened short letters: margins, completeness and block invariance

The admitted set is cut out by finitely many complete margins: the ball
margins of both slow-curve points and of the rescaled average argument, and
the tower margins of the passage. The auxiliary ties and the ball margins
read only the letter base and the logarithmic ties; the output tie and the
tower margins do not read the second-stage block.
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
variable (R : ℝ) (hR : 0 < R) (B : StepBox D.spec) (Nst : ℕ)

local notation "Q" => mbQ L0 hu i j N Z

section Avoid

variable {s : Fin (mbDim L0 hu i j N Z)}
  (hT : ∀ t, mbT L0 hu i j N Z t ≠ s) (hX : ∀ q, mbX L0 hu i j N Z q ≠ s)
include hT hX

theorem mbSArgs_avoid (t : Fin 4) (c) : AvoidsCoord (mbSArgs L0 hu i j N Z t c) s := by
  refine Fin.addCases (fun l => ?_) (fun q => ?_) c
  · simp only [mbSArgs, Fin.addCases_left]; exact avoidsCoord_coordinate (hX _)
  · simp only [mbSArgs, Fin.addCases_right]
    exact avoidsCoord_mul (avoidsCoord_coordinate (hX _))
      (avoidsCoord_affine (supp1_avoid (hT t) _))

theorem mbBArgs_avoid (c) : AvoidsCoord (mbBArgs L0 hu i j N Z c) s := by
  refine Fin.addCases (fun l => ?_) (fun q => ?_) c
  · simp only [mbBArgs, Fin.addCases_left]
    exact avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_add (avoidsCoord_coordinate (hX _)) (avoidsCoord_constant _ _))
  · simp only [mbBArgs, Fin.addCases_right]
    refine avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_coordinate (hX _)) (avoidsCoord_mul
        (avoidsCoord_affine ?_) (avoidsCoord_analytic fun c => mbSArgs_avoid L0 hu i j N Z hT hX 1 c)))
    simp [supp1_avoid (hT 0), supp1_avoid (hT 1)]

theorem mbψB_avoid (q : Fin 3) : AvoidsCoord (mbψB L0 hu i j N Z q) s := by
  have hst : ∀ t, AvoidsCoord (mbStPsi L0 hu i j N Z t) s := fun t =>
    avoidsCoord_add (avoidsCoord_coordinate (hT t))
      (avoidsCoord_analytic fun c => mbSArgs_avoid L0 hu i j N Z hT hX t c)
  fin_cases q
  · exact hst 1
  · exact hst 3
  · exact avoidsCoord_mul (avoidsCoord_coordinate (hX _))
      (avoidsCoord_inv (avoidsCoord_analytic fun c => mbBArgs_avoid L0 hu i j N Z hT hX c))

end Avoid

theorem mbXd_avoids_S2 (q : Fin (0 + 1)) :
    (mbXd L0 hu i j N Z).Avoids (lgS2 L0 i j (mbP L0 hu N Z) 3 0 q) :=
  ⟨lgTieI_ne_S2 L0 i j _ 3 0 0 q, lgTieI_ne_S2 L0 i j _ 3 0 2 q, lgB_ne_S2 L0 i j _ 3 0 0 q,
    lgB_ne_S2 L0 i j _ 3 0 2 q, fun _ => lgP_ne_S2 L0 i j _ 3 0 _ q,
    fun _ => lgP_ne_S2 L0 i j _ 3 0 _ q⟩

/-- The margin index of the admitted set. -/
abbrev mbMIdx (K mL mR k Nst : ℕ) : Type :=
  ((Fin K × Bool) ⊕ (Fin K × Bool) ⊕ (Fin K × Bool)) ⊕ (UIdx mL mR (k + 1) Nst ⊕ Fin Nst ⊕ Fin Nst)

/-- The margins of the admitted set. -/
def mbM : mbMIdx (N.factor.ordinaryCount + Z.S0.card) mL mR N.factor.ordinaryCount Nst →
    TerminalExpression Q
  | .inl (.inl ι) => mbSM L0 hu i j N Z 1 ι
  | .inl (.inr (.inl ι)) => mbSM L0 hu i j N Z 3 ι
  | .inl (.inr (.inr ι)) => mbBM L0 hu i j N Z ι
  | .inr (.inl ι) => uM (mbTw L0 hu i j N Z D R hR) B Nst ι
  | .inr (.inr (.inl m)) => inNeg (mbTw L0 hu i j N Z D R hR) B Nst m
  | .inr (.inr (.inr m)) => inPos (mbTw L0 hu i j N Z D R hR) B Nst m

theorem mbM_pos (z : Space (mbDim L0 hu i j N Z)) (hz : z ∈ mbExt L0 hu i j N Z D R hR B Nst) (ι) :
    0 < (mbM L0 hu i j N Z D R hR B Nst ι).eval z := by
  obtain ⟨⟨h1, h3, hb⟩, hV⟩ := hz
  rcases ι with (ι | ι | ι) | (ι | m | m)
  · exact h1 ι
  · exact h3 ι
  · exact hb ι
  · exact hV.1 ι
  · exact (hV.2 m m.isLt).1
  · exact (hV.2 m m.isLt).2

theorem mbExt_iff (z : Space (mbDim L0 hu i j N Z)) :
    z ∈ mbExt L0 hu i j N Z D R hR B Nst ↔ ∀ ι, 0 < (mbM L0 hu i j N Z D R hR B Nst ι).eval z := by
  refine ⟨fun hz ι => mbM_pos L0 hu i j N Z D R hR B Nst z hz ι, fun h => ?_⟩
  exact ⟨⟨fun ι => h (.inl (.inl ι)), fun ι => h (.inl (.inr (.inl ι))),
    fun ι => h (.inl (.inr (.inr ι)))⟩,
    ⟨fun ι => h (.inr (.inl ι)), fun m _ => ⟨h (.inr (.inr (.inl m))), h (.inr (.inr (.inr m)))⟩⟩⟩

theorem mbM_reg (hN : 0 < Nst) (z : Space (mbDim L0 hu i j N Z))
    (hz : z ∈ mbExt L0 hu i j N Z D R hR B Nst) (ι) :
    (mbM L0 hu i j N Z D R hR B Nst ι).RegularAt z := by
  obtain ⟨⟨h1, h3, hb⟩, hV⟩ := hz
  rcases ι with (ι | ι | ι) | (ι | m | m)
  · exact ballM_reg _ _ _ z (mbSArgs_reg L0 hu i j N Z 1 z) ι
  · exact ballM_reg _ _ _ z (mbSArgs_reg L0 hu i j N Z 3 z) ι
  · exact ballM_reg _ _ _ z (mbBArgs_reg L0 hu i j N Z z h1) ι
  · exact uM_regular _ B Nst z hV.1 ι
  · exact (inputs_regular _ B Nst hN z hV m).1
  · exact (inputs_regular _ B Nst hN z hV m).2

theorem mbExt_complete (hN : 0 < Nst) (zs : ℕ → Space (mbDim L0 hu i j N Z)) (b)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (mbM L0 hu i j N Z D R hR B Nst ι).eval (zs n)) :
    b ∈ mbExt L0 hu i j N Z D R hR B Nst := by
  have h1 : ∀ ι, 0 < (mbSM L0 hu i j N Z 1 ι).eval b := fun ι =>
    pos_of_limit ((mbSM_cont L0 hu i j N Z 1 ι).continuousAt) hlim (hm (.inl (.inl ι)))
  have h3 : ∀ ι, 0 < (mbSM L0 hu i j N Z 3 ι).eval b := fun ι =>
    pos_of_limit ((mbSM_cont L0 hu i j N Z 3 ι).continuousAt) hlim (hm (.inl (.inr (.inl ι))))
  have hb : ∀ ι, 0 < (mbBM L0 hu i j N Z ι).eval b := fun ι =>
    pos_of_limit (ballM_contAt _ _ _ b (mbBArgs_reg L0 hu i j N Z b h1) ι) hlim
      (hm (.inl (.inr (.inr ι))))
  exact ⟨⟨h1, h3, hb⟩, gV_complete _ B Nst hN zs b hlim (fun ι => hm (.inr (.inl ι)))
    (fun m => hm (.inr (.inr (.inl m)))) (fun m => hm (.inr (.inr (.inr m))))⟩

theorem mbM_avoid_S2 (hN : 0 < Nst) (ι) (q : Fin (0 + 1)) :
    AvoidsCoord (mbM L0 hu i j N Z D R hR B Nst ι) (lgS2 L0 i j (mbP L0 hu N Z) 3 0 q) := by
  have hT : ∀ t, mbT L0 hu i j N Z t ≠ lgS2 L0 i j (mbP L0 hu N Z) 3 0 q := fun t =>
    lgTieI_ne_S2 L0 i j _ 3 0 t q
  have hX : ∀ p, mbX L0 hu i j N Z p ≠ lgS2 L0 i j (mbP L0 hu N Z) 3 0 q := fun p =>
    lgP_ne_S2 L0 i j _ 3 0 p q
  have hav := mbXd_avoids_S2 L0 hu i j N Z q
  have gG := ArgsData.bundle_avoid (Qc := Q) D R hR hav
  have dG : ∀ l, AvoidsCoord ((mbXd L0 hu i j N Z).driftE (Qc := Q) D l) _ :=
    fun l => ArgsData.driftE_avoid D hav l
  rcases ι with (ι | ι | ι) | (ι | m | m)
  · exact ballM_avoid _ _ _ (mbSArgs_avoid L0 hu i j N Z hT hX 1) ι
  · exact ballM_avoid _ _ _ (mbSArgs_avoid L0 hu i j N Z hT hX 3) ι
  · exact ballM_avoid _ _ _ (mbBArgs_avoid L0 hu i j N Z hT hX) ι
  · exact uM_avoid (mbTw L0 hu i j N Z D R hR) B Nst hN gG dG ι
  · exact (inputs_avoid (mbTw L0 hu i j N Z D R hR) B Nst hN gG m).1
  · exact (inputs_avoid (mbTw L0 hu i j N Z D R hR) B Nst hN gG m).2

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)

theorem mbψB_inv (v v' : Space 3) (w w' : Space (0 + 1)) (q : Fin 3) :
    (mbψB L0 hu i j N Z q).eval (lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v w) =
      (mbψB L0 hu i j N Z q).eval (lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v' w') := by
  refine lg_eval_blocks_irrel L0 i j _ 3 0 _ (fun q' => ?_) (fun q' => ?_) xp e bi bj lg v v' w w'
  · exact mbψB_avoid L0 hu i j N Z (fun t => lgTieI_ne_B L0 i j _ 3 0 t q')
      (fun p => lgP_ne_B L0 i j _ 3 0 p q') q
  · exact mbψB_avoid L0 hu i j N Z (fun t => lgTieI_ne_S2 L0 i j _ 3 0 t q')
      (fun p => lgP_ne_S2 L0 i j _ 3 0 p q') q

theorem mbψE_inv (hN : 0 < Nst) (v : Space 3) (w w' : Space (0 + 1)) (q : Fin (0 + 1)) :
    (mbψE L0 hu i j N Z D R hR B Nst q).eval (lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v w) =
      (mbψE L0 hu i j N Z D R hR B Nst q).eval
        (lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v w') := by
  have hNr : (Nst : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine lg_eval_s2_irrel L0 i j _ 3 0 _ (fun q' => ?_) xp e bi bj lg v w w'
  have iA := iterExprX_avoid B (ArgsData.bundle_avoid (Qc := Q) D R hR
    (mbXd_avoids_S2 L0 hu i j N Z q')) R hR Nst hNr Nst
  exact avoidsCoord_add (avoidsCoord_add (avoidsCoord_coordinate (lgB_ne_S2 L0 i j _ 3 0 1 q'))
      (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (lgB_ne_S2 L0 i j _ 3 0 0 q'))))
    (avoidsCoord_add (avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_coordinate (lgB_ne_S2 L0 i j _ 3 0 2 q'))
        (avoidsCoord_add (avoidsCoord_coordinate (lgTieI_ne_S2 L0 i j _ 3 0 2 q'))
          (avoidsCoord_mul (avoidsCoord_constant _ _)
            (avoidsCoord_coordinate (lgTieI_ne_S2 L0 i j _ 3 0 0 q'))))))
      (avoidsCoord_mul (avoidsCoord_constant _ _) iA))

theorem mbExtB_inv (v v' : Space 3) (w w' : Space (0 + 1))
    (hz : lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v w ∈ mbExtB L0 hu i j N Z) :
    lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v' w' ∈ mbExtB L0 hu i j N Z := by
  have gen : ∀ (E : TerminalExpression Q), (∀ q, AvoidsCoord E (lgB L0 i j (mbP L0 hu N Z) 3 0 q)) →
      (∀ q, AvoidsCoord E (lgS2 L0 i j (mbP L0 hu N Z) 3 0 q)) →
      E.eval (lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v w) =
        E.eval (lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v' w') := fun E hB hS =>
    lg_eval_blocks_irrel L0 i j _ 3 0 E hB hS xp e bi bj lg v v' w w'
  have hTB : ∀ q t, mbT L0 hu i j N Z t ≠ lgB L0 i j (mbP L0 hu N Z) 3 0 q :=
    fun q t => lgTieI_ne_B L0 i j _ 3 0 t q
  have hXB : ∀ q p, mbX L0 hu i j N Z p ≠ lgB L0 i j (mbP L0 hu N Z) 3 0 q :=
    fun q p => lgP_ne_B L0 i j _ 3 0 p q
  have hTS : ∀ q t, mbT L0 hu i j N Z t ≠ lgS2 L0 i j (mbP L0 hu N Z) 3 0 q :=
    fun q t => lgTieI_ne_S2 L0 i j _ 3 0 t q
  have hXS : ∀ q p, mbX L0 hu i j N Z p ≠ lgS2 L0 i j (mbP L0 hu N Z) 3 0 q :=
    fun q p => lgP_ne_S2 L0 i j _ 3 0 p q
  obtain ⟨h1, h3, hb⟩ := hz
  refine ⟨fun ι => ?_, fun ι => ?_, fun ι => ?_⟩
  · rw [← gen _ (fun q => ballM_avoid _ _ _ (mbSArgs_avoid L0 hu i j N Z (hTB q) (hXB q) 1) ι)
      (fun q => ballM_avoid _ _ _ (mbSArgs_avoid L0 hu i j N Z (hTS q) (hXS q) 1) ι)]
    exact h1 ι
  · rw [← gen _ (fun q => ballM_avoid _ _ _ (mbSArgs_avoid L0 hu i j N Z (hTB q) (hXB q) 3) ι)
      (fun q => ballM_avoid _ _ _ (mbSArgs_avoid L0 hu i j N Z (hTS q) (hXS q) 3) ι)]
    exact h3 ι
  · rw [← gen _ (fun q => ballM_avoid _ _ _ (mbBArgs_avoid L0 hu i j N Z (hTB q) (hXB q)) ι)
      (fun q => ballM_avoid _ _ _ (mbBArgs_avoid L0 hu i j N Z (hTS q) (hXS q)) ι)]
    exact hb ι

theorem mbExt_inv (hN : 0 < Nst) (v : Space 3) (w w' : Space (0 + 1))
    (hz : lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v w ∈ mbExt L0 hu i j N Z D R hR B Nst) :
    lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v w' ∈ mbExt L0 hu i j N Z D R hR B Nst := by
  rw [mbExt_iff] at hz ⊢
  intro ι
  rw [← lg_eval_s2_irrel L0 i j _ 3 0 _ (mbM_avoid_S2 L0 hu i j N Z D R hR B Nst hN ι)
    xp e bi bj lg v w w']
  exact hz ι

#print axioms mbExt_complete
#print axioms mbψE_inv

end Hilbert16.TerminalAnnuli
