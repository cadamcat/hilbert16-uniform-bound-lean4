import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Margins
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixInput
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixSys
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Damped mixed letters: the letter system and the terminal letter

Source: 10-terminal.tex:220–252; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable (lib : RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm G.κ G.ω0 G.hω0)
    (G.M.certificate rfl)))

local notation "DM" => tgDim L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N)
local notation "Q" => mxQ G L0 i j lib

/-- The letter-specific data of a damped mixed letter. -/
def mxInput : TGInput L0 i j (boxTie L0 i j true) 0 (mxNA N)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) (G.presentation L0 i j) where
  cc := 1
  Qc := Q
  ExtB := univ
  ExtB_open := isOpen_univ
  Ext := mxExt G L0 i j lib
  Ext_open := mxExt_open G L0 i j lib
  Ext_sub := subset_univ _
  ψB := fun q => q.elim0
  ψE := mxψE G L0 i j lib
  ψB_reg := fun _ _ q => q.elim0
  ψ_reg := fun z hz q => by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp only [mxψE, Fin.append_left]; exact kargE_reg G L0 i j lib hz q
    · simp only [mxψE, Fin.append_right, outE]
      exact ⟨argE_reg G L0 i j lib _ z, hz.2⟩
  ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
  ψ_inv := fun xp e bi bj lg v w w' q => by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp only [mxψE, Fin.append_left]
      have h1 := congrFun (kargE_eval G L0 i j lib
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N) xp e bi bj lg v w)) q
      have h2 := congrFun (kargE_eval G L0 i j lib
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N) xp e bi bj lg v w')) q
      rw [h1, h2]
      simp only [mxT, mxP, tgPt_tie, tgPt_p]
    · simp only [mxψE, Fin.append_right]
      rw [outE_eval, outE_eval]
      simp only [mxT, mxP, tgPt_tie, tgPt_p]
  ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
  Ext_inv := fun xp e bi bj lg v w w' h => by
    have e1 : ∀ b, (fun l => (argE G L0 i j lib b l).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N) xp e bi bj lg v w')) =
        (fun l => (argE G L0 i j lib b l).eval
          (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N) xp e bi bj lg v w)) := by
      intro b
      rw [argE_eval, argE_eval]
      simp only [mxT, mxP, tgPt_tie, tgPt_p]
    show _ ∧ _
    rw [e1, e1]
    exact h
  Adm := mxAdm G L0 i j lib
  Adm_open := mxAdm_open G L0 i j lib
  T0 := mxT0 G L0 i j lib
  T0_reg := fun z _ hA => by
    refine ⟨trivial, ⟨trivial, ?_⟩⟩
    exact (mxAdm_iff G L0 i j lib z).mp hA
  T0_eval := fun xp e bi bj lg v w _ _ => by
    simp only [mxT0, TerminalExpression.eval, tgPt_s2, independentJet]
    show _ + -1 * G.M.kernel.transfer (fun q => tgPt L0 i j
      (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N) xp e bi bj lg v w
      (mxArgIdx (N := N) L0 i j q)) = _
    simp only [mxArgIdx, tgPt_s2]
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  kernel_adm := fun xp e bi bj lg v w hA => by
    have h := (mxAdm_iff G L0 i j lib _).mp hA
    simp only [mxArgIdx, tgPt_s2] at h
    exact h
  mCount := Fintype.card (MxMI N)
  m := fun q => mxM G L0 i j lib ((Fintype.equivFin _).symm q)
  m_reg := fun z _ q => mxM_reg G L0 i j lib z _
  m_pos := fun z hz q => mxM_pos G L0 i j lib hz _
  complete := fun zs b _ hlim hm => mxExt_complete G L0 i j lib zs b hlim fun ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := Fintype.card (DRoomIdx (simpleZeroSpec Fm G.κ G.ω0 G.hω0))
  am := fun q => droomM (Qc := Q) (mxArgIdx (N := N) L0 i j) G.M ((Fintype.equivFin _).symm q)
  am_reg := fun z _ q => droomM_regular _ G.M z _
  am_pos := fun z hz q => hz _
  am_complete := fun zs b _ hlim hm ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    refine pos_of_limit ((droomM_cont (Qc := Q) _ G.M ι).continuousAt) hlim ⟨c, hc, fun n => ?_⟩
    have := h n
    simp only [Equiv.symm_apply_apply] at this
    exact this
  base_charts := fun x hx => by
    refine ⟨hx.1.1.1.1, hx.1.1.1.2, fun t => ?_⟩
    fin_cases t
    · simp only [boxTie, stageRange]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, if_true, mem_Ioi]
      have := hx.1.1.2.1
      simpa [tgTie_val, rdClockL, tgBI] using this
    · simp [boxTie, stageRange]
    · simp only [boxTie, stageRange]
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, if_true,
        mem_Ioi]
      have := hx.1.1.2.2
      simpa [tgTie_val, rdClockR, tgBJ] using this
    · simp [boxTie, stageRange]
  act_ext := fun xp e hx => by
    refine ⟨?_, ?_⟩
    · rw [mxAct_arg]
      have h := hx.1.2
      unfold endC endρ
      cases hf : G.fwd
      · simp only [Bool.false_eq_true, ite_false]; exact h.2
      · simp only [ite_true]; exact h.1.1
    · rw [mxAct_arg]
      have h := hx.1.2
      unfold endC endρ
      cases hf : G.fwd
      · simp only [Bool.not_false, ite_true]; exact h.1.1
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]; exact h.2
  act_adm := fun xp e hx => by
    rw [mxAdm_iff]
    simp only [mxArgIdx, tgPt_s2, mxψE, Fin.append_left]
    rw [mxAct_kargs]
    exact hx.2
  arg_id := fun xp e hx q => by
    simp only [mxψE, Fin.append_left]
    exact congrFun (mxAct_kargs G L0 i j lib xp e _ 0) q
  out_id := fun xp e hx => by
    simp only [mxψE, Fin.append_right]
    exact mxAct_out G L0 i j lib xp e _ 0

/-- The terminal letter system of a damped mixed letter. -/
def mxSystem : TerminalLetterSystem (G.presentation L0 i j) :=
  tgSystem L0 i j (boxTie L0 i j true) 0 (mxNA N) (lpι L0 N.profiles.count N.factor.ordinaryCount)
    (mxInput G L0 i j lib)

/-- A damped mixed letter. -/
def letter : TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := mxNA N
  parameter := letterParam L0 N
  presentation := G.presentation L0 i j
  certificate := .primitive (.mixed (simpleZeroSpec Fm G.κ G.ω0 G.hω0) (G.M.certificate rfl)) lib
    G.M.stateRoom
  expressionSystem := mxSystem G L0 i j lib

end MixData

end Hilbert16.BoxKernels
