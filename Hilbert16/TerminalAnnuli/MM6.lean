import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGData
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LGLetter
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MM1
import Hilbert16.TerminalAnnuli.MM2
import Hilbert16.TerminalAnnuli.MM3
import Hilbert16.TerminalAnnuli.MM4
import Hilbert16.TerminalAnnuli.MM5
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.RoomMargins
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Trimmed mixed letters: letter systems

The letter-specific data of a trimmed mixed letter over the literal atlas of
a presentation, with trim clock lengths below a bound `Tmax`, its terminal
letter system, and existence of fitted step boxes for every positive
clock-ratio length, every positive bound and large rooms with state room to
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
variable {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (ΔW κr Tmax : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => mmCall L0 hu i j N Z D M lib
local notation "NA" => cNa mL mR N.factor.ordinaryCount
local notation "AQ" => l3aq (shortAtlas L0 hu) N

/-- The letter-specific data of a trimmed mixed letter. -/
def mmInput (hfit : MmFit N D M1 M2 Tmax Bf Nf Rf Bb Nb Rb R') (hΔW : 0 < ΔW) :
    LGInput L0 hu i j (3 + 3) NA (mbι L0 hu N Z)
      (gMPresentation Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr M Tmax) where
  cc := 1
  Qc := Q
  ExtB := mmExtB L0 hu i j N Z D M lib κr
  ExtB_open := mmExtB_open L0 hu i j N Z D M lib κr
  Ext := mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R'
  Ext_open := mmExt_open L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R'
    hfit.fF.N_pos hfit.fB.N_pos
  Ext_sub := fun _ hz => hz.1
  ψB := mmψB L0 hu i j N Z D M lib ΔW κr
  ψE := mmψE L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR'
  ψB_reg := mmψB_reg L0 hu i j N Z D M lib ΔW κr
  ψ_reg := mmψE_reg L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR'
    hfit.fF.N_pos hfit.fB.N_pos
  ψB_inv := fun xp e bi bj lg v w v' w' q =>
    mmψB_inv L0 hu i j N Z D M lib ΔW κr xp e bi bj lg v v' w w' q
  ψ_inv := fun xp e bi bj lg v w w' q =>
    mmψE_inv L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR' xp e bi bj lg
      hfit.fF.N_pos hfit.fB.N_pos v w w' q
  ExtB_inv := fun xp e bi bj lg v w v' w' h =>
    mmExtB_inv L0 hu i j N Z D M lib κr xp e bi bj lg v v' w w' h
  Ext_inv := fun xp e bi bj lg v w w' h =>
    mmExt_inv L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' xp e bi bj lg
      hfit.fF.N_pos hfit.fB.N_pos v w w' h
  Adm := mmAdm L0 hu i j N Z D M lib
  Adm_open := mmAdm_open L0 hu i j N Z D M lib
  T0 := mmT0 L0 hu i j N Z D M lib
  T0_reg := fun z _ hA => mmT0_reg L0 hu i j N Z D M lib z hA
  T0_eval := fun xp e bi bj lg v w _ _ => mmT0_eval L0 hu i j N Z D M lib xp e bi bj lg v w
  kernel_adm := fun xp e bi bj lg v w hA => by
    have h := mmAdm_args L0 hu i j N Z D M lib _ hA
    simp only [mmArgIdx, mmS2, lgPt_s2] at h
    exact h
  mCount := Fintype.card (mmMIdx (N.factor.ordinaryCount + Z.S0.card) mL mR
    N.factor.ordinaryCount N.profiles.count Nf Nb)
  m := fun q => mmM L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R'
    ((Fintype.equivFin _).symm q)
  m_reg := fun z hz q => mmM_reg L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R'
    hfit.fF.N_pos hfit.fB.N_pos z hz _
  m_pos := fun z hz q => mmM_pos L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' z hz _
  complete := fun zs b _ hlim hm => mmExt_complete L0 hu i j N Z D M lib κr Bf Nf Rf hRf
    Bb Nb Rb hRb R' hfit.fF.N_pos hfit.fB.N_pos zs b hlim fun ι => by
      obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
      exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := Fintype.card (RoomIdx D.spec)
  am := fun q => roomM (Qc := Q) (mmArgIdx L0 hu i j N Z D) M ((Fintype.equivFin _).symm q)
  am_reg := fun z _ q => roomM_regular _ M z _
  am_pos := fun z hz q => hz _
  am_complete := fun zs b _ hlim hm ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    refine pos_of_limit ((roomM_cont (Qc := Q) _ M ι).continuousAt) hlim ⟨c, hc, fun n => ?_⟩
    have := h n
    simp only [Equiv.symm_apply_apply] at this
    exact this
  base_charts := fun x hx => by
    rw [← blk_append_eq x] at hx ⊢
    have hch : Fin.append (blk1 _ 4 x) (blk2 _ 4 x) ∈ genChartSet (G := Z.G) i j :=
      hx.1.1.1.1.1
    refine ⟨?_, ?_⟩
    · rw [← mb_cpt_left]; exact hch.1.1
    · rw [← mb_cpt_right]; exact hch.2.1
  act_ext := fun xp e hx =>
    mmExt_actual L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf Bb Nb Rb hRb R' hR' xp e hfit hΔW hx 0
  act_adm := fun xp e hx => by
    show ∀ ι, _
    have hv := mmArgs_vec L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf Bb Nb Rb R' hR' xp e hfit
      hΔW hx 0
    have hA : ∀ ι, 0 < (roomM (Qc := Q) (mmArgIdx L0 hu i j N Z D) M ι).eval
        (lgPt L0 i j (mbP L0 hu N Z) (3 + 3) NA xp e (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e))
          (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
          (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e))
          (mmVA L0 hu i j N Z D M lib ΔW κr xp e)
          (fun q => (mmψE L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval
            (mmZ L0 hu i j N Z D M lib ΔW κr xp e 0))) := by
      refine (roomM_iff (Qc := Q) _ M _).mpr ?_
      have e1 : (fun q => lgPt L0 i j (mbP L0 hu N Z) (3 + 3) NA xp e
          (lgBI L0 i (mbι L0 hu N Z) (Fin.append xp e)) (lgBJ L0 j (mbι L0 hu N Z) (Fin.append xp e))
          (lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)) (mmVA L0 hu i j N Z D M lib ΔW κr xp e)
          (fun q => (mmψE L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval
            (mmZ L0 hu i j N Z D M lib ΔW κr xp e 0)) (mmArgIdx L0 hu i j N Z D q)) =
          fun q => (mmArgs L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf R' hR' q).eval
            (mmZ L0 hu i j N Z D M lib ΔW κr xp e 0) := by
        funext q
        simp only [mmArgIdx, mmS2, lgPt_s2, mmψE]
        erw [Fin.append_left]
      have hm : gMCompArgs Z.G i j Z.T Z.L AQ D M1 ΔW κr (Fin.append xp e) ∈ M.domain := hx.2.1
      exact cast (congrArg (fun v => v ∈ M.domain) (e1.trans hv)).symm hm
    exact hA
  arg_id := fun xp e hx q => by
    have hv := mmArgs_vec L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf Bb Nb Rb R' hR' xp e hfit
      hΔW hx 0
    simp only [mmψE, Fin.append_left]
    exact congrFun hv q
  out_id := fun xp e hx => by
    simp only [mmψE, Fin.append_right]
    exact mmOut_val L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf Bb Nb Rb hRb R' xp e hfit hΔW hx 0

/-- The terminal letter system of a trimmed mixed letter. -/
def mmSystem (hfit : MmFit N D M1 M2 Tmax Bf Nf Rf Bb Nb Rb R') (hΔW : 0 < ΔW) :
    TerminalLetterSystem (gMPresentation Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr M Tmax) :=
  lgSystem L0 hu i j (3 + 3) NA (mbι L0 hu N Z)
    (mmInput L0 hu i j N Z D M1 M2 M lib ΔW κr Tmax Bf Nf Rf hRf Bb Nb Rb hRb R' hR' hfit hΔW)

variable {N D M1 M2 Tmax}

theorem exists_mmFit (hT : 0 < Tmax) (h1 : RoomFit M1) (h2 : RoomFit M2) :
    ∃ (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (_ : 0 < Rf) (Bb : StepBox D.reverse.spec) (Nb : ℕ)
      (Rb : ℝ) (_ : 0 < Rb) (R' : ℝ) (_ : 0 < R'),
        MmFit N D M1 M2 Tmax Bf Nf Rf Bb Nb Rb R' := by
  have h2T : 0 < 2 * Tmax := by linarith
  set tF : Fin mR → ℝ := fun l =>
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Tmax)) / |(D.κ : ℝ)|
  set tB : Fin mL → ℝ := fun l =>
    |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Tmax)) / |(D.reverse.κ : ℝ)|
  have hms1 : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  have hms2 : 0 < M2.maxSlope := by
    linarith [M2.maxSlope_large, D.reverse.spec.slopeLimit_nonnegative]
  have htF : ∀ l, 0 ≤ tF l := fun l => by simp only [tF]; positivity
  have htB : ∀ l, 0 ≤ tB l := fun l => by simp only [tB]; positivity
  obtain ⟨Bf, Nf, Rf, hRf0, hF⟩ := exists_gFit M1 (2 * Tmax) (∑ l, tF l) h2T
    (Finset.sum_nonneg fun l _ => htF l) h1
  obtain ⟨Bb, Nb, Rb, hRb0, hB⟩ := exists_gFit M2 (2 * Tmax) (∑ l, tB l) h2T
    (Finset.sum_nonneg fun l _ => htB l) h2
  have hRf : 0 < Rf := lt_of_le_of_lt (Finset.sum_nonneg fun l _ => htF l) hRf0
  have hRb : 0 < Rb := lt_of_le_of_lt (Finset.sum_nonneg fun l _ => htB l) hRb0
  set tR : Fin N.profiles.count → ℝ := fun q =>
    |(D.β q : ℝ)| * (D.spec.stateRadius + |D.spec.stateCenter|)
  have htR : ∀ q, 0 ≤ tR q := fun q => by
    have := D.spec.stateRadius_positive
    simp only [tR]; positivity
  have hsR := Finset.sum_nonneg (fun q (_ : q ∈ Finset.univ) => htR q)
  refine ⟨Bf, Nf, Rf, hRf, Bb, Nb, Rb, hRb, 1 + ∑ q, tR q, by linarith, ⟨hF, hB, ?_, ?_, ?_⟩⟩
  · intro l hκ
    have hκp : 0 < |(D.κ : ℝ)| := abs_pos.mpr hκ
    have hle : tF l ≤ Rf := le_trans (Finset.single_le_sum (fun l _ => htF l) (Finset.mem_univ l))
      hRf0.le
    have e : |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Tmax)) = tF l * |(D.κ : ℝ)| := by
      simp only [tF]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hle hκp.le
  · intro l hκ
    have hκp : 0 < |(D.reverse.κ : ℝ)| := abs_pos.mpr hκ
    have hle : tB l ≤ Rb := le_trans (Finset.single_le_sum (fun l _ => htB l) (Finset.mem_univ l))
      hRb0.le
    have e : |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Tmax)) =
        tB l * |(D.reverse.κ : ℝ)| := by
      simp only [tB]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hle hκp.le
  · intro q
    have := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => htR q) (Finset.mem_univ q)
    show tR q < _
    linarith

include lib in
/-- Every trimmed mixed letter over a literal atlas, with a positive
clock-ratio length, a positive bound for the trim clock lengths, large rooms
with state room to spare and the library of its mixed room, has a terminal
letter system. -/
theorem m_system_exists (hΔW : 0 < ΔW) (hT : 0 < Tmax) (h1 : RoomFit M1) (h2 : RoomFit M2) :
    Nonempty (TerminalLetterSystem (gMPresentation Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr M Tmax)) := by
  obtain ⟨Bf, Nf, Rf, hRf, Bb, Nb, Rb, hRb, R', hR', hfit⟩ :=
    exists_mmFit (N := N) (D := D) hT h1 h2
  exact ⟨mmSystem L0 hu i j N Z D M1 M2 M lib ΔW κr Tmax Bf Nf Rf hRf Bb Nb Rb hRb R' hR' hfit hΔW⟩

#print axioms m_system_exists

end Hilbert16.TerminalAnnuli
