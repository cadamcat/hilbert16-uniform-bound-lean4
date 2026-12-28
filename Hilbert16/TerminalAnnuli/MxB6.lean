import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedShort
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Amp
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
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxB4
import Hilbert16.TerminalAnnuli.MxB5
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Straightened short letters: letter systems

The letter-specific data of a straightened short mixed letter over the
literal atlas of a presentation, its terminal letter system, and existence
of fitted step boxes for every positive length bound and every large room
with state room to spare.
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
variable (M1 : MixedRoom D.spec) (Lmax : ℝ)
variable (R : ℝ) (hR : 0 < R) (B : StepBox D.spec) (Nst : ℕ)

/-- The letter-specific data of a straightened short mixed letter. -/
def mbInput (hfit : MxFit N D M1 Lmax R B Nst) :
    LGInput L0 hu i j 3 0 (mbι L0 hu N Z)
      (gMxPresentation Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D M1 Lmax) where
  cc := 0
  Qc := mbQ L0 hu i j N Z
  ExtB := mbExtB L0 hu i j N Z
  ExtB_open := mbExtB_open L0 hu i j N Z
  Ext := mbExt L0 hu i j N Z D R hR B Nst
  Ext_open := mbExt_open L0 hu i j N Z D R hR B Nst hfit.f.N_pos
  Ext_sub := fun _ hz => hz.1
  ψB := mbψB L0 hu i j N Z
  ψE := mbψE L0 hu i j N Z D R hR B Nst
  ψB_reg := mbψB_reg L0 hu i j N Z
  ψ_reg := mbψE_reg L0 hu i j N Z D R hR B Nst hfit.f.N_pos
  ψB_inv := fun xp e bi bj lg v w v' w' q => mbψB_inv L0 hu i j N Z xp e bi bj lg v v' w w' q
  ψ_inv := fun xp e bi bj lg v w w' q =>
    mbψE_inv L0 hu i j N Z D R hR B Nst xp e bi bj lg hfit.f.N_pos v w w' q
  ExtB_inv := fun xp e bi bj lg v w v' w' h => mbExtB_inv L0 hu i j N Z xp e bi bj lg v v' w w' h
  Ext_inv := fun xp e bi bj lg v w w' h =>
    mbExt_inv L0 hu i j N Z D R hR B Nst xp e bi bj lg hfit.f.N_pos v w w' h
  Adm := univ
  Adm_open := isOpen_univ
  T0 := .coordinate (mbO L0 hu i j N Z)
  T0_reg := fun _ _ _ => trivial
  T0_eval := fun xp e bi bj lg v w _ _ => by
    show lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj lg v w (mbO L0 hu i j N Z) = _ - 0
    rw [sub_zero]
    exact lgPt_s2 L0 i j _ 3 0 xp e bi bj lg v w 0
  kernel_adm := fun _ _ _ _ _ _ _ _ => trivial
  mCount := Fintype.card (mbMIdx (N.factor.ordinaryCount + Z.S0.card) mL mR
    N.factor.ordinaryCount Nst)
  m := fun q => mbM L0 hu i j N Z D R hR B Nst ((Fintype.equivFin _).symm q)
  m_reg := fun z hz q => mbM_reg L0 hu i j N Z D R hR B Nst hfit.f.N_pos z hz _
  m_pos := fun z hz q => mbM_pos L0 hu i j N Z D R hR B Nst z hz _
  complete := fun zs b _ hlim hm => mbExt_complete L0 hu i j N Z D R hR B Nst hfit.f.N_pos
    zs b hlim fun ι => by
      obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
      exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := 0
  am := Fin.elim0
  am_reg := fun _ _ q => Fin.elim0 q
  am_pos := fun _ _ q => Fin.elim0 q
  am_complete := fun _ _ _ _ _ => trivial
  base_charts := fun x hx => by
    rw [← blk_append_eq x] at hx ⊢
    have hch : Fin.append (blk1 _ 4 x) (blk2 _ 4 x) ∈ genChartSet (G := Z.G) i j := hx.1.1.1
    refine ⟨?_, ?_⟩
    · rw [← mb_cpt_left]; exact hch.1.1
    · rw [← mb_cpt_right]; exact hch.2.1
  act_ext := fun xp e hx => mbZA_ext L0 hu i j N Z D R hR B Nst xp e hfit hx
  act_adm := fun _ _ _ => trivial
  arg_id := fun _ _ _ q => Fin.elim0 q
  out_id := fun xp e hx => mb_out L0 hu i j N Z D R hR B Nst xp e hfit hx

/-- The terminal letter system of a straightened short mixed letter. -/
def mbSystem (hfit : MxFit N D M1 Lmax R B Nst) :
    TerminalLetterSystem
      (gMxPresentation Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D M1 Lmax) :=
  lgSystem L0 hu i j 3 0 (mbι L0 hu N Z) (mbInput L0 hu i j N Z D M1 Lmax R hR B Nst hfit)

variable {N D M1 Lmax}

theorem exists_mxFit (hL : 0 < Lmax) (h1 : RoomFit M1) :
    ∃ (B : StepBox D.spec) (Nst : ℕ) (R : ℝ) (_ : 0 < R), MxFit N D M1 Lmax R B Nst := by
  set t : Fin mR → ℝ := fun l =>
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * Lmax) / |(D.κ : ℝ)|
  have hms : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  have ht : ∀ l, 0 ≤ t l := fun l => by simp only [t]; positivity
  obtain ⟨B, Nst, R, hR0, hF⟩ := exists_gFit M1 Lmax (∑ l, t l) hL
    (Finset.sum_nonneg fun l _ => ht l) h1
  have hR : 0 < R := lt_of_le_of_lt (Finset.sum_nonneg fun l _ => ht l) hR0
  refine ⟨B, Nst, R, hR, ⟨hF, fun l hκ => ?_⟩⟩
  have hκp : 0 < |(D.κ : ℝ)| := abs_pos.mpr hκ
  have hle : t l ≤ R := le_trans (Finset.single_le_sum (fun l _ => ht l) (Finset.mem_univ l))
    hR0.le
  have e : |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * Lmax) = t l * |(D.κ : ℝ)| := by
    simp only [t]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hle hκp.le

/-- Every straightened short mixed letter over a literal atlas, with a
positive length bound and a large room with state room to spare, has a
terminal letter system. -/
theorem mx_system_exists (hL : 0 < Lmax) (h1 : RoomFit M1) :
    Nonempty (TerminalLetterSystem
      (gMxPresentation Z.G i j Z.T Z.L (l3aq (shortAtlas L0 hu) N) D M1 Lmax)) := by
  obtain ⟨B, Nst, R, hR, hfit⟩ := exists_mxFit (N := N) hL h1
  exact ⟨mbSystem L0 hu i j N Z D M1 Lmax R hR B Nst hfit⟩

#print axioms mx_system_exists

end Hilbert16.TerminalAnnuli
