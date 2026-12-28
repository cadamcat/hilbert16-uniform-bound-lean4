import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.PowerNozero.ShortSys
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.BoxKernels.ZeroNozero.ZShortPres
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Short logarithmic-clock letters of nozero boxes: letter systems

The system of a short letter with zero time exponent has the two clock slot
ties logarithmic and the two state ties plain, no auxiliary tie, the zero
kernel and one output tie: the right state minus one bounded analytic
operation of explicit expressions (affine in the logarithmic clocks, with
exponentials of the left clock for the start profiles). The admitted set is
cut out by the ball margins of the operation.
Source: 10-terminal.tex:159-178; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable {r k : ℕ} (ρ : Fin r → ℚ)

local notation "DS" => tgDim L0 i j (lpDim L0 r k) 0 0
local notation "Q" => shQ L0 i j (r := r) (k := k)

/-- The explicit expressions of the packed logarithmic-clock short arguments. -/
def zshArgE : Fin (1 + 1 + r + k + 1) → TerminalExpression Q :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => .add
      (.mul (.coordinate (shP L0 i j (lpIdxB L0 r k))) (.coordinate (shT L0 i j 2)))
      (.mul (.constant (-1))
        (.mul (.coordinate (shP L0 i j (lpIdxB L0 r k))) (.coordinate (shT L0 i j 0)))))
    (fun _ : Fin 1 => .add (.coordinate (shT L0 i j 2))
      (.mul (.constant (-1)) (.coordinate (shT L0 i j 0)))))
    (fun jj => .mul (.coordinate (shP L0 i j (lpIdxC L0 r k jj)))
      (.affineExponential 0 (supp1 (shT L0 i j 0) (ρ jj : ℝ)))))
    (fun l => .coordinate (shP L0 i j (lpIdxO L0 r k l))))
    (fun _ : Fin 1 => .coordinate (shT L0 i j 1))

theorem zshArgE_eval (z : Space DS) :
    (fun l => (zshArgE L0 i j ρ l).eval z) =
      logArgsT ρ (z (shP L0 i j (lpIdxB L0 r k))) (fun jj => z (shP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (shP L0 i j (lpIdxO L0 r k l))) (z (shT L0 i j 0)) (z (shT L0 i j 1))
        (z (shT L0 i j 2)) := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [zshArgE, logArgsT, clockPar, Fin.append_left, TerminalExpression.eval]
          ring
        · simp only [zshArgE, logArgsT, clockPar, Fin.append_left, Fin.append_right,
            TerminalExpression.eval]
          ring
      · simp only [zshArgE, logArgsT, clockPar, Fin.append_left, Fin.append_right,
          TerminalExpression.eval, supp1_sum, zero_add]
    · simp only [zshArgE, logArgsT, clockPar, Fin.append_left, Fin.append_right,
        TerminalExpression.eval]
  · simp only [zshArgE, logArgsT, Fin.append_right, TerminalExpression.eval]

theorem zshArgE_reg (z : Space DS) (l : Fin (1 + 1 + r + k + 1)) :
    (zshArgE L0 i j ρ l).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [zshArgE, Fin.append_left]
          exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
        · simp only [zshArgE, Fin.append_left, Fin.append_right]
          exact ⟨trivial, ⟨trivial, trivial⟩⟩
      · simp only [zshArgE, Fin.append_left, Fin.append_right]
        exact ⟨trivial, trivial⟩
    · simp only [zshArgE, Fin.append_left, Fin.append_right]
      trivial
  · simp only [zshArgE, Fin.append_right]
    trivial

variable (op : BoundedAnalyticOperation (1 + 1 + r + k + 1))

/-- The output tie: right state minus the operation. -/
def zshOut : TerminalExpression Q :=
  .add (.coordinate (shT L0 i j 3)) (.mul (.constant (-1)) (.analytic _ op (zshArgE L0 i j ρ)))

theorem zshOut_eval (z : Space DS) :
    (zshOut L0 i j ρ op).eval z = z (shT L0 i j 3) - op.value
      (logArgsT ρ (z (shP L0 i j (lpIdxB L0 r k))) (fun jj => z (shP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (shP L0 i j (lpIdxO L0 r k l))) (z (shT L0 i j 0)) (z (shT L0 i j 1))
        (z (shT L0 i j 2))) := by
  simp only [zshOut, TerminalExpression.eval]
  rw [zshArgE_eval]
  ring

/-- The admitted set of a short system. -/
def zshExt : Set (Space DS) :=
  {z | (fun l => (zshArgE L0 i j ρ l).eval z) ∈ ball op.center op.radius}

theorem zshExt_open : IsOpen (zshExt L0 i j ρ op) := by
  have hc : Continuous (fun z : Space DS => fun l => (zshArgE L0 i j ρ l).eval z) := by
    apply continuous_pi
    intro l
    exact continuous_iff_continuousAt.mpr fun z =>
      (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
        (zshArgE_reg L0 i j ρ z l)).continuousAt
  exact isOpen_ball.preimage hc

/-- Margin index: the ball margins. -/
abbrev ZShMI (r k : ℕ) := Fin (1 + 1 + r + k + 1) × Bool

def zshM : ZShMI r k → TerminalExpression Q :=
  ballM (zshArgE L0 i j ρ) op.center op.radius

theorem zshExt_complete (zs : ℕ → Space DS) (b : Space DS)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (zshM L0 i j ρ op ι).eval (zs n)) :
    b ∈ zshExt L0 i j ρ op := by
  refine (ballM_iff _ _ op.radius_positive b).mp fun ι => ?_
  exact pos_of_limit (ballM_contAt _ _ _ b (zshArgE_reg L0 i j ρ b) ι) hlim (hm ι)

theorem zshExt_inv (xp : Space (lpDim L0 r k)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space 0) (w w' : Space (0 + 1))
    (h : tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w ∈ zshExt L0 i j ρ op) :
    tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w' ∈ zshExt L0 i j ρ op := by
  simp only [zshExt, mem_setOf_eq, zshArgE_eval, shPt_tie, shPt_p] at h ⊢
  exact h

variable (C : LogFlowData r k)

/-- The point of a letter base point with its chart and logarithmic tie values. -/
abbrev zshAct (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    Space DS :=
  tgPt L0 i j (lpDim L0 r k) 0 0 xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
    (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
    (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w

theorem zshAct_lg (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    zshAct L0 i j xp e v w (shT L0 i j 0) = Real.log (rdClockL L0 r k i (Fin.append xp e)) ∧
    zshAct L0 i j xp e v w (shT L0 i j 1) = rdStateL L0 r k i (Fin.append xp e) ∧
    zshAct L0 i j xp e v w (shT L0 i j 2) = Real.log (rdClockR L0 r k j (Fin.append xp e)) ∧
    zshAct L0 i j xp e v w (shT L0 i j 3) = rdStateR L0 r k j (Fin.append xp e) := by
  simp only [zshAct, shPt_tie, boxTie_lgv]
  simp [stageInv]

theorem zshAct_p (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    zshAct L0 i j xp e v w (shP L0 i j (lpIdxB L0 r k)) = rdB L0 r k (Fin.append xp e) ∧
    (fun jj => zshAct L0 i j xp e v w (shP L0 i j (lpIdxC L0 r k jj))) =
      rdC L0 r k (Fin.append xp e) ∧
    (fun l => zshAct L0 i j xp e v w (shP L0 i j (lpIdxO L0 r k l))) =
      rdO L0 r k (Fin.append xp e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zshAct, shPt_p, rdB]
  · funext jj; simp [zshAct, shPt_p, rdC]
  · funext l; simp [zshAct, shPt_p, rdO]

theorem zshAct_args (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    logArgsT ρ (zshAct L0 i j xp e v w (shP L0 i j (lpIdxB L0 r k)))
      (fun jj => zshAct L0 i j xp e v w (shP L0 i j (lpIdxC L0 r k jj)))
      (fun l => zshAct L0 i j xp e v w (shP L0 i j (lpIdxO L0 r k l)))
      (zshAct L0 i j xp e v w (shT L0 i j 0)) (zshAct L0 i j xp e v w (shT L0 i j 1))
      (zshAct L0 i j xp e v w (shT L0 i j 2)) = zShortArgs L0 i j ρ (Fin.append xp e) := by
  obtain ⟨h0, h1, h2, -⟩ := zshAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := zshAct_p L0 i j xp e v w
  rw [h0, h1, h2, hB, hC, hO]
  rfl

theorem zshAct_ext (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1))
    (hx : Fin.append xp e ∈ zShortBase L0 i j ρ C op) :
    zshAct L0 i j xp e v w ∈ zshExt L0 i j ρ op := by
  simp only [zshExt, mem_setOf_eq, zshArgE_eval]
  rw [zshAct_args]
  exact hx.2.1

theorem zshAct_out (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    (zshOut L0 i j ρ op).eval (zshAct L0 i j xp e v w) =
      zShortMismatch L0 i j ρ op (Fin.append xp e) := by
  obtain ⟨-, -, -, h3⟩ := zshAct_lg L0 i j xp e v w
  rw [zshOut_eval, zshAct_args, h3]
  rfl

/-- The letter-specific data of a short letter. -/
def zshInput : TGInput L0 i j (boxTie L0 i j true) 0 0 (lpι L0 r k)
    (zShortPresentation L0 i j ρ C op) where
  cc := 0
  Qc := Q
  ExtB := univ
  ExtB_open := isOpen_univ
  Ext := zshExt L0 i j ρ op
  Ext_open := zshExt_open L0 i j ρ op
  Ext_sub := subset_univ _
  ψB := fun q => q.elim0
  ψE := fun _ => zshOut L0 i j ρ op
  ψB_reg := fun _ _ q => q.elim0
  ψ_reg := fun z hz _ => ⟨trivial, ⟨trivial, ⟨zshArgE_reg L0 i j ρ z, hz⟩⟩⟩
  ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
  ψ_inv := fun xp e bi bj lg v w w' _ => by
    simp only [zshOut_eval, shPt_tie, shPt_p]
  ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
  Ext_inv := fun xp e bi bj lg v w w' h => zshExt_inv L0 i j ρ op xp e bi bj lg v w w' h
  Adm := univ
  Adm_open := isOpen_univ
  T0 := .coordinate (tgS2 L0 i j (lpDim L0 r k) 0 0 0)
  T0_reg := fun _ _ _ => trivial
  T0_eval := fun xp e bi bj lg v w _ _ => by
    show tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w (tgS2 L0 i j (lpDim L0 r k) 0 0 0) = _ - 0
    rw [sub_zero, tgPt_s2]
    rfl
  kernel_adm := fun _ _ _ _ _ _ _ _ => trivial
  mCount := Fintype.card (ZShMI r k)
  m := fun q => zshM L0 i j ρ op ((Fintype.equivFin _).symm q)
  m_reg := fun z _ q => ballM_reg _ _ _ z (zshArgE_reg L0 i j ρ z) _
  m_pos := fun z hz q => (ballM_iff _ _ op.radius_positive z).mpr hz _
  complete := fun zs b _ hlim hm => zshExt_complete L0 i j ρ op zs b hlim fun ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := 0
  am := fun q => q.elim0
  am_reg := fun _ _ q => q.elim0
  am_pos := fun _ _ q => q.elim0
  am_complete := fun _ _ _ _ _ => trivial
  base_charts := fun x hx => by
    refine ⟨hx.1.1.1, hx.1.1.2, fun t => ?_⟩
    have h0 := hx.1.2.1
    have h2 := hx.1.2.2
    simp only [rdClockL, rdClockR] at h0 h2
    fin_cases t <;> simp [boxTie, stageRange, tgTie_val] <;> assumption
  act_ext := fun xp e hx => zshAct_ext L0 i j ρ op C xp e _ _ hx
  act_adm := fun _ _ _ => trivial
  arg_id := fun _ _ _ q => q.elim0
  out_id := fun xp e _ => zshAct_out L0 i j ρ op xp e _ _

/-- The terminal letter system of a short letter. -/
def zshSystem : TerminalLetterSystem (zShortPresentation L0 i j ρ C op) :=
  tgSystem L0 i j (boxTie L0 i j true) 0 0 (lpι L0 r k) (zshInput L0 i j ρ op C)

/-- A short logarithmic-clock letter of a nozero box. -/
def zShortLetter {ε : ℝ} (N : TerminalBoxForm P ε)
    (C : LogFlowData N.profiles.count N.factor.ordinaryCount)
    (op : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1)) :
    TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := 0
  parameter := letterParam L0 N
  presentation := zShortPresentation L0 i j N.profiles.clockPower C op
  certificate := .ordinary zeroExtension
  expressionSystem := zshSystem L0 i j N.profiles.clockPower op C

#print axioms zshSystem
#print axioms zShortLetter

end Hilbert16.BoxKernels
