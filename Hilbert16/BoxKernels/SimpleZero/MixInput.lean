import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Margins
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixSys
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Damped mixed letters: the letter-specific system data and the letter

The admitted set of the system is cut out by the ball margins of both
endpoint arguments, the admitted kernel arguments by the damped room
margins. At actual endpoints the expressions evaluate to the presentation's
kernel arguments and output. The letter carries the damped mixed library.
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

/-- The admitted set: both endpoint arguments in their balls. -/
def mxExt : Set (Space DM) :=
  {z | (fun l => (argE G L0 i j lib G.fwd l).eval z) ∈ ball (G.endC G.fwd) (G.endρ G.fwd) ∧
    (fun l => (argE G L0 i j lib (!G.fwd) l).eval z) ∈ ball (G.endC (!G.fwd)) (G.endρ (!G.fwd))}

theorem argE_cont (e : Bool) :
    Continuous (fun z : Space DM => fun l => (argE G L0 i j lib e l).eval z) := by
  apply continuous_pi
  intro l
  exact continuous_iff_continuousAt.mpr fun z =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (argE_reg G L0 i j lib e z l)).continuousAt

theorem mxExt_open : IsOpen (mxExt G L0 i j lib) :=
  (isOpen_ball.preimage (argE_cont G L0 i j lib G.fwd)).inter
    (isOpen_ball.preimage (argE_cont G L0 i j lib (!G.fwd)))

theorem kargE_reg {z : Space DM} (hz : z ∈ mxExt G L0 i j lib) (q : Fin (mxNA N)) :
    (kargE G L0 i j lib q).RegularAt z := by
  have hA : ∀ e, (∀ l, (argE G L0 i j lib e l).RegularAt z) := fun e l => argE_reg G L0 i j lib e z l
  have hθ : ∀ e, (fun l => (argE G L0 i j lib e l).eval z) ∈ ball (G.endC e) (G.endρ e) →
      (thetaE G L0 i j lib e).RegularAt z := fun e he => ⟨trivial, hA e, he⟩
  have hy : ∀ e jj, (fun l => (argE G L0 i j lib e l).eval z) ∈ ball (G.endC e) (G.endρ e) →
      (yE G L0 i j lib e jj).RegularAt z := fun e jj he => ⟨⟨trivial, trivial⟩, hA e, he⟩
  have hlen : (lenE G L0 i j lib).RegularAt z :=
    ⟨trivial, hθ _ hz.2, trivial, hθ _ hz.1⟩
  refine Fin.addCases (fun m => ?_) (fun m => ?_) q
  · simp only [kargE, Fin.append_left]; exact hlen
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [kargE, Fin.append_left, Fin.append_right]
      exact ⟨⟨⟨trivial, trivial⟩, hA _, hz.1⟩, hlen⟩
    · refine Fin.addCases (fun jj => ?_) (fun m => ?_) m
      · simp only [kargE, Fin.append_left, Fin.append_right]
        split_ifs
        · exact hy _ jj hz.1
        · trivial
      · refine Fin.addCases (fun jj => ?_) (fun m => ?_) m
        · simp only [kargE, Fin.append_left, Fin.append_right]
          split_ifs
          · trivial
          · exact hy _ jj hz.2
        · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
          · simp only [kargE, Fin.append_left, Fin.append_right]
            exact ⟨hA _, hz.1⟩
          · simp only [kargE, Fin.append_right]; trivial

/-- The kernel argument and output expressions. -/
def mxψE : Fin (mxNA N + 1) → TerminalExpression Q :=
  Fin.append (kargE G L0 i j lib) (fun _ : Fin 1 => outE G L0 i j lib)

/-- The kernel row. -/
def mxT0 : TerminalExpression Q :=
  .add (.coordinate (tgS2 L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N)
    (Fin.natAdd (mxNA N) 0))) (.mul (.constant (-1)) (.primitive 0 []))

/-- Margins of the admitted set. -/
abbrev MxMI (N : TerminalBoxForm P ε) :=
  (Fin (N.factor.ordinaryCount + N.profiles.count + 1) × Bool) ⊕
    (Fin (N.factor.ordinaryCount + N.profiles.count + 1) × Bool)

def mxM : MxMI N → TerminalExpression Q
  | .inl ι => ballM (argE G L0 i j lib G.fwd) (G.endC G.fwd) (G.endρ G.fwd) ι
  | .inr ι => ballM (argE G L0 i j lib (!G.fwd)) (G.endC (!G.fwd)) (G.endρ (!G.fwd)) ι

theorem mxM_reg (z : Space DM) (ι : MxMI N) : (mxM G L0 i j lib ι).RegularAt z := by
  rcases ι with ι | ι
  · exact ballM_reg _ _ _ z (argE_reg G L0 i j lib _ z) ι
  · exact ballM_reg _ _ _ z (argE_reg G L0 i j lib _ z) ι

theorem mxM_pos {z : Space DM} (hz : z ∈ mxExt G L0 i j lib) (ι : MxMI N) :
    0 < (mxM G L0 i j lib ι).eval z := by
  rcases ι with ι | ι
  · exact (ballM_iff _ _ (G.endρ_pos _) z).mpr hz.1 ι
  · exact (ballM_iff _ _ (G.endρ_pos _) z).mpr hz.2 ι

theorem mxExt_complete (zs : ℕ → Space DM) (b : Space DM) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (mxM G L0 i j lib ι).eval (zs n)) :
    b ∈ mxExt G L0 i j lib := by
  refine ⟨(ballM_iff _ _ (G.endρ_pos _) b).mp fun ι => ?_,
    (ballM_iff _ _ (G.endρ_pos _) b).mp fun ι => ?_⟩
  · exact pos_of_limit (ballM_contAt _ _ _ b (argE_reg G L0 i j lib _ b) ι) hlim (hm (.inl ι))
  · exact pos_of_limit (ballM_contAt _ _ _ b (argE_reg G L0 i j lib _ b) ι) hlim (hm (.inr ι))

/-- The admitted kernel arguments: all room margins positive. -/
def mxAdm : Set (Space DM) :=
  {z | ∀ ι, 0 < (droomM (Qc := Q) (mxArgIdx (N := N) L0 i j) G.M ι).eval z}

theorem mxAdm_iff (z : Space DM) :
    z ∈ mxAdm G L0 i j lib ↔ (fun q => z (mxArgIdx (N := N) L0 i j q)) ∈ G.M.domain := by
  show (∀ ι, _) ↔ _
  exact droomM_iff _ _ rfl z

theorem mxAdm_open : IsOpen (mxAdm G L0 i j lib) := by
  have : mxAdm G L0 i j lib =
      ⋂ ι, {z | 0 < (droomM (Qc := Q) (mxArgIdx (N := N) L0 i j) G.M ι).eval z} := by
    ext z; simp [mxAdm]
  rw [this]
  exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (droomM_cont _ G.M ι)

section Actual

variable (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
  (v : Space 0) (w : Space (mxNA N + 1))

local notation "TP" => tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N)
  xp e (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
  (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
  (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
    (Fin.append xp e)) v w

theorem mxAct_lg :
    TP (mxT L0 i j 0) = Real.log (rdClockL L0 _ _ i (Fin.append xp e)) ∧
    TP (mxT L0 i j 1) = rdStateL L0 _ _ i (Fin.append xp e) ∧
    TP (mxT L0 i j 2) = Real.log (rdClockR L0 _ _ j (Fin.append xp e)) ∧
    TP (mxT L0 i j 3) = rdStateR L0 _ _ j (Fin.append xp e) := by
  simp only [mxT, tgPt_tie, boxTie_lgv]
  simp [stageInv]

theorem mxAct_p :
    TP (mxP L0 i j (lpIdxB L0 _ _)) = rdB L0 _ _ (Fin.append xp e) ∧
    (fun jj => TP (mxP L0 i j (lpIdxC L0 _ _ jj))) = rdC L0 _ _ (Fin.append xp e) ∧
    (fun l => TP (mxP L0 i j (lpIdxO L0 _ _ l))) = rdO L0 _ _ (Fin.append xp e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mxP, tgPt_p, rdB]
  · funext jj; simp [mxP, tgPt_p, rdC]
  · funext l; simp [mxP, tgPt_p, rdO]

theorem mxAct_end (b : Bool) :
    TP (mxT L0 i j (endT b)) =
      Real.log (if b then rdClockL L0 _ _ i (Fin.append xp e) else
        rdClockR L0 _ _ j (Fin.append xp e)) ∧
    TP (mxT L0 i j (endZ b)) = (if b then rdStateL L0 _ _ i (Fin.append xp e) else
        rdStateR L0 _ _ j (Fin.append xp e)) := by
  obtain ⟨h0, h1, h2, h3⟩ := mxAct_lg L0 i j xp e v w
  cases b
  · exact ⟨h2, h3⟩
  · exact ⟨h0, h1⟩

theorem mxAct_arg (b : Bool) :
    (fun l => (argE G L0 i j lib b l).eval TP) =
      if b then mixArgL N L0 i (Fin.append xp e) else mixArgR N L0 j (Fin.append xp e) := by
  rw [argE_eval]
  obtain ⟨hT, hZ⟩ := mxAct_end L0 i j xp e v w b
  obtain ⟨-, hC, hO⟩ := mxAct_p L0 i j xp e v w
  rw [hT, hZ, hC, hO]
  cases b <;> rfl

theorem mxAct_kargs :
    (fun q => (kargE G L0 i j lib q).eval TP) = G.kargs L0 i j (Fin.append xp e) := by
  rw [kargE_eval, G.kargs_eq_raw L0 i j]
  obtain ⟨hB, hC, hO⟩ := mxAct_p L0 i j xp e v w
  obtain ⟨hTi, hZi⟩ := mxAct_end L0 i j xp e v w G.fwd
  obtain ⟨hTo, hZo⟩ := mxAct_end L0 i j xp e v w (!G.fwd)
  rw [hB, hC, hO, hTi, hZi, hTo, hZo]
  unfold tauIn tauOut stateIn stateOut
  cases G.fwd <;> rfl

theorem mxAct_out :
    (outE G L0 i j lib).eval TP = G.output L0 i j (Fin.append xp e) := by
  rw [outE_eval, G.output_eq_raw L0 i j]
  obtain ⟨-, hC, hO⟩ := mxAct_p L0 i j xp e v w
  obtain ⟨hTo, hZo⟩ := mxAct_end L0 i j xp e v w (!G.fwd)
  rw [hC, hO, hTo, hZo]
  unfold tauOut stateOut
  cases G.fwd <;> rfl

end Actual

end MixData

end Hilbert16.BoxKernels
