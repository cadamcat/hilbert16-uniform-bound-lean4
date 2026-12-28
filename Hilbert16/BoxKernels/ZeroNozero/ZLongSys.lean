import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BaseLayer.BaseKernel
import Hilbert16.BoxKernels.BaseLayer.BaseMargins
import Hilbert16.BoxKernels.BaseLayer.BaseRoom
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongSys
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.BoxKernels.ZeroNozero.ZLayerSpec
import Hilbert16.BoxKernels.ZeroNozero.ZLongPres
import Hilbert16.BoxKernels.ZeroNozero.ZMainPath
import Hilbert16.BoxKernels.ZeroNozero.ZShortPres
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerMargins
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Long trimmed one-rate letters of nozero boxes with zero time exponent:
letter systems

The system of a long letter ties both clocks logarithmically and both states
plainly. Its kernel arguments are explicit expressions: the trimmed rate and
the two prefactors of the extended ordinary block are polynomial in the
logarithmic clocks and the amplitude, the decaying profiles are field
coefficients times affine exponentials, the trimmed input state is one
bounded analytic operation; the output is a second bounded analytic
operation. The kernel row calls the small-base one-rate library kernel once.
The admitted set is cut out by the ball margins of both operations, the
admitted kernel arguments by the room margins.
Source: 10-terminal.tex:159-178; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable {r k : ℕ} (G : ZLongData r k)

/-- The kernel argument count of a long letter. -/
abbrev zlnNA (r k : ℕ) : ℕ := 1 + (r + (r + (1 + (k + 2))))

local notation "DL" => tgDim L0 i j (lpDim L0 r k) 0 (zlnNA r k)

namespace ZLongData

/-- Kernel argument positions in the system. -/
def lnArgIdx (q : Fin (zlnNA r k)) : Fin DL := tgS2 L0 i j (lpDim L0 r k) 0 (zlnNA r k) (Fin.castAdd 1 q)

/-- The library call of a long letter. -/
def lnQ (hthr : 0 < G.M.thr) (lib : RetestablePrimitiveLibrary (.layer G.L.spec (G.M.certificate hthr))) :
    Fin 1 → PrimitiveCall DL :=
  fun _ => ⟨zlnNA r k, G.M.admitted hthr lib,
    ⟨lnArgIdx L0 i j (r := r) (k := k), fun q q' h => by
      simpa [lnArgIdx, tgS2, Fin.ext_iff] using h⟩⟩

variable (hthr : 0 < G.M.thr) (lib : RetestablePrimitiveLibrary (.layer G.L.spec (G.M.certificate hthr)))

local notation "Q" => lnQ L0 i j G hthr lib

abbrev lnT (t : Fin 4) : Fin DL := tgTieI L0 i j (lpDim L0 r k) 0 (zlnNA r k) t
abbrev lnP (s : Fin (lpDim L0 r k)) : Fin DL := tgP L0 i j (lpDim L0 r k) 0 (zlnNA r k) s

/-- The field block coefficient of a monomial. -/
def lnCf : Fin r → TerminalExpression Q :=
  fun jj => .coordinate (lnP L0 i j (lpIdxC L0 r k jj))

/-- `exp(c + q · lg)` at a tie position. -/
def lnExp (c : ℝ) (t : Fin 4) (q : ℝ) : TerminalExpression Q :=
  .affineExponential c (supp1 (lnT L0 i j t) q)

theorem lnExp_eval (c : ℝ) (t : Fin 4) (q : ℝ) (z : Space DL) :
    (lnExp L0 i j G hthr lib c t q).eval z = Real.exp (c + q * z (lnT L0 i j t)) := by
  simp only [lnExp, TerminalExpression.eval, supp1_sum]

/-- Trim argument expressions at the tie positions `tl` (logarithmic clock)
and `tz` (state), with clock ratio `cr`. -/
def lnTrimE (tl tz : Fin 4) (cr : ℝ) : Fin (1 + 1 + r + k + 1) → TerminalExpression Q :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => .mul (.coordinate (lnP L0 i j (lpIdxB L0 r k))) (.constant cr))
    (fun _ : Fin 1 => .constant cr))
    (fun jj => .mul (.coordinate (lnP L0 i j (lpIdxC L0 r k jj)))
      (lnExp L0 i j G hthr lib 0 tl (G.ρ jj : ℝ))))
    (fun l => .coordinate (lnP L0 i j (lpIdxO L0 r k l))))
    (fun _ : Fin 1 => .coordinate (lnT L0 i j tz))

theorem lnTrimE_eval (tl tz : Fin 4) (cr : ℝ) (z : Space DL) :
    (fun l => (lnTrimE L0 i j G hthr lib tl tz cr l).eval z) =
      G.trimRaw (z (lnP L0 i j (lpIdxB L0 r k))) (fun jj => z (lnP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (lnP L0 i j (lpIdxO L0 r k l))) (z (lnT L0 i j tl)) (z (lnT L0 i j tz)) cr := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [lnTrimE, trimRaw, clockPar, Fin.append_left, TerminalExpression.eval,
            lnExp_eval, zero_add]
        · simp only [lnTrimE, trimRaw, clockPar, Fin.append_left, Fin.append_right,
            TerminalExpression.eval]
      · simp only [lnTrimE, trimRaw, clockPar, Fin.append_left, Fin.append_right,
          TerminalExpression.eval, lnExp_eval, zero_add]
    · simp only [lnTrimE, trimRaw, clockPar, Fin.append_left, Fin.append_right,
        TerminalExpression.eval]
  · simp only [lnTrimE, trimRaw, Fin.append_right, TerminalExpression.eval]

theorem lnTrimE_reg (tl tz : Fin 4) (cr : ℝ) (z : Space DL) (l : Fin (1 + 1 + r + k + 1)) :
    (lnTrimE L0 i j G hthr lib tl tz cr l).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [lnTrimE, Fin.append_left]
          exact ⟨trivial, trivial⟩
        · simp only [lnTrimE, Fin.append_left, Fin.append_right]
          trivial
      · simp only [lnTrimE, Fin.append_left, Fin.append_right]
        exact ⟨trivial, trivial⟩
    · simp only [lnTrimE, Fin.append_left, Fin.append_right]
      trivial
  · simp only [lnTrimE, Fin.append_right]
    trivial

/-- The trimmed input state: the forward trim operation. -/
def lnZin : TerminalExpression Q := .analytic _ G.opF (lnTrimE L0 i j G hthr lib 0 1 G.cF)

/-- The output: the backward trim operation. -/
def lnOut : TerminalExpression Q := .analytic _ G.opB (lnTrimE L0 i j G hthr lib 2 3 G.cB)

/-- The kernel argument expressions. -/
def lnKargE : Fin (zlnNA r k) → TerminalExpression Q :=
  Fin.append (fun _ : Fin 1 => .add (.add (.mul (.constant (G.σ / G.D)) (.coordinate (lnT L0 i j 2)))
      (.mul (.constant (-(G.σ / G.D))) (.coordinate (lnT L0 i j 0)))) (.constant (-(2 * G.Δ / G.D))))
    (Fin.append
      (fun m => if G.σ * (G.ρ m : ℝ) < 0 then
        .mul (lnCf L0 i j G hthr lib m) (lnExp L0 i j G hthr lib
          ((G.ρ m : ℝ) * (G.σ * G.Δ)) 0 (G.ρ m : ℝ))
        else .constant 0)
      (Fin.append
        (fun m => if G.σ * (G.ρ m : ℝ) < 0 then .constant 0 else
          .mul (lnCf L0 i j G hthr lib m) (lnExp L0 i j G hthr lib
            (-((G.ρ m : ℝ) * (G.σ * G.Δ))) 2 (G.ρ m : ℝ)))
        (Fin.append (fun _ : Fin 1 => lnZin L0 i j G hthr lib)
          (Fin.append (fun l => .coordinate (lnP L0 i j (lpIdxO L0 r k l)))
            ![.mul (.coordinate (lnP L0 i j (lpIdxB L0 r k)))
                (.add (.add (.coordinate (lnT L0 i j 2)) (.mul (.constant (-1)) (.coordinate (lnT L0 i j 0))))
                  (.constant (-(2 * (G.σ * G.Δ))))),
              .mul (.constant G.σ) (.coordinate (lnP L0 i j (lpIdxB L0 r k)))]))))

theorem lnCf_eval (z : Space DL) (m : Fin r) :
    (lnCf L0 i j G hthr lib m).eval z = z (lnP L0 i j (lpIdxC L0 r k m)) := by
  simp [lnCf, TerminalExpression.eval]

theorem lnKargE_eval (z : Space DL) :
    (fun q => (lnKargE L0 i j G hthr lib q).eval z) =
      G.kargRaw (z (lnP L0 i j (lpIdxB L0 r k))) (fun jj => z (lnP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (lnP L0 i j (lpIdxO L0 r k l))) (z (lnT L0 i j 0)) (z (lnT L0 i j 2))
        (G.opF.value (G.trimRaw (z (lnP L0 i j (lpIdxB L0 r k)))
          (fun jj => z (lnP L0 i j (lpIdxC L0 r k jj))) (fun l => z (lnP L0 i j (lpIdxO L0 r k l)))
          (z (lnT L0 i j 0)) (z (lnT L0 i j 1)) G.cF)) := by
  have hsymm : ∀ v : LayerArguments r r (k + 2), (layerEquiv r r (k + 2)).symm v =
      Fin.append (fun _ : Fin 1 => v.1) (Fin.append v.2.1 (Fin.append v.2.2.1
        (Fin.append (fun _ : Fin 1 => v.2.2.2.1) v.2.2.2.2))) := fun v => rfl
  rw [kargRaw, hsymm]
  funext q
  refine Fin.addCases (fun m => ?_) (fun m => ?_) q
  · simp only [lnKargE, Fin.append_left, TerminalExpression.eval]
    ring
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [lnKargE, Fin.append_left, Fin.append_right]
      split_ifs
      · simp only [TerminalExpression.eval, lnCf_eval, lnExp_eval]
        congr 2; ring
      · rfl
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [lnKargE, Fin.append_left, Fin.append_right]
        split_ifs
        · rfl
        · simp only [TerminalExpression.eval, lnCf_eval, lnExp_eval]
          congr 2; ring
      · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
        · simp only [lnKargE, Fin.append_left, Fin.append_right, lnZin, TerminalExpression.eval]
          rw [lnTrimE_eval]
        · simp only [lnKargE, Fin.append_right, extPar]
          refine Fin.addCases (fun l => ?_) (fun m2 => ?_) l
          · simp only [Fin.append_left, TerminalExpression.eval]
          · simp only [Fin.append_right]
            fin_cases m2
            · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, TerminalExpression.eval]
              ring
            · simp [TerminalExpression.eval]

theorem lnOut_eval (z : Space DL) :
    (lnOut L0 i j G hthr lib).eval z =
      G.opB.value (G.trimRaw (z (lnP L0 i j (lpIdxB L0 r k)))
        (fun jj => z (lnP L0 i j (lpIdxC L0 r k jj))) (fun l => z (lnP L0 i j (lpIdxO L0 r k l)))
        (z (lnT L0 i j 2)) (z (lnT L0 i j 3)) G.cB) := by
  simp only [lnOut, TerminalExpression.eval]
  rw [lnTrimE_eval]

/-- The admitted set of a long system: both trim arguments in their balls. -/
def lnExt : Set (Space DL) :=
  {z | (fun l => (lnTrimE L0 i j G hthr lib 0 1 G.cF l).eval z) ∈ ball G.opF.center G.opF.radius ∧
    (fun l => (lnTrimE L0 i j G hthr lib 2 3 G.cB l).eval z) ∈ ball G.opB.center G.opB.radius}

theorem lnTrimE_cont (tl tz : Fin 4) (cr : ℝ) :
    Continuous (fun z : Space DL => fun l => (lnTrimE L0 i j G hthr lib tl tz cr l).eval z) := by
  apply continuous_pi
  intro l
  exact continuous_iff_continuousAt.mpr fun z =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (lnTrimE_reg L0 i j G hthr lib tl tz cr z l)).continuousAt

theorem lnExt_open : IsOpen (lnExt L0 i j G hthr lib) :=
  (isOpen_ball.preimage (lnTrimE_cont L0 i j G hthr lib 0 1 G.cF)).inter
    (isOpen_ball.preimage (lnTrimE_cont L0 i j G hthr lib 2 3 G.cB))

theorem lnKargE_reg {z : Space DL} (hz : z ∈ lnExt L0 i j G hthr lib) (q : Fin (zlnNA r k)) :
    (lnKargE L0 i j G hthr lib q).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) q
  · simp only [lnKargE, Fin.append_left]
    exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [lnKargE, Fin.append_left, Fin.append_right]
      split_ifs
      · exact ⟨trivial, trivial⟩
      · trivial
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [lnKargE, Fin.append_left, Fin.append_right]
        split_ifs
        · trivial
        · exact ⟨trivial, trivial⟩
      · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
        · simp only [lnKargE, Fin.append_left, Fin.append_right, lnZin]
          exact ⟨lnTrimE_reg L0 i j G hthr lib 0 1 G.cF z, hz.1⟩
        · simp only [lnKargE, Fin.append_right]
          refine Fin.addCases (fun l => ?_) (fun m2 => ?_) l
          · simp only [Fin.append_left]; trivial
          · simp only [Fin.append_right]
            fin_cases m2 <;> simp [TerminalExpression.RegularAt]

/-- The kernel argument and output expressions. -/
def lnψE : Fin (zlnNA r k + 1) → TerminalExpression Q :=
  Fin.append (lnKargE L0 i j G hthr lib) (fun _ : Fin 1 => lnOut L0 i j G hthr lib)

/-- The kernel row. -/
def lnT0 : TerminalExpression Q :=
  .add (.coordinate (tgS2 L0 i j (lpDim L0 r k) 0 (zlnNA r k) (Fin.natAdd (zlnNA r k) 0)))
    (.mul (.constant (-1)) (.primitive 0 []))

/-- Margins of the admitted set. -/
abbrev LnMI (r k : ℕ) := (Fin (1 + 1 + r + k + 1) × Bool) ⊕ (Fin (1 + 1 + r + k + 1) × Bool)

def lnM : LnMI r k → TerminalExpression Q
  | .inl ι => ballM (lnTrimE L0 i j G hthr lib 0 1 G.cF) G.opF.center G.opF.radius ι
  | .inr ι => ballM (lnTrimE L0 i j G hthr lib 2 3 G.cB) G.opB.center G.opB.radius ι

theorem lnM_reg (z : Space DL) (ι : LnMI r k) : (lnM L0 i j G hthr lib ι).RegularAt z := by
  rcases ι with ι | ι
  · exact ballM_reg _ _ _ z (lnTrimE_reg L0 i j G hthr lib 0 1 G.cF z) ι
  · exact ballM_reg _ _ _ z (lnTrimE_reg L0 i j G hthr lib 2 3 G.cB z) ι

theorem lnM_pos {z : Space DL} (hz : z ∈ lnExt L0 i j G hthr lib) (ι : LnMI r k) :
    0 < (lnM L0 i j G hthr lib ι).eval z := by
  rcases ι with ι | ι
  · exact (ballM_iff _ _ G.opF.radius_positive z).mpr hz.1 ι
  · exact (ballM_iff _ _ G.opB.radius_positive z).mpr hz.2 ι

theorem lnExt_complete (zs : ℕ → Space DL) (b : Space DL) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (lnM L0 i j G hthr lib ι).eval (zs n)) :
    b ∈ lnExt L0 i j G hthr lib := by
  refine ⟨(ballM_iff _ _ G.opF.radius_positive b).mp fun ι => ?_,
    (ballM_iff _ _ G.opB.radius_positive b).mp fun ι => ?_⟩
  · exact pos_of_limit (ballM_contAt _ _ _ b (lnTrimE_reg L0 i j G hthr lib 0 1 G.cF b) ι) hlim
      (hm (.inl ι))
  · exact pos_of_limit (ballM_contAt _ _ _ b (lnTrimE_reg L0 i j G hthr lib 2 3 G.cB b) ι) hlim
      (hm (.inr ι))

/-- The admitted kernel arguments: all room margins positive. -/
def lnAdm : Set (Space DL) :=
  {z | ∀ ι, 0 < (broomM (Qc := Q) (lnArgIdx L0 i j (r := r) (k := k)) G.M ι).eval z}

theorem lnAdm_iff (z : Space DL) :
    z ∈ lnAdm L0 i j G hthr lib ↔ (fun q => z (lnArgIdx L0 i j (r := r) (k := k) q)) ∈ G.M.domain := by
  show (∀ ι, _) ↔ _
  exact broomM_iff _ _ _

theorem lnAdm_open : IsOpen (lnAdm L0 i j G hthr lib) := by
  have : lnAdm L0 i j G hthr lib = ⋂ ι, {z | 0 < (broomM (Qc := Q) (lnArgIdx L0 i j (r := r) (k := k)) G.M ι).eval z} := by
    ext z; simp [lnAdm]
  rw [this]
  exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (broomM_cont _ G.M ι)

theorem lnAct_lg (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (zlnNA r k + 1)) :
    (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w) (lnT L0 i j 0) = Real.log (rdClockL L0 r k i (Fin.append xp e)) ∧
    (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w) (lnT L0 i j 1) = rdStateL L0 r k i (Fin.append xp e) ∧
    (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w) (lnT L0 i j 2) = Real.log (rdClockR L0 r k j (Fin.append xp e)) ∧
    (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w) (lnT L0 i j 3) = rdStateR L0 r k j (Fin.append xp e) := by
  simp only [lnT, tgPt_tie, boxTie_lgv]
  simp [stageInv]

theorem lnAct_p (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (zlnNA r k + 1)) :
    (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w) (lnP L0 i j (lpIdxB L0 r k)) = rdB L0 r k (Fin.append xp e) ∧
    (fun jj => (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w) (lnP L0 i j (lpIdxC L0 r k jj))) =
      rdC L0 r k (Fin.append xp e) ∧
    (fun l => (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w) (lnP L0 i j (lpIdxO L0 r k l))) =
      rdO L0 r k (Fin.append xp e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lnP, tgPt_p, rdB]
  · funext jj; simp [lnP, tgPt_p, rdC]
  · funext l; simp [lnP, tgPt_p, rdO]

theorem lnAct_trimF (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (zlnNA r k + 1)) :
    (fun l => (lnTrimE L0 i j G hthr lib 0 1 G.cF l).eval ((tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w))) =
      G.argsF L0 i (Fin.append xp e) := by
  obtain ⟨h0, h1, -, -⟩ := lnAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := lnAct_p L0 i j xp e v w
  rw [lnTrimE_eval, h0, h1, hB, hC, hO]
  rfl

theorem lnAct_trimB (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (zlnNA r k + 1)) :
    (fun l => (lnTrimE L0 i j G hthr lib 2 3 G.cB l).eval ((tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w))) =
      G.argsB L0 j (Fin.append xp e) := by
  obtain ⟨-, -, h2, h3⟩ := lnAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := lnAct_p L0 i j xp e v w
  rw [lnTrimE_eval, h2, h3, hB, hC, hO]
  rfl

theorem lnAct_kargs (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (zlnNA r k + 1)) :
    (fun q => (lnKargE L0 i j G hthr lib q).eval ((tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w))) =
      G.kargs L0 i j (Fin.append xp e) := by
  have hF := lnAct_trimF L0 i j G hthr lib xp e v w
  rw [lnTrimE_eval] at hF
  obtain ⟨h0, -, h2, -⟩ := lnAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := lnAct_p L0 i j xp e v w
  rw [lnKargE_eval, hF, h0, h2, hB, hC, hO]
  rfl

theorem lnAct_out (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (zlnNA r k + 1)) :
    (lnOut L0 i j G hthr lib).eval ((tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 r k) (Fin.append xp e)) v w)) = G.longOutput L0 j (Fin.append xp e) := by
  simp only [lnOut, TerminalExpression.eval]
  rw [lnAct_trimB]
  rfl

/-- The letter-specific data of a long letter. -/
def lnInput : TGInput L0 i j (boxTie L0 i j true) 0 (zlnNA r k) (lpι L0 r k)
    (G.longPresentation L0 i j) where
  cc := 1
  Qc := Q
  ExtB := univ
  ExtB_open := isOpen_univ
  Ext := lnExt L0 i j G hthr lib
  Ext_open := lnExt_open L0 i j G hthr lib
  Ext_sub := subset_univ _
  ψB := fun q => q.elim0
  ψE := lnψE L0 i j G hthr lib
  ψB_reg := fun _ _ q => q.elim0
  ψ_reg := fun z hz q => by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp only [lnψE, Fin.append_left]; exact lnKargE_reg L0 i j G hthr lib hz q
    · simp only [lnψE, Fin.append_right, lnOut]
      exact ⟨lnTrimE_reg L0 i j G hthr lib 2 3 G.cB z, hz.2⟩
  ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
  ψ_inv := fun xp e bi bj lg v w w' q => by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp only [lnψE, Fin.append_left]
      have h1 := congrFun (lnKargE_eval L0 i j G hthr lib
        (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e bi bj lg v w)) q
      have h2 := congrFun (lnKargE_eval L0 i j G hthr lib
        (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e bi bj lg v w')) q
      rw [h1, h2]
      simp only [lnT, lnP, tgPt_tie, tgPt_p]
    · simp only [lnψE, Fin.append_right]
      rw [lnOut_eval, lnOut_eval]
      simp only [lnT, lnP, tgPt_tie, tgPt_p]
  ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
  Ext_inv := fun xp e bi bj lg v w w' h => by
    have e1 : ∀ tl tz cr, (fun l => (lnTrimE L0 i j G hthr lib tl tz cr l).eval
        (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e bi bj lg v w')) =
        (fun l => (lnTrimE L0 i j G hthr lib tl tz cr l).eval
          (tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e bi bj lg v w)) := by
      intro tl tz cr
      rw [lnTrimE_eval, lnTrimE_eval]
      simp only [lnT, lnP, tgPt_tie, tgPt_p]
    show _ ∧ _
    rw [e1, e1]
    exact h
  Adm := lnAdm L0 i j G hthr lib
  Adm_open := lnAdm_open L0 i j G hthr lib
  T0 := lnT0 L0 i j G hthr lib
  T0_reg := fun z _ hA => by
    refine ⟨trivial, ⟨trivial, ?_⟩⟩
    exact (lnAdm_iff L0 i j G hthr lib z).mp hA
  T0_eval := fun xp e bi bj lg v w _ _ => by
    simp only [lnT0, TerminalExpression.eval, tgPt_s2, independentJet]
    show _ + -1 * G.M.kernel.transfer (fun q => tgPt L0 i j (lpDim L0 r k) 0 (zlnNA r k) xp e bi bj lg v w
      (lnArgIdx L0 i j q)) = _
    simp only [lnArgIdx, tgPt_s2]
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  kernel_adm := fun xp e bi bj lg v w hA => by
    have h := (lnAdm_iff L0 i j G hthr lib _).mp hA
    simp only [lnArgIdx, tgPt_s2] at h
    exact h
  mCount := Fintype.card (LnMI r k)
  m := fun q => lnM L0 i j G hthr lib ((Fintype.equivFin _).symm q)
  m_reg := fun z _ q => lnM_reg L0 i j G hthr lib z _
  m_pos := fun z hz q => lnM_pos L0 i j G hthr lib hz _
  complete := fun zs b _ hlim hm => lnExt_complete L0 i j G hthr lib zs b hlim fun ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := Fintype.card (LRoomIdx G.L.spec)
  am := fun q => broomM (Qc := Q) (lnArgIdx L0 i j (r := r) (k := k)) G.M ((Fintype.equivFin _).symm q)
  am_reg := fun z _ q => broomM_regular _ G.M z _
  am_pos := fun z hz q => hz _
  am_complete := fun zs b _ hlim hm ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    refine pos_of_limit ((broomM_cont (Qc := Q) _ G.M ι).continuousAt) hlim ⟨c, hc, fun n => ?_⟩
    have := h n
    simp only [Equiv.symm_apply_apply] at this
    exact this
  base_charts := fun x hx => by
    refine ⟨hx.1.1.1.1.1, hx.1.1.1.1.2, fun t => ?_⟩
    fin_cases t
    · simp only [boxTie, stageRange]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, if_true, mem_Ioi]
      have := hx.1.1.1.2.1
      simpa [tgTie_val, rdClockL, tgBI] using this
    · simp [boxTie, stageRange]
    · simp only [boxTie, stageRange]
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, if_true,
        mem_Ioi]
      have := hx.1.1.1.2.2
      simpa [tgTie_val, rdClockR, tgBJ] using this
    · simp [boxTie, stageRange]
  act_ext := fun xp e hx => by
    refine ⟨?_, ?_⟩
    · rw [lnAct_trimF]; exact hx.1.1.2.1.1
    · rw [lnAct_trimB]; exact hx.1.1.2.2.1
  act_adm := fun xp e hx => by
    rw [lnAdm_iff]
    simp only [lnArgIdx, tgPt_s2, lnψE, Fin.append_left]
    rw [lnAct_kargs]
    exact hx.1.2
  arg_id := fun xp e hx q => by
    simp only [lnψE, Fin.append_left]
    exact congrFun (lnAct_kargs L0 i j G hthr lib xp e _ 0) q
  out_id := fun xp e hx => by
    simp only [lnψE, Fin.append_right]
    exact lnAct_out L0 i j G hthr lib xp e _ 0

/-- The terminal letter system of a long letter. -/
def lnSystem : TerminalLetterSystem (G.longPresentation L0 i j) :=
  tgSystem L0 i j (boxTie L0 i j true) 0 (zlnNA r k) (lpι L0 r k) (lnInput L0 i j G hthr lib)

end ZLongData

/-- A long trimmed one-rate letter of a nozero box with zero time exponent. -/
def zLongLetter {ε : ℝ} (N : TerminalBoxForm P ε) (G : ZLongData N.profiles.count N.factor.ordinaryCount)
    (hthr : 0 < G.M.thr) (lib : RetestablePrimitiveLibrary (.layer G.L.spec (G.M.certificate hthr))) :
    TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := zlnNA N.profiles.count N.factor.ordinaryCount
  parameter := letterParam L0 N
  presentation := G.longPresentation L0 i j
  certificate := .primitive (.layer G.L.spec (G.M.certificate hthr)) lib G.M.stateRoom
  expressionSystem := ZLongData.lnSystem L0 i j G hthr lib

#print axioms ZLongData.lnSystem
#print axioms zLongLetter

end Hilbert16.BoxKernels
