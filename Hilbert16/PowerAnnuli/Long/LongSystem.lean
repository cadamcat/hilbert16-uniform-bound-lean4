import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongSys
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerMargins
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Long annular letters: letter systems

The system of a long annular letter ties both clocks and both states
logarithmically. Its kernel arguments are explicit expressions: the trimmed
rate is affine in the logarithmic clocks, the decaying monomials and the
profile constants are field coefficients times affine exponentials, the
trimmed input state is one bounded analytic operation; the output is the
difference of the logarithmic states plus a second bounded analytic
operation. The kernel row calls the one-rate library kernel once. The
admitted set is cut out by the ball margins of both operations, the admitted
kernel arguments by the room margins.
Source: 10-terminal.tex:160-194; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable {r k : ℕ}

/-- The four slot ties of a long annular letter: both clocks and both states,
all logarithmically. -/
def logTie : TieSpec L0 i j where
  slot := ![Fin.castAdd _ (L0.clockSlot i), Fin.castAdd _ (L0.stateSlot i),
    Fin.natAdd _ (L0.clockSlot j), Fin.natAdd _ (L0.stateSlot j)]
  kind := fun _ => some 1
  kind_ok := by
    intro t c h
    obtain rfl := Option.some_injective _ h.symm
    norm_num

theorem logTie_lgv (x : Space (lpDim L0 r k + 4)) :
    tgLgv L0 i j (logTie L0 i j) (lpι L0 r k) x =
      ![Real.log (rdClockL L0 r k i x), Real.log (rdStateL L0 r k i x),
        Real.log (rdClockR L0 r k j x), Real.log (rdStateR L0 r k j x)] := by
  funext t
  fin_cases t <;> simp [tgLgv, tgTie_val, logTie, rdClockL, rdStateL, rdClockR, rdStateR,
    stageInv]

/-- The kernel argument count of a long annular letter. -/
abbrev lgNA (r k : ℕ) : ℕ := 1 + ((r + 1) + ((r + 1) + (1 + (k + r))))

local notation "DL" => tgDim L0 i j (lpDim L0 r k) 0 (lgNA r k)

/-- Two-term affine exponents. -/
def supp2 {n : ℕ} (a b : Fin n) (p q : ℝ) : Space n := supp1 a p + supp1 b q

theorem supp2_sum {n : ℕ} (a b : Fin n) (p q : ℝ) (z : Space n) :
    ∑ t, supp2 a b p q t * z t = p * z a + q * z b := by
  simp only [supp2, Pi.add_apply, add_mul, Finset.sum_add_distrib, supp1_sum]

namespace LongLetterData

variable (G : LongLetterData r k)

/-- Kernel argument positions in the system. -/
def lgArgIdx (q : Fin (lgNA r k)) : Fin DL :=
  tgS2 L0 i j (lpDim L0 r k) 0 (lgNA r k) (Fin.castAdd 1 q)

/-- The library call of a long annular letter. -/
def lgQ (hthr : 0 < G.M.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.M.certificate hthr))) :
    Fin 1 → PrimitiveCall DL :=
  fun _ => ⟨lgNA r k, G.M.admitted hthr lib,
    ⟨lgArgIdx L0 i j (r := r) (k := k), fun q q' h => by
      simpa [lgArgIdx, tgS2, Fin.ext_iff] using h⟩⟩

variable (hthr : 0 < G.M.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.M.certificate hthr)))

local notation "Q" => lgQ L0 i j G hthr lib

abbrev lgT (t : Fin 4) : Fin DL := tgTieI L0 i j (lpDim L0 r k) 0 (lgNA r k) t
abbrev lgP (s : Fin (lpDim L0 r k)) : Fin DL := tgP L0 i j (lpDim L0 r k) 0 (lgNA r k) s

/-- `exp(c + p · lg_a + q · lg_b)` at two tie positions. -/
def lgExp (c : ℝ) (ta tb : Fin 4) (p q : ℝ) : TerminalExpression Q :=
  .affineExponential c (supp2 (lgT L0 i j ta) (lgT L0 i j tb) p q)

theorem lgExp_eval (c : ℝ) (ta tb : Fin 4) (p q : ℝ) (z : Space DL) :
    (lgExp L0 i j G hthr lib c ta tb p q).eval z =
      Real.exp (c + (p * z (lgT L0 i j ta) + q * z (lgT L0 i j tb))) := by
  simp only [lgExp, TerminalExpression.eval, supp2_sum]

/-- Trim argument expressions at the tie positions `tl` (logarithmic clock)
and `tv` (logarithmic state), with clock ratio `cr`. -/
def lgTrimE (tl tv : Fin 4) (cr : ℝ) : Fin (1 + 1 + r + k) → TerminalExpression Q :=
  Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => .mul (.coordinate (lgP L0 i j (lpIdxB L0 r k)))
      (lgExp L0 i j G hthr lib 0 tl tv 1 G.W.e))
    (fun _ : Fin 1 => .constant cr))
    (fun jj => .mul (.coordinate (lgP L0 i j (lpIdxC L0 r k jj)))
      (lgExp L0 i j G hthr lib 0 tl tv (G.W.aq jj : ℝ) (G.W.β jj))))
    (fun l => .coordinate (lgP L0 i j (lpIdxO L0 r k l)))

theorem lgTrimE_eval (tl tv : Fin 4) (cr : ℝ) (z : Space DL) :
    (fun l => (lgTrimE L0 i j G hthr lib tl tv cr l).eval z) =
      G.trimRaw (z (lgP L0 i j (lpIdxB L0 r k))) (fun jj => z (lgP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (lgP L0 i j (lpIdxO L0 r k l))) (z (lgT L0 i j tl)) (z (lgT L0 i j tv)) cr := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [lgTrimE, trimRaw, clockPar, Fin.append_left, TerminalExpression.eval,
          lgExp_eval, zero_add, one_mul]
      · simp only [lgTrimE, trimRaw, clockPar, Fin.append_left, Fin.append_right,
          TerminalExpression.eval]
    · simp only [lgTrimE, trimRaw, clockPar, Fin.append_left, Fin.append_right,
        TerminalExpression.eval, lgExp_eval, zero_add]
  · simp only [lgTrimE, trimRaw, clockPar, Fin.append_right, TerminalExpression.eval]

theorem lgTrimE_reg (tl tv : Fin 4) (cr : ℝ) (z : Space DL) (l : Fin (1 + 1 + r + k)) :
    (lgTrimE L0 i j G hthr lib tl tv cr l).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [lgTrimE, Fin.append_left]
        exact ⟨trivial, trivial⟩
      · simp only [lgTrimE, Fin.append_left, Fin.append_right]
        trivial
    · simp only [lgTrimE, Fin.append_left, Fin.append_right]
      exact ⟨trivial, trivial⟩
  · simp only [lgTrimE, Fin.append_right]
    trivial

/-- The monomial coefficient expressions. -/
def lgCoefE : Fin (r + 1) → TerminalExpression Q :=
  Fin.cons (.coordinate (lgP L0 i j (lpIdxB L0 r k)))
    (fun jj => if G.W.aq jj = 0 then .constant 0 else .coordinate (lgP L0 i j (lpIdxC L0 r k jj)))

theorem lgCoefE_eval (z : Space DL) (m : Fin (r + 1)) :
    (lgCoefE L0 i j G hthr lib m).eval z =
      lmCoef G.W.aq (z (lgP L0 i j (lpIdxB L0 r k))) (fun jj => z (lgP L0 i j (lpIdxC L0 r k jj))) m := by
  refine Fin.cases ?_ (fun jj => ?_) m
  · simp [lgCoefE, lmCoef, TerminalExpression.eval]
  · simp only [lgCoefE, lmCoef, Fin.cons_succ]
    split_ifs <;> rfl

theorem lgCoefE_reg (z : Space DL) (m : Fin (r + 1)) : (lgCoefE L0 i j G hthr lib m).RegularAt z := by
  refine Fin.cases ?_ (fun jj => ?_) m
  · simp [lgCoefE, TerminalExpression.RegularAt]
  · simp only [lgCoefE, Fin.cons_succ]
    split_ifs <;> trivial

/-- The monomial value expression at the logarithmic clock of tie `tl` shifted
by `s`, normalized at the left logarithmic state. -/
def lgValE (s : ℝ) (tl : Fin 4) (m : Fin (r + 1)) : TerminalExpression Q :=
  .mul (lgCoefE L0 i j G hthr lib m)
    (lgExp L0 i j G hthr lib ((lmRate G.W.aq m : ℝ) * s) tl 1 (lmRate G.W.aq m : ℝ) (lmSexp G.W.e G.W.β m))

theorem lgValE_eval (s : ℝ) (tl : Fin 4) (m : Fin (r + 1)) (z : Space DL) :
    (lgValE L0 i j G hthr lib s tl m).eval z =
      lmVal G.W.aq G.W.e G.W.β (z (lgP L0 i j (lpIdxB L0 r k)))
        (fun jj => z (lgP L0 i j (lpIdxC L0 r k jj))) (z (lgT L0 i j tl) + s) (z (lgT L0 i j 1)) m := by
  simp only [lgValE, TerminalExpression.eval, lgCoefE_eval, lgExp_eval, lmVal]
  congr 2
  ring

/-- The profile constant expressions. -/
def lgConstE (jj : Fin r) : TerminalExpression Q :=
  if G.W.aq jj = 0 then
    .mul (.coordinate (lgP L0 i j (lpIdxC L0 r k jj))) (lgExp L0 i j G hthr lib 0 1 1 (G.W.β jj) 0)
  else .constant 0

theorem lgConstE_eval (jj : Fin r) (z : Space DL) :
    (lgConstE L0 i j G hthr lib jj).eval z =
      lmConst G.W.aq G.W.β (fun jj => z (lgP L0 i j (lpIdxC L0 r k jj))) (z (lgT L0 i j 1)) jj := by
  simp only [lgConstE, lmConst]
  split_ifs
  · simp only [TerminalExpression.eval, lgExp_eval, zero_add, zero_mul, add_zero]
  · rfl

theorem lgConstE_reg (jj : Fin r) (z : Space DL) : (lgConstE L0 i j G hthr lib jj).RegularAt z := by
  simp only [lgConstE]
  split_ifs
  · exact ⟨trivial, trivial⟩
  · trivial

/-- The trimmed input state: the forward trim operation. -/
def lgZin : TerminalExpression Q := .analytic _ G.opF (lgTrimE L0 i j G hthr lib 0 1 G.cF)

/-- The output: the normalized backward-trimmed right state. -/
def lgOut : TerminalExpression Q :=
  .add (.add (.coordinate (lgT L0 i j 3)) (.mul (.constant (-1)) (.coordinate (lgT L0 i j 1))))
    (.analytic _ G.opB (lgTrimE L0 i j G hthr lib 2 3 G.cB))

/-- The kernel argument expressions. -/
def lgKargE : Fin (lgNA r k) → TerminalExpression Q :=
  Fin.append (fun _ : Fin 1 => .add (.add (.mul (.constant (G.σ / lmDen G.W.aq)) (.coordinate (lgT L0 i j 2)))
      (.mul (.constant (-(G.σ / lmDen G.W.aq))) (.coordinate (lgT L0 i j 0))))
      (.constant (-(2 * G.Δ / lmDen G.W.aq))))
    (Fin.append
      (fun m => if G.σ * (lmRate G.W.aq m : ℝ) < 0 then lgValE L0 i j G hthr lib (G.σ * G.Δ) 0 m
        else .constant 0)
      (Fin.append
        (fun m => if G.σ * (lmRate G.W.aq m : ℝ) < 0 then .constant 0
          else lgValE L0 i j G hthr lib (-(G.σ * G.Δ)) 2 m)
        (Fin.append (fun _ : Fin 1 => lgZin L0 i j G hthr lib)
          (Fin.append (fun l => .coordinate (lgP L0 i j (lpIdxO L0 r k l)))
            (fun jj => lgConstE L0 i j G hthr lib jj)))))

theorem lgKargE_eval (hσ : G.σ * G.σ = 1) (z : Space DL) :
    (fun q => (lgKargE L0 i j G hthr lib q).eval z) =
      G.kargRaw (z (lgP L0 i j (lpIdxB L0 r k))) (fun jj => z (lgP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (lgP L0 i j (lpIdxO L0 r k l))) (z (lgT L0 i j 0)) (z (lgT L0 i j 1))
        (z (lgT L0 i j 2))
        (G.opF.value (G.trimRaw (z (lgP L0 i j (lpIdxB L0 r k)))
          (fun jj => z (lgP L0 i j (lpIdxC L0 r k jj))) (fun l => z (lgP L0 i j (lpIdxO L0 r k l)))
          (z (lgT L0 i j 0)) (z (lgT L0 i j 1)) G.cF)) := by
  have hsymm : ∀ v : LayerArguments (r + 1) (r + 1) (k + r),
      (layerEquiv (r + 1) (r + 1) (k + r)).symm v =
      Fin.append (fun _ : Fin 1 => v.1) (Fin.append v.2.1 (Fin.append v.2.2.1
        (Fin.append (fun _ : Fin 1 => v.2.2.2.1) v.2.2.2.2))) := fun v => rfl
  have hD : (lmDen G.W.aq : ℝ) ≠ 0 := by exact_mod_cast (lmDen_pos G.W.aq).ne'
  rw [kargRaw, longPoint, hsymm]
  funext q
  refine Fin.addCases (fun m => ?_) (fun m => ?_) q
  · simp only [lgKargE, Fin.append_left, TerminalExpression.eval]
    field_simp
    linear_combination (2 * G.Δ) * hσ
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [lgKargE, Fin.append_left, Fin.append_right]
      split_ifs
      · rw [lgValE_eval]
      · rfl
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [lgKargE, Fin.append_left, Fin.append_right]
        split_ifs
        · rfl
        · rw [lgValE_eval, ← sub_eq_add_neg]
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [lgKargE, Fin.append_left, Fin.append_right, lgZin, TerminalExpression.eval]
          rw [lgTrimE_eval]
        · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
          · simp only [lgKargE, Fin.append_right, Fin.append_left, TerminalExpression.eval]
          · simp only [lgKargE, Fin.append_right]
            rw [lgConstE_eval]

theorem lgOut_eval (z : Space DL) :
    (lgOut L0 i j G hthr lib).eval z = z (lgT L0 i j 3) - z (lgT L0 i j 1) +
      G.opB.value (G.trimRaw (z (lgP L0 i j (lpIdxB L0 r k)))
        (fun jj => z (lgP L0 i j (lpIdxC L0 r k jj))) (fun l => z (lgP L0 i j (lpIdxO L0 r k l)))
        (z (lgT L0 i j 2)) (z (lgT L0 i j 3)) G.cB) := by
  simp only [lgOut, TerminalExpression.eval]
  rw [lgTrimE_eval]
  ring

/-- The admitted set of a long system: both trim arguments in their balls. -/
def lgExt : Set (Space DL) :=
  {z | (fun l => (lgTrimE L0 i j G hthr lib 0 1 G.cF l).eval z) ∈ ball G.opF.center G.opF.radius ∧
    (fun l => (lgTrimE L0 i j G hthr lib 2 3 G.cB l).eval z) ∈ ball G.opB.center G.opB.radius}

theorem lgTrimE_cont (tl tv : Fin 4) (cr : ℝ) :
    Continuous (fun z : Space DL => fun l => (lgTrimE L0 i j G hthr lib tl tv cr l).eval z) := by
  apply continuous_pi
  intro l
  exact continuous_iff_continuousAt.mpr fun z =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (lgTrimE_reg L0 i j G hthr lib tl tv cr z l)).continuousAt

theorem lgExt_open : IsOpen (lgExt L0 i j G hthr lib) :=
  (isOpen_ball.preimage (lgTrimE_cont L0 i j G hthr lib 0 1 G.cF)).inter
    (isOpen_ball.preimage (lgTrimE_cont L0 i j G hthr lib 2 3 G.cB))

theorem lgValE_reg (s : ℝ) (tl : Fin 4) (m : Fin (r + 1)) (z : Space DL) :
    (lgValE L0 i j G hthr lib s tl m).RegularAt z :=
  ⟨lgCoefE_reg L0 i j G hthr lib z m, trivial⟩

theorem lgKargE_reg {z : Space DL} (hz : z ∈ lgExt L0 i j G hthr lib) (q : Fin (lgNA r k)) :
    (lgKargE L0 i j G hthr lib q).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) q
  · simp only [lgKargE, Fin.append_left]
    exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [lgKargE, Fin.append_left, Fin.append_right]
      split_ifs
      · exact lgValE_reg L0 i j G hthr lib _ _ m z
      · trivial
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [lgKargE, Fin.append_left, Fin.append_right]
        split_ifs
        · trivial
        · exact lgValE_reg L0 i j G hthr lib _ _ m z
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [lgKargE, Fin.append_left, Fin.append_right, lgZin]
          exact ⟨lgTrimE_reg L0 i j G hthr lib 0 1 G.cF z, hz.1⟩
        · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
          · simp only [lgKargE, Fin.append_right, Fin.append_left]
            trivial
          · simp only [lgKargE, Fin.append_right]
            exact lgConstE_reg L0 i j G hthr lib jj z

/-- The kernel argument and output expressions. -/
def lgψE : Fin (lgNA r k + 1) → TerminalExpression Q :=
  Fin.append (lgKargE L0 i j G hthr lib) (fun _ : Fin 1 => lgOut L0 i j G hthr lib)

/-- The kernel row. -/
def lgT0 : TerminalExpression Q :=
  .add (.coordinate (tgS2 L0 i j (lpDim L0 r k) 0 (lgNA r k) (Fin.natAdd (lgNA r k) 0)))
    (.mul (.constant (-1)) (.primitive 0 []))

/-- Margins of the admitted set. -/
abbrev LgMI (r k : ℕ) := (Fin (1 + 1 + r + k) × Bool) ⊕ (Fin (1 + 1 + r + k) × Bool)

def lgM : LgMI r k → TerminalExpression Q
  | .inl ι => ballM (lgTrimE L0 i j G hthr lib 0 1 G.cF) G.opF.center G.opF.radius ι
  | .inr ι => ballM (lgTrimE L0 i j G hthr lib 2 3 G.cB) G.opB.center G.opB.radius ι

theorem lgM_reg (z : Space DL) (ι : LgMI r k) : (lgM L0 i j G hthr lib ι).RegularAt z := by
  rcases ι with ι | ι
  · exact ballM_reg _ _ _ z (lgTrimE_reg L0 i j G hthr lib 0 1 G.cF z) ι
  · exact ballM_reg _ _ _ z (lgTrimE_reg L0 i j G hthr lib 2 3 G.cB z) ι

theorem lgM_pos {z : Space DL} (hz : z ∈ lgExt L0 i j G hthr lib) (ι : LgMI r k) :
    0 < (lgM L0 i j G hthr lib ι).eval z := by
  rcases ι with ι | ι
  · exact (ballM_iff _ _ G.opF.radius_positive z).mpr hz.1 ι
  · exact (ballM_iff _ _ G.opB.radius_positive z).mpr hz.2 ι

theorem lgExt_complete (zs : ℕ → Space DL) (b : Space DL) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (lgM L0 i j G hthr lib ι).eval (zs n)) :
    b ∈ lgExt L0 i j G hthr lib := by
  refine ⟨(ballM_iff _ _ G.opF.radius_positive b).mp fun ι => ?_,
    (ballM_iff _ _ G.opB.radius_positive b).mp fun ι => ?_⟩
  · exact pos_of_limit (ballM_contAt _ _ _ b (lgTrimE_reg L0 i j G hthr lib 0 1 G.cF b) ι) hlim
      (hm (.inl ι))
  · exact pos_of_limit (ballM_contAt _ _ _ b (lgTrimE_reg L0 i j G hthr lib 2 3 G.cB b) ι) hlim
      (hm (.inr ι))

/-- The admitted kernel arguments: all room margins positive. -/
def lgAdm : Set (Space DL) :=
  {z | ∀ ι, 0 < (lroomM (Qc := Q) (lgArgIdx L0 i j (r := r) (k := k)) G.M ι).eval z}

theorem lgAdm_iff (z : Space DL) :
    z ∈ lgAdm L0 i j G hthr lib ↔ (fun q => z (lgArgIdx L0 i j (r := r) (k := k) q)) ∈ G.M.domain := by
  show (∀ ι, _) ↔ _
  exact lroomM_iff _ _ _

theorem lgAdm_open : IsOpen (lgAdm L0 i j G hthr lib) := by
  have : lgAdm L0 i j G hthr lib = ⋂ ι, {z | 0 < (lroomM (Qc := Q) (lgArgIdx L0 i j (r := r) (k := k)) G.M ι).eval z} := by
    ext z; simp [lgAdm]
  rw [this]
  exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (lroomM_cont _ G.M ι)

section Act

variable (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (lgNA r k + 1))

local notation "PT" => tgPt L0 i j (lpDim L0 r k) 0 (lgNA r k) xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
      (tgLgv L0 i j (logTie L0 i j) (lpι L0 r k) (Fin.append xp e)) v w

theorem lgAct_lg :
    PT (lgT L0 i j 0) = lgL L0 i (Fin.append xp e) ∧ PT (lgT L0 i j 1) = lvL L0 i (Fin.append xp e) ∧
    PT (lgT L0 i j 2) = lgR L0 j (Fin.append xp e) ∧ PT (lgT L0 i j 3) = lvR L0 j (Fin.append xp e) := by
  simp only [lgT, tgPt_tie, logTie_lgv]
  simp [lgL, lvL, lgR, lvR]

theorem lgAct_p :
    PT (lgP L0 i j (lpIdxB L0 r k)) = rdB L0 r k (Fin.append xp e) ∧
    (fun jj => PT (lgP L0 i j (lpIdxC L0 r k jj))) = rdC L0 r k (Fin.append xp e) ∧
    (fun l => PT (lgP L0 i j (lpIdxO L0 r k l))) = rdO L0 r k (Fin.append xp e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lgP, tgPt_p, rdB]
  · funext jj; simp [lgP, tgPt_p, rdC]
  · funext l; simp [lgP, tgPt_p, rdO]

theorem lgAct_trimF :
    (fun l => (lgTrimE L0 i j G hthr lib 0 1 G.cF l).eval PT) = G.argsF L0 i (Fin.append xp e) := by
  obtain ⟨h0, h1, -, -⟩ := lgAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := lgAct_p L0 i j xp e v w
  rw [lgTrimE_eval, h0, h1, hB, hC, hO]
  rfl

theorem lgAct_trimB :
    (fun l => (lgTrimE L0 i j G hthr lib 2 3 G.cB l).eval PT) = G.argsB L0 j (Fin.append xp e) := by
  obtain ⟨-, -, h2, h3⟩ := lgAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := lgAct_p L0 i j xp e v w
  rw [lgTrimE_eval, h2, h3, hB, hC, hO]
  rfl

theorem lgAct_kargs (hσ : G.σ * G.σ = 1) :
    (fun q => (lgKargE L0 i j G hthr lib q).eval PT) = G.kargs L0 i j (Fin.append xp e) := by
  have hF := lgAct_trimF L0 i j G hthr lib xp e v w
  rw [lgTrimE_eval] at hF
  obtain ⟨h0, h1, h2, -⟩ := lgAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := lgAct_p L0 i j xp e v w
  rw [lgKargE_eval L0 i j G hthr lib hσ, hF, h0, h1, h2, hB, hC, hO]
  rfl

theorem lgAct_out :
    (lgOut L0 i j G hthr lib).eval PT = G.longOutput L0 i j (Fin.append xp e) := by
  rw [lgOut_eval]
  have hB := lgAct_trimB L0 i j G hthr lib xp e v w
  rw [lgTrimE_eval] at hB
  obtain ⟨-, h1, -, h3⟩ := lgAct_lg L0 i j xp e v w
  rw [hB, h1, h3]
  rfl

end Act

/-- The letter-specific data of a long annular letter. -/
def lgInput (hσ : G.σ * G.σ = 1) : TGInput L0 i j (logTie L0 i j) 0 (lgNA r k) (lpι L0 r k)
    (G.longPresentation L0 i j) where
  cc := 1
  Qc := Q
  ExtB := univ
  ExtB_open := isOpen_univ
  Ext := lgExt L0 i j G hthr lib
  Ext_open := lgExt_open L0 i j G hthr lib
  Ext_sub := subset_univ _
  ψB := fun q => q.elim0
  ψE := lgψE L0 i j G hthr lib
  ψB_reg := fun _ _ q => q.elim0
  ψ_reg := fun z hz q => by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp only [lgψE, Fin.append_left]; exact lgKargE_reg L0 i j G hthr lib hz q
    · simp only [lgψE, Fin.append_right, lgOut]
      exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨lgTrimE_reg L0 i j G hthr lib 2 3 G.cB z, hz.2⟩⟩
  ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
  ψ_inv := fun xp e bi bj lg v w w' q => by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp only [lgψE, Fin.append_left]
      have h1 := congrFun (lgKargE_eval L0 i j G hthr lib hσ
        (tgPt L0 i j (lpDim L0 r k) 0 (lgNA r k) xp e bi bj lg v w)) q
      have h2 := congrFun (lgKargE_eval L0 i j G hthr lib hσ
        (tgPt L0 i j (lpDim L0 r k) 0 (lgNA r k) xp e bi bj lg v w')) q
      rw [h1, h2]
      simp only [lgT, lgP, tgPt_tie, tgPt_p]
    · simp only [lgψE, Fin.append_right]
      rw [lgOut_eval, lgOut_eval]
      simp only [lgT, lgP, tgPt_tie, tgPt_p]
  ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
  Ext_inv := fun xp e bi bj lg v w w' h => by
    have e1 : ∀ tl tv cr, (fun l => (lgTrimE L0 i j G hthr lib tl tv cr l).eval
        (tgPt L0 i j (lpDim L0 r k) 0 (lgNA r k) xp e bi bj lg v w')) =
        (fun l => (lgTrimE L0 i j G hthr lib tl tv cr l).eval
          (tgPt L0 i j (lpDim L0 r k) 0 (lgNA r k) xp e bi bj lg v w)) := by
      intro tl tv cr
      rw [lgTrimE_eval, lgTrimE_eval]
      simp only [lgT, lgP, tgPt_tie, tgPt_p]
    show _ ∧ _
    rw [e1, e1]
    exact h
  Adm := lgAdm L0 i j G hthr lib
  Adm_open := lgAdm_open L0 i j G hthr lib
  T0 := lgT0 L0 i j G hthr lib
  T0_reg := fun z _ hA => by
    refine ⟨trivial, ⟨trivial, ?_⟩⟩
    exact (lgAdm_iff L0 i j G hthr lib z).mp hA
  T0_eval := fun xp e bi bj lg v w _ _ => by
    simp only [lgT0, TerminalExpression.eval, tgPt_s2, independentJet]
    show _ + -1 * G.M.kernel.transfer (fun q => tgPt L0 i j (lpDim L0 r k) 0 (lgNA r k) xp e bi bj lg v w
      (lgArgIdx L0 i j q)) = _
    simp only [lgArgIdx, tgPt_s2]
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  kernel_adm := fun xp e bi bj lg v w hA => by
    have h := (lgAdm_iff L0 i j G hthr lib _).mp hA
    simp only [lgArgIdx, tgPt_s2] at h
    exact h
  mCount := Fintype.card (LgMI r k)
  m := fun q => lgM L0 i j G hthr lib ((Fintype.equivFin _).symm q)
  m_reg := fun z _ q => lgM_reg L0 i j G hthr lib z _
  m_pos := fun z hz q => lgM_pos L0 i j G hthr lib hz _
  complete := fun zs b _ hlim hm => lgExt_complete L0 i j G hthr lib zs b hlim fun ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := Fintype.card (LRoomIdx G.spec)
  am := fun q => lroomM (Qc := Q) (lgArgIdx L0 i j (r := r) (k := k)) G.M ((Fintype.equivFin _).symm q)
  am_reg := fun z _ q => lroomM_regular _ G.M z _
  am_pos := fun z hz q => hz _
  am_complete := fun zs b _ hlim hm ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    refine pos_of_limit ((lroomM_cont (Qc := Q) _ G.M ι).continuousAt) hlim ⟨c, hc, fun n => ?_⟩
    have := h n
    simp only [Equiv.symm_apply_apply] at this
    exact this
  base_charts := fun x hx => by
    refine ⟨hx.1.1.1.1, hx.1.1.1.2, fun t => ?_⟩
    have hp := hx.1.1.2
    fin_cases t
    · simpa [logTie, stageRange, tgTie_val, rdClockL, tgBI] using hp.1
    · simpa [logTie, stageRange, tgTie_val, rdStateL, tgBI] using hp.2.1
    · simpa [logTie, stageRange, tgTie_val, rdClockR, tgBJ] using hp.2.2.1
    · simpa [logTie, stageRange, tgTie_val, rdStateR, tgBJ] using hp.2.2.2
  act_ext := fun xp e hx => by
    refine ⟨?_, ?_⟩
    · rw [lgAct_trimF]; exact hx.1.2.1
    · rw [lgAct_trimB]; exact hx.1.2.2
  act_adm := fun xp e hx => by
    rw [lgAdm_iff]
    simp only [lgArgIdx, tgPt_s2, lgψE, Fin.append_left]
    rw [lgAct_kargs L0 i j G hthr lib xp e _ _ hσ]
    exact hx.2
  arg_id := fun xp e hx q => by
    simp only [lgψE, Fin.append_left]
    exact congrFun (lgAct_kargs L0 i j G hthr lib xp e _ 0 hσ) q
  out_id := fun xp e hx => by
    simp only [lgψE, Fin.append_right]
    exact lgAct_out L0 i j G hthr lib xp e _ 0

/-- The terminal letter system of a long annular letter. -/
def lgSystem (hσ : G.σ * G.σ = 1) : TerminalLetterSystem (G.longPresentation L0 i j) :=
  tgSystem L0 i j (logTie L0 i j) 0 (lgNA r k) (lpι L0 r k) (lgInput L0 i j G hthr lib hσ)

end LongLetterData

/-- A long annular letter. -/
def annLongLetter {ε : ℝ} (N : AnnulusData P ε)
    (G : LongLetterData N.profiles.count N.factor.ordinaryCount) (hσ : G.σ * G.σ = 1)
    (hthr : 0 < G.M.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.M.certificate hthr))) :
    TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := lgNA N.profiles.count N.factor.ordinaryCount
  parameter := annLetterParam L0 N
  presentation := G.longPresentation L0 i j
  certificate := .primitive (.layer G.spec (G.M.certificate hthr)) lib G.M.stateRoom
  expressionSystem := LongLetterData.lgSystem L0 i j G hthr lib hσ

#print axioms LongLetterData.lgSystem
#print axioms annLongLetter

end Hilbert16.PowerAnnuli
