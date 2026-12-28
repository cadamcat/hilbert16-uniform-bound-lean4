import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.ClockPath
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Letter bases of nozero box letters over literal charts

A nozero box letter reads the literal chart parameters of the piece followed
by the field-only block (amplitude, profile coefficients, ordinary block),
and the two proposed endpoints. At an actual field and endpoints of the piece
the chart slots are the prepared clock and state.
Source: 10-terminal.tex:143-194; 11-counting.tex:304-338.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (r k : ℕ)

/-- The letter parameter dimension: chart parameters and the field block. -/
abbrev lpDim : ℕ := L0.paramCount + (1 + r + k)

/-- The field block: amplitude, profile coefficients, ordinary block. -/
def fieldBlock {r k : ℕ} (B : ℝ) (coef : Space r) (ord : Space k) : Space (1 + r + k) :=
  Fin.append (Fin.append (fun _ : Fin 1 => B) coef) ord

/-- Chart parameters into the letter parameter block. -/
def lpι : Fin L0.paramCount → Fin (lpDim L0 r k) := fun s => Fin.castAdd _ s

/-- Positions of the field block in a letter base point. -/
def lpIdxB : Fin (lpDim L0 r k) := Fin.natAdd L0.paramCount (Fin.castAdd k (Fin.castAdd r 0))
def lpIdxC (j : Fin r) : Fin (lpDim L0 r k) := Fin.natAdd L0.paramCount (Fin.castAdd k (Fin.natAdd 1 j))
def lpIdxO (l : Fin k) : Fin (lpDim L0 r k) := Fin.natAdd L0.paramCount (Fin.natAdd (1 + r) l)

variable {r k}

/-- The letter parameter of a field. -/
def letterParam {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField) :
    Space (lpDim L0 N.profiles.count N.factor.ordinaryCount) :=
  Fin.append (L0.param V) (fieldBlock (N.amplitude (A.parameter V))
    (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V)))

@[simp] theorem letterParam_ι {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField)
    (s : Fin L0.paramCount) :
    letterParam L0 N V (lpι L0 N.profiles.count N.factor.ordinaryCount s) = L0.param V s := by
  simp [letterParam, lpι]

@[simp] theorem letterParam_B {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField) :
    letterParam L0 N V (lpIdxB L0 N.profiles.count N.factor.ordinaryCount) =
      N.amplitude (A.parameter V) := by
  simp only [letterParam, lpIdxB, Fin.append_right, fieldBlock, Fin.append_left]

@[simp] theorem letterParam_C {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField)
    (j : Fin N.profiles.count) :
    letterParam L0 N V (lpIdxC L0 N.profiles.count N.factor.ordinaryCount j) =
      N.profiles.coefficient j (A.parameter V) := by
  simp only [letterParam, lpIdxC, Fin.append_right, fieldBlock, Fin.append_left]

@[simp] theorem letterParam_O {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField)
    (l : Fin N.factor.ordinaryCount) :
    letterParam L0 N V (lpIdxO L0 N.profiles.count N.factor.ordinaryCount l) =
      N.factor.ordinary (A.parameter V) l := by
  simp only [letterParam, lpIdxO, Fin.append_right, fieldBlock]

theorem tgParam_letter {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField) :
    (fun s => letterParam L0 N V (lpι L0 N.profiles.count N.factor.ordinaryCount s)) =
      L0.param V := by
  funext s; simp

/-- The left chart input at a letter base point of actual endpoints. -/
theorem chL_letter {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField) (eL eR : Plane) :
    tgChL L0 (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append (letterParam L0 N V) (endpointPair eL eR)) =
      Fin.append (L0.param V) (planeCoordinates eL) := by
  rw [tgChL_append, tgParam_letter, leftPlaneL_apply]
  rfl

theorem chR_letter {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField) (eL eR : Plane) :
    tgChR L0 (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append (letterParam L0 N V) (endpointPair eL eR)) =
      Fin.append (L0.param V) (planeCoordinates eR) := by
  rw [tgChR_append, tgParam_letter, rightPlaneL_apply]
  rfl

section Readers

variable (r k) (i j : Fin L0.count)

/-- Chart slot readers at a letter base point. -/
def rdClockL (x : Space (lpDim L0 r k + 4)) : ℝ :=
  tgBI L0 i (lpι L0 r k) x (L0.clockSlot i)
def rdStateL (x : Space (lpDim L0 r k + 4)) : ℝ :=
  tgBI L0 i (lpι L0 r k) x (L0.stateSlot i)
def rdClockR (x : Space (lpDim L0 r k + 4)) : ℝ :=
  tgBJ L0 j (lpι L0 r k) x (L0.clockSlot j)
def rdStateR (x : Space (lpDim L0 r k + 4)) : ℝ :=
  tgBJ L0 j (lpι L0 r k) x (L0.stateSlot j)

/-- The set of letter base points over both chart bases. -/
def chartSet : Set (Space (lpDim L0 r k + 4)) :=
  {x | tgChL L0 (lpι L0 r k) x ∈ (L0.chart i).graph.base ∧
    tgChR L0 (lpι L0 r k) x ∈ (L0.chart j).graph.base}

theorem chartSet_open : IsOpen (chartSet L0 r k i j) :=
  ((L0.chart i).graph.base_open.preimage (tgChL L0 (lpι L0 r k)).continuous).inter
    ((L0.chart j).graph.base_open.preimage (tgChR L0 (lpι L0 r k)).continuous)

theorem rdClockL_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ chartSet L0 r k i j) :
    AnalyticAt ℝ (rdClockL L0 r k i) x :=
  (L0.slot_analytic i (L0.clockSlot i) _ hx.1).comp ((tgChL L0 (lpι L0 r k)).analyticAt x)
theorem rdStateL_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ chartSet L0 r k i j) :
    AnalyticAt ℝ (rdStateL L0 r k i) x :=
  (L0.slot_analytic i (L0.stateSlot i) _ hx.1).comp ((tgChL L0 (lpι L0 r k)).analyticAt x)
theorem rdClockR_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ chartSet L0 r k i j) :
    AnalyticAt ℝ (rdClockR L0 r k j) x :=
  (L0.slot_analytic j (L0.clockSlot j) _ hx.2).comp ((tgChR L0 (lpι L0 r k)).analyticAt x)
theorem rdStateR_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ chartSet L0 r k i j) :
    AnalyticAt ℝ (rdStateR L0 r k j) x :=
  (L0.slot_analytic j (L0.stateSlot j) _ hx.2).comp ((tgChR L0 (lpι L0 r k)).analyticAt x)

/-- Field block readers. -/
def rdB (x : Space (lpDim L0 r k + 4)) : ℝ := x (Fin.castAdd 4 (lpIdxB L0 r k))
def rdC (x : Space (lpDim L0 r k + 4)) : Space r := fun j => x (Fin.castAdd 4 (lpIdxC L0 r k j))
def rdO (x : Space (lpDim L0 r k + 4)) : Space k := fun l => x (Fin.castAdd 4 (lpIdxO L0 r k l))

theorem rdB_analytic (x : Space (lpDim L0 r k + 4)) : AnalyticAt ℝ (rdB L0 r k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (lpDim L0 r k + 4) => ℝ) _).analyticAt x
theorem rdC_analytic (j : Fin r) (x : Space (lpDim L0 r k + 4)) :
    AnalyticAt ℝ (fun x => rdC L0 r k x j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (lpDim L0 r k + 4) => ℝ) _).analyticAt x
theorem rdO_analytic (l : Fin k) (x : Space (lpDim L0 r k + 4)) :
    AnalyticAt ℝ (fun x => rdO L0 r k x l) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (lpDim L0 r k + 4) => ℝ) _).analyticAt x

end Readers

section Actual

variable {ε : ℝ} (N : TerminalBoxForm P ε) (V : PolynomialVectorField)
  (i j : Fin L0.count) (eL eR : Plane)

local notation "XP" => Fin.append (letterParam L0 N V) (endpointPair eL eR)

@[simp] theorem rdB_letter : rdB L0 N.profiles.count N.factor.ordinaryCount XP =
    N.amplitude (A.parameter V) := by
  simp [rdB]
@[simp] theorem rdC_letter : rdC L0 N.profiles.count N.factor.ordinaryCount XP =
    fun j => N.profiles.coefficient j (A.parameter V) := by
  funext j; simp [rdC]
@[simp] theorem rdO_letter : rdO L0 N.profiles.count N.factor.ordinaryCount XP =
    N.factor.ordinary (A.parameter V) := by
  funext l; simp [rdO]

theorem chartSet_letter_iff :
    XP ∈ chartSet L0 N.profiles.count N.factor.ordinaryCount i j ↔
      Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base ∧
      Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base := by
  simp only [chartSet, mem_setOf_eq, chL_letter, chR_letter]

theorem rdClockL_letter (hV : V.DegreeLE d) (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base) :
    rdClockL L0 N.profiles.count N.factor.ordinaryCount i XP =
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates eL))).1 := by
  show (L0.chart i).graph.branch (tgChL L0 _ XP) (L0.clockSlot i) = _
  rw [chL_letter]
  exact L0.slot_clock V hV i eL hL hdL

theorem rdStateL_letter (hV : V.DegreeLE d) (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base) :
    rdStateL L0 N.profiles.count N.factor.ordinaryCount i XP =
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates eL))).2 := by
  show (L0.chart i).graph.branch (tgChL L0 _ XP) (L0.stateSlot i) = _
  rw [chL_letter]
  exact L0.slot_state V hV i eL hL hdL

theorem rdClockR_letter (hV : V.DegreeLE d) (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hdR : Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base) :
    rdClockR L0 N.profiles.count N.factor.ordinaryCount j XP =
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates eR))).1 := by
  show (L0.chart j).graph.branch (tgChR L0 _ XP) (L0.clockSlot j) = _
  rw [chR_letter]
  exact L0.slot_clock V hV j eR hR hdR

theorem rdStateR_letter (hV : V.DegreeLE d) (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hdR : Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base) :
    rdStateR L0 N.profiles.count N.factor.ordinaryCount j XP =
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates eR))).2 := by
  show (L0.chart j).graph.branch (tgChR L0 _ XP) (L0.stateSlot j) = _
  rw [chR_letter]
  exact L0.slot_state V hV j eR hR hdR

end Actual

/-- The four slot ties of a nozero letter: both clocks and both states, the
clocks plainly (`none`) or logarithmically (`some 1`). -/
def boxTie (i j : Fin L0.count) (logClock : Bool) : TieSpec L0 i j where
  slot := ![Fin.castAdd _ (L0.clockSlot i), Fin.castAdd _ (L0.stateSlot i),
    Fin.natAdd _ (L0.clockSlot j), Fin.natAdd _ (L0.stateSlot j)]
  kind := ![if logClock then some 1 else none, none, if logClock then some 1 else none, none]
  kind_ok := by
    intro t c h
    fin_cases t <;> simp at h
    all_goals (obtain ⟨_, rfl⟩ := h; norm_num)

theorem boxTie_lgv (i j : Fin L0.count) (logClock : Bool) (x : Space (lpDim L0 r k + 4)) :
    tgLgv L0 i j (boxTie L0 i j logClock) (lpι L0 r k) x =
      ![stageInv (if logClock then some 1 else none) (rdClockL L0 r k i x), rdStateL L0 r k i x,
        stageInv (if logClock then some 1 else none) (rdClockR L0 r k j x), rdStateR L0 r k j x] := by
  funext t
  fin_cases t <;> simp [tgLgv, tgTie_val, boxTie, rdClockL, rdStateL, rdClockR, rdStateR, stageInv]

#print axioms boxTie_lgv
#print axioms rdClockL_letter

end Hilbert16.BoxKernels
