import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.LetterPres
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.ReadAnalytic
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Long.LongSystem
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Residual additive letters: `exists_addSystem`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels
open Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- Bundled data for a residual additive letter system. -/
structure AddData (N : AnnulusData P ε) (ω₀ : Space N.factor.ordinaryCount) (ρ₁ ρ₃ M C : ℝ) where
  L0 : Hilbert16.Blueprint.LiteralChartPresentation P
  i : Fin L0.count
  j : Fin L0.count
  Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C
  hρ₁ : 0 < ρ₁
  hρ₃ : 0 < ρ₃
  κ : ℝ
  D : ℕ
  hD : 0 < D
  rev : Bool
  Cw : ℝ
  K : Rd.AddK hρ₁ hρ₃ κ (D := D)
  cert : AdditiveBCertificate K (residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant κ D)
  lib : RetestablePrimitiveLibrary (.additiveB _ cert)
  room : UniformKernelStateRoom K
  /-- Preserve the selected independent-domain bounds on this exact certificate.
  Source: 10-terminal.tex:973–981; 11-counting.tex:315–434. -/
  working : (PrimitiveCertificate.additiveB _ cert).WorkingRoom
  thr : ℝ
  amp : ℝ
  inRad : ℝ
  pSlack : ℝ
  hamp : 0 < amp
  hin : 0 < inRad
  hpS : 0 < pSlack
  hdom : K.domain = admitBox (N.profiles.count + 1) N.profiles.count N.profiles.count
    N.factor.ordinaryCount thr amp inRad pSlack 0 ω₀

namespace AddData

open AnnularResidual

variable (G : AddData N ω₀ ρ₁ ρ₃ M C)

local notation "rP" => N.profiles.count
local notation "kO" => N.factor.ordinaryCount
abbrev naA (_ : AddData N ω₀ ρ₁ ρ₃ M C) : ℕ := 1 + (1 + (1 + ((rP + 1) + (rP + (rP + (1 + kO))))))
abbrev DA : ℕ := tgDim G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G)

/-- Kernel argument positions in the system. -/
def addArgIdx (q : Fin (naA G)) : Fin (DA G) :=
  tgS2 G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) (Fin.castAdd 1 q)

/-- The library call of a residual additive letter. -/
def addQ : Fin 1 → PrimitiveCall (DA G) :=
  fun _ => ⟨naA G, ⟨G.K, .additiveB _ G.cert, G.lib, G.room, G.working⟩,
    ⟨addArgIdx G, fun q q' h => by
      simpa [addArgIdx, tgS2, Fin.ext_iff] using h⟩⟩

local notation "Q" => addQ G

abbrev addT (t : Fin 4) : Fin (DA G) := tgTieI G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) t
abbrev addP (s : Fin (lpDim G.L0 rP kO)) : Fin (DA G) := tgP G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) s
abbrev addB (q : Fin 2) : Fin (DA G) := tgB G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) q
abbrev addOut : Fin (DA G) := tgS2 G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) (Fin.natAdd (naA G) 0)

abbrev addBc : Fin (DA G) := addP G (lpIdxB G.L0 rP kO)
abbrev addCc (jj : Fin rP) : Fin (DA G) := addP G (lpIdxC G.L0 rP kO jj)
abbrev addOc (l : Fin kO) : Fin (DA G) := addP G (lpIdxO G.L0 rP kO l)

def tq : Fin 4 := if G.rev then 2 else 0
def tp : Fin 4 := if G.rev then 0 else 2

/-- Reading argument expressions at tie `t`. -/
def readArgE (t : Fin 4) : Fin (kO + rP) → TerminalExpression Q :=
  Fin.append (fun l => .coordinate (addOc G l))
    (fun jj => if N.profiles.statePower jj = 0 then
      .mul (.coordinate (addCc G jj))
        (.affineExponential 0 (supp1 (addT G t) (N.profiles.clockPower jj : ℝ)))
      else .constant 0)

theorem readArgE_reg (t : Fin 4) (z : Space (DA G)) (l : Fin (kO + rP)) :
    (readArgE G t l).RegularAt z := by
  refine Fin.addCases (fun l => ?_) (fun jj => ?_) l
  · simp only [readArgE, Fin.append_left]; trivial
  · simp only [readArgE, Fin.append_right]
    split_ifs <;> trivial

theorem readArgE_cont (t : Fin 4) :
    Continuous (fun z : Space (DA G) => fun l => (readArgE G t l).eval z) := by
  apply continuous_pi
  intro l
  exact continuous_iff_continuousAt.mpr fun z =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (readArgE_reg G t z l)).continuousAt

theorem readArgE_eval (t : Fin 4)
    (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j))
    (lg : Space 4) (v : Space 2) (w : Space (naA G + 1)) :
    (fun l => (readArgE G t l).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w)) =
      readIn N (rdO G.L0 rP kO (Fin.append xp e)) (rdC G.L0 rP kO (Fin.append xp e)) (lg t) := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun jj => ?_) l
  · simp only [readArgE, readIn, Fin.append_left, TerminalExpression.eval, addOc, addP, tgPt_p, rdO]
  · simp only [readArgE, readIn, Fin.append_right]
    split_ifs with h
    · simp only [TerminalExpression.eval, tgPt_p, tgPt_tie, supp1_sum, rdC, pureY, h, ite_true, addCc, addP, Fin.append_left]
      rw [zero_add]
    · simp only [TerminalExpression.eval, pureY, h, ite_false]

/-- Action operation `actRe`. -/
def opActRe : BoundedAnalyticOperation (kO + rP) where
  center := readCenter ω₀
  radius := ρ₁ / 2
  radius_positive := by linarith [G.hρ₁]
  value := G.Rd.actRe
  analytic := by
    have : 2 * (ρ₁ / 2) = ρ₁ := by ring
    rw [this]
    exact fun x hx => G.Rd.read_analytic.2.1 x hx

/-- Remainder operation `restRe`. -/
def opRestRe : BoundedAnalyticOperation (kO + rP) where
  center := readCenter ω₀
  radius := ρ₁ / 2
  radius_positive := by linarith [G.hρ₁]
  value := G.Rd.restRe
  analytic := by
    have : 2 * (ρ₁ / 2) = ρ₁ := by ring
    rw [this]
    exact fun x hx => G.Rd.read_analytic.2.2.1 x hx

/-- Log-action operation `logActRe`. -/
def opLogActRe : BoundedAnalyticOperation (kO + rP) where
  center := readCenter ω₀
  radius := ρ₁ / 2
  radius_positive := by linarith [G.hρ₁]
  value := G.Rd.logActRe
  analytic := by
    have : 2 * (ρ₁ / 2) = ρ₁ := by ring
    rw [this]
    exact fun x hx => G.Rd.read_analytic.2.2.2.1 x hx

/-- Shift-power operation `shPowRe`. -/
def opShPowRe (jj : Fin rP) : BoundedAnalyticOperation (kO + rP) where
  center := readCenter ω₀
  radius := ρ₁ / 2
  radius_positive := by linarith [G.hρ₁]
  value := G.Rd.shPowRe (N.profiles.clockPower jj)
  analytic := by
    have : 2 * (ρ₁ / 2) = ρ₁ := by ring
    rw [this]
    exact fun x hx => G.Rd.read_analytic.2.2.2.2 (N.profiles.clockPower jj) x hx

/-- Real power operation for ratio powers. -/
def opPow (c : ℝ) : BoundedAnalyticOperation 1 where
  center := fun _ => 1
  radius := 1 / 2
  radius_positive := by norm_num
  value := fun y => Real.rpow (y 0) c
  analytic := by
    intro y hy
    have h1 : 0 < y 0 := by
      have hdist : dist y (fun _ => 1) < 2 * (1 / 2) := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at hdist
      have hle : |y 0 - 1| ≤ ‖y - fun _ => 1‖ := norm_le_pi_norm (y - fun _ => 1) 0
      have hlt : |y 0 - 1| < 1 := by linarith
      linarith [(abs_lt.mp hlt).1]
    have ha : AnalyticAt ℝ (fun t => Real.rpow t c) (y 0) := by
      have hrexp : AnalyticAt ℝ (fun x => Real.exp (Real.log x * c)) (y 0) :=
        analyticAt_rexp.comp ((analyticAt_log h1).mul analyticAt_const)
      apply hrexp.congr
      filter_upwards [isOpen_Ioi.mem_nhds h1] with x hx
      exact (Real.rpow_def_of_pos hx c).symm
    have hproj : AnalyticAt ℝ (fun x : Space 1 => x 0) y :=
      (ContinuousLinearMap.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).analyticAt y
    exact AnalyticAt.comp (g := fun t => Real.rpow t c) (f := fun x : Space 1 => x 0) ha hproj

/-- Action expression at tie `t`. -/
def addActE (t : Fin 4) : TerminalExpression Q :=
  .mul (.coordinate (addBc G))
    (.mul (.affineExponential 0 (supp1 (addT G t) 1))
      (.mul (.constant G.κ)
        (.analytic (kO + rP) (opActRe G) (readArgE G t))))

/-- Remainder expression at tie `t`. -/
def addGamE (t : Fin 4) : TerminalExpression Q :=
  .mul (.coordinate (addBc G))
    (.mul (.affineExponential 0 (supp1 (addT G t) 1))
      (.mul (.constant G.κ)
        (.analytic (kO + rP) (opRestRe G) (readArgE G t))))

theorem addActE_eval (t : Fin 4)
    (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j))
    (lg : Space 4) (v : Space 2) (w : Space (naA G + 1)) :
    (addActE G t).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) =
      G.Rd.actE G.κ (xp (lpIdxB G.L0 rP kO)) (rdC G.L0 rP kO (Fin.append xp e))
        (rdO G.L0 rP kO (Fin.append xp e)) (lg t) := by
  simp only [addActE, TerminalExpression.eval, addBc, addP, tgPt_p, tgPt_tie, supp1_sum, zero_add, one_mul]
  rw [readArgE_eval]
  simp only [actE, opActRe]
  ring

theorem addGamE_eval (t : Fin 4)
    (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j))
    (lg : Space 4) (v : Space 2) (w : Space (naA G + 1)) :
    (addGamE G t).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) =
      G.Rd.gamE G.κ (xp (lpIdxB G.L0 rP kO)) (rdC G.L0 rP kO (Fin.append xp e))
        (rdO G.L0 rP kO (Fin.append xp e)) (lg t) := by
  simp only [addGamE, TerminalExpression.eval, addBc, addP, tgPt_p, tgPt_tie, supp1_sum, zero_add, one_mul]
  rw [readArgE_eval]
  simp only [gamE, opRestRe]
  ring

/-- The auxiliary coordinate expressions `ψB` (for `q` and `Q`). -/
def addψB : Fin 2 → TerminalExpression Q :=
  ![.mul (.constant (1 / (G.D : ℝ))) (addActE G (tq G)),
    .add (.mul (.constant (1 / (G.D : ℝ))) (addActE G (tp G)))
      (.mul (.mul (.constant (1 / (G.D : ℝ))) (addGamE G (tq G)))
        (.add (.add (.coordinate (addT G (tp G)))
          (.mul (.constant (-1)) (.coordinate (addT G (tq G)))))
          (.add (.analytic (kO + rP) (opLogActRe G) (readArgE G (tp G)))
            (.mul (.constant (-1))
              (.analytic (kO + rP) (opLogActRe G) (readArgE G (tq G)))))))]

theorem addψB_eval (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j))
    (lg : Space 4) (v : Space 2) (w : Space (naA G + 1)) :
    (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w)) =
      ![G.Rd.actE G.κ (xp (lpIdxB G.L0 rP kO)) (rdC G.L0 rP kO (Fin.append xp e))
          (rdO G.L0 rP kO (Fin.append xp e)) (lg (tq G)) / G.D,
        G.Rd.outerE G.κ G.D (xp (lpIdxB G.L0 rP kO)) (rdC G.L0 rP kO (Fin.append xp e))
          (rdO G.L0 rP kO (Fin.append xp e)) (lg (tq G)) (lg (tp G))] := by
  funext q
  refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun q => q.elim0) q) q
  · simp only [addψB, Matrix.cons_val_zero, TerminalExpression.eval]
    rw [addActE_eval]
    ring
  · simp only [addψB, Matrix.cons_val_succ, Matrix.cons_val_zero, TerminalExpression.eval, tgPt_tie]
    rw [addActE_eval, addGamE_eval, readArgE_eval, readArgE_eval]
    simp only [outerE, opLogActRe, div_eq_mul_inv]
    ring

/-- Outer ratio expression `Q · D · (act tp)⁻¹`. -/
def ratioExpr : TerminalExpression Q :=
  .mul (.coordinate (addB G 1))
    (.mul (.constant (G.D : ℝ))
      (.inv (addActE G (tp G))))

theorem ratioExpr_eval (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j))
    (lg : Space 4) (v : Space 2) (w : Space (naA G + 1)) :
    (ratioExpr G).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) =
      v 1 * (G.D : ℝ) * (G.Rd.actE G.κ (xp (lpIdxB G.L0 rP kO)) (rdC G.L0 rP kO (Fin.append xp e))
        (rdO G.L0 rP kO (Fin.append xp e)) (lg (tp G)))⁻¹ := by
  simp only [ratioExpr, TerminalExpression.eval, tgPt_b]
  rw [addActE_eval]
  ring

theorem addActE_reg (t : Fin 4) (z : Space (DA G))
    (hz : (fun l => (readArgE G t l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2)) :
    (addActE G t).RegularAt z := by
  refine ⟨trivial, ⟨trivial, ⟨trivial, ⟨fun l => readArgE_reg G t z l, hz⟩⟩⟩⟩

theorem addGamE_reg (t : Fin 4) (z : Space (DA G))
    (hz : (fun l => (readArgE G t l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2)) :
    (addGamE G t).RegularAt z := by
  refine ⟨trivial, ⟨trivial, ⟨trivial, ⟨fun l => readArgE_reg G t z l, hz⟩⟩⟩⟩

theorem addActE_pos (t : Fin 4) (z : Space (DA G))
    (hB : 0 < G.κ * z (addBc G))
    (hz : (fun l => (readArgE G t l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2)) :
    0 < (addActE G t).eval z := by
  simp only [addActE, TerminalExpression.eval, opActRe]
  have hmem : (fun l => (readArgE G t l).eval z) ∈ ball (readCenter ω₀) ρ₁ := by
    rw [Metric.mem_ball] at hz ⊢
    linarith [G.hρ₁]
  have hact : 0 < G.Rd.actRe (fun l => (readArgE G t l).eval z) := by
    have h14 := G.Rd.read_analytic.1 (fun l => (readArgE G t l).eval z) hmem
    linarith
  have hexp : 0 < Real.exp (0 + ∑ j, supp1 (addT G t) 1 j * z j) := Real.exp_pos _
  have hpos : 0 < (G.κ * z (addBc G)) * Real.exp (0 + ∑ j, supp1 (addT G t) 1 j * z j) *
      G.Rd.actRe (fun l => (readArgE G t l).eval z) :=
    mul_pos (mul_pos hB hexp) hact
  convert hpos using 1
  ring

theorem ratioExpr_reg (z : Space (DA G))
    (hB : 0 < G.κ * z (addBc G))
    (hz : (fun l => (readArgE G (tp G) l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2)) :
    (ratioExpr G).RegularAt z := by
  refine ⟨trivial, ⟨trivial, ⟨addActE_reg G (tp G) z hz, ?_⟩⟩⟩
  exact (addActE_pos G (tp G) z hB hz).ne'

/-- Admitted base set for `ψB`. -/
def addExtB : Set (Space (DA G)) :=
  {z | (fun l => (readArgE G 0 l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2) ∧
       (fun l => (readArgE G 2 l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2)}

theorem addExtB_open : IsOpen (addExtB G) :=
  IsOpen.inter
    ((isOpen_ball (x := readCenter ω₀) (ε := ρ₁ / 2)).preimage (readArgE_cont G 0))
    ((isOpen_ball (x := readCenter ω₀) (ε := ρ₁ / 2)).preimage (readArgE_cont G 2))

/-- Extended base set for `ψE`. -/
def addExt : Set (Space (DA G)) :=
  {z | z ∈ addExtB G ∧ 0 < G.κ * z (addBc G) ∧ |(ratioExpr G).eval z - 1| < 1 / 2}

theorem addExt_sub : addExt G ⊆ addExtB G := fun _ hz => hz.1

theorem addExt_open : IsOpen (addExt G) := by
  set S0 := addExtB G ∩ {z | 0 < G.κ * z (addBc G)}
  have hS0 : IsOpen S0 :=
    IsOpen.inter (addExtB_open G) (isOpen_lt continuous_const (continuous_const.mul (continuous_apply (addBc G))))
  have hreg : ∀ z ∈ S0, (ratioExpr G).RegularAt z := fun z hz => by
    have hball : (fun l => (readArgE G (tp G) l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
      dsimp [tp]
      split_ifs
      · exact hz.1.1
      · exact hz.1.2
    exact ratioExpr_reg G z hz.2 hball
  have hcont : ContinuousOn (fun z => (ratioExpr G).eval z) S0 := fun z hz =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval (ratioExpr G) (hreg z hz)).continuousAt.continuousWithinAt
  have hopen := hcont.isOpen_inter_preimage hS0 (Metric.isOpen_ball (x := (1 : ℝ)) (ε := 1 / 2))
  have heq : addExt G = S0 ∩ (fun z => (ratioExpr G).eval z) ⁻¹' (Metric.ball 1 (1 / 2)) := by
    ext z
    simp only [addExt, S0, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, Real.dist_eq]
    tauto
  rw [heq]
  exact hopen

/-- Graph variables and slot expressions. -/
def addSlotQ : TerminalExpression Q := .coordinate (addB G 0)
def addSlotOuter : TerminalExpression Q := .coordinate (addB G 1)

def addSlotDelta : TerminalExpression Q :=
  .mul (.analytic (kO + rP) (opRestRe G) (readArgE G (tq G)))
    (.inv (.analytic (kO + rP) (opActRe G) (readArgE G (tq G))))

def pw (jj : Fin rP) : TerminalExpression Q :=
  .analytic 1 (opPow (N.profiles.clockPower jj : ℝ)) (fun _ => ratioExpr G)

def addSlotE (t : Fin 4) (lv : Fin 4) (jj : Fin rP) : TerminalExpression Q :=
  .mul (.coordinate (addCc G jj))
    (.mul (.affineExponential 0
        (supp2 (addT G t) (addT G lv)
          (N.profiles.clockPower jj : ℝ) (N.profiles.statePower jj : ℝ)))
      (.analytic (kO + rP) (opShPowRe G jj) (readArgE G t)))

def addSlowE : Fin (rP + 1) → TerminalExpression Q :=
  Fin.lastCases (addSlotDelta G)
    (fun jj => if N.profiles.statePower jj = 0 then
      if N.profiles.clockPower jj < 0 then addSlotE G (tq G) 1 jj
      else .mul (addSlotE G (tp G) 1 jj) (pw G jj)
      else .constant 0)

def addLeftE (jj : Fin rP) : TerminalExpression Q :=
  if leftSide G.κ N.profiles.statePower jj then
    .mul (addSlotE G (tq G) 1 jj)
      (.affineExponential 0
        (supp2 (addB G 1) (addB G 0)
          ((if G.rev then -(G.κ * G.D) else 0) * N.profiles.statePower jj)
          (-((if G.rev then -(G.κ * G.D) else 0) * N.profiles.statePower jj))))
  else .constant 0

def addRightE (jj : Fin rP) : TerminalExpression Q :=
  if rightSide G.κ N.profiles.statePower jj then
    .mul (.mul (addSlotE G (tp G) 1 jj)
      (.affineExponential 0
        (supp2 (addB G 1) (addB G 0)
          ((if G.rev then 0 else G.κ * G.D) * N.profiles.statePower jj)
          (-((if G.rev then 0 else G.κ * G.D) * N.profiles.statePower jj)))))
      (pw G jj)
  else .constant 0

def addInputE : TerminalExpression Q :=
  if G.rev then
    .add (.add (.coordinate (addT G 3))
      (.mul (.constant (-1)) (.coordinate (addT G 1))))
      (.mul (.constant (G.κ * G.D)) (.add (.coordinate (addB G 1))
        (.mul (.constant (-1)) (.coordinate (addB G 0)))))
  else .constant 0

def addOutE : TerminalExpression Q :=
  if G.rev then .constant 0
  else
    .add (.add (.coordinate (addT G 3))
      (.mul (.constant (-1)) (.coordinate (addT G 1))))
      (.mul (.constant (-(G.κ * G.D))) (.add (.coordinate (addB G 1))
        (.mul (.constant (-1)) (.coordinate (addB G 0)))))

def addKargE : Fin (naA G) → TerminalExpression Q :=
  Fin.append (fun _ : Fin 1 => addSlotQ G)
  (Fin.append (fun _ : Fin 1 => addSlotOuter G)
  (Fin.append (fun _ : Fin 1 => addSlotDelta G)
  (Fin.append (addSlowE G)
  (Fin.append (addLeftE G)
  (Fin.append (addRightE G)
  (Fin.append (fun _ : Fin 1 => addInputE G)
    (fun l => .coordinate (addOc G l))))))))

def addψE : Fin (naA G + 1) → TerminalExpression Q :=
  Fin.append (addKargE G) (fun _ : Fin 1 => addOutE G)

/-- System admission set. -/
def addAdm : Set (Space (DA G)) :=
  {z | (fun q : Fin (naA G) => z (addArgIdx G q)) ∈ G.K.domain}

theorem addAdm_open : IsOpen (addAdm G) := by
  have hcont : Continuous (fun z : Space (DA G) => fun q => z (addArgIdx G q)) := by
    apply continuous_pi
    intro q
    exact continuous_apply (addArgIdx G q)
  exact G.K.domain_open.preimage hcont

/-- The zero-finding expression `T0`. -/
def addT0 : TerminalExpression Q :=
  .add (.coordinate (addOut G)) (.mul (.constant (-1)) (.primitive 0 []))

theorem T0_reg (z : Space (DA G)) (hz : z ∈ addExt G) (hadm : z ∈ addAdm G) :
    (addT0 G).RegularAt z := by
  refine ⟨trivial, ⟨trivial, ?_⟩⟩
  exact hadm

theorem T0_eval (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j))
    (lg : Space 4) (v : Space 2) (w : Space (naA G + 1))
    (hext : tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w ∈ addExt G)
    (hadm : tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w ∈ addAdm G) :
    (addT0 G).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) =
      w (Fin.natAdd (naA G) 0) - G.K.transfer (fun q => w (Fin.castAdd 1 q)) := by
  simp only [addT0, TerminalExpression.eval, tgPt_s2, independentJet]
  show _ + -1 * G.K.transfer (fun q => tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w
    (addArgIdx G q)) = _
  simp only [addArgIdx, tgPt_s2]
  rw [neg_one_mul, ← sub_eq_add_neg]

theorem kernel_adm (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j))
    (lg : Space 4) (v : Space 2) (w : Space (naA G + 1))
    (hadm : tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w ∈ addAdm G) :
    (fun q => w (Fin.castAdd 1 q)) ∈ G.K.domain := by
  have h := hadm
  simpa [addAdm, addArgIdx, tgPt_s2] using h

/-- Indexing type for margins of `addExt`. -/
abbrev AddMI (r k : ℕ) := (Fin (k + r) × Bool) ⊕ ((Fin (k + r) × Bool) ⊕ (Fin 1 ⊕ (Fin 1 × Bool)))

def addM : AddMI rP kO → TerminalExpression Q
  | .inl ι => ballM (readArgE G 0) (readCenter ω₀) (ρ₁ / 2) ι
  | .inr (.inl ι) => ballM (readArgE G 2) (readCenter ω₀) (ρ₁ / 2) ι
  | .inr (.inr (.inl _)) => .mul (.constant G.κ) (.coordinate (addBc G))
  | .inr (.inr (.inr ι)) => ballM (fun _ : Fin 1 => ratioExpr G) (fun _ => 1) (1 / 2) ι

theorem addM_reg (z : Space (DA G)) (hz : z ∈ addExt G) (ι : AddMI rP kO) :
    (addM G ι).RegularAt z := by
  rcases ι with ι | ι | ⟨_⟩ | ι
  · exact ballM_reg _ _ _ z (fun l => readArgE_reg G 0 z l) ι
  · exact ballM_reg _ _ _ z (fun l => readArgE_reg G 2 z l) ι
  · exact ⟨trivial, trivial⟩
  · have htp : (fun l => (readArgE G (tp G) l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
      dsimp [tp]
      split_ifs
      · exact hz.1.1
      · exact hz.1.2
    exact ballM_reg _ _ _ z (fun _ => ratioExpr_reg G z hz.2.1 htp) ι

theorem addM_pos (z : Space (DA G)) (hz : z ∈ addExt G) (ι : AddMI rP kO) :
    0 < (addM G ι).eval z := by
  rcases ι with ι | ι | ⟨_⟩ | ι
  · have hr := (ballM_iff (readArgE G 0) (readCenter ω₀) (by linarith [G.hρ₁]) z).mpr hz.1.1
    exact hr ι
  · have hr := (ballM_iff (readArgE G 2) (readCenter ω₀) (by linarith [G.hρ₁]) z).mpr hz.1.2
    exact hr ι
  · simpa only [addM, TerminalExpression.eval] using hz.2.1
  · have hball : (fun _ : Fin 1 => (ratioExpr G).eval z) ∈ ball (fun _ => (1 : ℝ)) (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
      intro _
      simpa [Real.norm_eq_abs] using hz.2.2
    have hr := (ballM_iff (fun _ : Fin 1 => ratioExpr G) (fun _ => 1) (by norm_num) z).mpr hball
    exact hr ι

theorem addExt_complete (zs : ℕ → Space (DA G)) (b : Space (DA G))
    (hmem : ∀ n, zs n ∈ addExt G) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (addM G ι).eval (zs n)) :
    b ∈ addExt G := by
  have h0 : ∀ ι, 0 < (ballM (readArgE G 0) (readCenter ω₀) (ρ₁ / 2) ι).eval b := fun ι =>
    pos_of_limit (ballM_contAt _ _ _ b (readArgE_reg G 0 b) ι) hlim (hm (.inl ι))
  have h2 : ∀ ι, 0 < (ballM (readArgE G 2) (readCenter ω₀) (ρ₁ / 2) ι).eval b := fun ι =>
    pos_of_limit (ballM_contAt _ _ _ b (readArgE_reg G 2 b) ι) hlim (hm (.inr (.inl ι)))
  have hb0 : (fun l => (readArgE G 0 l).eval b) ∈ ball (readCenter ω₀) (ρ₁ / 2) :=
    (ballM_iff (readArgE G 0) (readCenter ω₀) (by linarith [G.hρ₁]) b).mp h0
  have hb2 : (fun l => (readArgE G 2 l).eval b) ∈ ball (readCenter ω₀) (ρ₁ / 2) :=
    (ballM_iff (readArgE G 2) (readCenter ω₀) (by linarith [G.hρ₁]) b).mp h2
  have hextB : b ∈ addExtB G := ⟨hb0, hb2⟩
  have hbc_cont : ContinuousAt (fun z : Space (DA G) => G.κ * z (addBc G)) b :=
    (continuous_const.mul (continuous_apply (addBc G))).continuousAt
  have hbc : 0 < G.κ * b (addBc G) :=
    pos_of_limit hbc_cont hlim (hm (.inr (.inr (.inl 0))))
  have htp : (fun l => (readArgE G (tp G) l).eval b) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
    dsimp [tp]
    split_ifs
    · exact hb0
    · exact hb2
  have hratio_reg : (ratioExpr G).RegularAt b := ratioExpr_reg G b hbc htp
  have hratio : ∀ ι, 0 < (ballM (fun _ : Fin 1 => ratioExpr G) (fun _ => 1) (1 / 2) ι).eval b := fun ι =>
    pos_of_limit (ballM_contAt _ _ _ b (fun _ => hratio_reg) ι) hlim (hm (.inr (.inr (.inr ι))))
  have hball : (fun _ : Fin 1 => (ratioExpr G).eval b) ∈ ball (fun _ => (1 : ℝ)) (1 / 2) :=
    (ballM_iff (fun _ : Fin 1 => ratioExpr G) (fun _ => 1) (by norm_num) b).mp hratio
  have hratio_dist : |(ratioExpr G).eval b - 1| < 1 / 2 := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hball
    have h1 := hball 0
    simpa [Real.norm_eq_abs] using h1
  exact ⟨hextB, hbc, hratio_dist⟩

/-- Admission margins `am` using `admitMargin`. -/
def addAM : Fin (naA G) → TerminalExpression Q :=
  Fin.append (fun _ : Fin 1 => .add (.coordinate (addArgIdx G (admIdxQ (rP + 1) rP rP kO))) (.constant (-G.thr)))
  (Fin.append (fun _ : Fin 1 => .add (.coordinate (addArgIdx G (admIdxQQ (rP + 1) rP rP kO)))
    (.mul (.constant (-4)) (.coordinate (addArgIdx G (admIdxQ (rP + 1) rP rP kO)))))
  (Fin.append (fun _ : Fin 1 => .add (.constant (G.amp ^ 2))
    (.mul (.constant (-1)) (.mul (.coordinate (addArgIdx G (admIdxD (rP + 1) rP rP kO)))
      (.coordinate (addArgIdx G (admIdxD (rP + 1) rP rP kO))))))
  (Fin.append (fun i : Fin (rP + 1) => .add (.constant (G.amp ^ 2))
    (.mul (.constant (-1)) (.mul (.coordinate (addArgIdx G (admIdxChi (rP + 1) rP rP kO i)))
      (.coordinate (addArgIdx G (admIdxChi (rP + 1) rP rP kO i))))))
  (Fin.append (fun i : Fin rP => .add (.constant (G.amp ^ 2))
    (.mul (.constant (-1)) (.mul (.coordinate (addArgIdx G (admIdxE (rP + 1) rP rP kO i)))
      (.coordinate (addArgIdx G (admIdxE (rP + 1) rP rP kO i))))))
  (Fin.append (fun i : Fin rP => .add (.constant (G.amp ^ 2))
    (.mul (.constant (-1)) (.mul (.coordinate (addArgIdx G (admIdxH (rP + 1) rP rP kO i)))
      (.coordinate (addArgIdx G (admIdxH (rP + 1) rP rP kO i))))))
  (Fin.append (fun _ : Fin 1 => .add (.constant (G.inRad ^ 2))
    (.mul (.constant (-1)) (.mul (.coordinate (addArgIdx G (admIdxZ (rP + 1) rP rP kO)))
      (.coordinate (addArgIdx G (admIdxZ (rP + 1) rP rP kO))))))
  (fun i : Fin kO => .add (.constant (G.pSlack ^ 2))
    (.mul (.constant (-1)) (.mul
      (.add (.coordinate (addArgIdx G (admIdxEta (rP + 1) rP rP kO i))) (.constant (-ω₀ i)))
      (.add (.coordinate (addArgIdx G (admIdxEta (rP + 1) rP rP kO i))) (.constant (-ω₀ i))))))))))))

theorem addAM_reg (z : Space (DA G)) (hz : z ∈ addAdm G) (q : Fin (naA G)) :
    (addAM G q).RegularAt z := by
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, TerminalExpression.RegularAt, true_and, and_true]
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.RegularAt, true_and, and_true]
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.RegularAt, true_and, and_true]
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.RegularAt, true_and, and_true]
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.RegularAt, true_and, and_true]
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.RegularAt, true_and, and_true]
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.RegularAt, true_and, and_true]
  · simp only [addAM, Fin.append_right, TerminalExpression.RegularAt, true_and, and_true]

theorem addAM_eval (z : Space (DA G)) (q : Fin (naA G)) :
    (addAM G q).eval z =
      admitMargin (rP + 1) rP rP kO G.thr G.amp G.inRad G.pSlack 0 ω₀ q
        (fun j => z (addArgIdx G j)) := by
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · fin_cases i; simp only [addAM, Fin.append_left, TerminalExpression.eval, admitMargin, sub_eq_add_neg]; rfl
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · fin_cases i; simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.eval, admitMargin, sub_eq_add_neg, neg_mul]; rfl
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · fin_cases i; simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.eval, admitMargin, sub_eq_add_neg, neg_mul, sq, one_mul]; rfl
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.eval, admitMargin, sub_eq_add_neg, neg_mul, sq, one_mul]; rfl
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.eval, admitMargin, sub_eq_add_neg, neg_mul, sq, one_mul]; rfl
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.eval, admitMargin, sub_eq_add_neg, neg_mul, sq, one_mul]; rfl
  refine Fin.addCases (fun i => ?_) (fun q => ?_) q
  · fin_cases i; simp only [addAM, Fin.append_left, Fin.append_right, TerminalExpression.eval, admitMargin, sub_eq_add_neg, neg_mul, sq, one_mul, sub_zero, neg_zero, add_zero]; rfl
  · simp only [addAM, Fin.append_right, TerminalExpression.eval, admitMargin, sub_eq_add_neg, neg_mul, sq, one_mul]; rfl

theorem addAM_pos (z : Space (DA G)) (hz : z ∈ addAdm G) (q : Fin (naA G)) :
    0 < (addAM G q).eval z := by
  rw [addAM_eval]
  have hmem : (fun j => z (addArgIdx G j)) ∈ G.K.domain := hz
  rw [G.hdom] at hmem
  exact admitMargin_pos (s := rP + 1) (e := rP) (h := rP) (p := kO) G.thr G.amp G.inRad G.pSlack 0 ω₀
    G.hamp G.hin G.hpS (fun j => z (addArgIdx G j)) hmem q

theorem addAdm_complete (zs : ℕ → Space (DA G)) (b : Space (DA G))
    (hmem : ∀ n, zs n ∈ addAdm G) (hlim : Tendsto zs atTop (𝓝 b))
    (hbounds : ∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (addAM G q).eval (zs n)) :
    b ∈ addAdm G := by
  have hlim_q : Tendsto (fun n => (fun j => zs n (addArgIdx G j))) atTop (𝓝 (fun j => b (addArgIdx G j))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact (continuous_apply (addArgIdx G j)).continuousAt.tendsto.comp hlim
  have hmem_box : ∀ n, (fun j => zs n (addArgIdx G j)) ∈ admitBox (rP + 1) rP rP kO G.thr G.amp G.inRad G.pSlack 0 ω₀ := by
    intro n
    have hn := hmem n
    rw [addAdm, Set.mem_setOf_eq, G.hdom] at hn
    exact hn
  have hbounds_box : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ admitMargin (rP + 1) rP rP kO G.thr G.amp G.inRad G.pSlack 0 ω₀ j
      (fun j' => zs n (addArgIdx G j')) := by
    intro j
    obtain ⟨c, hcpos, hc⟩ := hbounds j
    refine ⟨c, hcpos, fun n => ?_⟩
    have := hc n
    rwa [addAM_eval] at this
  have hb_box := admitMargin_complete (s := rP + 1) (e := rP) (h := rP) (p := kO) G.thr G.amp G.inRad G.pSlack 0 ω₀
    G.hamp G.hin G.hpS (fun n => (fun j => zs n (addArgIdx G j))) (fun j => b (addArgIdx G j)) hmem_box hlim_q hbounds_box
  show (fun j => b (addArgIdx G j)) ∈ G.K.domain
  rw [G.hdom]
  exact hb_box

theorem ψB_reg (z : Space (DA G)) (hz : z ∈ addExtB G) (q : Fin 2) :
    (addψB G q).RegularAt z := by
  have htq : (fun l => (readArgE G (tq G) l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
    dsimp [tq]
    split_ifs
    · exact hz.2
    · exact hz.1
  have htp : (fun l => (readArgE G (tp G) l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
    dsimp [tp]
    split_ifs
    · exact hz.1
    · exact hz.2
  refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun q => q.elim0) q) q
  · exact ⟨trivial, addActE_reg G (tq G) z htq⟩
  · refine ⟨⟨trivial, addActE_reg G (tp G) z htp⟩, ?_⟩
    refine ⟨⟨trivial, addGamE_reg G (tq G) z htq⟩, ?_⟩
    refine ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ?_⟩
    exact ⟨⟨fun l => readArgE_reg G (tp G) z l, htp⟩, ⟨trivial, ⟨fun l => readArgE_reg G (tq G) z l, htq⟩⟩⟩

theorem ψ_reg (z : Space (DA G)) (hz : z ∈ addExt G) (q : Fin (naA G + 1)) :
    (addψE G q).RegularAt z := by
  have htq : (fun l => (readArgE G (tq G) l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
    have h := hz.1
    dsimp [tq]
    split_ifs
    · exact h.2
    · exact h.1
  have htp : (fun l => (readArgE G (tp G) l).eval z) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
    have h := hz.1
    dsimp [tp]
    split_ifs
    · exact h.1
    · exact h.2
  have hratio_reg : (ratioExpr G).RegularAt z := ratioExpr_reg G z hz.2.1 htp
  have hratio_ball : (fun _ : Fin 1 => (ratioExpr G).eval z) ∈ ball (fun _ => (1 : ℝ)) (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    intro _
    simpa [Real.norm_eq_abs] using hz.2.2
  have hact_ne : (G.Rd.actRe (fun l => (readArgE G (tq G) l).eval z)) ≠ 0 := by
    have hmem : (fun l => (readArgE G (tq G) l).eval z) ∈ ball (readCenter ω₀) ρ₁ := by
      rw [Metric.mem_ball] at htq ⊢
      linarith [G.hρ₁]
    have h14 := G.Rd.read_analytic.1 (fun l => (readArgE G (tq G) l).eval z) hmem
    linarith
  refine Fin.addCases (fun q => ?_) (fun _ => ?_) q
  · simp only [addψE, Fin.append_left]
    refine Fin.addCases (fun _ => by simp only [addKargE, Fin.append_left, addSlotQ, TerminalExpression.RegularAt]) (fun q => ?_) q
    refine Fin.addCases (fun _ => by simp only [addKargE, Fin.append_left, Fin.append_right, addSlotOuter, TerminalExpression.RegularAt]) (fun q => ?_) q
    refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
    · simp only [addKargE, Fin.append_left, Fin.append_right, addSlotDelta]
      exact ⟨⟨fun l => readArgE_reg G (tq G) z l, htq⟩, ⟨⟨fun l => readArgE_reg G (tq G) z l, htq⟩, hact_ne⟩⟩
    refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
    · refine Fin.lastCases ?_ (fun jj => ?_) jj
      · simp only [addKargE, Fin.append_left, Fin.append_right, addSlowE, Fin.lastCases_last, addSlotDelta]
        exact ⟨⟨fun l => readArgE_reg G (tq G) z l, htq⟩, ⟨⟨fun l => readArgE_reg G (tq G) z l, htq⟩, hact_ne⟩⟩
      · simp only [addKargE, Fin.append_left, Fin.append_right, addSlowE, Fin.lastCases_castSucc]
        split_ifs with hstate hclock
        · exact ⟨trivial, ⟨trivial, ⟨fun l => readArgE_reg G (tq G) z l, htq⟩⟩⟩
        · exact ⟨⟨trivial, ⟨trivial, ⟨fun l => readArgE_reg G (tp G) z l, htp⟩⟩⟩,
            ⟨fun _ => hratio_reg, hratio_ball⟩⟩
        · trivial
    refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
    · simp only [addKargE, Fin.append_left, Fin.append_right, addLeftE]
      split_ifs
      · exact ⟨⟨trivial, ⟨trivial, ⟨fun l => readArgE_reg G (tq G) z l, htq⟩⟩⟩, trivial⟩
      · exact ⟨⟨trivial, ⟨trivial, ⟨fun l => readArgE_reg G (tq G) z l, htq⟩⟩⟩, trivial⟩
      · trivial
    refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
    · simp only [addKargE, Fin.append_left, Fin.append_right, addRightE]
      split_ifs
      · exact ⟨⟨⟨trivial, ⟨trivial, ⟨fun l => readArgE_reg G (tp G) z l, htp⟩⟩⟩, trivial⟩,
          ⟨fun _ => hratio_reg, hratio_ball⟩⟩
      · exact ⟨⟨⟨trivial, ⟨trivial, ⟨fun l => readArgE_reg G (tp G) z l, htp⟩⟩⟩, trivial⟩,
          ⟨fun _ => hratio_reg, hratio_ball⟩⟩
      · trivial
    refine Fin.addCases (fun _ => ?_) (fun _ => by simp only [addKargE, Fin.append_right, addOc, addP, TerminalExpression.RegularAt]) q
    · simp only [addKargE, Fin.append_left, Fin.append_right, addInputE]
      split_ifs <;> [exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩; trivial]
  · simp only [addψE, Fin.append_right, addOutE]
    split_ifs <;> [trivial; exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩]

theorem addKargE_w_inv (q : Fin (naA G))
    (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j)) (lg : Space 4)
    (v : Space 2) (w w' : Space (naA G + 1)) :
    (addKargE G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) =
      (addKargE G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w') := by
  refine Fin.addCases (fun _ => by simp [addKargE, Fin.append_left, addSlotQ, TerminalExpression.eval, tgPt_b]) (fun q => ?_) q
  refine Fin.addCases (fun _ => by simp [addKargE, Fin.append_left, Fin.append_right, addSlotOuter, TerminalExpression.eval, tgPt_b]) (fun q => ?_) q
  refine Fin.addCases (fun _ => by simp only [addKargE, Fin.append_left, Fin.append_right, addSlotDelta, TerminalExpression.eval]; rw [readArgE_eval, readArgE_eval]) (fun q => ?_) q
  refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
  · refine Fin.lastCases ?_ (fun jj => ?_) jj
    · simp only [addKargE, Fin.append_left, Fin.append_right, addSlowE, Fin.lastCases_last, addSlotDelta, TerminalExpression.eval]
      rw [readArgE_eval, readArgE_eval]
    · simp only [addKargE, Fin.append_left, Fin.append_right, addSlowE, Fin.lastCases_castSucc]
      split_ifs
      · simp only [addSlotE, TerminalExpression.eval, tgPt_p, tgPt_tie, supp2_sum, zero_add]
        rw [readArgE_eval, readArgE_eval]
      · simp only [TerminalExpression.eval, addSlotE, pw, tgPt_p, tgPt_tie, supp2_sum, zero_add]
        rw [readArgE_eval, readArgE_eval, ratioExpr_eval, ratioExpr_eval]
      · rfl
  refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
  · simp only [addKargE, Fin.append_left, Fin.append_right, addLeftE]
    split_ifs
    · simp only [TerminalExpression.eval, addSlotE, tgPt_p, tgPt_tie, tgPt_b, supp2_sum, zero_add]
      rw [readArgE_eval, readArgE_eval]
    · simp only [TerminalExpression.eval, addSlotE, tgPt_p, tgPt_tie, tgPt_b, supp2_sum, zero_add]
      rw [readArgE_eval, readArgE_eval]
    · rfl
  refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
  · simp only [addKargE, Fin.append_left, Fin.append_right, addRightE]
    split_ifs
    · simp only [TerminalExpression.eval, addSlotE, pw, tgPt_p, tgPt_tie, tgPt_b, supp2_sum, zero_add]
      rw [readArgE_eval, readArgE_eval, ratioExpr_eval, ratioExpr_eval]
    · simp only [TerminalExpression.eval, addSlotE, pw, tgPt_p, tgPt_tie, tgPt_b, supp2_sum, zero_add]
      rw [readArgE_eval, readArgE_eval, ratioExpr_eval, ratioExpr_eval]
    · rfl
  refine Fin.addCases (fun _ => ?_) (fun _ => by simp [addKargE, Fin.append_right, addOc, addP, TerminalExpression.eval, tgPt_p]) q
  · simp only [addKargE, Fin.append_left, Fin.append_right, addInputE]
    split_ifs
    · simp only [TerminalExpression.eval, tgPt_tie, tgPt_b]
    · rfl

theorem ψ_inv (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j)) (lg : Space 4)
    (v : Space 2) (w : Space (naA G + 1)) (w' : Space (naA G + 1)) (q : Fin (naA G + 1)) :
    (addψE G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) =
      (addψE G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w') := by
  refine Fin.addCases (fun q => ?_) (fun _ => ?_) q
  · simp only [addψE, Fin.append_left]; exact addKargE_w_inv G q xp e bi bj lg v w w'
  · simp only [addψE, Fin.append_right, addOutE]
    split_ifs with hrev
    · rfl
    · simp only [TerminalExpression.eval, tgPt_tie, tgPt_b]

theorem ψB_inv (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j)) (lg : Space 4)
    (v : Space 2) (w : Space (naA G + 1)) (v' : Space 2) (w' : Space (naA G + 1)) (q : Fin 2) :
    (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) =
      (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v' w') := by
  have h1 := congrFun (addψB_eval G xp e bi bj lg v w) q
  have h2 := congrFun (addψB_eval G xp e bi bj lg v' w') q
  rw [h1, h2]

theorem ExtB_inv (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j)) (lg : Space 4)
    (v : Space 2) (w : Space (naA G + 1)) (v' : Space 2) (w' : Space (naA G + 1)) :
    tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w ∈ addExtB G →
    tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v' w' ∈ addExtB G := by
  intro h
  have heq : ∀ t, (fun l => (readArgE G t l).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v' w')) =
      (fun l => (readArgE G t l).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w)) := by
    intro t; rw [readArgE_eval, readArgE_eval]
  show (fun l => (readArgE G 0 l).eval _) ∈ ball (readCenter ω₀) (ρ₁ / 2) ∧
       (fun l => (readArgE G 2 l).eval _) ∈ ball (readCenter ω₀) (ρ₁ / 2)
  rw [heq 0, heq 2]
  exact h

theorem Ext_inv (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (bi : Space (G.L0.aux G.i)) (bj : Space (G.L0.aux G.j)) (lg : Space 4)
    (v : Space 2) (w : Space (naA G + 1)) (w' : Space (naA G + 1)) :
    tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w ∈ addExt G →
    tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w' ∈ addExt G := by
  intro h
  have heqExtB : tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w' ∈ addExtB G :=
    ExtB_inv G xp e bi bj lg v w v w' h.1
  have heqBc : (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w') (addBc G) =
      (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) (addBc G) := by
    simp [addBc, addP, tgPt_p]
  have heqRatio : (ratioExpr G).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w') =
      (ratioExpr G).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e bi bj lg v w) := by
    rw [ratioExpr_eval, ratioExpr_eval]
  refine ⟨heqExtB, ?_, ?_⟩
  · rw [heqBc]; exact h.2.1
  · rw [heqRatio]; exact h.2.2

theorem base_charts (x : Space (lpDim G.L0 rP kO + 4))
    (hx : x ∈ (G.Rd.addPresentation G.L0 G.i G.j G.hρ₁ G.hρ₃ G.κ G.hD G.rev G.Cw G.K).arguments.base) :
    tgChL G.L0 (lpι G.L0 rP kO) x ∈ (G.L0.chart G.i).graph.base ∧
    tgChR G.L0 (lpι G.L0 rP kO) x ∈ (G.L0.chart G.j).graph.base ∧
    ∀ t, tgTie G.L0 G.i G.j (logTie G.L0 G.i G.j) t
      (Fin.append x (Fin.append (tgBI G.L0 G.i (lpι G.L0 rP kO) x)
        (tgBJ G.L0 G.j (lpι G.L0 rP kO) x))) ∈ stageRange ((logTie G.L0 G.i G.j).kind t) := by
  have hbase : x ∈ G.Rd.addBase G.L0 G.i G.j G.κ G.D G.rev G.Cw G.K.domain := hx
  have hpre : x ∈ G.Rd.addPre G.L0 G.i G.j G.κ G.D G.rev G.Cw := hbase.1
  have hpre0 : x ∈ addPre0 G.L0 G.i G.j ω₀ ρ₁ G.κ := hpre.1
  have hpos : x ∈ LongLetterData.posSet G.L0 (r := rP) (k := kO) G.i G.j := hpre0.1
  refine ⟨hpos.1.1, hpos.1.2, fun t => ?_⟩
  have hp := hpos.2
  fin_cases t
  · simpa [logTie, stageRange, tgTie_val, rdClockL, tgBI] using hp.1
  · simpa [logTie, stageRange, tgTie_val, rdStateL, tgBI] using hp.2.1
  · simpa [logTie, stageRange, tgTie_val, rdClockR, tgBJ] using hp.2.2.1
  · simpa [logTie, stageRange, tgTie_val, rdStateR, tgBJ] using hp.2.2.2

theorem act_ext (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (hx : Fin.append xp e ∈ (G.Rd.addPresentation G.L0 G.i G.j G.hρ₁ G.hρ₃ G.κ G.hD G.rev G.Cw G.K).arguments.base) :
    tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e))
      (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
      (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
        (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
        (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0)) 0 ∈ addExt G := by
  have hbase : Fin.append xp e ∈ G.Rd.addBase G.L0 G.i G.j G.κ G.D G.rev G.Cw G.K.domain := hx
  have hpre : Fin.append xp e ∈ G.Rd.addPre G.L0 G.i G.j G.κ G.D G.rev G.Cw := hbase.1
  have hpre0 : Fin.append xp e ∈ addPre0 G.L0 G.i G.j ω₀ ρ₁ G.κ := hpre.1
  set PT := tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e))
    (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
    (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
    (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
      (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0)) 0
  have h0 : (fun l => (readArgE G 0 l).eval PT) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
    rw [readArgE_eval]
    simp only [logTie_lgv]
    exact hpre0.2.1
  have h2 : (fun l => (readArgE G 2 l).eval PT) ∈ ball (readCenter ω₀) (ρ₁ / 2) := by
    rw [readArgE_eval]
    simp only [logTie_lgv]
    exact hpre0.2.2.1
  have hB : 0 < G.κ * PT (addBc G) := by
    simp only [PT, addBc, addP, tgPt_p]
    have := hpre0.2.2.2
    simpa [rdB, Fin.append_left] using this
  have hratio : |(ratioExpr G).eval PT - 1| < 1 / 2 := by
    rw [ratioExpr_eval]
    have hψ := congrFun (addψB_eval G xp e (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e))
      (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hψ
    rw [hψ]
    have htp : tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e) (tp G) =
        lgOut G.L0 G.i G.j G.rev (Fin.append xp e) := by
      dsimp [tp, lgOut, LongLetterData.lgL, LongLetterData.lgR]
      split_ifs <;> simp [logTie_lgv]
    have htq : tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e) (tq G) =
        lgIn G.L0 G.i G.j G.rev (Fin.append xp e) := by
      dsimp [tq, lgIn, LongLetterData.lgL, LongLetterData.lgR]
      split_ifs <;> simp [logTie_lgv]
    rw [htp, htq]
    have hratio0 := hpre.2.2.2.2
    simpa [ratioE, div_eq_mul_inv, mul_assoc, rdB, Fin.append_left] using hratio0
  exact ⟨⟨h0, h2⟩, hB, hratio⟩

theorem addAct_out (xp : Space (lpDim G.L0 rP kO)) (e : Space 4) :
    (addOutE G).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
      (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
      (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
        (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
        (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0)) 0) =
      G.Rd.addOutput G.L0 G.i G.j G.κ G.D G.rev (Fin.append xp e) := by
  have hψ := addψB_eval G xp e (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e))
    (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
    (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0
  have hψ0 := congrFun hψ 0
  have hψ1 := congrFun hψ 1
  simp only [Matrix.cons_val_zero] at hψ0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hψ1
  have htp : tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e) (tp G) =
      lgOut G.L0 G.i G.j G.rev (Fin.append xp e) := by
    dsimp [tp, lgOut, LongLetterData.lgL, LongLetterData.lgR]
    split_ifs <;> simp [logTie_lgv]
  have htq : tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e) (tq G) =
      lgIn G.L0 G.i G.j G.rev (Fin.append xp e) := by
    dsimp [tq, lgIn, LongLetterData.lgL, LongLetterData.lgR]
    split_ifs <;> simp [logTie_lgv]
  simp only [addOutE, AnnularResidual.addOutput, AnnularResidual.outputE]
  split_ifs with hrev
  · change 0 = 0; rfl
  · simp only [TerminalExpression.eval, tgPt_tie, tgPt_b, dQE]
    rw [hψ0, hψ1, htq, htp]
    simp only [logTie_lgv, LongLetterData.lvL, LongLetterData.lvR, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.append_left, rdB]
    ring

lemma additiveLayout_symm_eq (v : AdditiveBArguments (rP + 1) rP rP kO) :
    (additiveLayout (rP + 1) rP rP kO).symm v =
    Fin.append (fun _ : Fin 1 => v.1)
      (Fin.append (fun _ : Fin 1 => v.2.1)
        (Fin.append (fun _ : Fin 1 => v.2.2.1)
          (Fin.append v.2.2.2.1
            (Fin.append v.2.2.2.2.1
              (Fin.append v.2.2.2.2.2.1
                (Fin.append (fun _ : Fin 1 => v.2.2.2.2.2.2.1) v.2.2.2.2.2.2.2)))))) := rfl

theorem addAct_kargs (xp : Space (lpDim G.L0 rP kO)) (e : Space 4) :
    (fun q => (addKargE G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
      (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
      (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
        (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
        (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0)) 0)) =
      G.Rd.addKargs G.L0 G.i G.j G.κ G.D G.rev (Fin.append xp e) := by
  have hψ := addψB_eval G xp e (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e))
    (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
    (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0
  have hψ0 := congrFun hψ 0
  have hψ1 := congrFun hψ 1
  simp only [Matrix.cons_val_zero] at hψ0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hψ1
  have htp : tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e) (tp G) =
      lgOut G.L0 G.i G.j G.rev (Fin.append xp e) := by
    dsimp [tp, lgOut, LongLetterData.lgL, LongLetterData.lgR]
    split_ifs <;> simp [logTie_lgv]
  have htq : tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e) (tq G) =
      lgIn G.L0 G.i G.j G.rev (Fin.append xp e) := by
    dsimp [tq, lgIn, LongLetterData.lgL, LongLetterData.lgR]
    split_ifs <;> simp [logTie_lgv]
  dsimp only [AnnularResidual.addKargs, AnnularResidual.kargsE, additiveLayout_symm_eq]
  funext q
  refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
  · simp only [addKargE, Fin.append_left, addSlotQ, TerminalExpression.eval, tgPt_b]
    rw [hψ0, htq]
    simp only [rdB, Fin.append_left]
  refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
  · simp only [addKargE, Fin.append_left, Fin.append_right, addSlotOuter, TerminalExpression.eval, tgPt_b]
    rw [hψ1, htq, htp]
    simp only [rdB, Fin.append_left]
  refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
  · simp only [addKargE, Fin.append_left, Fin.append_right, addSlotDelta, TerminalExpression.eval, deltaE, opRestRe, opActRe, div_eq_mul_inv, readArgE_eval]
    rw [htq]
  refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
  · refine Fin.lastCases ?_ (fun jj => ?_) jj
    · simp only [addKargE, Fin.append_left, Fin.append_right, addSlowE, Fin.lastCases_last, slowE, Fin.snoc_last,
        addSlotDelta, TerminalExpression.eval, deltaE, opRestRe, opActRe, div_eq_mul_inv, readArgE_eval]
      rw [htq]
    · simp only [addKargE, Fin.append_left, Fin.append_right, addSlowE, Fin.lastCases_castSucc, slowE, Fin.snoc_castSucc]
      split_ifs with hs hc
      · simp only [addSlotE, TerminalExpression.eval, addCc, addP, tgPt_p, tgPt_tie, supp2_sum, zero_add, slotE, opShPowRe, rdC]
        rw [readArgE_eval, htq]
        simp only [logTie_lgv, LongLetterData.lvL, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.append_left]
        ring
      · simp only [TerminalExpression.eval, addSlotE, pw, addCc, addP, tgPt_p, tgPt_tie, supp2_sum, zero_add, slotE, opShPowRe, rdC, opPow, powE]
        rw [readArgE_eval, ratioExpr_eval, hψ1, htp, htq]
        simp only [logTie_lgv, LongLetterData.lgL, LongLetterData.lgR, LongLetterData.lvL, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.append_left]
        congr 1
        · ring
        · congr 1
          simp only [ratioE, div_eq_mul_inv, mul_inv_rev, inv_inv, rdB, Fin.append_left]; ring
      · change 0 = 0; rfl
  refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
  · simp only [addKargE, Fin.append_left, Fin.append_right, addLeftE, leftE]
    split_ifs with hl
    · simp only [TerminalExpression.eval, addSlotE, addCc, addP, tgPt_p, tgPt_tie, tgPt_b, supp2_sum, zero_add, slotE, opShPowRe, rdC]
      rw [readArgE_eval, hψ0, hψ1, htq, htp]
      congr 1
      · simp only [logTie_lgv, LongLetterData.lgL, LongLetterData.lgR, LongLetterData.lvL, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.append_left]
        ring
      · congr 1
        simp only [dQE, rdB, Fin.append_left]
        ring
    · simp only [TerminalExpression.eval, addSlotE, addCc, addP, tgPt_p, tgPt_tie, tgPt_b, supp2_sum, zero_add, slotE, opShPowRe, rdC]
      rw [readArgE_eval, hψ0, hψ1, htq, htp]
      congr 1
      · simp only [logTie_lgv, LongLetterData.lgL, LongLetterData.lgR, LongLetterData.lvL, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.append_left]
        ring
      · congr 1
        simp only [dQE, rdB, Fin.append_left]
        ring
    · change 0 = 0; rfl
  refine Fin.addCases (fun jj => ?_) (fun q => ?_) q
  · simp only [addKargE, Fin.append_left, Fin.append_right, addRightE, rightE]
    split_ifs with hr
    · simp only [TerminalExpression.eval, addSlotE, pw, addCc, addP, tgPt_p, tgPt_tie, tgPt_b, supp2_sum, zero_add, slotE, opShPowRe, rdC, opPow, powE]
      rw [readArgE_eval, ratioExpr_eval, hψ0, hψ1, htq, htp]
      congr 1
      · congr 1
        · simp only [logTie_lgv, LongLetterData.lgL, LongLetterData.lgR, LongLetterData.lvL, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.append_left]
          ring
        · congr 1
          simp only [dQE, rdB, Fin.append_left]
          ring
      · congr 1
        simp only [ratioE, div_eq_mul_inv, mul_inv_rev, inv_inv, rdB, Fin.append_left]; ring
    · simp only [TerminalExpression.eval, addSlotE, pw, addCc, addP, tgPt_p, tgPt_tie, tgPt_b, supp2_sum, zero_add, slotE, opShPowRe, rdC, opPow, powE]
      rw [readArgE_eval, ratioExpr_eval, hψ0, hψ1, htq, htp]
      congr 1
      · congr 1
        · simp only [logTie_lgv, LongLetterData.lgL, LongLetterData.lgR, LongLetterData.lvL, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.append_left]
          ring
        · congr 1
          simp only [dQE, rdB, Fin.append_left]
          ring
      · congr 1
        simp only [ratioE, div_eq_mul_inv, mul_inv_rev, inv_inv, rdB, Fin.append_left]; ring
    · change 0 = 0; rfl
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) q
  · simp only [addKargE, Fin.append_left, Fin.append_right, addInputE, inputE]
    split_ifs with hrev
    · simp only [TerminalExpression.eval, tgPt_tie, tgPt_b, dQE]
      rw [hψ0, hψ1, htq, htp]
      simp only [logTie_lgv, LongLetterData.lvL, LongLetterData.lvR, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.append_left, rdB]
      ring
    · change 0 = 0; rfl
  · simp only [addKargE, Fin.append_right, addOc, addP, TerminalExpression.eval, tgPt_p, rdO, Fin.append_left]

theorem act_adm (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (hx : Fin.append xp e ∈ (G.Rd.addPresentation G.L0 G.i G.j G.hρ₁ G.hρ₃ G.κ G.hD G.rev G.Cw G.K).arguments.base) :
    tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e))
      (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
      (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
        (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
        (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0))
      (fun q => (addψE G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
        (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
        (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
        (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
          (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
          (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0)) 0)) ∈ addAdm G := by
  have hbase : Fin.append xp e ∈ G.Rd.addBase G.L0 G.i G.j G.κ G.D G.rev G.Cw G.K.domain := hx
  simp only [addAdm, Set.mem_ofPred_eq, addArgIdx, tgPt_s2]
  have heq : (fun q : Fin (naA G) => (addψE G (Fin.castAdd 1 q)).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
      (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
      (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
        (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
        (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0)) 0)) =
      G.Rd.addKargs G.L0 G.i G.j G.κ G.D G.rev (Fin.append xp e) := by
    funext q
    simp only [addψE, Fin.append_left]
    exact congrFun (addAct_kargs G xp e) q
  rw [heq]
  exact hbase.2

theorem arg_id (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (_hx : Fin.append xp e ∈ (G.Rd.addPresentation G.L0 G.i G.j G.hρ₁ G.hρ₃ G.κ G.hD G.rev G.Cw G.K).arguments.base)
    (q : Fin (naA G)) :
    (addψE G (Fin.castAdd 1 q)).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
      (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
      (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
        (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
        (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0)) 0) =
      (G.Rd.addPresentation G.L0 G.i G.j G.hρ₁ G.hρ₃ G.κ G.hD G.rev G.Cw G.K).arguments.branch (Fin.append xp e) q := by
  simp only [addψE, Fin.append_left]
  exact congrFun (addAct_kargs G xp e) q

theorem out_id (xp : Space (lpDim G.L0 rP kO)) (e : Space 4)
    (_hx : Fin.append xp e ∈ (G.Rd.addPresentation G.L0 G.i G.j G.hρ₁ G.hρ₃ G.κ G.hD G.rev G.Cw G.K).arguments.base) :
    (addψE G (Fin.natAdd (naA G) 0)).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
      (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
      (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e))
      (fun q => (addψB G q).eval (tgPt G.L0 G.i G.j (lpDim G.L0 rP kO) 2 (naA G) xp e
        (tgBI G.L0 G.i (lpι G.L0 rP kO) (Fin.append xp e)) (tgBJ G.L0 G.j (lpι G.L0 rP kO) (Fin.append xp e))
        (tgLgv G.L0 G.i G.j (logTie G.L0 G.i G.j) (lpι G.L0 rP kO) (Fin.append xp e)) 0 0)) 0) =
      (G.Rd.addPresentation G.L0 G.i G.j G.hρ₁ G.hρ₃ G.κ G.hD G.rev G.Cw G.K).outputCoordinate (Fin.append xp e) := by
  simp only [addψE, Fin.append_right]
  exact addAct_out G xp e

/-- The TGInput structure for a residual additive letter. -/
def addInput : TGInput G.L0 G.i G.j (logTie G.L0 G.i G.j) 2 (naA G) (lpι G.L0 rP kO)
    (G.Rd.addPresentation G.L0 G.i G.j G.hρ₁ G.hρ₃ G.κ G.hD G.rev G.Cw G.K) where
  cc := 1
  Qc := addQ G
  ExtB := addExtB G
  ExtB_open := addExtB_open G
  Ext := addExt G
  Ext_open := addExt_open G
  Ext_sub := addExt_sub G
  ψB := addψB G
  ψE := addψE G
  ψB_reg := ψB_reg G
  ψ_reg := ψ_reg G
  ψB_inv := ψB_inv G
  ψ_inv := ψ_inv G
  ExtB_inv := ExtB_inv G
  Ext_inv := Ext_inv G
  Adm := addAdm G
  Adm_open := addAdm_open G
  T0 := addT0 G
  T0_reg := T0_reg G
  T0_eval := T0_eval G
  kernel_adm := kernel_adm G
  mCount := Fintype.card (AddMI rP kO)
  m := fun q => addM G ((Fintype.equivFin (AddMI rP kO)).symm q)
  m_reg := fun z hz q => addM_reg G z hz _
  m_pos := fun z hz q => addM_pos G z hz _
  complete := fun zs b hmem hlim hm => by
    apply addExt_complete G zs b hmem hlim
    intro ι
    obtain ⟨c, hcpos, hc⟩ := hm (Fintype.equivFin (AddMI rP kO) ι)
    exact ⟨c, hcpos, fun n => by simpa using hc n⟩
  aCount := naA G
  am := addAM G
  am_reg := addAM_reg G
  am_pos := addAM_pos G
  am_complete := addAdm_complete G
  base_charts := base_charts G
  act_ext := act_ext G
  act_adm := act_adm G
  arg_id := arg_id G
  out_id := out_id G

end AddData

/-- Every residual additive letter with an admitted primitive whose domain is the
admitted box has a finite expression system. -/
theorem AnnularResidual.exists_addSystem (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (hρ₁ : 0 < ρ₁)
    (hρ₃ : 0 < ρ₃) (κ : ℝ) {D : ℕ} (hD : 0 < D) (rev : Bool) (Cw : ℝ)
    (K : Rd.AddK hρ₁ hρ₃ κ (D := D))
    (cert : AdditiveBCertificate K (residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant κ D))
    (lib : RetestablePrimitiveLibrary (.additiveB _ cert)) (room : UniformKernelStateRoom K)
    (working : (PrimitiveCertificate.additiveB _ cert).WorkingRoom)
    {thr amp inRad pSlack : ℝ} (hamp : 0 < amp) (hin : 0 < inRad) (hpS : 0 < pSlack)
    (hdom : K.domain = admitBox (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount thr amp inRad pSlack 0 ω₀) :
    Nonempty (TerminalLetterSystem (Rd.addPresentation L0 i j hρ₁ hρ₃ κ hD rev Cw K)) := by
  let G : AddData N ω₀ ρ₁ ρ₃ M C :=
    { L0 := L0, i := i, j := j, Rd := Rd, hρ₁ := hρ₁, hρ₃ := hρ₃, κ := κ, D := D, hD := hD,
      rev := rev, Cw := Cw, K := K, cert := cert, lib := lib, room := room, working := working,
      thr := thr, amp := amp, inRad := inRad, pSlack := pSlack, hamp := hamp, hin := hin,
      hpS := hpS, hdom := hdom }
  exact ⟨tgSystem G.L0 G.i G.j (logTie G.L0 G.i G.j) 2 (AddData.naA G) (lpι G.L0 N.profiles.count N.factor.ordinaryCount) (AddData.addInput G)⟩

end Hilbert16.PowerAnnuli
