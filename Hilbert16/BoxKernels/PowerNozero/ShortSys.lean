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
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Short power-clock letters of nozero boxes: letter systems

The system of a short letter has the four plain slot ties, no auxiliary tie,
the zero kernel and one output tie: the right state minus one bounded
analytic operation of explicit expressions in the slot ties and the field
block. The admitted set is cut out by the positivity of both clocks and the
ball margins of the operation.
Source: 10-terminal.tex:179-194; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable {r k : ℕ} (lam : ℚ) (ρ : Fin r → ℚ)

local notation "DS" => tgDim L0 i j (lpDim L0 r k) 0 0

/-- No primitive calls. -/
def shQ : Fin 0 → PrimitiveCall DS := fun q => q.elim0

local notation "Q" => shQ L0 i j (r := r) (k := k)

abbrev shT (t : Fin 4) : Fin DS := tgTieI L0 i j (lpDim L0 r k) 0 0 t
abbrev shP (s : Fin (lpDim L0 r k)) : Fin DS := tgP L0 i j (lpDim L0 r k) 0 0 s

/-- The explicit expressions of the packed short arguments. -/
def shArgE : Fin (1 + 1 + r + k + 1) → TerminalExpression Q :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => .add
      (.mul (.coordinate (shP L0 i j (lpIdxB L0 r k))) (.rationalPower (shT L0 i j 2) lam))
      (.mul (.constant (-1))
        (.mul (.coordinate (shP L0 i j (lpIdxB L0 r k))) (.rationalPower (shT L0 i j 0) lam))))
    (fun _ : Fin 1 => .mul (.rationalPower (shT L0 i j 2) lam)
      (.rationalPower (shT L0 i j 0) (-lam))))
    (fun jj => .mul (.coordinate (shP L0 i j (lpIdxC L0 r k jj)))
      (.rationalPower (shT L0 i j 0) (ρ jj))))
    (fun l => .coordinate (shP L0 i j (lpIdxO L0 r k l))))
    (fun _ : Fin 1 => .coordinate (shT L0 i j 1))

theorem shArgE_eval (z : Space DS) :
    (fun l => (shArgE L0 i j lam ρ l).eval z) =
      shortArgsRaw lam ρ (z (shP L0 i j (lpIdxB L0 r k))) (fun jj => z (shP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (shP L0 i j (lpIdxO L0 r k l))) (z (shT L0 i j 0)) (z (shT L0 i j 1))
        (z (shT L0 i j 2)) := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [shArgE, shortArgsRaw, clockPar, Fin.append_left, TerminalExpression.eval]
          ring
        · simp only [shArgE, shortArgsRaw, clockPar, Fin.append_left, Fin.append_right,
            TerminalExpression.eval]
      · simp only [shArgE, shortArgsRaw, clockPar, Fin.append_left, Fin.append_right,
          TerminalExpression.eval]
    · simp only [shArgE, shortArgsRaw, clockPar, Fin.append_left, Fin.append_right,
        TerminalExpression.eval]
  · simp only [shArgE, shortArgsRaw, Fin.append_right, TerminalExpression.eval]

theorem shArgE_reg {z : Space DS} (h0 : 0 < z (shT L0 i j 0)) (h2 : 0 < z (shT L0 i j 2))
    (l : Fin (1 + 1 + r + k + 1)) : (shArgE L0 i j lam ρ l).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun jj => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [shArgE, Fin.append_left]
          exact ⟨⟨trivial, h2⟩, ⟨trivial, ⟨trivial, h0⟩⟩⟩
        · simp only [shArgE, Fin.append_left, Fin.append_right]
          exact ⟨h2, h0⟩
      · simp only [shArgE, Fin.append_left, Fin.append_right]
        exact ⟨trivial, h0⟩
    · simp only [shArgE, Fin.append_left, Fin.append_right]
      trivial
  · simp only [shArgE, Fin.append_right]
    trivial

variable (op : BoundedAnalyticOperation (1 + 1 + r + k + 1))

/-- The output tie: right state minus the operation. -/
def shOut : TerminalExpression Q :=
  .add (.coordinate (shT L0 i j 3)) (.mul (.constant (-1)) (.analytic _ op (shArgE L0 i j lam ρ)))

theorem shOut_eval (z : Space DS) :
    (shOut L0 i j lam ρ op).eval z = z (shT L0 i j 3) - op.value
      (shortArgsRaw lam ρ (z (shP L0 i j (lpIdxB L0 r k))) (fun jj => z (shP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (shP L0 i j (lpIdxO L0 r k l))) (z (shT L0 i j 0)) (z (shT L0 i j 1))
        (z (shT L0 i j 2))) := by
  simp only [shOut, TerminalExpression.eval]
  rw [shArgE_eval]
  ring

/-- The admitted set of a short system. -/
def shExt : Set (Space DS) :=
  {z | 0 < z (shT L0 i j 0) ∧ 0 < z (shT L0 i j 2) ∧
    (fun l => (shArgE L0 i j lam ρ l).eval z) ∈ ball op.center op.radius}

theorem shArgE_contOn : ContinuousOn (fun z : Space DS => fun l => (shArgE L0 i j lam ρ l).eval z)
    {z | 0 < z (shT L0 i j 0) ∧ 0 < z (shT L0 i j 2)} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro l
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (shArgE_reg L0 i j lam ρ hz.1 hz.2 l)).continuousAt

theorem shExt_open : IsOpen (shExt L0 i j lam ρ op) := by
  have hA : IsOpen {z : Space DS | 0 < z (shT L0 i j 0) ∧ 0 < z (shT L0 i j 2)} :=
    (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt continuous_const (continuous_apply _))
  have h := (shArgE_contOn L0 i j lam ρ).isOpen_inter_preimage hA
    (isOpen_ball (x := op.center) (ε := op.radius))
  convert h using 1
  ext z
  simp only [shExt, mem_inter_iff, mem_setOf_eq, mem_preimage]
  tauto

/-- Margin index: the two clocks and the ball margins. -/
abbrev ShMI (r k : ℕ) := Bool ⊕ (Fin (1 + 1 + r + k + 1) × Bool)

def shM : ShMI r k → TerminalExpression Q
  | .inl true => .coordinate (shT L0 i j 0)
  | .inl false => .coordinate (shT L0 i j 2)
  | .inr ι => ballM (shArgE L0 i j lam ρ) op.center op.radius ι

theorem shM_pos {z : Space DS} (hz : z ∈ shExt L0 i j lam ρ op) (ι : ShMI r k) :
    0 < (shM L0 i j lam ρ op ι).eval z := by
  rcases ι with b | ι
  · cases b
    · exact hz.2.1
    · exact hz.1
  · exact (ballM_iff _ _ op.radius_positive z).mpr hz.2.2 ι

theorem shM_reg {z : Space DS} (hz : z ∈ shExt L0 i j lam ρ op) (ι : ShMI r k) :
    (shM L0 i j lam ρ op ι).RegularAt z := by
  rcases ι with b | ι
  · cases b <;> trivial
  · exact ballM_reg _ _ _ z (shArgE_reg L0 i j lam ρ hz.1 hz.2.1) ι

theorem shExt_complete (zs : ℕ → Space DS) (b : Space DS)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (shM L0 i j lam ρ op ι).eval (zs n)) :
    b ∈ shExt L0 i j lam ρ op := by
  have hcoord : ∀ t : Fin DS, ContinuousAt (fun z : Space DS => z t) b :=
    fun t => (continuous_apply t).continuousAt
  have h0 : 0 < b (shT L0 i j 0) := pos_of_limit (hcoord _) hlim (hm (.inl true))
  have h2 : 0 < b (shT L0 i j 2) := pos_of_limit (hcoord _) hlim (hm (.inl false))
  refine ⟨h0, h2, ?_⟩
  refine (ballM_iff _ _ op.radius_positive b).mp fun ι => ?_
  exact pos_of_limit (ballM_contAt _ _ _ b (shArgE_reg L0 i j lam ρ h0 h2) ι) hlim (hm (.inr ι))

theorem shPt_tie (xp : Space (lpDim L0 r k)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space 0) (w : Space (0 + 1)) (t : Fin 4) :
    tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w (shT L0 i j t) = lg t :=
  tgPt_tie L0 i j _ 0 0 xp e bi bj lg v w t

theorem shPt_p (xp : Space (lpDim L0 r k)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space 0) (w : Space (0 + 1)) (s : Fin (lpDim L0 r k)) :
    tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w (shP L0 i j s) = xp s :=
  tgPt_p L0 i j _ 0 0 xp e bi bj lg v w s

theorem shExt_inv (xp : Space (lpDim L0 r k)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space 0) (w w' : Space (0 + 1))
    (h : tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w ∈ shExt L0 i j lam ρ op) :
    tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w' ∈ shExt L0 i j lam ρ op := by
  simp only [shExt, mem_setOf_eq, shArgE_eval, shPt_tie, shPt_p] at h ⊢
  exact h

variable (C : ClockFlowData r k)

/-- The point of a letter base point with its chart and tie values. -/
abbrev shAct (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    Space DS :=
  tgPt L0 i j (lpDim L0 r k) 0 0 xp e (tgBI L0 i (lpι L0 r k) (Fin.append xp e))
    (tgBJ L0 j (lpι L0 r k) (Fin.append xp e))
    (tgLgv L0 i j (boxTie L0 i j false) (lpι L0 r k) (Fin.append xp e)) v w

theorem shAct_lg (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    shAct L0 i j xp e v w (shT L0 i j 0) = rdClockL L0 r k i (Fin.append xp e) ∧
    shAct L0 i j xp e v w (shT L0 i j 1) = rdStateL L0 r k i (Fin.append xp e) ∧
    shAct L0 i j xp e v w (shT L0 i j 2) = rdClockR L0 r k j (Fin.append xp e) ∧
    shAct L0 i j xp e v w (shT L0 i j 3) = rdStateR L0 r k j (Fin.append xp e) := by
  simp only [shAct, shPt_tie, boxTie_lgv]
  simp [stageInv]

theorem shAct_p (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    shAct L0 i j xp e v w (shP L0 i j (lpIdxB L0 r k)) = rdB L0 r k (Fin.append xp e) ∧
    (fun jj => shAct L0 i j xp e v w (shP L0 i j (lpIdxC L0 r k jj))) =
      rdC L0 r k (Fin.append xp e) ∧
    (fun l => shAct L0 i j xp e v w (shP L0 i j (lpIdxO L0 r k l))) =
      rdO L0 r k (Fin.append xp e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [shAct, shPt_p, rdB]
  · funext jj; simp [shAct, shPt_p, rdC]
  · funext l; simp [shAct, shPt_p, rdO]

theorem shAct_args (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    shortArgsRaw lam ρ (shAct L0 i j xp e v w (shP L0 i j (lpIdxB L0 r k)))
      (fun jj => shAct L0 i j xp e v w (shP L0 i j (lpIdxC L0 r k jj)))
      (fun l => shAct L0 i j xp e v w (shP L0 i j (lpIdxO L0 r k l)))
      (shAct L0 i j xp e v w (shT L0 i j 0)) (shAct L0 i j xp e v w (shT L0 i j 1))
      (shAct L0 i j xp e v w (shT L0 i j 2)) = shortArgs L0 i j lam ρ (Fin.append xp e) := by
  obtain ⟨h0, h1, h2, -⟩ := shAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := shAct_p L0 i j xp e v w
  rw [h0, h1, h2, hB, hC, hO]
  rfl

theorem shAct_ext (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1))
    (hx : Fin.append xp e ∈ shortBase L0 i j lam ρ C op) :
    shAct L0 i j xp e v w ∈ shExt L0 i j lam ρ op := by
  obtain ⟨h0, -, h2, -⟩ := shAct_lg L0 i j xp e v w
  simp only [shExt, mem_setOf_eq, shArgE_eval]
  rw [shAct_args, h0, h2]
  exact ⟨hx.1.2.1, hx.1.2.2, hx.2.1⟩

theorem shAct_out (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    (shOut L0 i j lam ρ op).eval (shAct L0 i j xp e v w) =
      shortMismatch L0 i j lam ρ op (Fin.append xp e) := by
  obtain ⟨-, -, -, h3⟩ := shAct_lg L0 i j xp e v w
  rw [shOut_eval, shAct_args, h3]
  rfl

/-- The letter-specific data of a short letter. -/
def shInput : TGInput L0 i j (boxTie L0 i j false) 0 0 (lpι L0 r k)
    (shortPresentation L0 i j lam ρ C op) where
  cc := 0
  Qc := Q
  ExtB := univ
  ExtB_open := isOpen_univ
  Ext := shExt L0 i j lam ρ op
  Ext_open := shExt_open L0 i j lam ρ op
  Ext_sub := subset_univ _
  ψB := fun q => q.elim0
  ψE := fun _ => shOut L0 i j lam ρ op
  ψB_reg := fun _ _ q => q.elim0
  ψ_reg := fun z hz _ => ⟨trivial, ⟨trivial, ⟨shArgE_reg L0 i j lam ρ hz.1 hz.2.1, hz.2.2⟩⟩⟩
  ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
  ψ_inv := fun xp e bi bj lg v w w' _ => by
    simp only [shOut_eval, shPt_tie, shPt_p]
  ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
  Ext_inv := fun xp e bi bj lg v w w' h => shExt_inv L0 i j lam ρ op xp e bi bj lg v w w' h
  Adm := univ
  Adm_open := isOpen_univ
  T0 := .coordinate (tgS2 L0 i j (lpDim L0 r k) 0 0 0)
  T0_reg := fun _ _ _ => trivial
  T0_eval := fun xp e bi bj lg v w _ _ => by
    show tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w (tgS2 L0 i j (lpDim L0 r k) 0 0 0) = _ - 0
    rw [sub_zero, tgPt_s2]
    rfl
  kernel_adm := fun _ _ _ _ _ _ _ _ => trivial
  mCount := Fintype.card (ShMI r k)
  m := fun q => shM L0 i j lam ρ op ((Fintype.equivFin _).symm q)
  m_reg := fun z hz q => shM_reg L0 i j lam ρ op hz _
  m_pos := fun z hz q => shM_pos L0 i j lam ρ op hz _
  complete := fun zs b _ hlim hm => shExt_complete L0 i j lam ρ op zs b hlim fun ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := 0
  am := fun q => q.elim0
  am_reg := fun _ _ q => q.elim0
  am_pos := fun _ _ q => q.elim0
  am_complete := fun _ _ _ _ _ => trivial
  base_charts := fun x hx => by
    refine ⟨hx.1.1.1, hx.1.1.2, fun t => ?_⟩
    fin_cases t <;> simp [boxTie, stageRange]
  act_ext := fun xp e hx => shAct_ext L0 i j lam ρ op C xp e _ _ hx
  act_adm := fun _ _ _ => trivial
  arg_id := fun _ _ _ q => q.elim0
  out_id := fun xp e _ => shAct_out L0 i j lam ρ op xp e _ _

/-- The terminal letter system of a short letter. -/
def shSystem : TerminalLetterSystem (shortPresentation L0 i j lam ρ C op) :=
  tgSystem L0 i j (boxTie L0 i j false) 0 0 (lpι L0 r k) (shInput L0 i j lam ρ op C)

/-- A short power-clock letter of a nozero box. -/
def shortLetter {ε : ℝ} (N : TerminalBoxForm P ε)
    (C : ClockFlowData N.profiles.count N.factor.ordinaryCount)
    (op : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1)) :
    TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := 0
  parameter := letterParam L0 N
  presentation := shortPresentation L0 i j N.clockPower N.profiles.clockPower C op
  certificate := .ordinary zeroExtension
  expressionSystem := shSystem L0 i j N.clockPower N.profiles.clockPower op C

#print axioms shSystem
#print axioms shortLetter

end Hilbert16.BoxKernels
