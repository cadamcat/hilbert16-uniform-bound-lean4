import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortSys
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.PowerAnnuli.Large.LargePresentation
import Hilbert16.PowerAnnuli.Short.ShortPresentation
import Hilbert16.PowerAnnuli.Short.ShortSystem
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Large-weight annular letters: letter systems

The system of a large-weight annular letter has the four plain slot ties, no
auxiliary tie, the zero kernel and one output tie: the right state times the
inverse left state minus one bounded analytic operation of explicit
expressions in the slot ties and the field block. The admitted set is cut out
by the positivity of both clocks and of the left state and by the ball
margins of the operation.
Source: 10-terminal.tex:519-530; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable {r k : ℕ} (aq bq : Fin r → ℚ)

local notation "DS" => tgDim L0 i j (lpDim L0 r k) 0 0
local notation "Q" => shQ L0 i j (r := r) (k := k)

/-- The explicit expressions of the packed large-weight annular arguments. -/
def lgArgE : Fin (1 + 1 + r + k) → TerminalExpression Q :=
  Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => .mul (.coordinate (shP L0 i j (lpIdxB L0 r k)))
      (.add (.coordinate (shT L0 i j 2)) (.mul (.constant (-1)) (.coordinate (shT L0 i j 0)))))
    (fun _ : Fin 1 => .mul (.coordinate (shT L0 i j 2)) (.rationalPower (shT L0 i j 0) (-1))))
    (fun jj => .mul (.mul (.coordinate (shP L0 i j (lpIdxC L0 r k jj)))
      (.rationalPower (shT L0 i j 0) (aq jj))) (.rationalPower (shT L0 i j 1) (bq jj))))
    (fun l => .coordinate (shP L0 i j (lpIdxO L0 r k l)))

theorem lgArgE_eval (z : Space DS) :
    (fun l => (lgArgE L0 i j aq bq l).eval z) =
      lgArgsRaw aq bq (z (shP L0 i j (lpIdxB L0 r k)))
        (fun jj => z (shP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (shP L0 i j (lpIdxO L0 r k l))) (z (shT L0 i j 0)) (z (shT L0 i j 1))
        (z (shT L0 i j 2)) := by
  funext idx
  refine Fin.addCases (fun m' => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m' => ?_) (fun jj => ?_) m'
    · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m'
      · simp only [lgArgE, lgArgsRaw, clockPar, Fin.append_left, TerminalExpression.eval]
        ring
      · simp only [lgArgE, lgArgsRaw, clockPar, Fin.append_left, Fin.append_right,
          TerminalExpression.eval]
    · simp only [lgArgE, lgArgsRaw, clockPar, Fin.append_left, Fin.append_right,
        TerminalExpression.eval]
  · simp only [lgArgE, lgArgsRaw, clockPar, Fin.append_right, TerminalExpression.eval]

theorem lgArgE_reg {z : Space DS} (h0 : 0 < z (shT L0 i j 0)) (h1 : 0 < z (shT L0 i j 1))
    (l : Fin (1 + 1 + r + k)) : (lgArgE L0 i j aq bq l).RegularAt z := by
  refine Fin.addCases (fun m' => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun m' => ?_) (fun jj => ?_) m'
    · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m'
      · simp only [lgArgE, Fin.append_left]
        exact ⟨trivial, trivial, trivial, trivial⟩
      · simp only [lgArgE, Fin.append_left, Fin.append_right]
        exact ⟨trivial, h0⟩
    · simp only [lgArgE, Fin.append_left, Fin.append_right]
      exact ⟨⟨trivial, h0⟩, h1⟩
  · simp only [lgArgE, Fin.append_right]
    trivial

variable (op : BoundedAnalyticOperation (1 + 1 + r + k))

/-- The output tie: right state over left state minus the operation. -/
def largeOutE : TerminalExpression Q :=
  .add (.mul (.coordinate (shT L0 i j 3)) (.inv (.coordinate (shT L0 i j 1))))
    (.mul (.constant (-1)) (.analytic _ op (lgArgE L0 i j aq bq)))

theorem lgOut_eval (z : Space DS) :
    (largeOutE L0 i j aq bq op).eval z = z (shT L0 i j 3) * (z (shT L0 i j 1))⁻¹ - op.value
      (lgArgsRaw aq bq (z (shP L0 i j (lpIdxB L0 r k)))
        (fun jj => z (shP L0 i j (lpIdxC L0 r k jj)))
        (fun l => z (shP L0 i j (lpIdxO L0 r k l))) (z (shT L0 i j 0)) (z (shT L0 i j 1))
        (z (shT L0 i j 2))) := by
  simp only [largeOutE, TerminalExpression.eval]
  rw [lgArgE_eval]
  ring

/-- The admitted set of a large-weight annular system. -/
def lgExt : Set (Space DS) :=
  {z | 0 < z (shT L0 i j 0) ∧ 0 < z (shT L0 i j 1) ∧ 0 < z (shT L0 i j 2) ∧
    (fun l => (lgArgE L0 i j aq bq l).eval z) ∈ ball op.center op.radius}

theorem lgArgE_contOn : ContinuousOn
    (fun z : Space DS => fun l => (lgArgE L0 i j aq bq l).eval z)
    {z | 0 < z (shT L0 i j 0) ∧ 0 < z (shT L0 i j 1)} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro l
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (lgArgE_reg L0 i j aq bq hz.1 hz.2 l)).continuousAt

theorem lgExt_open : IsOpen (lgExt L0 i j aq bq op) := by
  have hA : IsOpen {z : Space DS | 0 < z (shT L0 i j 0) ∧ 0 < z (shT L0 i j 1)} :=
    (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt continuous_const (continuous_apply _))
  have h := (lgArgE_contOn L0 i j aq bq).isOpen_inter_preimage hA
    (isOpen_ball (x := op.center) (ε := op.radius))
  have h2 : IsOpen {z : Space DS | 0 < z (shT L0 i j 2)} :=
    isOpen_lt continuous_const (continuous_apply _)
  convert h.inter h2 using 1
  ext z
  simp only [lgExt, mem_inter_iff, mem_setOf_eq, mem_preimage]
  tauto

/-- Margin index: the two clocks, the left state and the ball margins. -/
abbrev LgMI (r k : ℕ) := Fin 3 ⊕ (Fin (1 + 1 + r + k) × Bool)

def lgM : LgMI r k → TerminalExpression Q
  | .inl 0 => .coordinate (shT L0 i j 0)
  | .inl 1 => .coordinate (shT L0 i j 1)
  | .inl 2 => .coordinate (shT L0 i j 2)
  | .inr ι => ballM (lgArgE L0 i j aq bq) op.center op.radius ι

theorem lgM_pos {z : Space DS} (hz : z ∈ lgExt L0 i j aq bq op) (ι : LgMI r k) :
    0 < (lgM L0 i j aq bq op ι).eval z := by
  rcases ι with b | ι
  · fin_cases b
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2.1
  · exact (ballM_iff _ _ op.radius_positive z).mpr hz.2.2.2 ι

theorem lgM_reg {z : Space DS} (hz : z ∈ lgExt L0 i j aq bq op) (ι : LgMI r k) :
    (lgM L0 i j aq bq op ι).RegularAt z := by
  rcases ι with b | ι
  · fin_cases b <;> trivial
  · exact ballM_reg _ _ _ z (lgArgE_reg L0 i j aq bq hz.1 hz.2.1) ι

theorem lgExt_complete (zs : ℕ → Space DS) (b : Space DS)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (lgM L0 i j aq bq op ι).eval (zs n)) :
    b ∈ lgExt L0 i j aq bq op := by
  have hcoord : ∀ t : Fin DS, ContinuousAt (fun z : Space DS => z t) b :=
    fun t => (continuous_apply t).continuousAt
  have h0 : 0 < b (shT L0 i j 0) := pos_of_limit (hcoord _) hlim (hm (.inl 0))
  have h1 : 0 < b (shT L0 i j 1) := pos_of_limit (hcoord _) hlim (hm (.inl 1))
  have h2 : 0 < b (shT L0 i j 2) := pos_of_limit (hcoord _) hlim (hm (.inl 2))
  refine ⟨h0, h1, h2, ?_⟩
  refine (ballM_iff _ _ op.radius_positive b).mp fun ι => ?_
  exact pos_of_limit (ballM_contAt _ _ _ b (lgArgE_reg L0 i j aq bq h0 h1) ι) hlim
    (hm (.inr ι))

theorem lgExt_inv (xp : Space (lpDim L0 r k)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space 0) (w w' : Space (0 + 1))
    (h : tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w ∈ lgExt L0 i j aq bq op) :
    tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w' ∈ lgExt L0 i j aq bq op := by
  simp only [lgExt, mem_setOf_eq, lgArgE_eval, shPt_tie, shPt_p] at h ⊢
  exact h

theorem shAct_lgArgs (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0)
    (w : Space (0 + 1)) :
    lgArgsRaw aq bq (shAct L0 i j xp e v w (shP L0 i j (lpIdxB L0 r k)))
      (fun jj => shAct L0 i j xp e v w (shP L0 i j (lpIdxC L0 r k jj)))
      (fun l => shAct L0 i j xp e v w (shP L0 i j (lpIdxO L0 r k l)))
      (shAct L0 i j xp e v w (shT L0 i j 0)) (shAct L0 i j xp e v w (shT L0 i j 1))
      (shAct L0 i j xp e v w (shT L0 i j 2)) = lgArgs L0 i j aq bq (Fin.append xp e) := by
  obtain ⟨h0, h1, h2, -⟩ := shAct_lg L0 i j xp e v w
  obtain ⟨hB, hC, hO⟩ := shAct_p L0 i j xp e v w
  rw [h0, h1, h2, hB, hC, hO]
  rfl

theorem shAct_lgExt (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1))
    (hx : Fin.append xp e ∈ lgBase L0 i j aq bq op) :
    shAct L0 i j xp e v w ∈ lgExt L0 i j aq bq op := by
  obtain ⟨h0, h1, h2, -⟩ := shAct_lg L0 i j xp e v w
  simp only [lgExt, mem_setOf_eq, lgArgE_eval]
  rw [shAct_lgArgs, h0, h1, h2]
  exact ⟨hx.1.2.1, hx.1.2.2.1, hx.1.2.2.2, hx.2⟩

theorem shAct_lgOut (xp : Space (lpDim L0 r k)) (e : Space 4) (v : Space 0) (w : Space (0 + 1)) :
    (largeOutE L0 i j aq bq op).eval (shAct L0 i j xp e v w) =
      lgMismatch L0 i j aq bq op (Fin.append xp e) := by
  obtain ⟨-, h1, -, h3⟩ := shAct_lg L0 i j xp e v w
  rw [lgOut_eval, shAct_lgArgs, h3, h1]
  rfl

/-- The letter-specific data of a large-weight annular letter. -/
def lgInput : TGInput L0 i j (boxTie L0 i j false) 0 0 (lpι L0 r k)
    (lgPresentation L0 i j aq bq op) where
  cc := 0
  Qc := Q
  ExtB := univ
  ExtB_open := isOpen_univ
  Ext := lgExt L0 i j aq bq op
  Ext_open := lgExt_open L0 i j aq bq op
  Ext_sub := subset_univ _
  ψB := fun q => q.elim0
  ψE := fun _ => largeOutE L0 i j aq bq op
  ψB_reg := fun _ _ q => q.elim0
  ψ_reg := fun z hz _ => ⟨⟨trivial, ⟨trivial, hz.2.1.ne'⟩⟩, ⟨trivial,
    ⟨lgArgE_reg L0 i j aq bq hz.1 hz.2.1, hz.2.2.2⟩⟩⟩
  ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
  ψ_inv := fun xp e bi bj lg v w w' _ => by
    simp only [lgOut_eval, shPt_tie, shPt_p]
  ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
  Ext_inv := fun xp e bi bj lg v w w' h => lgExt_inv L0 i j aq bq op xp e bi bj lg v w w' h
  Adm := univ
  Adm_open := isOpen_univ
  T0 := .coordinate (tgS2 L0 i j (lpDim L0 r k) 0 0 0)
  T0_reg := fun _ _ _ => trivial
  T0_eval := fun xp e bi bj lg v w _ _ => by
    show tgPt L0 i j (lpDim L0 r k) 0 0 xp e bi bj lg v w (tgS2 L0 i j (lpDim L0 r k) 0 0 0) = _ - 0
    rw [sub_zero, tgPt_s2]
    rfl
  kernel_adm := fun _ _ _ _ _ _ _ _ => trivial
  mCount := Fintype.card (LgMI r k)
  m := fun q => lgM L0 i j aq bq op ((Fintype.equivFin _).symm q)
  m_reg := fun z hz q => lgM_reg L0 i j aq bq op hz _
  m_pos := fun z hz q => lgM_pos L0 i j aq bq op hz _
  complete := fun zs b _ hlim hm => lgExt_complete L0 i j aq bq op zs b hlim fun ι => by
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
  act_ext := fun xp e hx => shAct_lgExt L0 i j aq bq op xp e _ _ hx
  act_adm := fun _ _ _ => trivial
  arg_id := fun _ _ _ q => q.elim0
  out_id := fun xp e _ => shAct_lgOut L0 i j aq bq op xp e _ _

/-- The terminal letter system of a large-weight annular letter. -/
def lgSystem : TerminalLetterSystem (lgPresentation L0 i j aq bq op) :=
  tgSystem L0 i j (boxTie L0 i j false) 0 0 (lpι L0 r k) (lgInput L0 i j aq bq op)

end Hilbert16.PowerAnnuli
