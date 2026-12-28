import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.ShortAdm
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Tower margins of a short letter

The global margin set and the input-margin tower of the stepped passage are
cut out by finitely many terminal expressions, collected here over one finite
index type. They are positive exactly on the top tower level, regular there,
and positive-margin complete.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)
variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (shortDim L0 hu i j (k := k) (r := r))}

/-- The index of the tower margins. -/
abbrev TowerIdx (nl nr kd N : ℕ) : Type :=
  Fin nr ⊕ Fin nr ⊕ (Fin N × Fin nl) ⊕ (Fin N × Fin nl) ⊕ (Fin N × Fin nr) ⊕
    (Fin N × Fin nr) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ (Fin N × Fin nl) ⊕ (Fin N × Fin nl) ⊕
    (Fin N × Fin nr) ⊕ (Fin N × Fin nr) ⊕ Fin kd ⊕ Fin kd ⊕ Fin N ⊕ Fin N

/-- The tower margins. -/
def towerM : TowerIdx D.spec.left.count D.spec.right.count D.spec.ordinaryDimension N →
    TerminalExpression Qc
  | .inl l => mDriftNeg (Qc := Qc) L0 hu i j D R l
  | .inr (.inl l) => mDriftPos (Qc := Qc) L0 hu i j D R l
  | .inr (.inr (.inl ml)) => mRateLNeg (bundleShort (Qc := Qc) L0 hu i j D R hR) R N ml.1.val ml.2
  | .inr (.inr (.inr (.inl ml))) => mRateLPos (bundleShort (Qc := Qc) L0 hu i j D R hR) R N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inl ml)))) => mRateRNeg (bundleShort (Qc := Qc) L0 hu i j D R hR) R N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inl ml))))) => mRateRPos (bundleShort (Qc := Qc) L0 hu i j D R hR) R N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl u)))))) => mLenNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) N
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl u))))))) => mLenPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) N
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl u)))))))) => mSlopeNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) N
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl u))))))))) => mSlopePosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) N
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ml)))))))))) => mLeftNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ml))))))))))) => mLeftPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ml)))))))))))) => mRightNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ml))))))))))))) => mRightPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))))))))))) => mParamNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))))))))))) => mParamPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl m)))))))))))))))) => mInputNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m.val
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (m))))))))))))))))) => mInputPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m.val

theorem negOne_reg {D' c : ℕ} {Q : Fin c → PrimitiveCall D'} {T : TerminalExpression Q}
    {z : Space D'} (h : T.RegularAt z) : (negOne T).RegularAt z := ⟨trivial, ⟨trivial, h⟩⟩

theorem posOne_reg {D' c : ℕ} {Q : Fin c → PrimitiveCall D'} {T : TerminalExpression Q}
    {z : Space D'} (h : T.RegularAt z) : (posOne T).RegularAt z := ⟨trivial, h⟩

theorem pos_of_limit {D' : ℕ} {f : Space D' → ℝ} {zs : ℕ → Space D'} {b : Space D'}
    (hf : ContinuousAt f b) (hlim : Tendsto zs atTop (𝓝 b))
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ f (zs n)) : 0 < f b := by
  obtain ⟨c, hc0, hcn⟩ := hc
  exact lt_of_lt_of_le hc0 (ge_of_tendsto (hf.tendsto.comp hlim) (Eventually.of_forall hcn))

theorem Vtower_anti {m n : ℕ} (hmn : m ≤ n) :
    Vtower (Qc := Qc) L0 hu i j D B R hR N n ⊆ Vtower (Qc := Qc) L0 hu i j D B R hR N m := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact (Vtower_mono L0 hu i j D B R hR N _).trans ih

/-- Tower margins are positive on the top tower level. -/
theorem towerM_pos (z : Space (shortDim L0 hu i j (k := k) (r := r)))
    (hz : z ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N N) :
    ∀ ι, 0 < ((towerM (Qc := Qc) L0 hu i j D B R hR N ι)).eval z := by
  have hU := Vtower_sub_Uglob (Qc := Qc) L0 hu i j D B R hR N N hz
  have hP := Uglob_pieces (Qc := Qc) L0 hu i j D B R hR N z hU
  rintro (l | l | ml | ml | ml | ml | u | u | u | u | ml | ml | ml | ml | l | l | m | m)
  · exact mem_iInter.mp hP.1 l
  · exact mem_iInter.mp hP.2.1 l
  · exact mem_iInter.mp (mem_iInter.mp hP.2.2.1 ml.1) ml.2
  · exact mem_iInter.mp (mem_iInter.mp hP.2.2.2.1 ml.1) ml.2
  · exact mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.1 ml.1) ml.2
  · exact mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.2.1 ml.1) ml.2
  · exact hP.2.2.2.2.2.2.1
  · exact hP.2.2.2.2.2.2.2.1
  · exact hP.2.2.2.2.2.2.2.2.1
  · exact hP.2.2.2.2.2.2.2.2.2.1
  · exact mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.1 ml.1) ml.2
  · exact mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.1 ml.1) ml.2
  · exact mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.2.1 ml.1) ml.2
  · exact mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ml.1) ml.2
  · exact mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l
  · exact mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 l
  · exact (input_of_mem_Vtower (Qc := Qc) L0 hu i j D B R hR N N m.val m.isLt z hz).1
  · exact (input_of_mem_Vtower (Qc := Qc) L0 hu i j D B R hR N N m.val m.isLt z hz).2

/-- Positive non-input tower margins give the global margin set. -/
theorem uglob_of_pos (z : Space (shortDim L0 hu i j (k := k) (r := r)))
    (h : ∀ ι, (∀ m : Fin N, ι ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl m)))))))))))))))) ∧ ι ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (m)))))))))))))))))) →
      0 < ((towerM (Qc := Qc) L0 hu i j D B R hR N ι)).eval z) :
    z ∈ Uglob (Qc := Qc) L0 hu i j D B R hR N := by
  have p1 : z ∈ UdriftN (Qc := Qc) L0 hu i j D R := mem_iInter.mpr fun l => h (.inl l) (fun _ => ⟨by simp, by simp⟩)
  have p2 : z ∈ UdriftP (Qc := Qc) L0 hu i j D R := mem_iInter.mpr fun l => h (.inr (.inl l)) (fun _ => ⟨by simp, by simp⟩)
  have p3 : z ∈ UrateLN (Qc := Qc) L0 hu i j D R hR N := mem_iInter.mpr fun m => mem_iInter.mpr fun l => h (.inr (.inr (.inl (m, l)))) (fun _ => ⟨by simp, by simp⟩)
  have p4 : z ∈ UrateLP (Qc := Qc) L0 hu i j D R hR N := mem_iInter.mpr fun m => mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inl (m, l))))) (fun _ => ⟨by simp, by simp⟩)
  have p5 : z ∈ UrateRN (Qc := Qc) L0 hu i j D R hR N := mem_iInter.mpr fun m => mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inr (.inl (m, l)))))) (fun _ => ⟨by simp, by simp⟩)
  have p6 : z ∈ UrateRP (Qc := Qc) L0 hu i j D R hR N := mem_iInter.mpr fun m => mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inr (.inr (.inl (m, l))))))) (fun _ => ⟨by simp, by simp⟩)
  have p7 : z ∈ UsubLN (Qc := Qc) L0 hu i j D B R hR N := h (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) (fun _ => ⟨by simp, by simp⟩)
  have p8 : z ∈ UsubLP (Qc := Qc) L0 hu i j D B R hR N := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))) (fun _ => ⟨by simp, by simp⟩)
  have p9 : z ∈ UsubSN (Qc := Qc) L0 hu i j D B R hR N := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))) (fun _ => ⟨by simp, by simp⟩)
  have p10 : z ∈ UsubSP (Qc := Qc) L0 hu i j D B R hR N := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))) (fun _ => ⟨by simp, by simp⟩)
  have p11 : z ∈ UsubEN (Qc := Qc) L0 hu i j D B R hR N := mem_iInter.mpr fun m => mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (m, l)))))))))))) (fun _ => ⟨by simp, by simp⟩)
  have p12 : z ∈ UsubEP (Qc := Qc) L0 hu i j D B R hR N := mem_iInter.mpr fun m => mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (m, l))))))))))))) (fun _ => ⟨by simp, by simp⟩)
  have p13 : z ∈ UsubRN (Qc := Qc) L0 hu i j D B R hR N := mem_iInter.mpr fun m => mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (m, l)))))))))))))) (fun _ => ⟨by simp, by simp⟩)
  have p14 : z ∈ UsubRP (Qc := Qc) L0 hu i j D B R hR N := mem_iInter.mpr fun m => mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (m, l))))))))))))))) (fun _ => ⟨by simp, by simp⟩)
  have p15 : z ∈ UsubPN (Qc := Qc) L0 hu i j D B R hR := mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))))))))))) (fun _ => ⟨by simp, by simp⟩)
  have p16 : z ∈ UsubPP (Qc := Qc) L0 hu i j D B R hR := mem_iInter.mpr fun l => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))))))))))))) (fun _ => ⟨by simp, by simp⟩)
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, p9⟩, p10⟩, p11⟩, p12⟩,
    p13⟩, p14⟩, p15⟩, p16⟩

/-- Positive tower margins give the top tower level. -/
theorem mem_of_towerM_pos (z : Space (shortDim L0 hu i j (k := k) (r := r)))
    (h : ∀ ι, 0 < ((towerM (Qc := Qc) L0 hu i j D B R hR N ι)).eval z) :
    z ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N N := by
  have hU := uglob_of_pos (Qc := Qc) L0 hu i j D B R hR N z (fun ι _ => h ι)
  have key : ∀ m ≤ N, z ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N m := by
    intro m
    induction m with
    | zero => intro _; exact hU
    | succ m ih =>
        intro hm
        have hmN : m < N := hm
        exact ⟨⟨ih hmN.le, h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, hmN⟩)))))))))))))))))⟩, h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨m, hmN⟩))))))))))))))))))⟩
  exact key N le_rfl

/-- The tower margins are positive-margin complete. -/
theorem tower_complete (zs : ℕ → Space (shortDim L0 hu i j (k := k) (r := r)))
    (b : Space (shortDim L0 hu i j (k := k) (r := r))) (hN : 0 < N)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ ((towerM (Qc := Qc) L0 hu i j D B R hR N ι)).eval (zs n)) :
    b ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N N := by
  have hglob : ∀ ι, (∀ m : Fin N, ι ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl m)))))))))))))))) ∧ ι ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (m)))))))))))))))))) →
      0 < ((towerM (Qc := Qc) L0 hu i j D B R hR N ι)).eval b := by
    rintro (l | l | ml | ml | ml | ml | u | u | u | u | ml | ml | ml | ml | l | l | m | m) hι
    · exact pos_of_limit ((contDriftM L0 hu i j D R l).1).continuousAt hlim (hm _)
    · exact pos_of_limit ((contDriftM L0 hu i j D R l).2).continuousAt hlim (hm _)
    · exact pos_of_limit ((contRateLM L0 hu i j D R hR N ml.1.val ml.2).1).continuousAt hlim (hm _)
    · exact pos_of_limit ((contRateLM L0 hu i j D R hR N ml.1.val ml.2).2).continuousAt hlim (hm _)
    · exact pos_of_limit ((contRateRM L0 hu i j D R hR N ml.1.val ml.2).1).continuousAt hlim (hm _)
    · exact pos_of_limit ((contRateRM L0 hu i j D R hR N ml.1.val ml.2).2).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubLen L0 hu i j D B R hR N).1).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubLen L0 hu i j D B R hR N).2).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubSlope L0 hu i j D B R hR N).1).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubSlope L0 hu i j D B R hR N).2).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubLeft L0 hu i j D B R hR N ml.1.val ml.2).1).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubLeft L0 hu i j D B R hR N ml.1.val ml.2).2).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubRight L0 hu i j D B R hR N ml.1.val ml.2).1).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubRight L0 hu i j D B R hR N ml.1.val ml.2).2).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubParam L0 hu i j D B R hR l).1).continuousAt hlim (hm _)
    · exact pos_of_limit ((contSubParam L0 hu i j D B R hR l).2).continuousAt hlim (hm _)
    · exact absurd rfl (hι m).1
    · exact absurd rfl (hι m).2
  have hU : b ∈ Uglob (Qc := Qc) L0 hu i j D B R hR N :=
    uglob_of_pos (Qc := Qc) L0 hu i j D B R hR N b hglob
  have key : ∀ m ≤ N, b ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N m := by
    intro m
    induction m with
    | zero => intro _; exact hU
    | succ m ih =>
        intro hmle
        have hmN : m < N := hmle
        have hb := ih hmN.le
        have hreg := (Vtower_reg (Qc := Qc) L0 hu i j D B R hR N hN m hmN.le).2 b hb
        have hit : ContinuousAt (fun z => ((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z) b :=
          (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ hreg).continuousAt
        have cN : ContinuousAt (fun z => ((mInputNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z) b := by
          have e : (fun z => ((mInputNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z) = fun z =>
              1 + -1 * ((((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z - D.spec.stateCenter) / B.wZ) := by
            funext z
            rw [mInputNegX_eval, inputX_eval]
          rw [e]
          exact continuousAt_const.add (continuousAt_const.mul
            ((hit.sub continuousAt_const).div_const _))
        have cP : ContinuousAt (fun z => ((mInputPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z) b := by
          have e : (fun z => ((mInputPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z) = fun z =>
              1 + ((((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z - D.spec.stateCenter) / B.wZ) := by
            funext z
            rw [mInputPosX_eval, inputX_eval]
          rw [e]
          exact continuousAt_const.add ((hit.sub continuousAt_const).div_const _)
        exact ⟨⟨hb, pos_of_limit cN hlim (hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, hmN⟩))))))))))))))))))⟩, pos_of_limit cP hlim (hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨m, hmN⟩)))))))))))))))))))⟩
  exact key N le_rfl

/-- The bundle is regular on the global margin set. -/
theorem bundleShort_reg (y : Space (shortDim L0 hu i j (k := k) (r := r)))
    (hU : y ∈ Uglob (Qc := Qc) L0 hu i j D B R hR N) :
    BundleReg (bundleShort (Qc := Qc) L0 hu i j D R hR) y := by
  have hP := Uglob_pieces L0 hu i j D B R hR N y hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((lenE (Qc := Qc) L0 hu i j)).RegularAt y
    unfold lenE
    exact ⟨trivial, ⟨trivial, trivial⟩⟩
  · show ((slopeE (Qc := Qc) L0 hu i j D)).RegularAt y
    unfold slopeE
    exact ⟨trivial, ⟨trivial, by
      unfold lenE
      exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
  · intro l
    show (((ampLE (Qc := Qc) L0 hu i j D l))).RegularAt y
    unfold ampLE
    exact ⟨trivial, trivial⟩
  · intro l
    show (((ampHE (Qc := Qc) L0 hu i j D R hR l))).RegularAt y
    have hd0 : 0 < ((mDriftNeg (Qc := Qc) L0 hu i j D R l)).eval y :=
      Set.mem_iInter.mp hP.1 l
    have hd1 : 0 < ((mDriftPos (Qc := Qc) L0 hu i j D R l)).eval y :=
      Set.mem_iInter.mp hP.2.1 l
    have hdb := driftBallX L0 hu i j D R hR y l hd0 hd1
    unfold ampHE
    refine ⟨trivial, ⟨trivial, ⟨fun _ => ?_, ?_⟩⟩⟩
    · unfold driftRateE
      exact ⟨trivial, ⟨trivial, by
        unfold lenE
        exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
    · exact hdb
  · show (((.constant (0 : ℝ)) : TerminalExpression _)).RegularAt y
    trivial
  · intro s
    show (((paramE (Qc := Qc) L0 hu i j D s))).RegularAt y
    unfold paramE
    trivial

theorem driftRateE_reg (y : Space (shortDim L0 hu i j (k := k) (r := r)))
    (l : Fin D.spec.right.count) : ((driftRateE (Qc := Qc) L0 hu i j D l)).RegularAt y := by
  unfold driftRateE
  exact ⟨trivial, ⟨trivial, by
    unfold lenE
    exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩

/-- Tower margins are regular on the top tower level. -/
theorem towerM_regular (hN : 0 < N) (z : Space (shortDim L0 hu i j (k := k) (r := r)))
    (hz : z ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N N) :
    ∀ ι, ((towerM (Qc := Qc) L0 hu i j D B R hR N ι)).RegularAt z := by
  have hU := Vtower_sub_Uglob (Qc := Qc) L0 hu i j D B R hR N N hz
  have hP := Uglob_pieces (Qc := Qc) L0 hu i j D B R hR N z hU
  have hG := bundleShort_reg (Qc := Qc) L0 hu i j D B R hR N z hU
  rintro (l | l | ml | ml | ml | ml | u | u | u | u | ml | ml | ml | ml | l | l | m | m)
  · exact negOne_reg ⟨driftRateE_reg L0 hu i j D z l, trivial⟩
  · exact posOne_reg ⟨driftRateE_reg L0 hu i j D z l, trivial⟩
  · exact negOne_reg ⟨rateLeftX_regular _ N _ z _ hG, trivial⟩
  · exact posOne_reg ⟨rateLeftX_regular _ N _ z _ hG, trivial⟩
  · exact negOne_reg ⟨rateRightX_regular _ N _ z _ hG, trivial⟩
  · exact posOne_reg ⟨rateRightX_regular _ N _ z _ hG, trivial⟩
  · exact negOne_reg (lenX_regular B _ N z hG.len)
  · exact posOne_reg (lenX_regular B _ N z hG.len)
  · exact negOne_reg (slopeX_regular B _ N z hG.slope)
  · exact posOne_reg (slopeX_regular B _ N z hG.slope)
  · have h0 := mem_iInter.mp (mem_iInter.mp hP.2.2.1 ml.1) ml.2
    have h1 := mem_iInter.mp (mem_iInter.mp hP.2.2.2.1 ml.1) ml.2
    exact negOne_reg (leftX_regular B _ R hR N _ z _ hG
      (decayLeftX_regular _ R hR N _ z _ hG (rateBallX _ R hR N _ z _ h0 h1)))
  · have h0 := mem_iInter.mp (mem_iInter.mp hP.2.2.1 ml.1) ml.2
    have h1 := mem_iInter.mp (mem_iInter.mp hP.2.2.2.1 ml.1) ml.2
    exact posOne_reg (leftX_regular B _ R hR N _ z _ hG
      (decayLeftX_regular _ R hR N _ z _ hG (rateBallX _ R hR N _ z _ h0 h1)))
  · have h0 := mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.1 ml.1) ml.2
    have h1 := mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.2.1 ml.1) ml.2
    exact negOne_reg (rightX_regular B _ R hR N _ z _ hG
      (decayRightX_regular _ R hR N _ z _ hG (rateBallRX _ R hR N _ z _ h0 h1)))
  · have h0 := mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.1 ml.1) ml.2
    have h1 := mem_iInter.mp (mem_iInter.mp hP.2.2.2.2.2.1 ml.1) ml.2
    exact posOne_reg (rightX_regular B _ R hR N _ z _ hG
      (decayRightX_regular _ R hR N _ z _ hG (rateBallRX _ R hR N _ z _ h0 h1)))
  · exact negOne_reg (paramX_regular B _ _ z (hG.param l))
  · exact posOne_reg (paramX_regular B _ _ z (hG.param l))
  · exact negOne_reg (inputX_regular B _ z ((Vtower_reg (Qc := Qc) L0 hu i j D B R hR N hN
      m.val m.isLt.le).2 z (Vtower_anti L0 hu i j D B R hR N m.isLt.le hz)))
  · exact posOne_reg (inputX_regular B _ z ((Vtower_reg (Qc := Qc) L0 hu i j D B R hR N hN
      m.val m.isLt.le).2 z (Vtower_anti L0 hu i j D B R hR N m.isLt.le hz)))

end Hilbert16.TerminalAnnuli
