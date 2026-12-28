import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.StepOp
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Margin towers of stepped passages

A stepped passage over a room-argument bundle is controlled by finitely many
margins: drift pairs for the bounded drift exponents of the right
amplitudes, rate pairs for the exponential decays, substituted pairs for the
scaled step arguments, parameter pairs, and the input pairs of the nested
step expressions, one level at a time. This file treats an arbitrary bundle
whose expressions are continuous and regular once the drifts are in the
exponential ball.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec} {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm}

/-- A room-argument bundle with bounded drift exponents. -/
structure TowerData (Qc : Fin c → PrimitiveCall Dm) (S : MixedSpec) where
  G : StepBundle Qc S
  R : ℝ
  hR : 0 < R
  DR : Fin S.right.count → TerminalExpression Qc
  cLE : Continuous G.LE.eval
  cWE : Continuous G.WE.eval
  cEE : ∀ l, Continuous (G.EE l).eval
  cHE : ∀ l, Continuous (G.HE l).eval
  cPE : ∀ l, Continuous (G.PE l).eval
  cDR : ∀ l, Continuous (DR l).eval
  reg : ∀ z, (∀ l, |(DR l).eval z| < R) → BundleReg G z
  regDR : ∀ z l, (DR l).RegularAt z

/-- The index of the global margins. -/
abbrev UIdx (nl nr kd N : ℕ) : Type :=
  Fin nr ⊕ Fin nr ⊕ (Fin N × Fin nl) ⊕ (Fin N × Fin nl) ⊕ (Fin N × Fin nr) ⊕
    (Fin N × Fin nr) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ (Fin N × Fin nl) ⊕ (Fin N × Fin nl) ⊕
    (Fin N × Fin nr) ⊕ (Fin N × Fin nr) ⊕ Fin kd ⊕ Fin kd

variable (T : TowerData Qc S) (B : StepBox S) (N : ℕ)

/-- The global margins. -/
def uM : UIdx S.left.count S.right.count S.ordinaryDimension N → TerminalExpression Qc
  | .inl l => negOne (.mul (T.DR l) (.constant T.R⁻¹))
  | .inr (.inl l) => posOne (.mul (T.DR l) (.constant T.R⁻¹))
  | .inr (.inr (.inl ml)) => mRateLNeg T.G T.R N ml.1.val ml.2
  | .inr (.inr (.inr (.inl ml))) => mRateLPos T.G T.R N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inl ml)))) => mRateRNeg T.G T.R N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inl ml))))) => mRateRPos T.G T.R N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl u)))))) => mLenNegX (P := Qc) B T.G N
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl u))))))) => mLenPosX (P := Qc) B T.G N
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl u)))))))) => mSlopeNegX (P := Qc) B T.G N
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl u))))))))) => mSlopePosX (P := Qc) B T.G N
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ml)))))))))) => mLeftNegX (P := Qc) B T.G T.R T.hR N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ml))))))))))) => mLeftPosX (P := Qc) B T.G T.R T.hR N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ml)))))))))))) => mRightNegX (P := Qc) B T.G T.R T.hR N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ml))))))))))))) => mRightPosX (P := Qc) B T.G T.R T.hR N ml.1.val ml.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))))))))))) => mParamNegX (P := Qc) B T.G l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (l))))))))))))))) => mParamPosX (P := Qc) B T.G l

/-- The input margins of a level. -/
def inNeg (m : Fin N) : TerminalExpression Qc := mInputNegX (P := Qc) B T.G T.R T.hR N m.val

def inPos (m : Fin N) : TerminalExpression Qc := mInputPosX (P := Qc) B T.G T.R T.hR N m.val

/-- The global margin set. -/
def gU : Set (Space Dm) := {z | ∀ ι, 0 < (uM T B N ι).eval z}

/-- The tower levels. -/
def gV (m : ℕ) : Set (Space Dm) :=
  {z | z ∈ gU T B N ∧ ∀ m' : Fin N, m'.val < m →
    0 < (inNeg T B N m').eval z ∧ 0 < (inPos T B N m').eval z}

theorem uM_cont (hN : 0 < N) (ι) : Continuous (fun z => (uM T B N ι).eval z) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rcases ι with (l | l | ml | ml | ml | ml | u | u | u | u | ml | ml | ml | ml | l | l)
  · have := T.cDR l
    simp only [uM, negOne_eval, posOne_eval, TerminalExpression.eval]
    fun_prop
  · have := T.cDR l
    simp only [uM, negOne_eval, posOne_eval, TerminalExpression.eval]
    fun_prop
  · have := T.cLE; have := T.cWE
    simp only [uM, mRateLNeg_eval, rateLeftX_eval]
    fun_prop
  · have := T.cLE; have := T.cWE
    simp only [uM, mRateLPos_eval, rateLeftX_eval]
    fun_prop
  · have := T.cLE; have := T.cWE
    simp only [uM, mRateRNeg_eval, rateRightX_eval]
    fun_prop
  · have := T.cLE; have := T.cWE
    simp only [uM, mRateRPos_eval, rateRightX_eval]
    fun_prop
  · have := T.cLE
    simp only [uM, mLenNegX_eval, lenX_eval B _ N hNr]
    fun_prop
  · have := T.cLE
    simp only [uM, mLenPosX_eval, lenX_eval B _ N hNr]
    fun_prop
  · have := T.cWE
    simp only [uM, mSlopeNegX_eval, slopeX_eval B _ N hNr]
    fun_prop
  · have := T.cWE
    simp only [uM, mSlopePosX_eval, slopeX_eval B _ N hNr]
    fun_prop
  · have := T.cLE; have := T.cWE; have := T.cEE ml.2
    simp only [uM, mLeftNegX_eval, leftX_eval, rateLeftX_eval]
    fun_prop
  · have := T.cLE; have := T.cWE; have := T.cEE ml.2
    simp only [uM, mLeftPosX_eval, leftX_eval, rateLeftX_eval]
    fun_prop
  · have := T.cLE; have := T.cWE; have := T.cHE ml.2
    simp only [uM, mRightNegX_eval, rightX_eval, rateRightX_eval]
    fun_prop
  · have := T.cLE; have := T.cWE; have := T.cHE ml.2
    simp only [uM, mRightPosX_eval, rightX_eval, rateRightX_eval]
    fun_prop
  · have := T.cPE l
    simp only [uM, mParamNegX_eval, paramX_eval]
    fun_prop
  · have := T.cPE l
    simp only [uM, mParamPosX_eval, paramX_eval]
    fun_prop

theorem gU_open (hN : 0 < N) : IsOpen (gU T B N) := by
  have e : gU T B N = ⋂ ι, {z | 0 < (uM T B N ι).eval z} := by
    ext z
    simp [gU]
  rw [e]
  exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (uM_cont T B N hN ι)

theorem gV_anti {m n : ℕ} (hmn : m ≤ n) : gV T B N n ⊆ gV T B N m := fun z hz =>
  ⟨hz.1, fun m' hm' => hz.2 m' (lt_of_lt_of_le hm' hmn)⟩

theorem gV_zero : gV T B N 0 = gU T B N := by
  ext z
  simp [gV]

/-- On the global margin set the drifts lie in the exponential ball. -/
theorem drift_lt (z : Space Dm) (hz : z ∈ gU T B N) (l) : |(T.DR l).eval z| < T.R := by
  have h0 := hz (.inl l)
  have h1 := hz (.inr (.inl l))
  simp only [uM, negOne_eval, posOne_eval, TerminalExpression.eval] at h0 h1
  have habs := abs_lt_one_of_pairs _ h0 h1
  rw [abs_mul, abs_inv, abs_of_pos T.hR, ← div_eq_mul_inv, div_lt_one T.hR] at habs
  exact habs

theorem bundleReg_of_gU (z : Space Dm) (hz : z ∈ gU T B N) : BundleReg T.G z :=
  T.reg z (drift_lt T B N z hz)

/-- The tower levels are open and the nested step expressions are regular on
them. -/
theorem gV_reg (hN : 0 < N) : ∀ m ≤ N, IsOpen (gV T B N m) ∧
    ∀ z ∈ gV T B N m, ((iterExprX B T.G T.R T.hR N m)).RegularAt z := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  intro m
  induction m with
  | zero =>
      intro _
      rw [gV_zero]
      exact ⟨gU_open T B N hN, fun z _ => T.reg z (fun l => by
        simpa using drift_lt T B N z (by assumption) l) |>.input⟩
  | succ m ih =>
      intro hmN
      have hm : m < N := hmN
      obtain ⟨hopen, hreg⟩ := ih hm.le
      have hit : ∀ z ∈ gV T B N m, ContinuousAt (fun z => ((iterExprX B T.G T.R T.hR N m)).eval z) z :=
        fun z hz => (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hreg z hz)).continuousAt
      have cN : ContinuousOn (fun z => (inNeg T B N ⟨m, hm⟩).eval z) (gV T B N m) := by
        intro z hz
        have e : (fun z => (inNeg T B N ⟨m, hm⟩).eval z) = fun z =>
            1 + -1 * ((((iterExprX B T.G T.R T.hR N m)).eval z - S.stateCenter) / B.wZ) := by
          funext z
          simp only [inNeg, mInputNegX_eval, inputX_eval]
        rw [e]
        exact (continuousAt_const.add (continuousAt_const.mul
          (((hit z hz).sub continuousAt_const).div_const _))).continuousWithinAt
      have cP : ContinuousOn (fun z => (inPos T B N ⟨m, hm⟩).eval z) (gV T B N m) := by
        intro z hz
        have e : (fun z => (inPos T B N ⟨m, hm⟩).eval z) = fun z =>
            1 + ((((iterExprX B T.G T.R T.hR N m)).eval z - S.stateCenter) / B.wZ) := by
          funext z
          simp only [inPos, mInputPosX_eval, inputX_eval]
        rw [e]
        exact (continuousAt_const.add
          (((hit z hz).sub continuousAt_const).div_const _)).continuousWithinAt
      have eV : gV T B N (m + 1) = (gV T B N m ∩ (fun z => (inNeg T B N ⟨m, hm⟩).eval z) ⁻¹' Ioi 0) ∩
          (fun z => (inPos T B N ⟨m, hm⟩).eval z) ⁻¹' Ioi 0 := by
        ext z
        simp only [gV, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioi]
        constructor
        · rintro ⟨hU, h⟩
          refine ⟨⟨⟨hU, fun m' hm' => h m' (Nat.lt_succ_of_lt hm')⟩, (h ⟨m, hm⟩ (Nat.lt_succ_self m)).1⟩,
            (h ⟨m, hm⟩ (Nat.lt_succ_self m)).2⟩
        · rintro ⟨⟨⟨hU, h⟩, h1⟩, h2⟩
          refine ⟨hU, fun m' hm' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with h' | h'
          · exact h m' h'
          · have : m' = ⟨m, hm⟩ := Fin.ext h'
            subst this
            exact ⟨h1, h2⟩
      have hopen' : IsOpen (gV T B N (m + 1)) := by
        rw [eV]
        exact (cP.mono inter_subset_left).isOpen_inter_preimage
          (cN.isOpen_inter_preimage hopen isOpen_Ioi) isOpen_Ioi
      refine ⟨hopen', fun z hz => ?_⟩
      have hzm : z ∈ gV T B N m := gV_anti T B N (Nat.le_succ m) hz
      have hU := hz.1
      have hG := bundleReg_of_gU T B N z hU
      have hRL : ∀ l, (fun _ : Fin 1 => ((rateLeftX T.G N m l)).eval z) ∈
          Metric.ball (expOp T.R T.hR).center (expOp T.R T.hR).radius := fun l =>
        rateBallX _ _ _ _ _ z l (hU (.inr (.inr (.inl (⟨m, hm⟩, l)))))
          (hU (.inr (.inr (.inr (.inl (⟨m, hm⟩, l))))))
      have hRR : ∀ l, (fun _ : Fin 1 => ((rateRightX T.G N m l)).eval z) ∈
          Metric.ball (expOp T.R T.hR).center (expOp T.R T.hR).radius := fun l =>
        rateBallRX _ _ _ _ _ z l (hU (.inr (.inr (.inr (.inr (.inl (⟨m, hm⟩, l)))))))
          (hU (.inr (.inr (.inr (.inr (.inr (.inl (⟨m, hm⟩, l))))))))
      have hball := substBallX B T.G T.R T.hR N m hNr z
        ⟨hU (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))), hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))⟩ ⟨hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))), hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))⟩
        (fun l => ⟨hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨m, hm⟩, l)))))))))))), hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨m, hm⟩, l)))))))))))))⟩)
        (fun l => ⟨hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨m, hm⟩, l)))))))))))))), hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨m, hm⟩, l)))))))))))))))⟩)
        (hz.2 ⟨m, hm⟩ (Nat.lt_succ_self m))
        (fun l => ⟨hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))))))))))), hU (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (l))))))))))))))))⟩)
      exact stepNextX_regular B T.G T.R T.hR N m hNr _ z hG (hreg z hzm) hRL hRR hball

/-- The global margins are regular on the global margin set. -/
theorem uM_regular (z : Space Dm) (hz' : z ∈ gU T B N) :
    ∀ ι, ((uM T B N ι)).RegularAt z := by
  have hG := bundleReg_of_gU T B N z hz'
  have hz := hz'
  rintro (l | l | ml | ml | ml | ml | u | u | u | u | ml | ml | ml | ml | l | l)
  · exact negOne_reg ⟨T.regDR z l, trivial⟩
  · exact posOne_reg ⟨T.regDR z l, trivial⟩
  · exact negOne_reg ⟨rateLeftX_regular _ N _ z _ hG, trivial⟩
  · exact posOne_reg ⟨rateLeftX_regular _ N _ z _ hG, trivial⟩
  · exact negOne_reg ⟨rateRightX_regular _ N _ z _ hG, trivial⟩
  · exact posOne_reg ⟨rateRightX_regular _ N _ z _ hG, trivial⟩
  · exact negOne_reg (lenX_regular B _ N z hG.len)
  · exact posOne_reg (lenX_regular B _ N z hG.len)
  · exact negOne_reg (slopeX_regular B _ N z hG.slope)
  · exact posOne_reg (slopeX_regular B _ N z hG.slope)
  · exact negOne_reg (leftX_regular B _ T.R T.hR N _ z _ hG
      (decayLeftX_regular _ T.R T.hR N _ z _ hG (rateBallX _ T.R T.hR N _ z _
        (hz (.inr (.inr (.inl ml)))) (hz (.inr (.inr (.inr (.inl ml))))))))
  · exact posOne_reg (leftX_regular B _ T.R T.hR N _ z _ hG
      (decayLeftX_regular _ T.R T.hR N _ z _ hG (rateBallX _ T.R T.hR N _ z _
        (hz (.inr (.inr (.inl ml)))) (hz (.inr (.inr (.inr (.inl ml))))))))
  · exact negOne_reg (rightX_regular B _ T.R T.hR N _ z _ hG
      (decayRightX_regular _ T.R T.hR N _ z _ hG (rateBallRX _ T.R T.hR N _ z _
        (hz (.inr (.inr (.inr (.inr (.inl ml)))))) (hz (.inr (.inr (.inr (.inr (.inr (.inl ml))))))))))
  · exact posOne_reg (rightX_regular B _ T.R T.hR N _ z _ hG
      (decayRightX_regular _ T.R T.hR N _ z _ hG (rateBallRX _ T.R T.hR N _ z _
        (hz (.inr (.inr (.inr (.inr (.inl ml)))))) (hz (.inr (.inr (.inr (.inr (.inr (.inl ml))))))))))
  · exact negOne_reg (paramX_regular B _ _ z (hG.param l))
  · exact posOne_reg (paramX_regular B _ _ z (hG.param l))

#print axioms gV_reg

end Hilbert16.TerminalAnnuli
