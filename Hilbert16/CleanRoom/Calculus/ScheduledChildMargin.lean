import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
/-! # The uniform margin of an original negative child

Fix a gap to the larger exponents and to zero before the words.
A fixed positive lower bound for the angle converts this margin
to a fixed fraction of the join cost.
Source: `02-flags.tex:581–630`, `03-separation.tex:1053–1115`,
`04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.ChildIsolation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b R ι} {d : DeletedChild C}
  {η ε : ℝ} {p : Fin m}

def DeletedChild.transition (d : DeletedChild C) : TransitionRequest m := ⟨d.sign, d.band, 0, 1⟩

def DeletedChild.Margin (d : DeletedChild C) (η : ℝ) : Prop :=
  0 < η ∧ d.exponent + 4 * η ≤ 0 ∧
    ∀ x ∈ C.tree.children d.sign d.band 0, d.exponent < x → d.exponent + 4 * η ≤ x

theorem DeletedChild.margin (d : DeletedChild C) : ∃ η, d.Margin η := by
  let I := (C.tree.children d.sign d.band 0 ∩ Iic 0) ∩ Ioi d.exponent
  have finite : I.Finite := (C.tree.children_left_finite d.sign d.band 0 0).inter_of_left _
  obtain ⟨a, a0, low⟩ := exists_pos_le_on finite (fun x => x - d.exponent) (fun x h => sub_pos.mpr h.2)
  let r := min a (-d.exponent)
  have pos : 0 < r := lt_min a0 (neg_pos.mpr d.negative)
  have small : d.exponent + 4 * (r / 4) ≤ 0 := by unfold r; linarith [min_le_right a (-d.exponent)]
  refine ⟨r / 4, by positivity, small, ?_⟩
  intro x child after
  rcases le_total 0 x with h|h
  · exact small.trans h
  have member : x ∈ I := ⟨⟨child, h⟩, after⟩
  unfold r
  linarith [low x member, min_le_left a (-d.exponent)]

def collarFraction (ε : ℝ) := Real.exp (-1) * ε / 2

theorem collarFraction_pos (low : 0 < ε) : 0 < collarFraction ε := by
  unfold collarFraction
  positivity

theorem collarLower (A : ControlledPacketTests F b R ι) (angle : ∀ i, ε ≤ (A.test i).geometry.epsilon p) :
    ∃ H, CommonFar A H ∧ ∀ i s z, z ∈ ((A.test i).geometry.room s p).collar →
      H.Ready (A.test i).path z.re →
      collarFraction ε * (A.test i).path.joinCost p z.re ≤
        (((A.test i).geometry.determination s p).scale p z).re := by
  obtain ⟨H, common, late⟩ := controlledFamily_lateFloors A 1 (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨H, common, ?_⟩
  intro i s z hz ready
  let T := A.test i
  have start := T.geometry.commonStart_lt_of_mem_room hz.1
  have accurate := (A.geometry_error_bound i _ (T.cut_le_re_of_mem_room hz.1)).trans
    (late i _ (T.geometry.path_start.trans_lt start) ready).1
  have r := T.geometry.rates_positive s p z.re hz.1.1
  have u := T.geometry.epsilon_positive p
  have thin := quarter_collar_is_thin _ _ _ _ r u.le (T.geometry.error.nonnegative _) accurate
    (T.geometry.collar_width_quarter s p _ hz.1.1)
  have v0 : 0 ≤ T.path.joinCost p z.re := div_nonneg (Real.exp_pos _).le r.le
  refine le_trans ?_ (collar_scale_re_lower T.geometry s p z hz thin)
  unfold collarFraction
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ v0) two_pos.le
  exact (mul_le_mul_of_nonneg_left (angle i) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) u.le)

#print axioms DeletedChild.margin
#print axioms collarLower

end Hilbert16.CleanRoom.Route
