import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RecedingInnerLabel
import Hilbert16.CleanRoom.Calculus.RecedingWindowLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
/-! # A common depth and inner part for a finite set of labels -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Increasing the level pays a later starting distance, a smaller
angle and a larger side weight at the same side power. -/
theorem LabelValueDecayInnerPastPowerFrom.raise_level
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {sign : Bool} {p : Fin m} {power : ℝ} {H₀ : RateThreshold m} {cut : ι → ℝ}
    {label : PacketLabel m} {q Q : ℕ} (h : q ≤ Q)
    (estimate : LabelValueDecayInnerPastPowerFrom A E sign p label
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
      (leafThreshold H₀ q) cut (q : ℝ)) :
    LabelValueDecayInnerPastPowerFrom A E sign p label
      (1 / ((Q : ℝ) + 1)) ((Q : ℝ) + 1) power (1 / ((Q : ℝ) + 1)) ((Q : ℝ) + 1)
      (leafThreshold H₀ Q) cut (Q : ℝ) := by
  intro i z adm distance narrow
  have level : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h
  have size : (q : ℝ) + 1 ≤ (Q : ℝ) + 1 := by linarith only [level]
  have small : 1 / ((Q : ℝ) + 1) ≤ 1 / ((q : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) size
  have room : z ∈ ((A.test i).geometry.room sign p).domain := adm.1.1
  have levels : ∀ l, p < l → 0 ≤ (A.test i).path.referenceLog l z.re := by
    have top : (rateGapLevelThreshold m (Q : ℝ)).Ready (A.test i).path z.re :=
      fun e he => adm.2.2 e (List.mem_append_right _ he)
    exact fun l _ => (Nat.cast_nonneg Q).trans (rateGapLevelThreshold_log_ge top l)
  have narrower : InnerVerticalAt (A.test i) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power sign p z :=
    narrow.mono_angle_weight room levels small size
  have earlier : z ∈ (A.test i).admittedRegion (leafThreshold H₀ q) sign p .fringe :=
    ⟨adm.1, adm.2.1, leafThreshold_ready_mono h adm.2.2⟩
  have bound := estimate i z earlier (by linarith only [level, distance]) narrower
  have cost0 := joinCost_nonneg_of_mem_room (A.test i) room
  have expBound : Real.exp (-(1 / ((q : ℝ) + 1)) * (A.test i).path.joinCost p z.re) ≤
      Real.exp (-(1 / ((Q : ℝ) + 1)) * (A.test i).path.joinCost p z.re) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact bound.trans (mul_le_mul size expBound (Real.exp_pos _).le (by positivity))

/-- Finitely many selected label estimates can use the same level,
angle, side weight, depth and decay rate. The largest of their levels
pays every estimate on its inner region.
Source: `03-separation.tex:91–112`; `04-calculus.tex:504–534,541–557`. -/
theorem labelValueDecayInnerPastPowerFrom_on_finset
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (sign : Bool) (p : Fin m) (power : ℝ) (H₀ : RateThreshold m) (cut : ι → ℝ)
    (labels : Finset (PacketLabel m))
    (values : ∀ label ∈ labels, ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom A E sign p label
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
      (leafThreshold H₀ q) cut (q : ℝ)) :
    ∃ Q : ℕ, ∀ label ∈ labels, LabelValueDecayInnerPastPowerFrom A E sign p label
      (1 / ((Q : ℝ) + 1)) ((Q : ℝ) + 1) power (1 / ((Q : ℝ) + 1)) ((Q : ℝ) + 1)
      (leafThreshold H₀ Q) cut (Q : ℝ) := by
  classical
  choose q pays using fun label : {label // label ∈ labels} => values label.1 label.2
  refine ⟨labels.attach.sup q, fun label held => ?_⟩
  let a := (⟨label, held⟩ : {label // label ∈ labels})
  exact LabelValueDecayInnerPastPowerFrom.raise_level (Finset.le_sup (f := q) (Finset.mem_attach labels a)) (pays a)

#print axioms LabelValueDecayInnerPastPowerFrom.raise_level
#print axioms labelValueDecayInnerPastPowerFrom_on_finset

end Hilbert16.CleanRoom.Cleanup
