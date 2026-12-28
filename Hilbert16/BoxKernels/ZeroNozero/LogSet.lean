import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockCover
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ClockSet
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.BoxKernels.ZeroNozero.ZShortPres
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The compact set of logarithmic-clock passage arguments of a nozero box

The packed arguments of logarithmic-clock passages with bounded prefactor and
length whose normalized profiles and start state keep the room of the factor
form a compact set. A uniform time slack keeps the profiles in a larger
ball, so the compact set lies in the admitted inputs of the
logarithmic-clock family with that slack.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

/-- The profile exponents of a box. -/
def boxρ : Fin N.profiles.count → ℝ := fun j => (N.profiles.clockPower j : ℝ)

/-- Packed passage arguments with bounded prefactor and length whose profiles
and start state keep the factor room. -/
def logSet (b0 Λ : ℝ) : Set (Space (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1)) :=
  {y | |cpInc (blk1 _ 1 y)| ≤ b0 ∧ |cpRatio (blk1 _ 1 y)| ≤ Λ ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ‖complexify (Fin.append (cpOrd (blk1 _ 1 y))
      (expProfiles (boxρ N) (cpRatio (blk1 _ 1 y)) s (cpStart (blk1 _ 1 y)))) -
        boxOrdCenter N‖ ≤ N.factor.radius) ∧
    ‖((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius}

/-- The profile-ball function of a packed argument at a time. -/
def logProfileGap (w : Space (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1) × ℝ) : ℝ :=
  ‖complexify (Fin.append (cpOrd (blk1 _ 1 w.1))
    (expProfiles (boxρ N) (cpRatio (blk1 _ 1 w.1)) w.2 (cpStart (blk1 _ 1 w.1)))) -
      boxOrdCenter N‖

theorem logProfileGap_continuous : Continuous (logProfileGap N) := by
  apply Continuous.norm
  apply Continuous.sub _ continuous_const
  apply (complexify_continuous _).comp
  apply continuous_pi
  intro i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, cpOrd]
    exact (continuous_apply _).comp ((blk1 _ 1).continuous.comp continuous_fst)
  · simp only [Fin.append_right, expProfiles, cpStart]
    have h1 : Continuous (fun w : Space (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1)
        × ℝ => cpRatio (blk1 _ 1 w.1)) :=
      (continuous_apply _).comp ((blk1 _ 1).continuous.comp continuous_fst)
    exact ((continuous_apply _).comp ((blk1 _ 1).continuous.comp continuous_fst)).mul
      (Real.continuous_exp.comp ((continuous_const.mul h1).mul continuous_snd))

theorem zcoord_abs_le {n : ℕ} (x : Space n) (c : ComplexSpace n) (radius : ℝ)
    (h : ‖complexify x - c‖ ≤ radius) (i : Fin n) : |x i| ≤ radius + ‖c‖ := by
  have hcoord : ‖complexify x i - c i‖ ≤ radius :=
    (norm_le_pi_norm (complexify x - c) i).trans h
  calc |x i| = ‖(x i : ℂ)‖ := by simp
    _ = ‖((x i : ℂ) - c i) + c i‖ := by congr 1; ring
    _ ≤ ‖(x i : ℂ) - c i‖ + ‖c i‖ := norm_add_le _ _
    _ ≤ radius + ‖c‖ := add_le_add hcoord (norm_le_pi_norm c i)

theorem logSet_isBounded (b0 Λ : ℝ) : Bornology.IsBounded (logSet N b0 Λ) := by
  set R : ℝ := N.factor.radius + ‖N.factor.center‖ + |b0| + |Λ| with hRdef
  have hr := N.factor.radius_positive.le
  have hc0 := norm_nonneg N.factor.center
  have hb0 := abs_nonneg b0
  have hΛ0 := abs_nonneg Λ
  have hR : 0 ≤ R := by rw [hRdef]; positivity
  have hcenter : ‖boxOrdCenter N‖ ≤ ‖N.factor.center‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact norm_le_pi_norm N.factor.center (Fin.castAdd 1 i)
  apply (isBounded_closedBall (x := (0 : Space (1 + 1 + N.profiles.count +
      N.factor.ordinaryCount + 1))) (r := R)).subset
  intro y hy
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs]
  have hprofiles :
      ‖complexify (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y))) -
          boxOrdCenter N‖ ≤ N.factor.radius := by
    have h := hy.2.2.1 0 ⟨le_rfl, zero_le_one⟩
    have hzero : expProfiles (boxρ N) (cpRatio (blk1 _ 1 y)) 0 (cpStart (blk1 _ 1 y)) =
        cpStart (blk1 _ 1 y) := by
      funext j; simp [expProfiles]
    rw [hzero] at h
    exact h
  refine Fin.lastCases ?_ (fun q => ?_) i
  · have hstate := hy.2.2.2
    have hc : ‖N.factor.center (Fin.last _)‖ ≤ ‖N.factor.center‖ :=
      norm_le_pi_norm N.factor.center (Fin.last _)
    have hz : |blk2 _ 1 y 0| ≤ N.factor.radius + ‖N.factor.center‖ := by
      calc |blk2 _ 1 y 0| = ‖((blk2 _ 1 y 0 : ℝ) : ℂ)‖ := by simp
        _ = ‖(((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)) +
            N.factor.center (Fin.last _)‖ := by congr 1; ring
        _ ≤ ‖((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)‖ +
            ‖N.factor.center (Fin.last _)‖ := norm_add_le _ _
        _ ≤ N.factor.radius + ‖N.factor.center‖ := add_le_add hstate hc
    have : blk2 _ 1 y 0 = y (Fin.last _) := rfl
    rw [← this]
    linarith
  · rw [Fin.castSucc]
    change |(blk1 _ 1 y) q| ≤ R
    refine Fin.addCases (fun q => ?_) (fun l => ?_) q
    · refine Fin.addCases (fun q => ?_) (fun j => ?_) q
      · refine Fin.addCases (fun t => ?_) (fun t => ?_) q
        · have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
          subst t
          have hi : |cpInc (blk1 _ 1 y)| ≤ |b0| := hy.1.trans (le_abs_self b0)
          have : |cpInc (blk1 _ 1 y)| ≤ R := by linarith
          simpa [cpInc] using this
        · have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
          subst t
          have hi : |cpRatio (blk1 _ 1 y)| ≤ |Λ| := hy.2.1.trans (le_abs_self Λ)
          have : |cpRatio (blk1 _ 1 y)| ≤ R := by linarith
          simpa [cpRatio] using this
      · have hcoord := zcoord_abs_le
          (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y)))
          (boxOrdCenter N) N.factor.radius hprofiles (Fin.natAdd N.factor.ordinaryCount j)
        have hvalue : (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y)))
            (Fin.natAdd N.factor.ordinaryCount j) = cpStart (blk1 _ 1 y) j := by simp
        rw [hvalue] at hcoord
        have : |cpStart (blk1 _ 1 y) j| ≤ R := by linarith
        simpa [cpStart] using this
    · have hcoord := zcoord_abs_le
        (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y)))
        (boxOrdCenter N) N.factor.radius hprofiles (Fin.castAdd N.profiles.count l)
      have hvalue : (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y)))
          (Fin.castAdd N.profiles.count l) = cpOrd (blk1 _ 1 y) l := by simp
      rw [hvalue] at hcoord
      have : |cpOrd (blk1 _ 1 y) l| ≤ R := by linarith
      simpa [cpOrd] using this

theorem logSet_isCompact (b0 Λ : ℝ) : IsCompact (logSet N b0 Λ) := by
  set n := 1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1
  have hS : ∀ s : ℝ, IsClosed {y : Space n | logProfileGap N (y, s) ≤ N.factor.radius} :=
    fun s => isClosed_le ((logProfileGap_continuous N).comp
      (continuous_id.prodMk continuous_const)) continuous_const
  have h1 : IsClosed {y : Space n | |cpInc (blk1 _ 1 y)| ≤ b0} :=
    isClosed_le ((continuous_apply _).comp (blk1 _ 1).continuous).abs continuous_const
  have h2 : IsClosed {y : Space n | |cpRatio (blk1 _ 1 y)| ≤ Λ} :=
    isClosed_le ((continuous_apply _).comp (blk1 _ 1).continuous).abs continuous_const
  have h4 : IsClosed {y : Space n |
      ‖((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius} :=
    isClosed_le ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp
      (blk2 _ 1).continuous)).sub continuous_const).norm continuous_const
  have h3 : IsClosed (⋂ s ∈ Icc (0 : ℝ) 1,
      {y : Space n | logProfileGap N (y, s) ≤ N.factor.radius}) :=
    isClosed_biInter fun s _ => hS s
  have e : logSet N b0 Λ = {y : Space n | |cpInc (blk1 _ 1 y)| ≤ b0} ∩
      {y : Space n | |cpRatio (blk1 _ 1 y)| ≤ Λ} ∩
      (⋂ s ∈ Icc (0 : ℝ) 1, {y : Space n | logProfileGap N (y, s) ≤ N.factor.radius}) ∩
      {y | ‖((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius} := by
    ext y
    simp only [logSet, mem_inter_iff, mem_iInter, mem_setOf_eq, logProfileGap]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  have hcl : IsClosed (logSet N b0 Λ) := by
    rw [e]; exact ((h1.inter h2).inter h3).inter h4
  exact Metric.isCompact_of_isClosed_isBounded hcl (logSet_isBounded N b0 Λ)

/-- A uniform time slack keeps the profiles of the compact set in the larger
ball. -/
theorem logSet_slack (b0 Λ : ℝ) :
    ∃ δ > 0, ∀ y ∈ logSet N b0 Λ, ∀ s ∈ Icc (-δ) (1 + δ),
      logProfileGap N (y, s) < 3 / 2 * N.factor.radius := by
  set n := 1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1
  set W : Set (Space n × ℝ) := {w | logProfileGap N w < 3 / 2 * N.factor.radius} with hW
  have hWo : IsOpen W := isOpen_lt (logProfileGap_continuous N) continuous_const
  have hsub : logSet N b0 Λ ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    have := hy.2.2.1 s hs
    have hr := N.factor.radius_positive
    show logProfileGap N (y, s) < _
    unfold logProfileGap
    linarith
  obtain ⟨u, v, _, hvo, hu, hv, huv⟩ := generalized_tube_lemma (logSet_isCompact N b0 Λ)
    isCompact_Icc hWo hsub
  obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_superset_of_Icc hvo hv zero_le_one
  refine ⟨δ / 2, half_pos hδ, fun y hy s hs => ?_⟩
  have hsv : s ∈ v := hIoo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact huv (show (y, s) ∈ u ×ˢ v from ⟨hu hy, hsv⟩)

/-- The logarithmic-clock family of a nozero box with a given prefactor bound
and time slack. -/
def boxLogData (him : |(N.factor.center (Fin.last _)).im| < N.factor.radius)
    (inc : ℝ) (hinc : 0 < inc) (hsmall : inc * N.factor.field.bound < N.factor.radius / 2)
    (δ : ℝ) (hδ : 0 < δ) : LogFlowData N.profiles.count N.factor.ordinaryCount where
  field := N.factor.field
  center := N.factor.center
  radius := N.factor.radius
  radius_pos := N.factor.radius_positive
  room := N.factor.larger_room
  imag_small := him
  ρ := boxρ N
  inc := inc
  inc_pos := hinc
  inc_small := hsmall
  slack := δ
  slack_pos := hδ

theorem logSet_sub_inputs (him : |(N.factor.center (Fin.last _)).im| < N.factor.radius)
    (inc : ℝ) (hinc : 0 < inc) (hsmall : inc * N.factor.field.bound < N.factor.radius / 2)
    (b0 Λ δ : ℝ) (hδ : 0 < δ) (hb0 : b0 < inc)
    (hslack : ∀ y ∈ logSet N b0 Λ, ∀ s ∈ Icc (-δ) (1 + δ),
      logProfileGap N (y, s) < 3 / 2 * N.factor.radius) :
    logSet N b0 Λ ⊆ (boxLogData N him inc hinc hsmall δ hδ).inputsM := by
  intro y hy
  refine ⟨⟨lt_of_le_of_lt hy.1 hb0, fun s hs => hslack y hy s hs⟩, ?_⟩
  have hB := N.factor.field.bound_positive
  exact state_room_margin N.factor.radius_positive him (by positivity) hsmall hy.2.2.2

#print axioms logSet_isCompact
#print axioms logSet_slack
#print axioms logSet_sub_inputs

end Hilbert16.BoxKernels
