import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.L2Amp
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2RoomClosed
import Hilbert16.TerminalAnnuli.L2Sep
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogReverse
/-!
# The compact set of cell centers

In the bounded-slope regime the pairs of an ordinary block and a signed
amplitude of actual points lie in a compact set: the ordinary block is
within the factor radius of the factor center, the signed amplitude lies in
a closed interval away from zero, and every profile rate at that amplitude
is separated from zero. Every point of this set is a valid center of a
logarithmic spec.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The parameter pair of an actual parameter. -/
def l2Pair (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) (p : Space a) :
    Space (N.factor.ordinaryCount + 1) :=
  Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary p) (signedAmp C N p)

/-- Admissible cell centers. -/
def l2CenterSet (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) (m cs Cs : ℝ) :
    Set (Space (N.factor.ordinaryCount + 1)) :=
  {q | (∀ l, ‖((q (Fin.castSucc l) : ℝ) : ℂ) -
      N.factor.center (Fin.castAdd 1 (Fin.castAdd N.profiles.count l))‖ ≤ N.factor.radius) ∧
    cs ≤ |q (Fin.last _)| ∧ |q (Fin.last _)| ≤ Cs ∧
    ∀ j, m ≤ |l2Rate C N (q (Fin.last _)) j|}

theorem l2Rate_continuous (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (j : Fin N.profiles.count) : Continuous fun A0 : ℝ => l2Rate C N A0 j := by
  unfold l2Rate
  fun_prop

theorem l2CenterSet_closed (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (m cs Cs : ℝ) : IsClosed (l2CenterSet C N m cs Cs) := by
  have hlast : Continuous fun q : Space (N.factor.ordinaryCount + 1) => q (Fin.last _) :=
    continuous_apply _
  simp only [l2CenterSet, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun l => isClosed_le ?_ continuous_const
    exact ((Complex.continuous_ofReal.comp (continuous_apply (Fin.castSucc l))).sub
      continuous_const).norm
  · exact isClosed_le continuous_const hlast.abs
  · exact isClosed_le hlast.abs continuous_const
  · refine isClosed_iInter fun j => isClosed_le continuous_const ?_
    exact ((l2Rate_continuous C N j).comp hlast).abs

theorem l2CenterSet_bounded (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (m cs Cs : ℝ) : Bornology.IsBounded (l2CenterSet C N m cs Cs) := by
  rw [isBounded_iff_subset_closedBall 0]
  refine ⟨‖N.factor.center‖ + N.factor.radius + |Cs|, fun q hq => ?_⟩
  obtain ⟨hord, _, hCs, _⟩ := hq
  have hR : 0 ≤ ‖N.factor.center‖ + N.factor.radius + |Cs| := by
    have := N.factor.radius_positive
    positivity
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_
  refine Fin.lastCases ?_ (fun l => ?_) i
  · rw [Real.norm_eq_abs]
    have := le_abs_self Cs
    have := norm_nonneg N.factor.center
    linarith [N.factor.radius_positive]
  · rw [← Complex.norm_real]
    have h1 := norm_le_pi_norm N.factor.center (Fin.castAdd 1 (Fin.castAdd N.profiles.count l))
    have h2 : ‖((q (Fin.castSucc l) : ℝ) : ℂ)‖ ≤
        ‖((q (Fin.castSucc l) : ℝ) : ℂ) -
          N.factor.center (Fin.castAdd 1 (Fin.castAdd N.profiles.count l))‖ +
        ‖N.factor.center (Fin.castAdd 1 (Fin.castAdd N.profiles.count l))‖ := by
      have := norm_add_le (((q (Fin.castSucc l) : ℝ) : ℂ) -
          N.factor.center (Fin.castAdd 1 (Fin.castAdd N.profiles.count l)))
        (N.factor.center (Fin.castAdd 1 (Fin.castAdd N.profiles.count l)))
      simpa using this
    have := hord l
    have := abs_nonneg Cs
    linarith

theorem l2CenterSet_compact (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (m cs Cs : ℝ) : IsCompact (l2CenterSet C N m cs Cs) :=
  isCompact_of_isClosed_isBounded (l2CenterSet_closed C N m cs Cs)
    (l2CenterSet_bounded C N m cs Cs)

/-- The signed amplitude has the absolute value of the amplitude. -/
theorem abs_signedAmp (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) (p : Space a) :
    |signedAmp C N p| = |N.amplitude p| := by
  unfold signedAmp
  rcases C.sign_cases with h | h <;> simp [h]

/-- Actual parameter pairs are admissible cell centers. -/
theorem l2Pair_mem (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    {cs Cs : ℝ} (hcs : 0 ≤ cs)
    (x : Space (a + 2)) (hx : x ∈ P.region)
    (hA : cs ≤ |N.amplitude (fun i => x (Fin.castAdd 2 i))|)
    (hA' : |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ Cs) :
    l2Pair C N (fun i => x (Fin.castAdd 2 i)) ∈ l2CenterSet C N (l2Margin F cs) cs Cs := by
  refine ⟨fun l => ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, hball, _⟩ := N.bounds x hx
    obtain ⟨hu, _, _⟩ := append3_coord_lt _ _ _ _ hball
    simpa [l2Pair] using (hu l).le
  · simpa [l2Pair, abs_signedAmp] using hA
  · simpa [l2Pair, abs_signedAmp] using hA'
  · intro j
    simpa [l2Pair] using l2sep_at_region_point C N F hfit hm hc hcs x hx hA j

/-- The profile and state blocks of the factor center are controlled by any
actual point. -/
theorem factor_center_bounds {ε : ℝ} (N : AnnulusForm P ε)
    (x : Space (a + 2)) (hx : x ∈ P.region) :
    (∀ l, ‖N.factor.center (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount l))‖ ≤
      N.factor.radius + ε) ∧
    ‖N.factor.center (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) 0)‖ ≤
      N.factor.radius := by
  obtain ⟨hX, hball, _⟩ := N.bounds x hx
  obtain ⟨_, hv, hw⟩ := append3_coord_lt _ _ _ _ hball
  refine ⟨fun l => ?_, ?_⟩
  · have h1 := hv l
    have h2 := hX l
    set X := N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
      (P.coordinate x).2
    have h3 : ‖N.factor.center (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount l))‖ ≤
        ‖((X l : ℝ) : ℂ) - N.factor.center (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount l))‖ +
          ‖((X l : ℝ) : ℂ)‖ := by
      have := norm_sub_le (((X l : ℝ) : ℂ) -
          N.factor.center (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount l)))
        (((X l : ℝ) : ℂ))
      simpa [norm_sub_rev] using this
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    linarith
  · have h1 := hw
    simp only [Complex.ofReal_zero, zero_sub, norm_neg] at h1
    exact h1.le

/-- The flipped pair is as close to the flipped center as the pair is to the center. -/
theorem ampFlip_dist_lt {k : ℕ} (ord : Space k) (A0 : ℝ) (q : Space (k + 1)) {R : ℝ}
    (h : ‖(Fin.snoc (α := fun _ => ℝ) ord A0 : Space (k + 1)) - q‖ < R) :
    ‖(Fin.snoc (α := fun _ => ℝ) ord (-A0) : Space (k + 1)) - ampFlip q‖ < R := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h
  have hc := (pi_norm_lt_iff hR).mp h
  refine (pi_norm_lt_iff hR).mpr (fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h1 := hc (Fin.last k)
    simp only [Pi.sub_apply, Fin.snoc_last, Real.norm_eq_abs] at h1
    simp only [Pi.sub_apply, ampFlip, Fin.snoc_last, Real.norm_eq_abs]
    rw [show -A0 - -q (Fin.last k) = -(A0 - q (Fin.last k)) by ring, abs_neg]
    exact h1
  · have h1 := hc (Fin.castSucc j)
    simp only [Pi.sub_apply, Fin.snoc_castSucc] at h1
    simp only [Pi.sub_apply, ampFlip, Fin.snoc_castSucc]
    exact h1

#print axioms l2CenterSet_compact
#print axioms l2Pair_mem
#print axioms factor_center_bounds
#print axioms ampFlip_dist_lt

end Hilbert16.TerminalAnnuli
