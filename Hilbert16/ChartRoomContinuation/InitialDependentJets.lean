import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialAffineGrowth
import Hilbert16.ChartRoomContinuation.InitialAffineJets
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealPaths
/-! # Finite-order real jets of dependent logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The later real rates and jet bounds control a leading affine row at a
common logarithm floor. Source: `02-flags.tex:338–364,366–387,409–424`. -/
theorem initialAffine_jets_from_later_exists {m k : ℕ} {F : FlagSignature m k} (i lead : Fin m)
    (later : i < lead) (c : Fin m → ℝ) (before : ∀ l, l < lead → c l = 0)
    (positive : 0 < c lead) {B M : ℝ} (rateCap : 0 ≤ B) (backgroundCap : 0 ≤ M)
    (p N : ℕ) (order : 1 ≤ N) :
    ∃ (constant floor : ℝ) (power : ℕ), 0 ≤ constant ∧
      ∀ (P : FreePath F) (β : ℝ → ℝ) (u : ℝ), Smooth β →
        (∀ l, i < l → floor ≤ P.referenceLog l u) →
        (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, i < l → P.referenceLog l u / 2 ≤ P.rate l u) →
        (∀ l s, i < l → l ≤ s → P.rate s u ≤ P.rate l u) →
        (∀ l, i < l → JetsAt N B p (P.referenceLog l) u) →
        (∀ r, r ≤ N → |iteratedDeriv r β u| ≤ M) →
        JetsAt N constant power (affSum c P.referenceLog β) u := by
  obtain ⟨floorControl, controls⟩ :=
    initialAffine_growth_control_exists c lead before positive backgroundCap
  obtain ⟨constant, floorJets, power, nonnegative, estimate⟩ :=
    initialAffine_jets_of_control_exists c lead positive rateCap backgroundCap p N
  let floor := max 2 (max floorControl floorJets)
  refine ⟨constant, floor, power, nonnegative, ?_⟩
  intro P β u smooth logs gaps rates ordered jets bg
  have two : 2 ≤ floor := le_max_left _ _
  have floorControlLe : floorControl ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
  have floorJetsLe : floorJets ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
  have rateOne (l : Fin m) (after : i < l) : 1 ≤ P.rate l u := by
    have big := two.trans (logs l after)
    linarith only [rates l after, big]
  have comparison (l : Fin m) (after : lead ≤ l) : P.referenceLog l u ≤ P.referenceLog lead u := by
    rcases eq_or_lt_of_le after with equal | lt
    · simp [equal]
    · have large := two.trans (gaps lead l later lt)
      linarith only [large]
  have control := controls P.referenceLog β u (floorControlLe.trans (logs lead later))
    (fun s lt => floorControlLe.trans (gaps lead s later lt)) (rateOne lead later)
    (fun s lt => ordered lead s later lt.le)
    (fun s after => zero_le_one.trans (rateOne s (later.trans_le after)))
    (by simpa only [iteratedDeriv_zero] using bg 0 (Nat.zero_le _))
    (by simpa only [iteratedDeriv_one] using bg 1 order)
  have smoothLog (l : Fin m) : Smooth (P.referenceLog l) := fun r =>
    (P.referenceLog_smooth l).of_le (by exact_mod_cast le_top)
  exact estimate P.referenceLog β u control smoothLog smooth (floorJetsLe.trans (logs lead later))
    (fun l after => (by norm_num : (1 : ℝ) ≤ 2).trans (two.trans (logs l (later.trans_le after))))
    comparison (fun l after => jets l (later.trans_le after)) (fun r _ hr => bg r hr)

/-- A dependent logarithm has a common finite-order jet bound when the
later real logarithms and the background satisfy the corresponding bounds.
Source: `02-flags.tex:338–364,366–387`. -/
theorem initialDependent_jets_exists {m k : ℕ} {F : FlagSignature m k} {i : Fin m}
    (dependent : i ∉ Set.range F.freeNode) {B M : ℝ} (rateCap : 0 ≤ B) (backgroundCap : 0 ≤ M)
    (p N : ℕ) (order : 1 ≤ N) :
    ∃ (constant floor : ℝ) (power : ℕ), 0 ≤ constant ∧
      ∀ (P : FreePath F) (u : ℝ), P.start < u →
        (∀ l, i < l → floor ≤ P.referenceLog l u) →
        (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, i < l → P.referenceLog l u / 2 ≤ P.rate l u) →
        (∀ l s, i < l → l ≤ s → P.rate s u ≤ P.rate l u) →
        (∀ l, i < l → JetsAt N B p (P.referenceLog l) u) →
        (∀ r, r ≤ N → |iteratedDeriv r (fun v => P.referenceBackground v i) u| ≤ M) →
        JetsAt N constant power (P.referenceLog i) u := by
  obtain ⟨lead, later, positive, before⟩ := F.leading i dependent
  obtain ⟨constant, floor, power, nonnegative, estimate⟩ :=
    initialAffine_jets_from_later_exists (F := F) i lead later (F.coefficient i) before positive
      rateCap backgroundCap p N order
  refine ⟨constant, floor, power, nonnegative, ?_⟩
  intro P u past logs gaps rates ordered jets bg
  let β (v : ℝ) := P.referenceBackground v i
  have smooth : Smooth β := fun r =>
    (contDiff_pi.mp P.referenceBackground_smooth i).of_le (by exact_mod_cast le_top)
  exact JetsAt.congr (fun v hv => P.dependent_agreement i v hv dependent) past
    (estimate P β u smooth logs gaps rates ordered jets bg)

#print axioms initialAffine_jets_from_later_exists
#print axioms initialDependent_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
