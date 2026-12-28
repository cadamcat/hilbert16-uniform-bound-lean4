import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ChartRoomContinuation.InitialAffineGrowth
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.LeadingDifference
import Hilbert16.FlagPaths.RealCalc
/-! # Lower real rates of dependent logarithms and gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

/-- The later nodes give a half-log rate bound for a positive leading affine
row. The same estimate applies when the row represents a logarithm gap.
Source: `02-flags.tex:366–387,409–424`. -/
theorem initialAffine_rate_floor_exists {m k : ℕ} {F : FlagSignature m k} (i lead : Fin m)
    (later : i < lead) (c : Fin m → ℝ) (before : ∀ l, l < lead → c l = 0)
    (positive : 0 < c lead) {M : ℝ} (backgroundCap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (β : ℝ → ℝ) (u : ℝ), Smooth β →
      (∀ l, i < l → floor ≤ P.referenceLog l u) →
      (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      (∀ l, i < l → P.referenceLog l u / 2 ≤ P.rate l u) →
      (∀ l s, i < l → l ≤ s → P.rate s u ≤ P.rate l u) →
      |β u| ≤ M → |deriv β u| ≤ M →
      affSum c P.referenceLog β u / 2 ≤ deriv (affSum c P.referenceLog β) u := by
  obtain ⟨floor, controls⟩ := initialAffine_growth_control_exists c lead before positive backgroundCap
  let rateFloor := max 2 (2 * (4 * coeffMass c / (3 * c lead)))
  refine ⟨max floor rateFloor, ?_⟩
  intro P β u smooth logs gaps rates ordered val der
  have rateOne (l : Fin m) (after : i < l) : 1 ≤ P.rate l u := by
    have big := (le_max_left 2 _).trans ((le_max_right floor rateFloor).trans (logs l after))
    linarith only [rates l after, big]
  have cost : 4 * coeffMass c / (3 * c lead) ≤ P.rate lead u := by
    have big := (le_max_right 2 _).trans ((le_max_right floor rateFloor).trans (logs lead later))
    linarith only [rates lead later, big]
  have control := controls P.referenceLog β u ((le_max_left _ _).trans (logs lead later))
    (fun s order => (le_max_left _ _).trans (gaps lead s later order)) (rateOne lead later)
    (fun s order => ordered lead s later order.le)
    (fun s order => zero_le_one.trans (rateOne s (later.trans_le order))) val der
  exact initialAffine_half_growth (fun l n => (P.referenceLog_smooth l).of_le (by exact_mod_cast le_top))
    smooth control cost

/-- Each dependent logarithm has half-log growth from the ordered rates and
logarithm floors of the later nodes. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialDependent_rate_floor_exists {m k : ℕ} {F : FlagSignature m k} {i : Fin m}
    (dependent : i ∉ Set.range F.freeNode) {M : ℝ} (backgroundCap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, i < l → floor ≤ P.referenceLog l u) →
      (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      (∀ l, i < l → P.referenceLog l u / 2 ≤ P.rate l u) →
      (∀ l s, i < l → l ≤ s → P.rate s u ≤ P.rate l u) →
      |P.referenceBackground u i| ≤ M → |deriv (fun v => P.referenceBackground v i) u| ≤ M →
      P.referenceLog i u / 2 ≤ P.rate i u := by
  obtain ⟨lead, later, positive, before⟩ := F.leading i dependent
  obtain ⟨floor, estimate⟩ :=
    initialAffine_rate_floor_exists (F := F) i lead later (F.coefficient i) before positive backgroundCap
  refine ⟨floor, ?_⟩
  intro P u past logs gaps rates ordered value derivative
  let β (v : ℝ) := P.referenceBackground v i
  have smooth : Smooth β := fun r =>
    (contDiff_pi.mp P.referenceBackground_smooth i).of_le (by exact_mod_cast le_top)
  have germ : P.referenceLog i =ᶠ[𝓝 u] affSum (F.coefficient i) P.referenceLog β :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds past) (fun v hv => P.dependent_agreement i v hv dependent)
  rw [germ.eq_of_nhds, FreePath.rate, germ.deriv_eq]
  exact estimate P β u smooth logs gaps rates ordered value derivative

/-- A gap between dependent nodes has half-gap growth from the later nodes'
ordered rates and logarithm floors. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialDependent_pair_rate_floor_exists {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j : Fin m} (order : i < j)
    (left : i ∉ Set.range F.freeNode) (right : j ∉ Set.range F.freeNode)
    {M : ℝ} (backgroundCap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, i < l → floor ≤ P.referenceLog l u) →
      (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      (∀ l, i < l → P.referenceLog l u / 2 ≤ P.rate l u) →
      (∀ l s, i < l → l ≤ s → P.rate s u ≤ P.rate l u) →
      (∀ l, |P.referenceBackground u l| ≤ M) →
      (∀ l, |deriv (fun v => P.referenceBackground v l) u| ≤ M) →
      (P.referenceLog i u - P.referenceLog j u) / 2 ≤ P.rate i u - P.rate j u := by
  obtain ⟨lead, before, positive⟩ := exists_leading_difference A left right order
  have later : i < lead := by
    by_contra! h
    rw [F.triangular i lead h, F.triangular j lead (h.trans order.le), sub_self] at positive
    exact (lt_irrefl 0) positive
  let c (l : Fin m) := F.coefficient i l - F.coefficient j l
  obtain ⟨floor, estimate⟩ := initialAffine_rate_floor_exists (F := F) i lead later c before positive
    (add_nonneg backgroundCap backgroundCap)
  refine ⟨floor, ?_⟩
  intro P u past logs gaps rates ordered values derivatives
  let β (v : ℝ) := P.referenceBackground v i - P.referenceBackground v j
  have smoothBg (l : Fin m) : Smooth (fun v => P.referenceBackground v l) := fun r =>
    (contDiff_pi.mp P.referenceBackground_smooth l).of_le (by exact_mod_cast le_top)
  have smooth := (smoothBg i).sub (smoothBg j)
  have smoothLog (l : Fin m) : Smooth (P.referenceLog l) := fun r =>
    (P.referenceLog_smooth l).of_le (by exact_mod_cast le_top)
  have germ : (fun v => P.referenceLog i v - P.referenceLog j v) =ᶠ[𝓝 u] affSum c P.referenceLog β := by
    filter_upwards [Ioi_mem_nhds past] with v hv
    rw [P.dependent_agreement i v hv left, P.dependent_agreement j v hv right]
    simp only [affSum, c, β, sub_mul, Finset.sum_sub_distrib]
    ring
  have bgValue : |β u| ≤ M + M := (abs_sub _ _).trans (add_le_add (values i) (values j))
  have bgRate : |deriv β u| ≤ M + M := by
    rw [show deriv β u = deriv (fun v => P.referenceBackground v i) u -
      deriv (fun v => P.referenceBackground v j) u from
      deriv_sub (((smoothBg i) 1).differentiable (by norm_num) u)
        (((smoothBg j) 1).differentiable (by norm_num) u)]
    exact (abs_sub _ _).trans (add_le_add (derivatives i) (derivatives j))
  have sameRate : P.rate i u - P.rate j u = deriv (affSum c P.referenceLog β) u :=
    (deriv_sub (((smoothLog i) 1).differentiable (by norm_num) u)
      (((smoothLog j) 1).differentiable (by norm_num) u)).symm.trans germ.deriv_eq
  have sameValue : P.referenceLog i u - P.referenceLog j u = affSum c P.referenceLog β u := germ.eq_of_nhds
  rw [sameRate, sameValue]
  exact estimate P β u smooth logs gaps rates ordered bgValue bgRate

#print axioms initialAffine_rate_floor_exists
#print axioms initialDependent_rate_floor_exists
#print axioms initialDependent_pair_rate_floor_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
