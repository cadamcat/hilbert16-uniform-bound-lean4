import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimates.Construction.RealGood
import Hilbert16.PackageProofs.PathEstimates.Construction.RealInduction
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.Tail
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
/-!
# The regime uniformly over a tail of anchors

For controlled variations of the explicit paths of a saturated sequence, the
node values and all gaps are uniformly large on the full ranges after
`anchor - B`, for a tail of anchors. Hence the quantitative regime of the
contour construction holds there with the common constants of the uniform
path estimates.
-/

noncomputable section

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

theorem eventually_exp_ge (F0 : ℝ) : ∀ᶠ u in atTop, F0 ≤ Real.exp u := by
  filter_upwards [eventually_ge_atTop F0] with u hu
  have := Real.add_one_le_exp u; linarith

/-- The regime holds uniformly on a tail of anchors. -/
theorem uniform_regime (hA : Saturated A) (hJ : 1 ≤ J) (U : UniformPathEstimates V N)
    {w εmin : ℝ} (hw : 0 < w) (hε : 0 < εmin) :
    Tail (startOf V) (fun q u => ∀ h : U.first ≤ q,
      Regime (U.estimate q h) U.constant U.polylogPower w εmin u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  have hC0 : 0 ≤ U.constant := U.constant_positive.le
  obtain ⟨F0, hF0⟩ := eventually_atTop.1 (eventually_Qf m hC0 hε U.polylogPower (w := w))
  obtain ⟨G0, hG0⟩ := eventually_atTop.1 (eventually_Qg m hC0 hw hε U.polylogPower)
  obtain ⟨u0, hu0⟩ := eventually_atTop.1 (U.error.tends_zero.eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨u1, hu1⟩ := eventually_atTop.1 (eventually_exp_ge F0)
  have h1 : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  have h2 : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
      G0 ≤ gapFun V q p.1 p.2 u) := by
    apply Tail.all
    intro p
    by_cases hp : p.1 < p.2
    · exact ((hall p.1).gap_large p.2 hp G0).mono fun q u _ h _ => h
    · exact Tail.of_forall fun q u _ h => absurd h hp
  have h3 := Tail.start_ge (tendsto_startOf V) (max u0 u1)
  refine ((h1.and h2).and h3).mono fun q u hu ⟨⟨hexp, hgap⟩, hst⟩ hq => ?_
  refine ⟨hu, ?_, fun i => ?_, fun i l hil => ?_⟩
  · exact ((U.error_bound q hq u).trans (hu0 u (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hst))))
  · apply hF0
    exact (hu1 u (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hst))).trans (hexp i)
  · exact hG0 _ (hgap (i, l) hil)

end Hilbert16.PackageProofs.UniformContours
