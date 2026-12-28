import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.DependentOrdinaryBackgroundCoordinates
set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- An ordinary analytic background vector supplies independent coordinates
on one tail, after choosing a relatively compact ordinary neighborhood.
Source: 02-flags.tex:25–49; 04-calculus.tex:46–57,1107–1135. -/
theorem dependentOrdinaryBackgroundTailCoordinates_exists
    {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (A : FlagSequence F) (hsaturated : Saturated A)
    (ordinary : ℕ → Space n) (hlimit : Tendsto ordinary atTop (𝓝 b))
    (U : Set (Space n)) (hU : IsOpen U) (hb : b ∈ U)
    (background : Space n → Space m) (hanalytic : AnalyticOnNhd ℝ background U)
    (hdependent : ∀ q, ordinary q ∈ U → ∀ i, i ∉ Set.range F.freeNode →
      A.background q i = background (ordinary q) i) :
    ∃ (N : ℕ) (D : RealFlagCoordinates F n b),
      D.ordinaryDomain ⊆ U ∧
      D.freeDomain = {s | ∀ j, 0 < s j} ∧
      D.background = background ∧
      D.flag.scale = (fun q => A.scale (q + N)) ∧
      D.reference = (fun q => Fin.append (ordinary (q + N))
        (fun j => A.scale (q + N) (F.freeNode j))) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hb)
  have hclosed : Metric.closedBall b (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall b (r / 2)).exists_bound_of_continuousOn
    (hanalytic.continuousOn.mono hclosed)
  have hlimRoom : ∀ᶠ q in atTop, ordinary q ∈ Metric.ball b (r / 2) :=
    hlimit.eventually (Metric.ball_mem_nhds b (half_pos hr))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlimRoom
  have htail : StrictMono (fun q : ℕ => q + N) := fun _ _ h => Nat.add_lt_add_right h N
  have hOrdinary : ∀ q, ordinary (q + N) ∈ Metric.ball b (r / 2) := by
    intro q
    exact hN (q + N) (by omega)
  have hsub : Metric.ball b (r / 2) ⊆ U := Metric.ball_subset_closedBall.trans hclosed
  let D := dependentOrdinaryBackgroundCoordinates (A.tail N) (hsaturated.tail N)
    (fun q => ordinary (q + N)) (hlimit.comp htail.tendsto_atTop)
    (Metric.ball b (r / 2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hr))
    hOrdinary background (hanalytic.mono hsub) (max M 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (fun t ht => (hM t (Metric.ball_subset_closedBall ht)).trans (le_max_left _ _))
    (fun q i hi => hdependent (q + N) (hsub (hOrdinary q)) i hi)
  exact ⟨N, D, hsub, rfl, rfl, rfl, rfl⟩

end Hilbert16.TerminalAtlas
