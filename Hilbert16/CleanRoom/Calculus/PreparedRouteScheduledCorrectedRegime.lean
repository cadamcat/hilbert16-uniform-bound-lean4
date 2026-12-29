import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonWords
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
/-! # Selecting a regime for corrected inputs of an ordinary recipe -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source}

/-- Accept a prescribed vanishing displacement along any cofinal
selection, fixing just the original free positions. An eventual
condition on the chosen hits holds everywhere after selection.
Source: `05-elimination.tex:84–98,387–400`. -/
theorem NoCut.corrected_regime (uncut : E.NoCut) {t : ℕ → ℕ} (ht : StrictMono t)
    (u : ℕ → Space (E.n + E.k)) (small : Tendsto u atTop (𝓝 0))
    (fixed : ∀ a i, u a (Fin.natAdd E.n (E.oldFree i)) = 0)
    {ok : ℕ → Prop} (late : ∀ᶠ a in atTop, ok a) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ a, ok (s a)) ∧
      RegimeAt E.field.core (fun a => E.anchors.point (t (s a)) + u (s a)) := by
  let x (a : ℕ) := E.anchors.point (t a) + u a
  obtain ⟨r, hr, room⟩ := uncut.room (fun _ => 1)
  have inside : ∀ᶠ a in atTop, x a ∈ E.field.core.realDomain := by
    filter_upwards [ht.tendsto_atTop.eventually room, small.eventually (ball_mem_nhds _ hr)]
      with a allowed near
    refine allowed ⟨?_, fun i => ?_⟩
    · simpa only [region, mem_ball, dist_eq_norm, x, add_sub_cancel_left, sub_zero, pow_zero, mul_one]
        using near
    · exact add_eq_left.mpr (fixed a i)
  obtain ⟨N, all⟩ := eventually_atTop.mp (inside.and late)
  let v (a : ℕ) := a + N
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  have covered (a : ℕ) := all (v a) (Nat.le_add_left _ _)
  have close : Tendsto (fun a => x (v a) - E.anchors.point (t (v a))) atTop (𝓝 0) := by
    simpa only [x, add_sub_cancel_left, Function.comp_def] using small.comp hv.tendsto_atTop
  obtain ⟨w, hw, W, hits⟩ := packet_perturbation_regime
    (reindex E.anchors (t ∘ v) (ht.comp hv)) (x ∘ v) (fun a => (covered a).1) close
  exact ⟨v ∘ w, hv.comp hw, fun a => (covered (w a)).2, W, funext hits⟩

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
