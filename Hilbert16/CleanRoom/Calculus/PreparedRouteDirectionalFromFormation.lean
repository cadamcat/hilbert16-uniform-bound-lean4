import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValue
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.BackgroundNeighborhood
import Hilbert16.CleanRoom.Calculus.RecordedCalculation
/-! # The prepared directional store reads its calculated coefficient -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- The uniform limits of two readings of the same scalar agree as
ordinary germs on the original regime. Their calculated cuts can differ.
Source: `04-calculus.tex:197–205,561–586,607–615`. -/
theorem ordinary_limits_of_common_value {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketRegimeWitness C)
    {Q R : RealPacketField Tag F n b} {f : Space (n+k) → ℝ}
    (Qcut : PacketRestriction C Q.core) (Rcut : PacketRestriction C R.core)
    (Qread : EqOn Q.value f Q.core.realDomain) (Rread : EqOn R.value f R.core.realDomain)
    (L : OrdinaryPacketLimit Q) (M : OrdinaryPacketLimit R) : L.value =ᶠ[𝓝 b] M.value := by
  obtain ⟨r, hr, first⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := A) L Qcut Qread
  obtain ⟨s, hs, second⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := A) M Rcut Rread
  filter_upwards [ball_mem_nhds b (lt_min hr hs)] with t near
  have t₁ : t ∈ ball b r := ball_subset_ball (min_le_left r s) near
  have t₂ : t ∈ ball b s := ball_subset_ball (min_le_right r s) near
  let x (a : ℕ) := f (Fin.append t (packetFreeInput (A.point a)))
  have firstLimit : Tendsto x atTop (𝓝 (L.value t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (first ε hε).mono fun a h => by rw [Real.dist_eq]; exact h t t₁
  have secondLimit : Tendsto x atTop (𝓝 (M.value t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (second ε hε).mono fun a h => by rw [Real.dist_eq]; exact h t t₂
  exact tendsto_nhds_unique firstLimit secondLimit

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

end Hilbert16.CleanRoom.Route
