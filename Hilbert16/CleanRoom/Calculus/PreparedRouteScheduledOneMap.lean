import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionGrowth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionMaps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReweight
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTwoMaps
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveScalarNear
/-! # Exact pullback on the independent neighborhoods -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {δ : Space E.m} {β : Space D.m}
  {u : Space (E.n + E.k) → Space (D.n + D.k)} {f g : Space (D.n + D.k) → ℝ}
  {order target loss : ℕ}

/-- An exact affine change or an exact selection costs no
derivative orders and no powers. The image is the center of the
earlier comparison ball.
Source: `05-elimination.tex:233–245,254–269,383–400`. -/
theorem TwoMaps.exact_pull (R : TwoMaps D E β δ u u)
    (close : D.Compares β order target f g) (growth : D.Grows β order loss g) :
    E.Compares δ order target (f ∘ u) (g ∘ u) ∧ E.Grows δ order loss (g ∘ u) := by
  have both {s : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)} {p : ℕ}
      (near : E.NearSamples s z) (hs : StrictMono s) (power : 1 ≤ p) :
      let W := monomialValue E.field δ ∘ z
      let cut := frozenSlice E.oldFree z
      NearIn z W p cut order target (fun _ => f ∘ u) (fun _ => g ∘ u) ∧
        GrowIn z W p cut order loss (fun _ => g ∘ u) := by
    intro W cut
    have reach := near.tendsto_source hs
    have lim : Tendsto W atTop (𝓝 0) := (R.uncut.monomial_zero R.positive).comp reach
    have pos : ∀ᶠ a in atTop, 0 < W a := Eventually.of_forall fun _ => Real.exp_pos _
    have unit := pos.and (lim.eventually (ge_mem_nhds one_pos))
    have same : monomialValue D.field β ∘ (u ∘ z) =ᶠ[atTop] W := reach.eventually R.width
    have aligned := R.maps.map_near near hs
    have clock := R.strict.comp hs
    let slice := frozenSlice D.oldFree (u ∘ z)
    have maps := (R.forward 1).1.maps (R.smooth.mono fun _ h => h.1.differentiableAt)
      near hs power lim pos (u ∘ z) slice (by simp)
      (fun a x hx i => (R.fixed x i).trans ((hx i).trans (R.fixed (z a) i).symm))
    have jets := (R.forward order).1.growth (R.smooth.mono fun _ h => h.1.contDiffAt) near hs power lim
    have first := ((close aligned clock le_rfl).same_width same).comp_right' jets maps (by simp) unit
    have second := ((growth aligned clock le_rfl).same_width same).comp_right' jets maps unit
    rw [mul_zero, Nat.sub_zero] at first
    rw [mul_zero, add_zero] at second
    exact ⟨first, second⟩
  constructor
  · intro s z p near hs power
    exact (both near hs power).1
  · intro s z p near hs power
    exact (both near hs power).2

#print axioms TwoMaps.exact_pull

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
