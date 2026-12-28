import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Comparison bounds under a change of reference and a restriction -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {order target loss : ℕ}

namespace ScheduledPreparedEndpoint

theorem SendsBalls.map_near {f : Space (E.n + E.k) → Space (D.n + D.k)}
    (maps : E.SendsBalls D f s) {t : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)}
    (near : E.NearSamples t z) (ht : StrictMono t) : D.NearSamples (s ∘ t) (f ∘ z) := by
  intro ε pos
  obtain ⟨r, hr, room⟩ := maps ε pos
  filter_upwards [near r hr, ht.tendsto_atTop.eventually room] with a ha good
  exact good ha

theorem Compares.of_le {β : Space E.m} {f g : Space (E.n + E.k) → ℝ}
    (close : E.Compares β order target f g) (uncut : E.NoCut)
    (strict : 0 < exponentOfCoordinates E.m β)
    {j a : ℕ} (hj : j ≤ order) (ha : a ≤ target) : E.Compares β j a f g := by
  intro s z p near hs power
  have small := (uncut.monomial_zero strict).comp (near.tendsto_source hs)
  exact (close near hs power).of_le hj ha
    ((small.eventually (ge_mem_nhds one_pos)).mono fun _ h => ⟨Real.exp_pos _, h⟩)

end ScheduledPreparedEndpoint

namespace ScheduledPreparedChain

variable {Tag : Type} {m n k d e : ℕ} {F : FlagSignature m k} {b : Space n}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {Z : Fin (e+1) → RealPacketField Tag F n b} {C : PacketRegimeWitness (Z 0).core}
  {H : ScheduledPreparedChain source free Y B} {J : ScheduledPreparedChain source free Z C}
  {β : Space m} {f f' g g' : Space (n+k) → ℝ}

/-- The restriction preserves a comparison even when the two
expressions agree with the new readings only on smaller open rooms.
Source: `05-elimination.tex:264–281,319–332,439–489`. -/
theorem transfer_comparison (maps : J.endpoint.SendsBalls H.endpoint id s) (hs : StrictMono s)
    (uncut : J.endpoint.NoCut) (strict : 0 < exponentOfCoordinates m β)
    (width : ∀ᶠ x in J.endpoint.sourceFilter, monomialValue (Y 0) β x = monomialValue (Z 0) β x)
    (same : ∀ᶠ x in J.endpoint.sourceFilter, f =ᶠ[𝓝 x] f' ∧ g =ᶠ[𝓝 x] g')
    (close : H.endpoint.Compares β order target f g) :
    J.endpoint.Compares β order target f' g' := by
  intro u z p near hu power
  obtain ⟨c, K, hc, hK, bound⟩ := close (maps.map_near near hu) (hs.comp hu) power
  have small := (uncut.monomial_zero strict).comp (near.tendsto_source hu)
  have radius : Tendsto (fun a => c * monomialValue (Z 0) β (z a) ^ p) atTop (𝓝 0) := by
    have limit := (small.pow p).const_mul c
    rw [zero_pow (show p ≠ 0 by omega), mul_zero] at limit
    exact limit
  have old : NearIn z (monomialValue (Z 0) β ∘ z) p (frozenSlice free z) order target
      (fun _ => f) (fun _ => g) := by
    refine ⟨c, K, hc, hK, ?_⟩
    change ∀ᶠ a in atTop, ∀ x ∈ region z (monomialValue (Y 0) β ∘ z) p (frozenSlice free z) c a,
      ContDiffAt ℝ order f x ∧ ContDiffAt ℝ order g x ∧ ∀ j ≤ order,
        ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ K * monomialValue (Y 0) β (z a) ^ target at bound
    filter_upwards [bound, (near.tendsto_source hu).eventually width] with a h eq
    change ∀ x ∈ ball (z a) (c * monomialValue (Y 0) β (z a) ^ p) ∩ frozenSlice free z a,
      ContDiffAt ℝ order f x ∧ ContDiffAt ℝ order g x ∧ ∀ j ≤ order,
        ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ K * monomialValue (Y 0) β (z a) ^ target at h
    rw [eq] at h
    exact h
  exact old.congr ⟨c, hc, near.on_balls hu radius same⟩ (Eventually.of_forall fun _ => (Real.exp_pos _).le)

theorem transfer_growth (maps : J.endpoint.SendsBalls H.endpoint id s) (hs : StrictMono s)
    (uncut : J.endpoint.NoCut) (strict : 0 < exponentOfCoordinates m β)
    (width : ∀ᶠ x in J.endpoint.sourceFilter, monomialValue (Y 0) β x = monomialValue (Z 0) β x)
    (same : ∀ᶠ x in J.endpoint.sourceFilter, g =ᶠ[𝓝 x] g')
    (growth : H.endpoint.Grows β order loss g) : J.endpoint.Grows β order loss g' := by
  intro u z p near hu power
  obtain ⟨c, K, hc, hK, bound⟩ := growth (maps.map_near near hu) (hs.comp hu) power
  have small := (uncut.monomial_zero strict).comp (near.tendsto_source hu)
  have radius : Tendsto (fun a => c * monomialValue (Z 0) β (z a) ^ p) atTop (𝓝 0) := by
    have limit := (small.pow p).const_mul c
    rw [zero_pow (show p ≠ 0 by omega), mul_zero] at limit
    exact limit
  have old : GrowIn z (monomialValue (Z 0) β ∘ z) p (frozenSlice free z) order loss (fun _ => g) := by
    refine ⟨c, K, hc, hK, ?_⟩
    change ∀ᶠ a in atTop, ∀ x ∈ region z (monomialValue (Y 0) β ∘ z) p (frozenSlice free z) c a,
      ContDiffAt ℝ order g x ∧ ∀ j ≤ order,
        ‖iteratedFDeriv ℝ j g x‖ * monomialValue (Y 0) β (z a) ^ loss ≤ K at bound
    filter_upwards [bound, (near.tendsto_source hu).eventually width] with a h eq
    change ∀ x ∈ ball (z a) (c * monomialValue (Y 0) β (z a) ^ p) ∩ frozenSlice free z a,
      ContDiffAt ℝ order g x ∧ ∀ j ≤ order,
        ‖iteratedFDeriv ℝ j g x‖ * monomialValue (Y 0) β (z a) ^ loss ≤ K at h
    rw [eq] at h
    exact h
  exact old.congr ⟨c, hc, near.on_balls hu radius same⟩ (Eventually.of_forall fun _ => (Real.exp_pos _).le)

#print axioms transfer_comparison
#print axioms transfer_growth

end ScheduledPreparedChain

#print axioms ScheduledPreparedEndpoint.SendsBalls.map_near
#print axioms ScheduledPreparedEndpoint.Compares.of_le

end Hilbert16.CleanRoom
