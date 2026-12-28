import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Packet
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Tree
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # The specified ordinary limit and all its independent ordinary jets -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem dist_real_le_dist_complex (x y : Space n) :
    dist x y ≤ dist (fun j => (x j : ℂ)) (fun j => (y j : ℂ)) := by
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  have hj := dist_le_pi_dist (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) j
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at hj
  simpa only [Real.dist_eq, Real.norm_eq_abs] using hj

/-- The real value is already the specified ordinary function on the whole
admitted real domain. Its ordinary jets therefore agree there exactly.
Source: 04-calculus.tex:210–241,623–652; 05-elimination.tex:60–67. -/
theorem Input.ordinaryJet_eq (A : Input n b) (P : RealPacketField Tag F n b)
    (D : PacketData (A.core P)) (order : ℕ) (x : Space (n + k))
    (hx : x ∈ (A.core P).realDomain) :
    (RealPacketField.ofCore (A.core P) D (A.core_real_imaginary P)).ordinaryJet order x =
      iteratedFDeriv ℝ order A.realValue (fun j => x (Fin.castAdd k j)) := by
  let Q := RealPacketField.ofCore (A.core P) D (A.core_real_imaginary P)
  let a := Q.ordinaryInput x
  let z := Q.freeInput x
  obtain ⟨ha, hz⟩ := ((A.core P).real_domain_product x).mp hx
  have hloc : (fun t => Q.value (Fin.append t z)) =ᶠ[𝓝 a] A.realValue := by
    filter_upwards [(A.core P).ordinaryDomain_open.mem_nhds ha] with t ht
    have hOrd : (fun j => (Fin.append t z) (Fin.castAdd k j)) = t := by
      funext j
      exact Fin.append_left t z j
    have hFree : (fun j => (Fin.append t z) (Fin.natAdd n j)) = z := by
      funext j
      exact Fin.append_right t z j
    have hmem : Fin.append t z ∈ (A.core P).realDomain :=
      ((A.core P).real_domain_product _).mpr ⟨hOrd.symm ▸ ht, hFree.symm ▸ hz⟩
    rw [RealPacketField.ofCore_value (A.core_realFunction P) hmem, hOrd]
  exact (hloc.iteratedFDeriv (𝕜 := ℝ) order).self_of_nhds

/-- The ordinary limit retains the entire specified function; every finite
request is narrowed into a ball where that function is analytic. -/
theorem Input.limit (A : Input n b) (P : RealPacketField Tag F n b)
    (D : PacketData (A.core P)) :
    ∃ L : OrdinaryPacketLimit
      (RealPacketField.ofCore (A.core P) D (A.core_real_imaginary P)), L.value = A.realValue := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((A.core P).ordinaryDomain_open.mem_nhds (A.core P).ordinary_contains)
  obtain ⟨s, hs, han⟩ := A.realAnalytic.exists_ball_analyticOnNhd
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  refine ⟨{
    value := A.realValue
    analytic_at := A.realAnalytic
    room := ρ
    room_positive := hρ
    analytic := han.mono (Metric.ball_subset_ball (min_le_right r s))
    room_inside := (Metric.ball_subset_ball (min_le_left r s)).trans hsub
    zero_coefficient := A.array_zero
    convergence := ?_ }, rfl⟩
  intro order R
  let R' := requestWithRoom R (ballRoom R.ordinary ρ hρ)
  have href : R.Refines R' :=
    refines_requestWithRoom R.refines_refl R.ordinary (ballRoom R.ordinary ρ hρ)
      inter_subset_left inter_subset_left
  refine ⟨R', href, ?_, ?_⟩
  · intro t ht
    have hball : dist (fun j => (t j : ℂ)) (fun j => (b j : ℂ)) < ρ :=
      Metric.mem_ball.mp ht.2
    exact (dist_real_le_dist_complex t b).trans_lt hball
  · intro T
    have hzero : (fun q =>
        (RealPacketField.ofCore (A.core P) D (A.core_real_imaginary P)).ordinaryJet order
          (T.point q) - iteratedFDeriv ℝ order A.realValue
          ((RealPacketField.ofCore (A.core P) D (A.core_real_imaginary P)).ordinaryInput
            (T.point q))) = fun _ => 0 := by
      funext q
      rw [A.ordinaryJet_eq P D order (T.point q) (T.point_admissible q)]
      exact sub_self _
    rw [hzero]
    exact tendsto_const_nhds

end Hilbert16.OrdinaryPacketPackages.FunctionSource
