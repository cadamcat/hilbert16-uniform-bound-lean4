import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutForwardJets
import Hilbert16.CleanRoom.LayoutInverseBounds
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackedRegime
/-! # Conditioning a selected layout by its inverse Jacobian

A power room and an inverse Jacobian bound at the tracked centers
suffice for all the forward, record and inverse bounds. The choice of
powers uses only the requested order, the available source exponent
and the inverse Jacobian exponent.
Source: `05-elimination.tex:184–220,413–435,495–506,653–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem boundsAt_of_jacobian (order pw loss : ℕ) :
    ∃ p : Powers, p.availableSource = pw ∧ pw < p.inverseSource ∧
      ∀ {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
        {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
        {source : RootCertificate P A} {X I E : Endpoint source}
        {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
        (time : ℕ → ℕ) (point : ℕ → Space (X.n + e)) (ρ : ℕ → ℝ),
      let q := fun i => L.assemble (time i) (point i)
      Tracks E.anchors.point E.b q time →
      Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
      RoomIn q ρ pw (frozenSlice C.oldFree q) E.field.core.realDomain →
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
        (fderiv ℝ (L.square (time i)) (point i)).IsInvertible ∧
        ‖(fderiv ℝ (L.square (time i)) (point i)).inverse‖ ≤ K * (ρ i ^ loss)⁻¹) →
      L.boundsAt time point ρ order p none := by
  obtain ⟨p, size, margin, condition⟩ :=
    boundsAt_of_forward order pw loss (fun _ => 0) (fun _ => 0)
  refine ⟨p, size, margin, ?_⟩
  intro T m k n F b P A source X I E C e r L time point ρ q track lim unit room inverse
  obtain ⟨K, hK, inv⟩ := inverse
  obtain ⟨c, M, hc, hM, jets⟩ := L.forward_jets (max order 2) track unit room
  obtain ⟨start, tail⟩ := eventually_atTop.mp (unit.and (inv.and jets))
  refine condition L time point ρ c (max K M) M start lim (fun i hi => (tail i hi).1)
    hc (hK.trans_le (le_max_left _ _)) ?_ ?_ (fun i hi => (tail i hi).2.1.1) ?_ ?_
  · exact fun i hi _ hx => ((tail i hi).2.2 _ hx).1
  · intro i hi x hx
    exact ((tail i hi).2.2 x hx).2.1.contDiffWithinAt
  · intro i hi
    exact (tail i hi).2.1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (inv_nonneg.mpr (pow_nonneg (tail i hi).1.1.le _)))
  · intro i hi x hx j lo high
    obtain ⟨left, right⟩ := ((tail i hi).2.2 x hx).2.2 j lo high
    simp only [pow_zero, inv_one, mul_one]
    exact ⟨left.trans (le_max_right _ _), right⟩

#print axioms boundsAt_of_jacobian

end Hilbert16.CleanRoom.Layout
