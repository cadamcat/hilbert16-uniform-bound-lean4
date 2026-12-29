import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.OrdinaryBox
/-! # Transport of a real bound on a common domain

The old ordinary neighborhood can be cut down inside the open
ordinary domain. The free inputs of its anchors are unchanged.
Source: `04-calculus.tex:197–205,561–586`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem PacketFormula.BoundedNear.of_domain_eq {f g : Space (n + k) → ℝ}
    (bounded : PacketFormula.BoundedNear A.point b f)
    (eq : EqOn f g P.core.realDomain) :
    PacketFormula.BoundedNear A.point b g := by
  obtain ⟨r, M, hr, hM, test⟩ := bounded
  obtain ⟨s, hs, room⟩ := Metric.isOpen_iff.mp P.core.ordinaryDomain_open b P.core.ordinary_contains
  refine ⟨min r s, M, lt_min hr hs, hM, ?_⟩
  filter_upwards [test] with i hi t ht
  have inside : Fin.append t (fun j => A.point i (Fin.natAdd n j)) ∈ P.core.realDomain := by
    apply (P.core.real_domain_product _).mpr
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨room (Metric.ball_subset_ball (min_le_right _ _) ht),
      ((P.core.real_domain_product _).mp (A.admissible i)).2⟩
  rw [← eq inside]
  exact hi _ (Metric.ball_subset_ball (min_le_left _ _) ht)

end Hilbert16.CleanRoom
