import Hilbert16.PackageProofs.WeightedMaximum.NamedPieces
import Hilbert16.PackageProofs.TerminalIsolation.PieceCentral
/-!
# The packet of the original seam gluing

The literal glued value and the glued scales satisfy the packet identities.
The original scalar join estimates and finite supported sources are retained.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {ell : Space m} {H : RateThreshold m}

/-- A closed interior point of a band in the coupled domain lies at or below the band's side. -/
theorem coupledClosedInterior_belowSide {P : FreePath F} (geometry : AngularGeometry P)
    {j q : Fin m} (hjq : j ≤ q) {z : ℂ}
    (hz : z ∈ coupledClosedInterior geometry sign j q) (hzc : z ∈ coupledDomain geometry sign q) :
    z ∈ (geometry.room sign j).belowSide := by
  refine ⟨hz.1, ?_⟩
  by_cases hj : j < q
  · have hstart := hz.1.1
    have ho := (geometry.room sign j).ordered z.re hstart
    have hc := (geometry.room sign j).collar_positive z.re hstart
    have hs := (geometry.room sign j).side_positive z.re hstart
    have h := hz.2.2 hj
    linarith [ho.2.1]
  · have hjeq : j = q := le_antisymm hjq (not_lt.mp hj)
    subst hjeq
    exact (Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side geometry hzc).le

/-- A collar point of a band lies below the side of that band and of the next band, and below
the entering collar's top of the next band. -/
theorem coupledCollar_belowSide_next {P : FreePath F} (geometry : AngularGeometry P)
    {j : Fin m} (hj : j.val + 1 < m) {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign j).belowSide ∧ z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).belowSide ∧
      signedHeight sign z < (geometry.room sign ⟨j.val + 1, hj⟩).good z.re +
        (geometry.room sign ⟨j.val + 1, hj⟩).collarWidth z.re := by
  have hstart := hz.1.1
  have hcommon : geometry.commonStart < z.re := by
    rw [← geometry.common_start sign j]
    exact hstart
  have hnext := Hilbert16.PackageProofs.WeightedMaximum.next_band_of_collar geometry hj hz
  have ho := (geometry.room sign j).ordered z.re hstart
  have hs := (geometry.room sign j).side_positive z.re hstart
  have hup := (abs_lt.mp hz.2).2
  have hnest := geometry.contours_nested sign j hj z.re hcommon
  have ho' := (geometry.room sign ⟨j.val + 1, hj⟩).ordered z.re hnext.1
  have hs' := (geometry.room sign ⟨j.val + 1, hj⟩).side_positive z.re hnext.1
  have hc' := (geometry.room sign ⟨j.val + 1, hj⟩).collar_positive z.re hnext.1
  exact ⟨⟨hz.1, by linarith [ho.2.1]⟩, ⟨hnext, by linarith [ho'.2.1]⟩, by linarith⟩

/-- The piece domains of a band and the next contain the window points of its collar. -/
theorem coupledPiece_mem_collar
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    {j : Fin m} (hj : j < p) (hjnext : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).collar) (hwin : T.InWindow H z.re) :
    z ∈ (T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ ∧
      z ∈ (T.geometry.room sign ⟨j.val + 1, hjnext⟩).domain ∩
        E.domain sign ⟨(⟨j.val + 1, hjnext⟩ : Fin m).castSucc,
          prefixCoefficients ell ⟨j.val + 1, hjnext⟩⟩ := by
  obtain ⟨hb, hb', ht'⟩ := coupledCollar_belowSide_next T.geometry hjnext hz
  refine ⟨⟨hz.1, hdomain j hj.le z ⟨hb, hwin⟩ (fun _ => by
    have := (abs_lt.mp hz.2).2
    linarith)⟩, ⟨hb'.1, hdomain ⟨j.val + 1, hjnext⟩
      (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj) z ⟨hb', hwin⟩ (fun _ => ht')⟩⟩

end Hilbert16.PackageProofs.TerminalIsolation
