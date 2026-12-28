import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
/-!
# Endpoint-complete cover of the original coupled domain

Closed pure pieces together with the open collars include each collar
endpoint and cover every point of the selected coupled domain.
Source: 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every actual coupled-domain point is either in a closed pure piece or
in an open interpolation collar, including both collar endpoints.
Source: 03-separation.tex:270–294. -/
theorem coupled_domain_closed_cover (G : AngularGeometry P) (sign : Bool) (p : Fin m)
    (z : ℂ) (hz : z ∈ coupledDomain G sign p) :
    (∃ j : Fin m, j ≤ p ∧ z ∈ coupledClosedInterior G sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar := by
  classical
  by_cases hcollar : ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar
  · exact Or.inr hcollar
  apply Or.inl
  obtain ⟨j, hj, hroom, hstop⟩ := hz
  have hcommon : G.commonStart < z.re := by
    simpa only [G.common_start] using hroom.1
  refine ⟨j, hj, hroom, ?_, ?_⟩
  · intro hpositive
    let previous : Fin m := ⟨j.val - 1, by omega⟩
    have hprevious : previous < j := by change previous.val < j.val; dsimp [previous]; omega
    have hstart : (G.room sign previous).start < z.re := by
      simpa only [G.common_start] using hcommon
    have hlower : (G.room sign previous).good z.re -
        (G.room sign previous).collarWidth z.re < signedHeight sign z := by
      simpa only [G.entering_boundary sign j hpositive z.re hcommon] using hroom.2.1
    by_contra hupper
    have hheight : signedHeight sign z < (G.room sign previous).good z.re +
        (G.room sign previous).collarWidth z.re := lt_of_not_ge hupper
    have hordered := (G.room sign previous).ordered z.re hstart
    have hside := (G.room sign previous).side_positive z.re hstart
    have hprevroom : z ∈ (G.room sign previous).domain :=
      ⟨hstart, hordered.1.trans hlower, by linarith [hordered.2.1, hordered.2.2]⟩
    apply hcollar
    refine ⟨previous, hprevious.trans_le hj, hprevroom, ?_⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hstrict
    have htop : signedHeight sign z < (G.room sign j).good z.re +
        (G.room sign j).collarWidth z.re := by simpa only [if_pos hstrict] using hstop
    by_contra hbottom
    have hheight : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re <
        signedHeight sign z := lt_of_not_ge hbottom
    exact hcollar ⟨j, hstrict, hroom, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
