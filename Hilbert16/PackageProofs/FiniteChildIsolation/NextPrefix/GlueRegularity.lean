import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CollarTopology
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CoupledCover
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamGlue
import Hilbert16.PackageProofs.WeightedMaximum.NamedPieces
/-!
# Continuous differentiability of the actual seam gluing

Pure-piece and collar neighbourhood formulas give continuous
differentiability on the entire original coupled domain.
Source: 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}

theorem seamGlue_local (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) (sign : Bool) (v : Fin m → ℂ → ℂ) :
    (∀ (j : Fin m), j ≤ p → ∀ z, z ∈ coupledClosedInterior T.geometry sign j p →
      seamGlue rule sign v =ᶠ[𝓝 z] v j) ∧
    (∀ (j : Fin m) (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      seamGlue rule sign v =ᶠ[𝓝 z] (fun w =>
        (1 - (rule sign j hj).value w) * v j w +
          (rule sign j hj).value w * v ⟨j.val + 1, by omega⟩ w)) ∧
    ((∀ j, ContDiffOn ℝ 1 (v j) (T.geometry.room sign j).domain) →
      ContDiffOn ℝ 1 (seamGlue rule sign v) (coupledDomain T.geometry sign p)) := by
  refine ⟨fun j hjp z hz => seamGlue_closed rule left right v hjp hz,
    fun j hj z hz => seamGlue_collar rule left right v hj hz, ?_⟩
  intro hv z hz
  rcases coupled_domain_closed_cover T.geometry sign p z hz with
    ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hvj := (hv j).contDiffAt
      ((Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.bandRoom_domain_isOpen (T.geometry.room sign j)).mem_nhds hpiece.1)
    exact (hvj.congr_of_eventuallyEq (seamGlue_closed rule left right v hjp hpiece)).contDiffWithinAt
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnext := Hilbert16.PackageProofs.WeightedMaximum.next_band_of_collar T.geometry hjnext hcollar
    have ha := (hv j).contDiffAt
      ((Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.bandRoom_domain_isOpen (T.geometry.room sign j)).mem_nhds hcollar.1)
    have hb := (hv next).contDiffAt
      ((Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.bandRoom_domain_isOpen (T.geometry.room sign next)).mem_nhds hnext)
    have hχ := ((rule sign j hj).smooth.contDiffAt
      ((inner_collar_isOpen T.geometry sign j hjnext).mem_nhds hcollar)).of_le
        (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    have hmodel : ContDiffAt ℝ 1 (fun w =>
        (1 - (rule sign j hj).value w) * v j w +
        (rule sign j hj).value w * v next w) z :=
      ((contDiffAt_const.sub hχ).mul ha).add (hχ.mul hb)
    exact (hmodel.congr_of_eventuallyEq (seamGlue_collar rule left right v hj hcollar)).contDiffWithinAt

/-- Pointwise regularity of the seam gluing from the regularity, at the point, of the pieces the
gluing reads near it. Source: 03-separation.tex:270–294. -/
theorem seamGlue_contDiffAt (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) (sign : Bool) (v : Fin m → ℂ → ℂ)
    {z : ℂ} (hz : z ∈ coupledDomain T.geometry sign p)
    (hint : ∀ j, j ≤ p → z ∈ coupledClosedInterior T.geometry sign j p → ContDiffAt ℝ 1 (v j) z)
    (hcol : ∀ (j : Fin m) (hj : j < p), z ∈ (T.geometry.room sign j).collar →
      ContDiffAt ℝ 1 (v j) z ∧ ContDiffAt ℝ 1 (v ⟨j.val + 1, by omega⟩) z) :
    ContDiffAt ℝ 1 (seamGlue rule sign v) z := by
  rcases coupled_domain_closed_cover T.geometry sign p z hz with
    ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · exact (hint j hjp hpiece).congr_of_eventuallyEq (seamGlue_closed rule left right v hjp hpiece)
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    obtain ⟨ha, hb⟩ := hcol j hj hcollar
    have hχ := ((rule sign j hj).smooth.contDiffAt
      ((inner_collar_isOpen T.geometry sign j hjnext).mem_nhds hcollar)).of_le
        (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    have hmodel : ContDiffAt ℝ 1 (fun w =>
        (1 - (rule sign j hj).value w) * v j w +
        (rule sign j hj).value w * v ⟨j.val + 1, hjnext⟩ w) z :=
      ((contDiffAt_const.sub hχ).mul ha).add (hχ.mul hb)
    exact hmodel.congr_of_eventuallyEq (seamGlue_collar rule left right v hj hcollar)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
