import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Placement
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Window
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Moved
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.MovedProxies
/-!
# Safe left columns on the same coupling at a later anchor

The new test retains the path, geometry, values and proxy barrier. Its
backstep contains a safe search interval past every fixed threshold.
Source: 03-separation.tex:106–112,799–817,1243–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafIsolation.Backstep
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R Unit} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)

theorem exists_moved_left_columns (B₀ : CoupledProxyFamily G)
    (g₀ : CoupledProxyGrowth G B₀) :
    ∃ (B a : ℝ) (hle : R.backstep ≤ B)
      (ha : ∀ i, (A.test i).workingAnchor ≤ a)
      (hord : ∀ i, (A.test i).ordinary.start ≤ a - B)
      (hpath : ∀ i, (A.test i).path.start ≤ a - B)
      (hgeo : ∀ i, (A.test i).workingAnchor - R.backstep = a - B),
      Nonempty (CoupledLeftColumns (movedCoupled B hle a ha hord hpath hgeo G)
        (movedProxies G B hle a ha hord hpath hgeo B₀)
        (movedGrowth G B hle a ha hord hpath hgeo B₀ g₀)) := by
  obtain ⟨B, a, σ, hle, hcut, hσcut, hfit, hanchor, hnarrowσ, hstartσ, hreadyσ, hreg, hfront⟩ :=
    exists_moved_window B₀ g₀
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hconstlog : 0 < (A.test ()).geometry.constant * Real.log 4 :=
    mul_pos (A.test ()).geometry.constant_positive hlog
  have ha : ∀ i, (A.test i).workingAnchor ≤ a := by
    intro i; cases i; exact hanchor
  have hgeo : ∀ i, (A.test i).workingAnchor - R.backstep = a - B := by
    intro i; cases i; exact hcut
  have hord : ∀ i, (A.test i).ordinary.start ≤ a - B := by
    intro i; cases i; rw [← hcut]; exact (A.test ()).backstep_room
  have hpath : ∀ i, (A.test i).path.start ≤ a - B := by
    intro i; cases i; rw [← hcut]; exact (A.test ()).path_backstep
  have hσ : a - B ≤ σ := by rw [← hcut]; exact hσcut
  have hmax : max (a - B) σ = σ := max_eq_right hσ
  let M := movedCoupled B hle a ha hord hpath hgeo G
  let P := movedProxies G B hle a ha hord hpath hgeo B₀
  let g := movedGrowth G B hle a ha hord hpath hgeo B₀ g₀
  let T := (movedFamily B hle a ha hord hpath hgeo).test ()
  have hstart : T.geometry.commonStart + g.backstep ≤ σ := hstartσ
  obtain ⟨col, hlo, hhi, hcolready, hsafe⟩ :=
    exists_safeColumn_with_ready_at g σ () hσ hstart hreadyσ
  have L : CoupledLeftColumns M P g := by
    refine coupledLeftColumns_of_premises g (fun _ => col) (fun _ => σ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      change max (a - B) σ ≤ col
      rw [hmax]
      exact hlo
    · intro i
      change (B₀.narrowing ()).geometry.commonStart < col
      exact hnarrowσ.trans_le hlo
    · intro i
      exact hstart.trans hlo
    · intro i
      change col ≤ max (a - B) σ + R.safeIntervalLength
      rw [hmax]
      exact hhi
    · intro i
      change max (a - B) σ + R.safeIntervalLength ≤ a
      rw [hmax]
      linarith
    · intro i
      change (A.test ()).geometry.constant * Real.log 4 ≤
        a - max (a - B) σ - R.safeIntervalLength
      rw [hmax]
      linarith
    · intro i left hleft
      exact hreg left hleft
    · intro i u hu
      exact hcolready u hu
    · intro i z hz hre
      exact hsafe z hz hre
    · intro i z hz
      exact hfront col hlo z hz
  exact ⟨B, a, hle, ha, hord, hpath, hgeo, ⟨L⟩⟩

end Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns
