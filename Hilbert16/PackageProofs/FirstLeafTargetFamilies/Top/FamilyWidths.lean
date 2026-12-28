import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GoodCollarMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootFamilyUniform
import Hilbert16.RootTargets.RootWidths
/-!
# Common widths on the original coupled family

The selected family's angular powers and positive collar constants give
one width exponent and margin constant at its existing far threshold.
Source: 03-separation.tex:91–112,174–205,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- Common side and collar widths, and their quadratic margin, for the
same coupling and its already chosen threshold. -/
theorem leaf_family_widths
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {p : Fin m} {ell : Space m} (G : CoupledFamily S.family S.evaluation p ell)
    (far : CoupledFarThreshold G) :
    ∃ W : ℕ,
      (∀ i sign j u, (S.family.test i).geometry.commonStart < u →
        far.threshold.Ready (S.family.test i).path u →
        1 / ((1 + (S.family.test i).path.referenceLog j u) ^ W *
          (S.family.test i).path.rate j u) ≤
            ((S.family.test i).geometry.room sign j).sideWidth u ∧
        1 / ((1 + (S.family.test i).path.referenceLog j u) ^ W *
          (S.family.test i).path.rate j u) ≤
            ((S.family.test i).geometry.room sign j).collarWidth u) ∧
      (∀ i sign j u, (S.family.test i).geometry.commonStart < u →
        far.threshold.Ready (S.family.test i).path u →
        S.controls.epsilon j / (S.family.commonBound * (S.family.test i).path.rate j u ^ 2) ≤
          ((S.family.test i).geometry.room sign j).collarWidth u) ∧
      ∀ i sign j u, ((S.family.test i).geometry.room sign j).start < u →
        ((S.family.test i).geometry.room sign j).collarWidth u ≤
          S.controls.epsilon j / (4 * (S.family.test i).path.rate j u ^ 2) := by
  classical
  let ε0 : ℝ := (Finset.univ : Finset (Fin m)).inf'
    ⟨p, Finset.mem_univ _⟩ S.controls.epsilon
  have hεpos : 0 < ε0 :=
    (Finset.lt_inf'_iff _).mpr fun j _ => S.controls.epsilon_positive j
  obtain ⟨Ws, hWs⟩ := Hilbert16.RootTargets.exists_side_width_power (F := F)
    (Bpow := S.controls.bufferPower) (C := S.family.commonBound)
  obtain ⟨Wc, hWc⟩ := Hilbert16.RootTargets.exists_collar_width_power_uniform (F := F)
    (C := S.family.commonBound) (ε0 := ε0) (Ppow := S.controls.polylogPower)
    S.family.commonBound_positive hεpos
  refine ⟨max Ws Wc, ?_, ?_, ?_⟩
  · intro i sign j u hstart hready
    have hroom := far.room_ready i u hstart hready sign j
    have hside := hWs (S.family.test i).geometry (S.family.geometry_bound i)
      (S.controls.buffer_bound i) sign j u hroom
    have hεle : ∀ j', ε0 ≤ (S.family.test i).geometry.epsilon j' := by
      intro j'
      rw [S.controls.epsilon_fixed i j']
      exact Finset.inf'_le S.controls.epsilon (Finset.mem_univ j')
    have hcollar := hWc (S.family.test i).geometry (S.family.geometry_bound i)
      (S.controls.polylog_bound i) hεle sign j u hroom
    have href : 1 < (S.family.test i).path.referenceLog j u :=
      (S.family.test i).geometry.reference_positive sign j j u hroom
    have hbase : (1 : ℝ) ≤ 1 + (S.family.test i).path.referenceLog j u := by linarith
    have hrate := (S.family.test i).geometry.rates_positive sign j u hroom
    exact ⟨Hilbert16.RootTargets.one_div_reference_antitone hbase hrate
        (le_max_left _ _) hside,
      Hilbert16.RootTargets.one_div_reference_antitone hbase hrate
        (le_max_right _ _) hcollar⟩
  · intro i sign j u hstart hready
    exact controlled_good_collar_margin S.family S.controls.epsilon
      S.controls.epsilon_fixed i sign j u (far.room_ready i u hstart hready sign j)
  · intro i sign j u hu
    rw [← S.controls.epsilon_fixed i j]
    exact (S.family.test i).geometry.collar_width_quarter sign j u hu

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
