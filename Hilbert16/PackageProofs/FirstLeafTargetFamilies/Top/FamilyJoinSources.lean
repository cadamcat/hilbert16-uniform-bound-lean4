import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinSource
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinSourceThreshold
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.RootTargets.RootThreshold
/-!
# Supported sources from the same family's actual cutoff and join bounds

Raise the original differentiated packet threshold by one finite allowed
comparison threshold. The actual cutoff and adjacent-value functions then
supply supported sources with one positive precision and one prefactor.
Source: 03-separation.tex:270–294,379–411,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The same family and evaluations carry the actual supported join
sources above strengthened original bounds with unchanged constant. -/
theorem leaf_family_join_sources (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (j : Fin m) (hj : j.val + 1 < m) (cutoff lower upper : ι → Bool → ℂ → ℂ)
    (K β Dcut : ℝ) (hK : 0 < K) (hβ : 0 < β) (hDcut : 0 ≤ Dcut)
    (hlog : ∀ i sign z, z ∈ ((A.test i).geometry.room sign j).collar →
      B.threshold.Ready (A.test i).path z.re → ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ (cutoff i sign) z direction) ≤
        Dcut * (A.test i).path.referenceLog j z.re)
    (hjoin : ∀ i sign z, z ∈ ((A.test i).geometry.room sign j).collar →
      B.threshold.Ready (A.test i).path z.re →
      ‖lower i sign z - upper i sign z‖ ≤ K * Real.exp (-β * (A.test i).path.joinCost j z.re)) :
    ∃ (B' : DifferentiatedPacketBounds A E)
      (source : ∀ i sign, PacketSource (E i) sign ⟨j.val + 1, hj⟩ B'.threshold),
      B'.constant = B.constant ∧
      (∀ i u, B'.threshold.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u) ∧
      ∀ i sign,
        (source i sign).mechanism = .join j (Nat.lt_succ_self _) ∧
        (∀ z ∈ ((A.test i).geometry.room sign j).collar,
          (source i sign).value z = (upper i sign z - lower i sign z) *
            (fderiv ℝ (cutoff i sign) z Complex.I - Complex.I * fderiv ℝ (cutoff i sign) z 1)) ∧
        (∀ z, z ∉ ((A.test i).geometry.room sign j).collar → (source i sign).value z = 0) ∧
        (source i sign).cost = (fun z => (A.test i).path.joinCost j z.re) ∧
        (source i sign).costLower = 1 ∧ (source i sign).precision = β / 2 ∧
        (source i sign).prefactor = 2 * K := by
  classical
  obtain ⟨Hp, hHp, hpaid⟩ := leaf_join_reference_loss_threshold A Dcut β hDcut hβ
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ Hp.comparisons⟩
  have hbase : ∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u :=
    fun _ _ hu e he => hu e (List.mem_append_left _ he)
  have hexpr : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · exact hHp e he
  let B' := Hilbert16.RootTargets.differentiatedPacketBounds_of_stronger B H hbase hexpr
  have supplier := fun i sign => leaf_supported_join_source (E i) sign j hj H
    (cutoff i sign) (lower i sign) (upper i sign) K β hK hβ
    (fun z hz hu direction hdir =>
      (hlog i sign z hz (hbase i z.re hu) direction hdir).trans
        (hpaid i sign j z hz.1 (fun e he => hu e (List.mem_append_right _ he))))
    (fun z hz hu => hjoin i sign z hz (hbase i z.re hu))
  choose source hsource using supplier
  exact ⟨B', source, rfl, hbase, hsource⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
