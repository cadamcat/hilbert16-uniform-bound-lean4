import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutoffLoss
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.RootTargets.RootThreshold
/-!
# The actual family's cutoff loss on one strengthened threshold

Keep the original family, evaluations and bound constant while imposing
the common relative cutoff loss on every original collar.
Source: 03-separation.tex:270–294,1335–1365.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

/-- The same original bounds can carry a single vanishing relative loss
for all actual cutoff derivatives, with their constant unchanged. -/
theorem leaf_family_cutoff_loss {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (cutoff : ι → Bool → Fin m → ℂ → ℂ)
    (D : ℝ) (hD : 0 ≤ D)
    (hlog : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).collar →
      B.threshold.Ready (A.test i).path z.re → ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ (cutoff i sign j) z direction) ≤
        D * (A.test i).path.referenceLog j z.re) :
    ∃ (B' : DifferentiatedPacketBounds A E) (loss : VanishingModulus),
      B'.constant = B.constant ∧ loss.value = (fun u => Real.exp (-u)) ∧
      (∀ i u, B'.threshold.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).collar →
        B'.threshold.Ready (A.test i).path z.re → ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
        logPlusNorm (fderiv ℝ (cutoff i sign j) z direction) ≤
          loss.value z.re * (A.test i).path.joinCost j z.re := by
  obtain ⟨loss, Hl, hloss, hHl, hpaid⟩ := leaf_join_cutoff_loss_modulus A D hD
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ Hl.comparisons⟩
  have hbase : ∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u :=
    fun _ _ hu e he => hu e (List.mem_append_left _ he)
  have hexpr : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · exact hHl e he
  let B' := Hilbert16.RootTargets.differentiatedPacketBounds_of_stronger B H hbase hexpr
  refine ⟨B', loss, rfl, hloss, hbase, ?_⟩
  intro i sign j z hz hu direction hdir
  exact (hlog i sign j z hz (hbase i z.re hu) direction hdir).trans
    (hpaid i sign j z hz.1 (fun e he => hu e (List.mem_append_right _ he)))

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
