import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SuccessorChildUpgrade
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TransitionIdentity
/-!
# Actual raw values on a common earlier-child region

The selected lift and physical input identify the upgraded raw child with
the later family's literal evaluation. Region membership is kept explicit.
Source: 03-separation.tex:1080–1092,1211–1218.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.ChildUpgradeTransport

/-- Evaluations at the same lifted input have equal values on their
actual domains, with separately supplied input functions. -/
theorem leaf_lifted_empty_jet_eq {Tag : Type} {s : ℕ} {g : LiftedFunction Tag s}
    {D₁ D₂ : Set ℂ} {input₁ input₂ : ℂ → ComplexSpace s}
    (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (lift : E₁.lift = E₂.lift) (z : ℂ) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (input : input₁ z = input₂ z) : E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, _, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, _, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have hlocal₁ := hrep₁ z ⟨hzW₁, hz₁⟩
  have hlocal₂ := hrep₂ z ⟨hzW₂, hz₂⟩
  have heq : g.value r₁ (input₁ z) = g.value r₂ (input₂ z) := by
    rw [← input]
    exact g.overlap r₁ r₂ (htag₁.trans (lift.trans htag₂.symm))
      ⟨hlocal₁.1, by rw [input]; exact hlocal₂.1⟩
  calc
    E₁.jet [] z = g.value r₁ (input₁ z) := by
      simpa only [complexIndependentJet] using hlocal₁.2 []
    _ = g.value r₂ (input₂ z) := heq
    _ = E₂.jet [] z := by
      simpa only [complexIndependentJet] using (hlocal₂.2 []).symm

/-- A same-path successor reads the actual upgraded raw child at every
point in both the selected upgrade region and its own evaluation domain. -/
theorem leaf_earlier_successor_raw_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {a : ℝ} (Z : EarlierChildUpgrade G a)
    (hp : p.val + 1 < m)
    {R' : PacketRequest m n k b} (T : PacketTest F n b R') (E : PacketEvaluation C T)
    (same : SamePacketPath G.test T) (lifts : E.lift = (G.evaluation ()).lift)
    (sign : Bool) (z : ℂ) (hz : z ∈ (Z.selected.geometry.room sign p).fringe)
    (above : (Z.selected.geometry.room sign p).good z.re +
      (Z.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (ready : Z.far.threshold.Ready G.test.path z.re)
    (domain : z ∈ E.domain sign (PacketLabel.child p (prefixCoefficients ell p) a)) :
    (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
      (Z.raw sign).jet [] z := by
  have hlift : (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).lift =
      (Z.raw sign).lift := by
    rw [Z.lift sign, Hilbert16.Blueprint.child_label_next_prefix p ell a hp,
      E.raw_lift, (G.evaluation ()).raw_lift]
    exact congrFun (congrFun lifts sign) _
  exact leaf_lifted_empty_jet_eq _ _ hlift z domain
    (Z.covers_fringe sign z hz above ready)
    (congrFun (samePacketPath_input_eq _ _ same).symm z)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
